#!/usr/bin/env python3
"""Build the import closure in dependency order and audit the final theorems."""

import argparse
import concurrent.futures as futures
import os
from pathlib import Path
import re
import subprocess

import prepare


def file(module, extension=".lean"):
    return Path(module.replace(".", "/") + extension)


def graph():
    dependencies = {}

    def visit(module):
        if module in dependencies:
            return
        source = file(module).read_text(encoding="utf-8")
        local = set(re.findall(r"^(?:public )?import\s+((?:Wikipedia|JSP992)\.[\w.]+)$",
                               source, re.M))
        dependencies[module] = local
        for child in local:
            visit(child)

    visit("JSP992")
    if {str(file(k)) for k in dependencies if k.startswith("Wikipedia.")} != set(
            prepare.LOCK["modules"]):
        raise ValueError("Upstream import closure does not match upstream.lock.json")
    return dependencies


def build(jobs, output):
    output.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = os.pathsep.join(
        [str(output.resolve()), os.environ.get("LEAN_PATH", "")])
    dependencies = graph()

    def compile_one(module):
        target = output / file(module, ".olean")
        inputs = [file(module)] + [output / file(dep, ".olean") for dep in dependencies[module]]
        if target.exists() and all(p.stat().st_mtime_ns <= target.stat().st_mtime_ns for p in inputs):
            return
        target.parent.mkdir(exist_ok=True, parents=True)
        print("Building", module, flush=True)
        subprocess.run(["lean", "-j2", "-o", str(target), str(file(module))], check=True)

    pending, done, running = set(dependencies), set(), {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted(m for m in pending if dependencies[m] <= done)
            for module in ready[:jobs - len(running)]:
                pending.remove(module)
                running[pool.submit(compile_one, module)] = module
            if not running:
                raise ValueError("Cyclic import graph")
            for task in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                task.result()
                done.add(running.pop(task))
    print(f"Built or up to date: {len(done)} modules", flush=True)


def audit():
    report = subprocess.check_output(["lean", "-j2", "Check.lean"], text=True)
    print(report, end="")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in re.findall(r"^#print axioms (\S+)", Path("Check.lean").read_text(), re.M):
        result = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^]]*)\]", report)
        if not result or set(map(str.strip, result[1].split(","))) - allowed:
            raise ValueError(f"Unexpected or missing axiom report for {name}")


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("-j", type=int, default=2, help="concurrent Lean invocations")
    args.add_argument("--output", type=Path, default=Path(".lake/direct"))
    args.add_argument("--source", type=Path, help="offline path to upstream src/latest")
    options = args.parse_args()
    os.chdir(prepare.ROOT)
    subprocess.run(["lean", "--version"], check=True)
    for path in prepare.LOCK["modules"]:
        prepare.prepare(path, options.source)
    build(options.j, options.output)
    audit()
