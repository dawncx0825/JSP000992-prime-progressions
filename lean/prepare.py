#!/usr/bin/env python3
"""Fetch the locked Green–Tao imports and apply the Lean 4.36 port locally."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parent
LOCK = json.loads((ROOT / "upstream.lock.json").read_text(encoding="utf-8"))
BASE = "https://raw.githubusercontent.com/plby/lean-proofs/" + LOCK["commit"] + "/src/latest/"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepare(path, source):
    if not path.startswith("Wikipedia/") or not path.endswith(".lean") or ".." in path:
        raise ValueError(path)
    item = LOCK["modules"][path]
    final = item.get("ported", item["sha256"])
    destination = ROOT / path
    if destination.exists():
        existing = destination.read_bytes()
        if digest(existing) == final:
            return
        if digest(existing) != item["sha256"]:
            raise ValueError(f"Local edits in {path}, refusing to overwrite")
        data = existing
    elif source is not None:
        data = (source / path).read_bytes()
    else:
        data = subprocess.run(
            ["curl", "-fsSL", "--retry", "3", "--max-time", "60", BASE + path],
            check=True, stdout=subprocess.PIPE,
        ).stdout
    if digest(data) != item["sha256"]:
        raise ValueError(f"Upstream checksum mismatch in {path}")

    # Each edit replaces a half-open range of Unicode character offsets
    # in the original text. Work backwards to preserve the offsets.
    text = data.decode("utf-8")
    for start, end, replacement in reversed(item.get("edits", [])):
        text = text[:start] + replacement + text[end:]
    port = text.encode("utf-8")
    if digest(port) != final:
        raise ValueError(f"Port checksum mismatch in {path}")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(port)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="offline path to upstream src/latest")
    parser.add_argument("-j", type=int, default=6, help="concurrent downloads")
    args = parser.parse_args()
    with ThreadPoolExecutor(max_workers=args.j) as pool:
        list(pool.map(lambda path: prepare(path, args.source), LOCK["modules"]))
    print(f"Verified {len(LOCK['modules'])} modules from {LOCK['commit']}")


if __name__ == "__main__":
    main()
