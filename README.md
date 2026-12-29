# Monochromatic affine patterns in the primes

[Paper](paper/main.pdf) · [Typst source](paper/main.typ) · [Lean theorems](lean/JSP992.lean) · [Axiom report](lean/axioms.txt)

For [JSP-000992](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0901-1000.md#JSP-000992) and [Erdős problem 1187](https://www.erdosproblems.com/1187), the prime-terms question has an affirmative answer. The prime-step question has a negative answer. The same two-coloring excludes every length at least three.

## Statements

| Domain | Prime terms | Prime step |
| --- | --- | --- |
| Positive integers | `JSP992.positive_primes` | `JSP992.positive_obstruction` |
| Integers | `Erdos1187.erdos_1187.parts.i` | `Erdos1187.erdos_1187.parts.ii` |

The integer statements use exact cardinality. [Definitions.lean](lean/JSP992/Definitions.lean) checks the two imported set predicates by definitional equality. [Transfer.lean](lean/JSP992/Transfer.lean) proves a general result for any subset of the natural numbers containing arbitrarily long progressions. An ultrafilter chooses a color in each column of an array of progressions. A monochromatic copy of a finite shape in the column coloring lifts to one sufficiently late row. Specialization to the primes gives `JSP992.prime_pattern` for every finite shape and every lower bound on the start. [Obstruction.lean](lean/JSP992/Obstruction.lean) proves that every monochromatic triple in the coloring by adjacent residue pairs modulo four has step divisible by four.

## Reproduction

Use Python 3.9 or later, curl and Lean via elan. From this repository run

```sh
cd lean
python3 prepare.py
lake exe cache get
lake env python3 verify.py -j 2
```

The toolchain is Lean 4.36.0. The manifest pins [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With a matching prebuilt Mathlib and dependencies on `LEAN_PATH`, run the same `prepare.py` and `verify.py` commands directly under that toolchain. The verifier builds the 215 local modules with Lean, including the 211 upstream modules, and checks the output of [Check.lean](lean/Check.lean). Its default output directory is `.lake/direct`. For a fresh build choose a new directory with `--output`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the paper, run `typst compile paper/main.typ paper/main.pdf` from the repository root.

## Sources and acknowledgments

- The two statements and progression predicates follow [Formal Conjectures, problem 1187](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/1187.lean) and the corresponding [definitions](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean). The source comments give the two-color construction. The authors' notices and [Apache 2.0 license](LICENSE-formal-conjectures.txt) are included.
- The proof uses [Green and Tao's theorem](https://doi.org/10.4007/annals.2008.167.481) and [Mathlib's monochromatic homothetic copy theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/HalesJewett.lean#L459).
- [prepare.py](lean/prepare.py) retrieves the dependency closure of [Wikipedia.GreenTao](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao.lean) from `plby/lean-proofs`. The [lock file](lean/upstream.lock.json) records original SHA-256 digests, small Lean 4.36 compatibility edits and the resulting digests. The edits update finite-product inequality names, induction case names and elaboration hints. A continuity proof splits the finite sums and products explicitly. A recursive regularity argument factors out a projection equality, a bounded branch construction and a scale estimate to reduce kernel work. The original files stay outside version control and retain their notices, including those of Boris Alexeev, OpenAI Codex and the Formal Conjectures Authors. To use an offline checkout of that revision, pass `--source /path/to/src/latest` to `prepare.py`.
- Xiru An prepared this work with AI assistance from OpenAI Codex.
