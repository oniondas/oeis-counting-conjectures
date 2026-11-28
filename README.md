# Sums of Cubes and Fourth Powers Modulo n, and Other Conjectures from the OEIS

Lean 4 formalization and numerical checks for the paper

> Shounak Das, *Sums of Cubes and Fourth Powers Modulo n, and Other Conjectures from the OEIS*.

The paper source and PDF are in [`paper/`](paper/).

## What is proved

| File | OEIS | Main statements |
|------|------|-----------------|
| `OeisConjectures/CubeSums.lean` | [A254073](https://oeis.org/A254073), [A276919](https://oeis.org/A276919), [A087412](https://oeis.org/A087412) | `S m n = n^(m-1) ↔ ¬ 3 ∣ φ n` for `m = 2, 3, 4`; `S 3 p ≠ p^2` for primes `p ≡ 1 (mod 3)` |
| `OeisConjectures/A087412.lean` | [A087412](https://oeis.org/A087412) | `card_solutions`: `x^3 + y^3 ≡ 1 (mod 3^e)` has `2·3^e` solutions for `e ≥ 2` |
| `OeisConjectures/A227784.lean` | [A227784](https://oeis.org/A227784) | `level_eq_fifteen_iff`, `level_eq_seven_iff`, `level_le_four` (least number of fourth powers summing to −1 mod n; typo in the entry corrected) |
| `OeisConjectures/A367175.lean` | [A367175](https://oeis.org/A367175) | `main_sigma`: `a k ∣ σ k ↔ k ∈ {1, 2, 3, 6, 14, 15, 35}` |
| `OeisConjectures/A277548.lean` | [A277548](https://oeis.org/A277548) | `main`: `a n = 4n ↔` all base-5 digits of `n` are 0 or 1 |
| `OeisConjectures/A334386.lean` | [A334386](https://oeis.org/A334386) | `main`: `a n ≡ 4(n−1) (mod 12)` |

The formal proofs contain no `sorry`. Every main theorem depends only on Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`); `Axioms.lean` prints this for each one.

## Rebuilding the Lean proofs

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain manager) and git.
The toolchain (Lean 4.36.0) and Mathlib version are pinned in `lean-toolchain` and
`lakefile.toml`, so elan fetches the right versions automatically.

```sh
git clone <this repository>
cd <repository folder>
lake exe cache get   # download prebuilt Mathlib (a few GB, saves hours of compiling)
lake build           # check all proofs
```

A successful `lake build` ends with `Build completed successfully` and reports no errors and no
`declaration uses 'sorry'` warnings.

To confirm the axioms used by each main theorem:

```sh
lake env lean Axioms.lean
```

Each line of output should read
`'<theorem>' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Numerical checks

`scripts/verify.py` recomputes each statement by brute force directly from the OEIS definitions
(independently of the Lean code). It needs Python 3 and SymPy and runs in under a minute.

```sh
pip install sympy
python3 scripts/verify.py
```

## Building the paper

```sh
cd paper
pdflatex paper.tex && pdflatex paper.tex
```

## Earlier version

[`previous-version/`](previous-version/) contains the earlier version of the paper and its proofs (A087726, A087412, A216971, A227781, A008578 and the sums of cubes), as a separate Lean project.
