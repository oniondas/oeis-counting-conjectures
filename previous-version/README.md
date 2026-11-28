> Earlier version of the paper and its proofs. This folder is a self-contained Lean project: run the commands below from inside `previous-version/`.

# Square-Zero Matrices, Sums of Cubes, and Other Counting Conjectures from the OEIS

Lean 4 formalization and numerical checks for the paper

> Shounak Das, *Square-Zero Matrices, Sums of Cubes, and Other Counting Conjectures from the OEIS*.

The paper source and PDF are in [`paper/`](paper/).

## What is proved

| File | OEIS | Main statements |
|------|------|-----------------|
| `OeisConjectures/A087726.lean` | [A087726](https://oeis.org/A087726) | `a_eq_sq_iff`: `a n = n^2 ↔ Squarefree n`; `a_lower`: `n^2 ≤ a n` |
| `OeisConjectures/A087726PrimePow.lean` | [A087726](https://oeis.org/A087726) | `a_prime_pow`, `israel` (R. Israel's closed formula for `a(p^k)`) |
| `OeisConjectures/CubeSums.lean` | [A087412](https://oeis.org/A087412), [A254073](https://oeis.org/A254073), [A276919](https://oeis.org/A276919) | `S m n = n^(m-1) ↔ ¬ 3 ∣ φ n` for `m = 2, 3, 4` |
| `OeisConjectures/A087412.lean` | [A087412](https://oeis.org/A087412) | `card_solutions`: `x^3 + y^3 ≡ 1 (mod 3^e)` has `2·3^e` solutions for `e ≥ 2` |
| `OeisConjectures/A216971.lean` | [A216971](https://oeis.org/A216971) | `dvd_T`: `n ∣ T n k` |
| `OeisConjectures/A227781.lean` | [A227781](https://oeis.org/A227781) | `stufe_eq_four_iff`, `stufe_eq_three_iff` |
| `OeisConjectures/A008578.lean` | [A008578](https://oeis.org/A008578) | `gerasimova`, `sigma_eq_mul_Omega_iff` |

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
