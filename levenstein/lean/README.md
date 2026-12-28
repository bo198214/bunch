# Convergence of Levenstein's algorithm: Lean 4 formalization

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
No `sorry`, no own axioms, no `native_decide`. The construction of Kneser's function comes from the
project in `kneser/lean`, which is used through its relative path.

Main theorems (base e, no hypotheses): `Levenstein.sexpinit_convergence_e` in
`LevensteinConvergence/Sexpinit.lean` and `Levenstein.levenstein_convergence_e` in `LevensteinConvergence/Final.lean`. Other bases: `Levenstein.levenstein_convergence_of_geometry`, with the geometric
estimates (`Data.Geometry`, Lemma 3 of the article `levenstein/text/levenstein-convergence.tex`) as a hypothesis.

Theorem and lemma numbers refer to that article.

Differences between the Lean theorems and the article:

* `levenstein_convergence_e` (Theorem 5, parts 1 and 3): the factor is 0.99 instead of 0.9803; the error of the function
  is bounded by C(R'^N + σ^Q) for some R', σ < 1.
* `sexpinit_convergence_e` (Theorem 7): states only the convergence.
* `rates_e` (`Rates.lean`): Theorem 5, part 2, and the error recursion and the bound for bounded numbers N, Q in Theorem 7,
  for every R' with 4/5 < R' < 1. The factor is 0.91 instead of 0.867, and the distance is measured to the truncated
  power series instead of the full one.

## What is proved, on one page

[`Check.lean`](Check.lean) states both main theorems for base e with definitions that use only Mathlib, next to
the usual mathematical formulation. To know what is proved, read its parts 1 and 3; nothing else in this
directory is needed. After the build

```
lake env lean Check.lean
```

must print

```
'Check.check_linear_system' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check.check_sexpinit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean. A missing proof would appear as `sorryAx`.

## Files

| File | Content |
|---|---|
| Fourier, Parseval | discrete Fourier analysis |
| Algorithm | the equations, the iteration, Theorem 2, unique solution |
| Error | error estimate, geometric convergence |
| Kneser | Lemma 4, Theorem 5 with hypotheses |
| Num, OrbitE, Cert, Eval | error bounds for exp, log and the regular Abel function |
| Data, Checks | certificates for base e and their test in the kernel |
| GeomE, BaseE, Final | Lemma 3 (weaker constants) and Theorem 5 for base e |
| Renorm | the correction and one step of `sexpinit`, error recursion |
| Region, GeomC | the bound for the corrected step, base e |
| Sexpinit | convergence of `sexpinit` |
| Rates | error bounds for both methods, base e |

`tools/gen.py` generated `Data.lean` (run it in this directory with `PYTHONPATH=tools`). Its output is
not trusted: the kernel tests every entry.

## Which settings of `fatou.gp` are covered

The theorems are about the radii `ctr=8/10`, `ir=7/10`, which `sexpinit` selects for base e, with exact
arithmetic.

* `sexpinit_convergence_e`: the iteration of `sexpinit`, i.e. correction of the first two coefficients
  (`corr`, `renormr` in the program), then one step with new numbers of sample points and theta terms
  (`cstep`). These numbers are arbitrary sequences that tend to infinity.
* `levenstein_convergence_e`: the linear system that `matrix_ir` solves when called with `8/10, 7/10` or with
  `matrixradius=1`. Without these arguments it uses `ctr=0.5833`, `ir=24/25`, which is not covered.

The program applies exp or log repeatedly as long as the distance to the centre decreases; the
theorems use one application. That this gives the same equations is checked with interval arithmetic
(`../text/verify_sexpinit.py`), not in Lean.

Also not covered: rounding errors, the rule by which the program chooses the numbers of points, Theorem 9 (a posteriori bound) and
Theorem 10 (all bases) of the article, and the estimates for bases other than e.
