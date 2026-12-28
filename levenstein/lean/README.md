# Convergence of Levenstein's algorithm: Lean 4 formalization

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
No `sorry`, no own axioms, no `native_decide`. The construction of Kneser's function comes from the
project in `kneser/lean`, which is used through its relative path.

Main theorem: `Levenstein.levenstein_convergence_e` in `LevensteinConvergence/Final.lean` (base e, no
hypotheses). Other bases: `Levenstein.levenstein_convergence_of_geometry`, with the geometric
estimates (`Data.Geometry`, Lemma 2 of `levenstein/text/convergence-draft.tex`) as a hypothesis.

| File | Content |
|---|---|
| Fourier, Parseval | discrete Fourier analysis |
| Algorithm | the equations, the iteration, Theorem 1, unique solution |
| Error | error estimate, geometric convergence |
| Kneser | Lemma 4, Theorem 5 with hypotheses |
| Num, OrbitE, Cert, Eval | error bounds for exp, log and the regular Abel function |
| Data, Checks | certificates for base e and their test in the kernel |
| GeomE, BaseE, Final | Lemma 2 and Theorem 5 for base e |

`tools/gen.py` generated `Data.lean` (run it in this directory with `PYTHONPATH=tools`). Its output is
not trusted: the kernel tests every entry.

## Which settings of `fatou.gp` are covered

The theorem is about the radii `ctr=8/10`, `ir=7/10` with exact arithmetic. `sexpinit` selects these
radii for base e, but also corrects the first coefficients between the steps (`renormr`), which is not
covered. `matrix_ir` solves exactly these equations when called with `8/10, 7/10` or with
`matrixradius=1`; without these arguments it uses `ctr=0.5833`, `ir=24/25`, which is not covered.

Also not covered: rounding errors, Theorem 6 of the draft, Lemma 2 for bases other than e.
