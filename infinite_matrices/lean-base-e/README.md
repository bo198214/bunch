# The intuitive method for base e: convergence near [0,1]

Work in progress. This project uses Lean 4.24 and Mathlib `f897ebc`, because it depends on
[finite-julia-tetration](https://github.com/enesunal/finite-julia-tetration) by Enes Unal
(commit `cb14abe`). That project proves the convergence of the Julia systems and contains the two
conformal charts and Kneser's superlogarithm. Its code is used as a dependency and is not copied.

State:

- proved: the systems of the intuitive method for base `e` at the expansion point `0`
  (`System.lean`), the estimate of their solutions that is uniform in the size of the system
  (`exists_bound` in `Bound.lean`), and the uniqueness of the limit (`CoreAbel.eq_kneser` in
  `Rigid.lean`);
- not yet written: the convergence theorem itself and the divergence on the full disk.

The files contain no `sorry`. The project is not yet part of the GitHub check.
