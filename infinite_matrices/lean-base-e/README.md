# The intuitive method for base e: convergence on [0,1], but not on the disk

For base `e` and the expansion point `0`, the intuitive method looks for a polynomial `q_N` of
degree at most `N` with `q_N(0) = 0`, such that `q_N(exp z) - q_N(z) - 1` has a zero of order at
least `N` at `0`. This is an `N × N` linear system. This project proves in Lean 4:

| Theorem | Statement |
|---|---|
| `eventually_unique_solution` | For all large `N` the matrix is invertible, and `q_N` is the only solution, also among the polynomials with complex coefficients. |
| `intuitive_tendsto_kneser` | `q_N` converges locally uniformly on a complex domain that contains `[0,1]`. The limit is Kneser's superlogarithm with the value `0` at `0`. |
| `intuitive_tendsto_kneser_Icc` | The convergence on `[0,1]` is uniform. |
| `intuitive_coeff_tendsto` | Each coefficient of `q_N` converges to the Taylor coefficient of Kneser's superlogarithm at `0`. |
| `slog_tendsto`, `slog_spec` | Continued from `[0,1]` with `S(exp x) = S(x) + 1`, the `q_N` converge uniformly on the whole real axis to Kneser's superlogarithm. |
| `slogN_spec`, `tet_spec` | For all large `N` the continued function has an inverse function on `(-2, ∞)`, up to the shift of the height by 1. The inverse function of Kneser's superlogarithm is his tetration. |
| `tet_tendsto` | These inverse functions converge to Kneser's tetration, uniformly on each compact subset of `(-2, ∞)`. |
| `intuitive_exponential_growth` | Let `L` be the fixed point of `exp` in the upper half plane with the smallest imaginary part, `|L| = 1.3745…`. There is a `c > 1` such that the maximum of `|q_N|` on the disk `|z| ≤ |L|` is larger than `c^N` for all large `N`. |
| `intuitive_not_tendsto` | No subsequence of `q_N` converges locally uniformly on the disk `|z| < |L|`, to whatever limit. |

The first four are in [Main.lean](IntuitiveBaseE/Main.lean), the next three in
[RealAxis.lean](IntuitiveBaseE/RealAxis.lean), the last two in
[Divergence.lean](IntuitiveBaseE/Divergence.lean). There are no open hypotheses and no `sorry`; the
proofs use only the three standard axioms of Lean.

`|z| < |L|` is the disk of convergence of the Taylor series of the limit. So the limit is better
than the approximations: each coefficient converges, but the polynomials do not converge on the
disk.

## What is not proved here

- Nothing is said about how large `N` has to be, or how fast the convergence is.
- The domain of convergence is not given explicitly.
- Only base `e` and the expansion point `0` are treated.
- The accelerated systems of Jay D. Fox, which use the known singularities at `L` and its conjugate,
  are not treated.

## The dependency

The project depends on [finite-julia-tetration](https://github.com/enesunal/finite-julia-tetration)
by Enes Unal (commit `cb14abe`). That project proves the convergence of the Julia systems for base `e`.
We use from it: Kneser's superlogarithm and its uniqueness, the two conformal charts with their
behaviour at the fixed point, the inverse functions of coordinates on `[0,1]` and their continuation to `(-2, ∞)`, the theorem that the Julia equation has only one solution on the union
of the chart and its image under `exp`, and several general lemmas on holomorphic functions and on
growth. Its repository has no licence file, therefore its code is only used as a dependency and not
copied. Because of this dependency the project uses Lean 4.24 and Mathlib `f897ebc`, older versions
than the other projects here.

The idea of the proof is that of Unal's proof for the Julia systems: bound the solutions on the charts,
and identify the limit. New are the steps that the right side `1` and the missing derivative make
necessary, and the proof of the uniqueness of the limit. The written version is
[intuitive-method-convergence.pdf](../text/intuitive-method-convergence.pdf).

## The steps

| File | Content |
|---|---|
| [System.lean](IntuitiveBaseE/System.lean) | the systems and their matrix |
| [Basic.lean](IntuitiveBaseE/Basic.lean) | the chart, its image, and the weight `|(w-u)(w-ū)|^(1/4)` |
| [Edge.lean](IntuitiveBaseE/Edge.lean), [Seam.lean](IntuitiveBaseE/Seam.lean) | bounded sequences of solutions, the residual inside and outside the circle |
| [Symbol.lean](IntuitiveBaseE/Symbol.lean), [Flat.lean](IntuitiveBaseE/Flat.lean) | a function of a boundary problem in the plane vanishes, by a positive quadratic form |
| [Zoom.lean](IntuitiveBaseE/Zoom.lean), [Layer.lean](IntuitiveBaseE/Layer.lean), [Wide.lean](IntuitiveBaseE/Wide.lean) | enlargement near the fixed point, in two cases |
| [Peak.lean](IntuitiveBaseE/Peak.lean) | a sequence with the limit `0` cannot keep a maximum `1` |
| [Rigid.lean](IntuitiveBaseE/Rigid.lean) | the limit is a multiple of Kneser's superlogarithm |
| [Bound.lean](IntuitiveBaseE/Bound.lean) | the uniform bound for all large systems |
| [Main.lean](IntuitiveBaseE/Main.lean), [RealAxis.lean](IntuitiveBaseE/RealAxis.lean), [Divergence.lean](IntuitiveBaseE/Divergence.lean) | the theorems |

## Compile

    lake exe cache get
    lake build

The first build also compiles the dependency.
