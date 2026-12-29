# Infinite matrices: Lean 4 formalization

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
The projects `kneser/lean` and `shishikura/lean` are used through their relative paths.

| Directory | Content |
|---|---|
| `InfiniteMatrices/MinimalNorm` | the modified method with minimal norm ([article](../text/minimal-norm-convergence.tex)) – **work in progress, the theorems of the article are not proved here yet** |
| `InfiniteMatrices/Divergence` | the intuitive method (square truncation) diverges – complete, see [below](#divergence-of-the-intuitive-method) |

All files under `InfiniteMatrices` are built by default (`globs` in `lakefile.toml`); there is no root file to edit.

## Divergence of the intuitive method

`IsIntuitive f x₀ N P` says that `P` solves the `N × N` system: `deg P ≤ N`, `P(x₀) = 0`, and
`P(f(x)) - P(x)` agrees with `1` in the Taylor coefficients of order `0, …, N-1` at `x₀`.

**Theorem** (`intuitive_diverges` in `Divergence/Main.lean`). Let `f` map a closed disc around `x₀`
analytically into its interior, let `f` be nonconstant there and let `p ≠ x₀` be its fixed point in the disc.
Then there is no nonempty open subset of the disc on which the solutions `P_N` converge pointwise.

The multiplier `λ = f'(p)` is arbitrary: positive, negative, complex or `0`.

| Statement | Lean |
|---|---|
| the system has exactly one solution for all large `N` | `SelfMapOfDisc.exists_unique` |
| the same divergence if the inverse function has the disc property at `f(x₀)` (repelling fixed point) | `intuitive_diverges_repelling` |
| `f(x) = bx`, complex `b` with `0 < abs b < 1` or `abs b > 1`, every `x₀ ≠ 0` | `linear_diverges`, `linear_diverges_repelling` |
| `f(x) = b^x`, `1 < b < e^(1/e)`, every real `x₀` left of the lower fixed point | `exp_diverges`, `exp_diverges_zero` |
| `b^x` expanded at `0`, single real points `x` with `abs x < p`: convergence is only possible if the regular Abel function takes values at `x` and `0` that differ by an integer | `exp_pointwise` |

Idea of the proof, for `x₀ = 0`:

1. `Contraction.lean`, `Error.lean`: the error `E = 1 + P - P∘f` satisfies `E(x) = (x/p)^N (1 + O(ρ^N))` with `ρ < 1`.
   In `E = x^N H` the Taylor coefficients of `H` of positive order come only from `P∘f`, because `deg P ≤ N`.
2. `Growth.lean`: `P(x) - P(p) = ∑ i, (E(f^i x) - 1)`. If an orbit leaves the disc `|x| ≤ |p|`, these sums grow exponentially.
3. `Superattracting.lean`, `Koenigs.lean`: if no orbit from an open set leaves that disc, then `λ` is real with `0 < λ < 1`,
   and the Koenigs function `κ(x) = lim λ^(-i) (1 - f^i(x)/p)` has positive real part.
4. `GammaIntegral.lean`, `Oscillation.lean`: along `N ≈ c λ^(-m)` the difference `P(x) - P(y)` tends to
   `∑ j : ℤ, (exp(-c λ^j κ(x)) - exp(-c λ^j κ(y)))`. Its first Fourier coefficient in `log c` is a nonzero multiple of
   `Γ(χ) (κ(x)^(-χ) - κ(y)^(-χ))` with `χ = 2πi / log λ`, so it is not constant in `c` for suitable `x`, `y`.

Not covered: `b ≥ e^(1/e)`, and expansion points for which no such disc exists, for example `1.1^x` at `x₀ = 30`.
The size of the oscillation is not stated as a theorem.
