# Infinite matrices: Lean 4 formalization

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
The projects `kneser/lean` and `shishikura/lean` are used through their relative paths.

| Directory | Content |
|---|---|
| `InfiniteMatrices/MinimalNorm` | the modified method with minimal norm ([article](../text/minimal-norm-convergence.tex)) converges to Kneser's superlogarithm – complete, see [below](#convergence-of-the-method-with-minimal-norm) |
| `InfiniteMatrices/Divergence` | the intuitive method (square truncation) diverges for log and for slog with 1 < b < e^(1/e) ([article](../text/intuitive-method-divergence.tex)) – complete, see [below](#divergence-of-the-intuitive-method) |

All files under `InfiniteMatrices` are built by default (`globs` in `lakefile.toml`); there is no root file to edit.

## Convergence of the method with minimal norm

Notation: `f(z) = b^z`, `p` its fixed point in the upper half plane, `ρ = |p|`, `D` the disc `|z| < ρ`, `σ = Re(2πi/log λ)` with `λ = p ln b`.
`H_β` is the space of power series with `∑ |c_m|² ρ^(2m) m^(2β) < ∞` and `c_0 = 0`. `Λ_n(q)` is the `n`-th Taylor coefficient of `q∘f - q` at `w₀`.

**Theorem** (`min_norm_method` in `MinimalNorm/Main.lean`). Let `b > e^(1/e)`, `-ρ < w₀ < Re p` and `1/2 - σ < β < 1/2 + σ`
(without acceleration `β < 1/2`). There is a constant `C` such that for all `M(K) ≥ C K` the first `K` equations have exactly one solution of
degree at most `M(K)` with minimal norm, and these solutions converge for `K → ∞` to Kneser's superlogarithm, uniformly on compact subsets of `D`.

**Theorem** (`square_systems`). Let `e^(1/e) < b < e^(π/2)` and `w₀ = 0`. If the solutions of the original systems with `N` equations and `N` unknowns
are bounded in `H_β` for some `β > 1/2 - σ`, they converge to Kneser's superlogarithm in the same sense. *Whether they are bounded is open.*

| Article | Lean |
|---|---|
| Lemma 1 (every orbit in the disc reaches the sickle) | `exists_exit` |
| Lemma 2: continuation of Kneser's function, behaviour at `p`, size of the coefficients | `PS_an`, `PS_abel`; `near_p`; `coeff_qs` |
| Theorem 3: the infinite system has exactly one solution in `H_β` | `unique_accel`, `unique_plain` |
| Lemma 5: small polynomial solutions of the first `K` equations | `right_inverse` |
| Theorem 6: convergence, also in the norm of `H_β` | `conv_accel` |
| Corollary 7: the same without Fox's acceleration | `conv_plain` |
| Theorem 8: square systems, if bounded | `cond_accel`, `cond_plain` |
| Formula (9): the minimal solution from a system of size `K` (sufficient condition) | `isMin_of_gram` |

How the definitions correspond to the article:

| Lean | Meaning |
|---|---|
| `Base b p` | `b > 1`, `b^p = p`, `0 < Im p < π / ln b`. Such a `p` exists for every `b > e^(1/e)` (`exists_base`) |
| `Kneser b p Φ` | `Φ` is Kneser's Abel function (from `kneser/lean`). `PS b p Φ` is its continuation to the disc |
| `IsSlog b p S` | `S` is `Φ - Φ(1)`, continued to `D` |
| `SS b p`, `RR b s` | Fox's function `s` (principal logarithms near the real axis: `SS_eq`), and `R = 1 + s - s∘f` |
| `MemH ρ β c`, `nrm ρ β c`, `ev c` | `c ∈ H_β`, its norm, the function with the coefficients `c` |
| `Lam f w₀ c n`, `tc g w₀ n` | `Λ_n(c)`, the `n`-th Taylor coefficient of `g` at `w₀` |
| `IsSol`, `IsMin` | polynomial solution of the first `K` equations, the one with minimal norm |

The theorems need no hypotheses beyond the ones stated above. Existence of Kneser's function and its properties are proved in `kneser/lean` and `shishikura/lean`.
The step from uniqueness to convergence (`conv_abstract`, `cond_abstract` in `Conv.lean`) holds for every `f` that is holomorphic at `w₀` with `f(w₀) ≠ w₀`, `f'(w₀) ≠ 0`
and `w₀, f(w₀) ∈ D`, if the homogeneous system has only the solution `0` in `H_β`.

Differences to the proofs in the article: the size of the coefficients is derived from Cauchy's inequality instead of a theorem of Flajolet and Sedgewick, weak convergence
is shown without subsequences, and `w₀` may be complex.

| File | Content |
|---|---|
| `Hilbert.lean` | convergence in Hilbert spaces from convergence of functionals and norms, element of minimal norm |
| `Orbit.lean` | orbits in the disc, continuation of Kneser's function |
| `Coeff.lean`, `NearP.lean` | size of Taylor coefficients, behaviour at `p` |
| `Space.lean` | the spaces `H_β` and the functionals `Λ_n` |
| `Factor.lean`, `Unique.lean`, `Liouville.lean` | an invariant function is a function of `e^(2πiΦ)`, and it is constant if it grows slowly |
| `RightInverse.lean`, `Conv.lean`, `Gram.lean` | the method for general `f` |
| `Main.lean` | the theorems for `b^z` |

Not covered: that the solutions of the square systems are bounded, a speed of convergence, an explicit `C`, the sharpness of the lower bound for `β` (Remark 4),
the equivalence with Fox's original equations, rounding errors and the numerical results.

To check the axioms: `#print axioms InfMat.min_norm_method` gives `propext, Classical.choice, Quot.sound`.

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
