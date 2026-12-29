# The continuum sum of Kneser's super-exponential in Lean 4

Ansus' formula writes a superfunction σ of b^z with a *continuum sum* S, that is, S(z+1) − S(z) = σ(z) and S(0) = 0:

σ′(z) = σ′(0) · ln(b)^z · b^S(z), hence σ(z) = G(z)/G(0) with G(z) = ∫₋₁ᶻ ln(b)^w b^S(w) dw.

The difference equation determines S only up to a function with period 1. Here it is proved that for Kneser's
super-exponential the formula holds with the continuum sum of least growth, and that this continuum sum is unique.
The written proof is in [`../text/continuum-sum.tex`](../text/continuum-sum.tex) ([PDF](../text/continuum-sum.pdf)); the method is described in the
section "The Continuum Sum Approach" of the [overview paper](../../overview/main.pdf).

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
The projects `kneser/lean` and `shishikura/lean` are used through their relative paths.

## What is proved

**Theorem** (`kneser_continuum_sum` in [`ContinuumSum/Main.lean`](ContinuumSum/Main.lean)). Let b > e^(1/e) and let σ be Kneser's
super-exponential, on Re z > −2. Then σ(0) = 1, σ(z+1) = b^σ(z), σ′ has no zeros, and there is a holomorphic continuum sum S of σ such that

1. S(x) = log_b(σ′(x)/σ′(0)) − x log_b(ln b) for real x > −2;
2. σ′(z) = σ′(0) ln(b)^z b^S(z);
3. σ(z) = G(z)/G(0), with the integral along the line segment from −1 to z;
4. on every strip x₁ ≤ Re z ≤ x₂ with x₁ > −2 there is a C with |S(z)| ≤ C (1 + |z|);
5. every holomorphic continuum sum T of σ on Re z > −2 with T(z) = o(e^(2π|Im z|)) on the strip 0 ≤ Re z ≤ 1 is equal to S.

| Theorem | Content |
|---|---|
| `exists_kneser_sexp` | Kneser's super-exponential exists for every b > e^(1/e) |
| `IsKneserSexp.unique` | it is unique, whichever Kneser function Φ is used |
| `IsContinuumSum.unique` | two continuum sums of any σ with growth o(e^(2π\|Im z\|)) are equal |

No `sorry`, no additional axioms, and no assumptions about Kneser's function: its existence is taken from `kneser/lean`, its
injectivity, uniqueness and range from `shishikura/lean`, and its behaviour for Im z → ±∞ is proved here.

**Not proved:** that σ is the only solution of the equation σ = G/G(0), and that the iteration of this equation, the actual continuum sum
algorithm, converges. Both are open.

How to read the definitions:

| Lean | Meaning |
|---|---|
| `Base b p` | b > 1, b^p = p, 0 < Im p < π / ln b. Such a p exists for every b > e^(1/e) (`exists_base`) |
| `Kneser b p Φ` | Φ is Kneser's Abel function (from `kneser/lean`), up to a real constant |
| `IsKneserSexp b p Φ σ` | σ is holomorphic on Re z > −2 and σ(Φ(x) − Φ(1)) = x for real x |
| `IsContinuumSum σ S` | S is holomorphic on Re z > −2, S(0) = 0, S(z+1) − S(z) = σ(z) |
| `ansusIntegral b S z` | G(z) |
| `SmallGrowth T x₁ x₂` | T(z) = o(e^(2π\|Im z\|)) for Im z → ±∞, uniformly for x₁ ≤ Re z ≤ x₂ |

## Files

| File | Content |
|---|---|
| `Super.lean` | the inverse of the Schröder function at p is entire |
| `Upper.lean` | uniqueness of Kneser's function; its inverse on the upper half-plane is z ↦ E(λ^(z + v(e^(2πiz)))) with v holomorphic on the unit disc |
| `Sexp.lean` | the super-exponential on ℂ ∖ (−∞, −2], σ′ ≠ 0, σ′(z) = m λ^z (1 + o(1)) for Im z → ∞ |
| `Periodic.lean` | an entire function with period 1 and growth o(e^(2π\|Im z\|)) is constant |
| `Main.lean` | the theorems |

## Checking the proof yourself

Follow the [instructions in the Kneser README](../../kneser/lean/README.md#checking-the-proof-yourself), with the directory `ansus/lean`.
`lake env lean ContinuumSum/Main.lean` must print

```
'Ansus.exists_kneser_sexp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ansus.IsKneserSexp.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ansus.IsContinuumSum.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ansus.kneser_continuum_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
```
