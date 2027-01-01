# The change of base and the 2sinh method are nowhere analytic, in Lean 4

Lean and Mathlib v4.37.1. In this directory: `lake exe cache get && lake build`.
The project `shishikura/lean` is used through its relative path, only for Kœnigs' theorem on the Schröder function. The written proof is in
[`../text/nowhere-analytic.tex`](../text/nowhere-analytic.tex) ([PDF](../text/nowhere-analytic.pdf)).

## What is proved

"Analytic" is Mathlib's `AnalyticAt ℝ`: equal to a convergent power series in a neighbourhood of the point.

| Theorem | Content |
|---|---|
| `mu_not_analyticAt` (`BaseChange.lean`) | 1 < a < b, b > e^(1/e): μ(x) = lim log_a^[n](exp_b^[n](x)) is analytic at no real x |
| `mu_not_analyticAt_of_fixed` (`BaseChange.lean`) | 1 < a < b with a fixed point b^p = p ≥ e (so b ≤ e^(1/e), p the upper fixed point): μ is analytic at no x > p |
| `change_of_base` (`BaseChange.lean`) | in both cases: the limit exists, μ(b^x) = a^μ(x), μ is continuous; for each A that is analytic with A′ ≠ 0 on the values of μ, neither A ∘ μ nor an inverse function of it is analytic anywhere. With an Abel function A of a^x this is the superlogarithm by change of base |
| `two_sinh_method` (`Sinh.lean`) | the regular Abel function α of 2 sinh at 0 exists; for every analytic Abel function α of 2 sinh on (0, ∞) with α′ > 0 the limit slog(x) = lim α(exp^[n](x)) − n exists, is continuous and strictly increasing, satisfies slog(e^x) = slog(x) + 1, and neither slog nor an inverse function of it is analytic anywhere |
| `exp_sub_exp_method` (`Sinh.lean`) | the same for e^x − e^(−qx), q > 0 |
| `paulsen_method` (`Sinh.lean`) | the same for Paulsen's function b^x − (1 + ln ln b)/(ln b)² · b^(−x), for all b > e^(1/e) |
| `Conj.not_analyticAt` (`Main.lean`) | the main theorem behind all of them: if h(b^x) = f(h(x)) with f(y) = b^y − κ b^(−qy), κ > 0, q ≥ 0, and 0 ≤ h(x) − x ≤ B for big x, then h is analytic at no point |
| `not_eq_add_const` (`BaseChange.lean`) | so these superlogarithms differ from every one that is analytic somewhere, for example Kneser's, by more than a constant |

No `sorry`, no additional axioms: `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

**Not proved here:**

* that the functions are infinitely differentiable; only continuity is proved here. The written proofs are in the text and, for the change of base, in the overview paper;
* the existence of the function A in `change_of_base`. The theorem holds for every A. For the constructions of Lévy and Walker, A is the regular Abel function at the base
  e^(1/e), whose fixed point is parabolic;
* the formula slog_b(x) = lim slog_a(exp_b^[n](x)) − n for the change of base. Here slog_b is defined as slog_a ∘ μ;
* the last two corollaries of the text (section "Consequences") in the form stated there. They follow from `change_of_base` and `not_eq_add_const`.

How to read the definitions:

| Lean | Meaning |
|---|---|
| `er β x`, `fr β κ q y` | e^(βx) and e^(βy) − κ e^(−qβy), with β = ln b |
| `mu a b x` | lim log_a^[n](exp_b^[n](x)) |
| `Dom β S` | S is open and unbounded above, e^(βx) maps it to itself, and all orbits in S tend to ∞: S = ℝ for b > e^(1/e), S = (p, ∞) otherwise |
| `IsAbel f p α` | α is analytic on (p, ∞), α′ > 0 and α(f(y)) = α(y) + 1 |
| `IsRegular f p α` | near p, α = ln χ / ln f′(p) with the analytic Schröder function χ |
| `slogLim g α x` | lim α(g^[n](x)) − n |
| `NowhereAnalyticSlog g α` | the list of properties in the row `two_sinh_method` |

## Files

| File | Content |
|---|---|
| `TwoConstants.lean` | \|g(0)\|² ≤ m M for g bounded by M on a disk and by m on a real segment, from Hadamard's three-lines theorem; holomorphic continuation of a real analytic function |
| `Growth.lean` | the iterates of f on small disks |
| `Main.lean` | the decay of h(x) − x and the main theorem |
| `Compose.lean` | h is continuous; compositions and inverse functions |
| `Limit.lean` | existence of h as a limit |
| `BaseChange.lean` | the change of base |
| `Abel.lean` | the regular Abel function of f |
| `Sinh.lean` | the 2sinh method and its variants |

## Checking the proof yourself

Build as above. The build must end with `Build completed successfully`, and `lake env lean NonAnalyticLean.lean` must print for each theorem

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

Installation and an explanation for readers without knowledge of Lean are in the
[README of the Kneser proof](../../kneser/lean/README.md#checking-the-proof-yourself).
