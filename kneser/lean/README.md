# Kneser's real analytic Abel function in Lean 4

Lean and Mathlib v4.37.1. Build in this directory with `lake exe cache get && lake build`.
The proof and its differences from Kneser's paper are described in [`../text/kneser.tex`](../text/kneser.tex).

| Theorem (`KneserLean/Main.lean`) | Content |
|---|---|
| `kneser_half_iterate_exp` | φ : ℝ → ℝ real analytic, φ' > 0, φ(φ(x)) = e^x |
| `exists_half_iterate` | the same for b^x, b > e^(1/e) |
| `exists_real_abel_range` | A real analytic, A' > 0, A(b^x) = A(x) + 1, range (0, ∞) |
| `Base.exists_kneser` | the complex function Φ on \|Im z\| < Im p, with Φ = α_p + u(e^(2πi α_p)) |
| `Base.exists_kneser_of_riemann` | the same with the Riemann mapping theorem as an explicit hypothesis |

No `sorry`, no additional axioms: `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

| Module | Content |
|---|---|
| `Koenigs`, `RegularAbel`, `Sheet` | log_b-iteration, regular Abel function α_p, injectivity on the strip |
| `Defs` | the set `WW` and the structure `Kneser b p Φ` |
| `FixedPoint` | existence of the fixed point p for b > e^(1/e) |
| `RiemannMapping` | statement and proof of the Riemann mapping theorem |
| `Orbits`, `Dynamics`, `Domain` | α_p modulo ℤ, behaviour at the real axis, the domain W |
| `Reflection` | continuation across the real axis |
| `Main` | the theorems |

Another Lake project in this repository can use it with

```toml
[[require]]
name = "KneserLean"
path = "../../kneser/lean"
```
