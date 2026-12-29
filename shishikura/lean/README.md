# Shishikura's existence theorem in Lean 4

Existence of a Fatou coordinate (Abel function) for a function close to the translation by 1, proved with a
quasiconformal map and the Beltrami equation, and existence and uniqueness of the Abel function between two fixed
points joined by an admissible curve. Lean and Mathlib v4.37.1. The proof is described in
[`../text/shishikura.tex`](../text/shishikura.tex) ([PDF](../text/shishikura.pdf)).

| Theorem | Content |
|---|---|
| `Near.exists_abel` (`Abel.lean`) | Proposition 2.5.2 of Shishikura's paper, existence: if F is holomorphic on Q(b₁, b₂), Re b₂ > Re b₁ + 2, \|F(w) − (w+1)\| < 1/4 and \|F′(w) − 1\| < 1/4, then there is an injective holomorphic Φ on Q(b₁, b₂) with Φ(F(w)) = Φ(w) + 1 |
| `Beltrami.exists_solution` (`Uniform.lean`) | for a coefficient μ with period 1 and \|μ\| ≤ k < 1 whose equation has local solutions, there is a homeomorphism Ψ of ℂ with ∂̄Ψ = μ ∂Ψ and Ψ(w+1) = Ψ(w) + 1 |
| `exists_unique_abel` (`ExpSickle.lean`) | for every b > e^(1/e): on the region between the line from p̄ to p and its image under b^z, Kneser's Abel function is injective, its values cover ℂ/ℤ, and it is, up to a constant, the only Abel function with the behavior of the regular Abel functions at p and p̄ |
| `prop14` (`Prop14.lean`) | two different fixed points p, q of any F with an admissible C¹ curve γ from q to p, multipliers not on the unit circle and not positive real: on the region on the right side between γ and F(γ) there is an injective Abel function Φ, its values cover ℂ/ℤ, its difference to the regular Abel functions converges at p and q, and it is, up to a constant, the only Abel function with bounded differences |
| `Sickle.unique`, `Sickle.cover` (`Sickle.lean`) | uniqueness up to a constant and covering of ℂ/ℤ for an Abel function on a general region between a curve and its image |
| `Param.exists_abel` (`Param.lean`) | existence of an injective Abel function on such a region if the region has a smooth quasiconformal parametrization |
| `weyl` (`Weyl.lean`) | Weyl's lemma: a weakly holomorphic function is holomorphic |

No `sorry`, no additional axioms: `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound`.

**Not proved here:** the uniqueness of Φ in Shishikura's proposition 2.5.2, the general uniformization theorem, and
the general measurable Riemann mapping theorem. The coefficient μ is continuous and has local smooth solutions; this is the
case that occurs in the proof.

| Module | Content |
|---|---|
| `Basic` | the operators ∂ and ∂̄ |
| `Weyl` | Weyl's lemma |
| `Energy`, `Density`, `Solver` | weighted energy estimate on the cylinder, weak solution by a contraction in L² |
| `Periodic`, `Chart`, `Local`, `Regular` | periodic functions, solutions as charts, regularity of the weak solution |
| `Tools`, `Liouville`, `Ends` | identity theorem, maximum principle, Liouville's theorem, limits at the ends |
| `Pole`, `Inj`, `Uniform` | solution with one simple pole, its injectivity, the homeomorphism Ψ |
| `Strip`, `Glue` | the region Q, injectivity of F, the quasiconformal map h with \|∂̄h\| ≤ (5/7) \|∂h\| |
| `Abel` | Φ = Ψ ∘ h⁻¹ and its continuation to Q |
| `Param` | the same for a general quasiconformal parametrization |
| `Sickle` | maximum principle on the glued region, uniqueness, covering |
| `KneserInj`, `ExpSickle` | the region for b^z; uses the project [`kneser/lean`](../../kneser/lean) |
| `Surf`, `SurfWeyl`, `SurfForms` | the glued surface: integrals, integration by parts, Weyl's lemma, primitives |
| `SurfEnd`, `SurfAbel`, `SurfMain`, `SurfInj` | the ends as half cylinders, Liouville's theorem, existence and injectivity of the Abel function |
| `CurveExact`, `CurveSide` | closed differentials on the glued surface are exact, the two sides of a C¹ curve |
| `Schroeder`, `LogGraph`, `EndChart`, `EndSide`, `EndMake` | Kœnigs' theorem, the region near a fixed point in the coordinate log χ |
| `CurveSurf`, `CurveConj`, `Prop14` | the glued surface of an admissible curve, the other fixed point by conjugation, the theorem |

## Checking the proof yourself

Build in this directory:

```
lake exe cache get
lake build
lake env lean ShishikuraLean.lean
```

The build must end with `Build completed successfully`, and the last command must print

```
'Shishikura.Near.exists_abel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shishikura.Beltrami.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shishikura.exists_unique_abel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shishikura.prop14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shishikura.Sickle.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'Shishikura.Param.exists_abel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Installation and an explanation for readers without knowledge of Lean are in the
[README of the Kneser proof](../../kneser/lean/README.md#checking-the-proof-yourself).
