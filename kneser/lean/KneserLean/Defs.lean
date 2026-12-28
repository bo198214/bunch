import KneserLean.Sheet

/-!
# The characteristic properties of Kneser's Abel function

`Kneser b p Φ` collects the properties of Kneser's Abel function which are used elsewhere, for
instance in the convergence proof of Levenstein's algorithm. That such a function exists for every
`b > e^{1/e}` is proved in `KneserLean.Main` (`Base.exists_kneser`).
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- the image of the strip under `z ↦ e^{2πi α_p(z)}`, with `0` (the image of `p`) added -/
noncomputable def WW (b : ℝ) (p : ℂ) : Set ℂ :=
  insert 0 ((fun z => cexp (2 * π * I * regularAbel b p z)) '' Str p)

/-- The properties of Kneser's Abel function `Φ` (up to a real additive constant). -/
structure Kneser (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) : Prop where
  /-- `Φ` is holomorphic on the strip `|Im z| < Im p` -/
  holo : DifferentiableOn ℂ Φ {z | |z.im| < p.im}
  /-- `Φ` is real on the real axis -/
  symm : ∀ z : ℂ, |z.im| < p.im → Φ (conj z) = conj (Φ z)
  /-- Abel's equation -/
  abel : ∀ z : ℂ, |z.im| < p.im → |(ex b z).im| < p.im → Φ (ex b z) = Φ z + 1
  /-- `W` is open -/
  isOpen_W : IsOpen (WW b p)
  /-- `W` has no holes: zero free holomorphic functions have holomorphic logarithms -/
  log_W : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (WW b p) → (∀ y ∈ WW b p, f y ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (WW b p) ∧ ∀ y ∈ WW b p, cexp (g y) = f y
  /-- `Φ - α_p` is a holomorphic function of `e^{2πi α_p}` on the strip `0 < Im z < Im p` -/
  theta : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (WW b p) ∧
    ∀ z ∈ Str p, Φ z = regularAbel b p z + u (cexp (2 * π * I * regularAbel b p z))

end Levenstein
