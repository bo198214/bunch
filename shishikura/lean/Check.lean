import ShishikuraLean

/-! The main theorems, stated only with notions of Mathlib. See `README.md`. -/

open Complex

/-- Shishikura's existence theorem (Proposition 2.5.2 of his paper, existence). -/
theorem check_shishikura (F : ℂ → ℂ) (b₁ b₂ : ℂ) (Q : Set ℂ)
    (hQ : Q = {w | -|(w - b₁).im| < (w - b₁).re ∧ (w - b₂).re < |(w - b₂).im|})
    (hb : b₁.re + 2 < b₂.re) (hF : DifferentiableOn ℂ F Q)
    (h1 : ∀ w ∈ Q, ‖F w - (w + 1)‖ < 1 / 4) (h2 : ∀ w ∈ Q, ‖deriv F w - 1‖ < 1 / 4) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ Q ∧ Set.InjOn Φ Q ∧
      ∀ w ∈ Q, F w ∈ Q → Φ (F w) = Φ w + 1 := by
  subst hQ
  exact Shishikura.Near.exists_abel ⟨hb, hF, h1, h2⟩

/-- The Beltrami equation on the cylinder: `∂̄Ψ = μ ∂Ψ` has a solution that is a homeomorphism of
the plane and commutes with the translation by `1`. The hypothesis `hloc` says that the equation
can be solved locally. -/
theorem check_beltrami (μ : ℂ → ℂ) (k : ℝ) (hk0 : 0 ≤ k) (hk : k < 1) (hc : Continuous μ)
    (hper : ∀ w, μ (w + 1) = μ w) (hμ : ∀ w, ‖μ w‖ ≤ k)
    (hloc : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ h : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) h O ∧ ∀ w ∈ O,
      (fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2 ≠ 0 ∧
      (fderiv ℝ h w 1 + I * fderiv ℝ h w I) / 2 =
        μ w * ((fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2)) :
    ∃ Ψ : ℂ ≃ₜ ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ (∀ w, Ψ (w + 1) = Ψ w + 1) ∧ ∀ w,
      (fderiv ℝ Ψ w 1 + I * fderiv ℝ Ψ w I) / 2 =
        μ w * ((fderiv ℝ Ψ w 1 - I * fderiv ℝ Ψ w I) / 2) := by
  have B : Shishikura.Beltrami μ k := ⟨hper, hc, hk0, hk, hμ, hloc⟩
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := B.exists_solution
  have hs := contDiffOn_univ.1 h1.smooth
  exact ⟨(Equiv.ofBijective Ψ h2).toHomeomorphOfContinuousOpen hs.continuous h3, hs, h4,
    fun w => h1.eq w (Set.mem_univ w)⟩

#print axioms check_shishikura
#print axioms check_beltrami
