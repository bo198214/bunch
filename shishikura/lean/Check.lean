import ShishikuraLean

/-! The main theorems, stated only with notions of Mathlib. See `README.md`. -/

open Complex Filter Topology
open scoped ComplexConjugate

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

/-- The Abel function of `b^z` between its two fixed points, for every `b > e^{1/e}`. `H` is the
region between the straight line from `p̄` to `p` and its image, the arc of the circle `|z| = |p|`,
without `p` and `p̄`. `log (z - p) / log (p log b)` is the regular Abel function at `p` up to a
bounded function. -/
theorem check_abel_exp (b : ℝ) (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ p : ℂ, (b : ℂ) ^ p = p ∧ 0 < p.im ∧ p.im * Real.log b < Real.pi ∧
      ∀ H : Set ℂ, H = {z | p.re ≤ z.re ∧ ‖z‖ ≤ ‖p‖ ∧ z ≠ p ∧ z ≠ conj p} →
      ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ H ∧
        (∀ z : ℂ, z.re = p.re → |z.im| < p.im → Φ ((b : ℂ) ^ z) = Φ z + 1) ∧
        Set.InjOn Φ H ∧ (∀ ζ, ∃ z ∈ H, ∃ n : ℤ, Φ z = ζ + n) ∧
        (∀ z ∈ H, Φ (conj z) = conj (Φ z)) ∧
        (∃ C, ∀ᶠ z in 𝓝[H] p, ‖Φ z - log (z - p) / log (p * Real.log b)‖ ≤ C) ∧
        (∃ C, ∀ᶠ z in 𝓝[H] (conj p),
          ‖Φ z - log (z - conj p) / conj (log (p * Real.log b))‖ ≤ C) ∧
        ∀ α : ℂ → ℂ, AnalyticOnNhd ℂ α H →
          (∀ z : ℂ, z.re = p.re → |z.im| < p.im → α ((b : ℂ) ^ z) = α z + 1) →
          (∃ C, ∀ᶠ z in 𝓝[H] p, ‖α z - log (z - p) / log (p * Real.log b)‖ ≤ C) →
          (∃ C, ∀ᶠ z in 𝓝[H] (conj p),
            ‖α z - log (z - conj p) / conj (log (p * Real.log b))‖ ≤ C) →
          ∃ c, ∀ z ∈ H, α z = Φ z + c := by
  obtain ⟨p, B⟩ := Levenstein.exists_base hb
  have hb0 : (0:ℝ) < b := one_pos.trans B.one_lt
  have he : ∀ z : ℂ, (b : ℂ) ^ z = Levenstein.ex b z := fun z => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hb0.ne'), ← ofReal_log hb0.le, mul_comm]; rfl
  refine ⟨p, by rw [he]; exact B.ex_p, B.im_pos, B.im_lt, ?_⟩
  rintro H rfl
  obtain ⟨Φ, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Shishikura.exists_unique_abel B
  refine ⟨Φ, h1, fun z a c => by rw [he]; exact h2 z ⟨a, c⟩, h3, h4, h5, h6, h7, ?_⟩
  intro α a1 a2 a3 a4
  exact h8 α a1 (fun z hz => by rw [← he]; exact a2 z hz.1 hz.2) a3 a4

#print axioms check_shishikura
#print axioms check_beltrami
#print axioms check_abel_exp
#print axioms Shishikura.Sickle.unique
#print axioms Shishikura.Param.exists_abel
