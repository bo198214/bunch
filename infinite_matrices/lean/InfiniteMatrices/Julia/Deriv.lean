import InfiniteMatrices.MinimalNorm.Factor
import ShishikuraLean.Schroeder

/-!
# The derivative of Kneser's function has no zeros

`PS_deriv_ne`: the continuation of Kneser's Abel function to the closed disc, without the fixed points, has no
critical points. The article deduces this from the injectivity of `Φ` on `HE p`.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

variable {b : ℝ} {p : ℂ} (B : Base b p)
include B

/-- Two Kneser functions differ on `HE p` by a constant, so (K1) holds for each of them. -/
lemma PH_K1 {Φ : ℂ → ℂ} (K : Kneser b p Φ) : InjOn (PH b p Φ) (HE p) ∧
    ∀ z ∈ HE p, ∀ w ∈ HE p, PH b p Φ w = PH b p Φ z + 1 → w = ex b z := by
  obtain ⟨Φ₀, K₀, hpos, hder, hq⟩ := exists_kneser_inj B
  have A := PH_isAbel B K
  obtain ⟨C₁, h1⟩ := PH_near B K
  obtain ⟨C₂, h2⟩ := PH_near B K₀
  obtain ⟨C₃, h3⟩ := PH_near' B K
  obtain ⟨C₄, h4⟩ := PH_near' B K₀
  obtain ⟨c, hc⟩ := (sickle_ex B).unique (PH_isAbel B K₀) A.an A.abel (C := max (C₁ + C₂) (C₃ + C₄))
    (by
      filter_upwards [h1, h2] with z a1 a2
      refine le_trans ?_ (le_max_left _ _)
      have := norm_sub_le (PH b p Φ z - log (z - p) / ll b p) (PH b p Φ₀ z - log (z - p) / ll b p)
      rw [sub_sub_sub_cancel_right] at this; linarith)
    (by
      filter_upwards [h3, h4] with z a1 a2
      refine le_trans ?_ (le_max_right _ _)
      have := norm_sub_le (PH b p Φ z - log (z - conj p) / conj (ll b p))
        (PH b p Φ₀ z - log (z - conj p) / conj (ll b p))
      rw [sub_sub_sub_cancel_right] at this; linarith)
  refine ⟨fun z hz w hw h => PH_injOn B K₀ hpos hder hq hz hw ?_, fun z hz w hw h => ?_⟩
  · simpa [hc z hz, hc w hw] using h
  · refine (step B K₀ hpos hder hq hz hw (n := 0) ?_).2
    rw [hc z hz, hc w hw] at h
    push_cast
    linear_combination h

lemma PH_deriv_ne {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ HE p) :
    deriv (PH b p Φ) z ≠ 0 := by
  have S := sickle_ex B
  have A := PH_isAbel B K
  obtain ⟨hinj, hstep⟩ := PH_K1 B K
  have onG : ∀ g ∈ GE p, deriv (PH b p Φ) g ≠ 0 := by
    intro g hg
    refine deriv_ne_zero_of_injOn (A.an g (S.sub hg)) (U := {z | (z ∈ HE p ∨ ex b z ∈ HE p) ∧
      PH b p Φ (ex b z) = PH b p Φ z + 1 ∧ |z.im| < p.im}) ?_ ?_
    · filter_upwards [S.glue g hg, A.abel g hg, isOpen_TT.mem_nhds hg.2] with z a c d using ⟨a, c, d⟩
    · rintro z ⟨a1, a2, a3⟩ w ⟨b1, b2, b3⟩ h
      have hexi : ex b z = ex b w → z = w := fun h => by
        rw [← (ex_mem_EE B a3).2, h, (ex_mem_EE B b3).2]
      rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1
      · exact hinj a1 b1 h
      · exact hexi (hstep z a1 _ b1 (by rw [b2, h])).symm
      · exact hexi (hstep w b1 _ a1 (by rw [a2, h]))
      · exact hexi (hinj a1 b1 (by rw [a2, b2, h]))
  rcases S.bdry z hz with h | h | ⟨g, hg, rfl⟩
  · exact deriv_ne_zero_of_injOn (A.an z hz) h hinj
  · exact onG z h
  · intro h0
    have h1 : HasDerivAt (fun w => PH b p Φ (ex b w)) (deriv (PH b p Φ) (ex b g) * deriv (ex b) g) g :=
      (A.an _ hz).differentiableAt.hasDerivAt.comp g (ex_an g).differentiableAt.hasDerivAt
    have h2 := h1.deriv
    have h3 : (fun w => PH b p Φ (ex b w)) =ᶠ[𝓝 g] fun w => PH b p Φ w + 1 := A.abel g hg
    rw [h3.deriv_eq, h0, zero_mul, deriv_add_const] at h2
    exact onG g hg h2

lemma PS_eventually {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ HE p) :
    PS b p Φ =ᶠ[𝓝 z] PH b p Φ := by
  rcases hz.1.lt_or_eq with h | h
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with w hw using PS_right hw.le
  · have hG : z ∈ GE p := ⟨h.symm, im_abs_of_re B hz h.symm⟩
    have e : ∀ᶠ w in 𝓝 z, p.re < (ex b w).re :=
      (continuous_re.continuousAt.comp (ex_an z).continuousAt).eventually (lt_mem_nhds (ex_re_gt B hG))
    filter_upwards [e, isOpen_TT.mem_nhds hG.2] with w h1 h2
    rcases le_or_gt p.re w.re with h3 | h3
    · exact PS_right h3
    · have h4 := PS_abel B (Φ := Φ) h3
      rw [PS_right h1.le, PH_abel B K h2] at h4
      exact (add_right_cancel h4).symm

/-- `Φ'(b^z) (b^z)' = Φ'(z)` -/
lemma PS_deriv_abel {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (h : z.re < p.re) :
    deriv (PS b p Φ) (ex b z) * deriv (ex b) z = deriv (PS b p Φ) z := by
  have h1 : HasDerivAt (fun w => PS b p Φ (ex b w)) (deriv (PS b p Φ) (ex b z) * deriv (ex b) z) z :=
    (PS_an B K _ (ex_mem_DD B h)).differentiableAt.hasDerivAt.comp z (ex_an z).differentiableAt.hasDerivAt
  have h2 : (fun w => PS b p Φ (ex b w)) =ᶠ[𝓝 z] fun w => PS b p Φ w + 1 := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with w hw using PS_abel B hw
  rw [← h1.deriv, h2.deriv_eq, deriv_add_const]

theorem PS_deriv_ne {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) :
    deriv (PS b p Φ) z ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_exit B hz
  induction k generalizing z with
  | zero =>
    have hH : z ∈ HE p := ⟨hk, hz.1, hz.2.1, hz.2.2⟩
    rw [(PS_eventually B K hH).deriv_eq]; exact PH_deriv_ne B K hH
  | succ k ih =>
    rcases le_or_gt p.re z.re with h | h
    · have hH : z ∈ HE p := ⟨h, hz.1, hz.2.1, hz.2.2⟩
      rw [(PS_eventually B K hH).deriv_eq]; exact PH_deriv_ne B K hH
    · rw [← PS_deriv_abel B K h]
      refine mul_ne_zero (ih (ex_mem_DD B h) (by rwa [Function.iterate_succ_apply] at hk)) ?_
      have h1 : HasDerivAt (ex b) (cexp (z * Real.log b) * (1 * Real.log b)) z :=
        ((hasDerivAt_id z).mul_const _).cexp
      rw [h1.deriv, one_mul]
      exact mul_ne_zero (exp_ne_zero _) (by exact_mod_cast B.L_pos.ne')

end InfMat
