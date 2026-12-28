import Mathlib

/-!
# The regular Abel function at the fixed point

For `b > 1` and a fixed point `p` of `z ↦ b^z` with `0 < Im p < π / ln b` we show that the iterates of
`log_b` converge to `p` on the upper half plane, and construct the regular Abel function at `p`.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- `p` is the primary fixed point of `z ↦ b^z` in the upper half plane. -/
structure Base (b : ℝ) (p : ℂ) : Prop where
  one_lt : 1 < b
  fix : cexp (p * Real.log b) = p
  im_pos : 0 < p.im
  im_lt : p.im * Real.log b < π

/-- principal `log_b` -/
noncomputable def lg (b : ℝ) (z : ℂ) : ℂ := Complex.log z / Real.log b
/-- `b^z` -/
noncomputable def ex (b : ℝ) (z : ℂ) : ℂ := cexp (z * Real.log b)

/-- upper half plane -/
def HH : Set ℂ := {z | 0 < z.im}

lemma mem_HH {z : ℂ} : z ∈ HH ↔ 0 < z.im := Iff.rfl

lemma isOpen_HH : IsOpen HH := isOpen_lt continuous_const Complex.continuous_im
lemma convex_HH : Convex ℝ HH := convex_halfSpace_im_gt 0

lemma slit_of_HH {z : ℂ} (hz : z ∈ HH) : z ∈ slitPlane := Or.inr (ne_of_gt hz)
lemma ne_zero_of_HH {z : ℂ} (hz : z ∈ HH) : z ≠ 0 := slitPlane_ne_zero (slit_of_HH hz)

lemma arg_HH {z : ℂ} (hz : z ∈ HH) : 0 < z.arg ∧ z.arg < π := by
  have h : (0 : ℝ) < z.im := hz
  constructor
  · rcases (Complex.arg_nonneg_iff.2 h.le).lt_or_eq with h1 | h1
    · exact h1
    · have := (Complex.arg_eq_zero_iff.1 h1.symm).2; linarith
  · refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h1 => ?_
    have := (Complex.arg_eq_pi_iff.1 h1).2; linarith

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

lemma L_pos : 0 < Real.log b := Real.log_pos B.one_lt
lemma L_ne : (Real.log b : ℂ) ≠ 0 := by exact_mod_cast B.L_pos.ne'
lemma p_mem : p ∈ HH := B.im_pos

lemma lg_im (z : ℂ) : (lg b z).im = z.arg / Real.log b := by
  rw [lg, Complex.div_ofReal_im, Complex.log_im]
lemma lg_re (z : ℂ) : (lg b z).re = Real.log ‖z‖ / Real.log b := by
  rw [lg, Complex.div_ofReal_re, Complex.log_re]

lemma lg_mem {z : ℂ} (hz : z ∈ HH) : lg b z ∈ HH := by
  rw [mem_HH, B.lg_im]; exact div_pos (arg_HH hz).1 B.L_pos

lemma lg_im_lt {z : ℂ} (hz : z ∈ HH) : (lg b z).im < π / Real.log b := by
  rw [B.lg_im]; exact div_lt_div_of_pos_right (arg_HH hz).2 B.L_pos

lemma ex_lg {z : ℂ} (hz : z ≠ 0) : ex b (lg b z) = z := by
  rw [ex, lg, div_mul_cancel₀ _ B.L_ne, Complex.exp_log hz]

lemma lg_ex {z : ℂ} (h1 : -π < z.im * Real.log b) (h2 : z.im * Real.log b ≤ π) :
    lg b (ex b z) = z := by
  rw [ex, lg, Complex.log_exp (by simpa using h1) (by simpa using h2),
    mul_div_cancel_right₀ _ B.L_ne]

lemma ex_p : ex b p = p := B.fix
lemma lg_p : lg b p = p := by
  have h := B.lg_ex (z := p) (by have := mul_pos B.im_pos B.L_pos; linarith [Real.pi_pos]) B.im_lt.le
  rwa [B.ex_p] at h
lemma log_p : Complex.log p = p * Real.log b := by
  have := B.lg_p; rw [lg, div_eq_iff B.L_ne] at this; exact this

lemma lg_inj {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : lg b z = lg b w) : z = w := by
  rw [← B.ex_lg hz, h, B.ex_lg hw]

lemma lg_diff {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (lg b) z :=
  (differentiableAt_id.clog hz).div_const _

lemma iter_mem {z : ℂ} (hz : z ∈ HH) (n : ℕ) : (lg b)^[n] z ∈ HH := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact B.lg_mem ih

end Base

/-! ### Cayley transform -/

noncomputable def cay (p z : ℂ) : ℂ := (z - p) / (z - conj p)
noncomputable def cinv (p w : ℂ) : ℂ := (p - conj p * w) / (1 - w)

lemma cay_den {p z : ℂ} (hp : p ∈ HH) (hz : z ∈ HH) : z - conj p ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  have h1 : 0 < p.im := hp
  have h2 : 0 < z.im := hz
  simp at this; linarith

lemma norm_cay_lt {p z : ℂ} (hp : p ∈ HH) (hz : z ∈ HH) : ‖cay p z‖ < 1 := by
  have h := cay_den hp hz
  rw [cay, norm_div, div_lt_one (norm_pos_iff.2 h)]
  have h1 : 0 < p.im := hp
  have h2 : 0 < z.im := hz
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp; nlinarith

lemma one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h; rw [sub_eq_zero] at h; rw [← h] at hw; simp at hw

lemma cinv_mem {p w : ℂ} (hp : p ∈ HH) (hw : ‖w‖ < 1) : cinv p w ∈ HH := by
  have h1 : 0 < p.im := hp
  have h := one_sub_ne hw
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h
  have h3 : Complex.normSq w < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
  rw [mem_HH, cinv, Complex.div_im, ← sub_div]
  refine div_pos ?_ h2
  rw [Complex.normSq_apply] at h3
  simp; nlinarith

lemma cinv_cay {p z : ℂ} (hp : p ∈ HH) (hz : z ∈ HH) : cinv p (cay p z) = z := by
  have h := cay_den hp hz
  have h2 : 1 - cay p z ≠ 0 := one_sub_ne (norm_cay_lt hp hz)
  rw [cinv, div_eq_iff h2, cay]; field_simp; ring

lemma cay_cinv {p w : ℂ} (hp : p ∈ HH) (hw : ‖w‖ < 1) : cay p (cinv p w) = w := by
  have h := one_sub_ne hw
  have h2 := cay_den hp (cinv_mem hp hw)
  rw [cay, div_eq_iff h2, cinv]; field_simp; ring

lemma cay_p (p : ℂ) : cay p p = 0 := by simp [cay]
lemma cinv_zero (p : ℂ) : cinv p 0 = p := by simp [cinv]

lemma cinv_diff (p : ℂ) : DifferentiableOn ℂ (cinv p) (ball 0 1) := by
  intro w hw
  have := one_sub_ne (mem_ball_zero_iff.1 hw)
  exact (((differentiableAt_id.const_mul (conj p)).const_sub p).div
    (differentiableAt_id.const_sub 1) this).differentiableWithinAt

lemma cay_diff {p z : ℂ} (hp : p ∈ HH) (hz : z ∈ HH) : DifferentiableAt ℂ (cay p) z := by
  exact (differentiableAt_id.sub_const p).div (differentiableAt_id.sub_const (conj p)) (cay_den hp hz)

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B

/-- `log_b` is a strict contraction towards `p`, uniformly on `{|cay| ≤ ρ}`. -/
lemma contract {ρ : ℝ} (hρ : ρ < 1) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ z ∈ HH, ‖cay p z‖ ≤ ρ → ‖cay p (lg b z)‖ ≤ q * ‖cay p z‖ := by
  have hp := B.p_mem
  set f : ℂ → ℂ := fun w => cay p (lg b (cinv p w)) with hf
  have hd : DifferentiableOn ℂ f (ball 0 1) := by
    intro w hw
    have h1 := cinv_mem hp (mem_ball_zero_iff.1 hw)
    exact ((cay_diff hp (B.lg_mem h1)).comp _ (B.lg_diff (slit_of_HH h1))).comp_differentiableWithinAt
      w (cinv_diff p w hw)
  have hm : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ < 1 := fun w hw =>
    norm_cay_lt hp (B.lg_mem (cinv_mem hp (mem_ball_zero_iff.1 hw)))
  have h0 : f 0 = 0 := by simp only [hf, cinv_zero, B.lg_p, cay_p]
  set k := dslope f 0 with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd
  have hfk : ∀ w, f w = w * k w := by
    intro w; have := sub_smul_dslope f 0 w; simp [h0] at this; rw [hk, this]
  have hk1 : ∀ w ∈ ball (0 : ℂ) 1, ‖k w‖ ≤ 1 := by
    intro w hw
    have hne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → ‖k w‖ ≤ 1 := by
      intro w hw hw0
      have h1 := Complex.norm_le_norm_of_mapsTo_ball hd
        (fun z hz => mem_closedBall_zero_iff.2 (hm z hz).le) h0 (mem_ball_zero_iff.1 hw)
      rw [hfk, norm_mul] at h1
      have := norm_pos_iff.2 hw0
      nlinarith
    rcases eq_or_ne w 0 with rfl | hw0
    · have hc : ContinuousAt k 0 := (hkd.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
      have : Tendsto (fun w => ‖k w‖) (𝓝[≠] 0) (𝓝 ‖k 0‖) :=
        (hc.norm.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto this ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
        with w h1 h2 using hne w h2 h1
    · exact hne w hw hw0
  have hk2 : ∀ w ∈ ball (0 : ℂ) 1, ‖k w‖ < 1 := by
    intro w hw
    refine lt_of_le_of_ne (hk1 w hw) fun h1 => ?_
    have hmax : IsMaxOn (norm ∘ k) (ball 0 1) w := fun z hz => by
      simp only [Function.comp, mem_ofPred_eq, h1]; exact hk1 z hz
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hkd hw hmax
    -- then `log_b` would be onto the upper half plane
    set z1 : ℂ := (2 * π / Real.log b : ℝ) * I with hz1
    have hz1m : z1 ∈ HH := by
      rw [mem_HH, hz1, Complex.im_ofReal_mul]; simp
      exact div_pos (by positivity) B.L_pos
    have hkw : k w ≠ 0 := by intro h; rw [h] at h1; simp at h1
    set w1 := cay p z1 / k w with hw1
    have hw1m : ‖w1‖ < 1 := by rw [hw1, norm_div, h1, div_one]; exact norm_cay_lt hp hz1m
    have h2 : f w1 = cay p z1 := by
      rw [hfk, hconst (mem_ball_zero_iff.2 hw1m)]; simp only [Function.const, hw1]
      exact div_mul_cancel₀ _ hkw
    have h3 : lg b (cinv p w1) = z1 := by
      rw [← cinv_cay hp (B.lg_mem (cinv_mem hp hw1m)), ← cinv_cay hp hz1m]
      exact congrArg (cinv p) h2
    have h4 := B.lg_im_lt (cinv_mem hp hw1m)
    rw [h3, hz1, Complex.im_ofReal_mul, I_im, mul_one] at h4
    have := div_pos Real.pi_pos B.L_pos
    rw [mul_div_assoc] at h4; linarith
  rcases lt_or_ge ρ 0 with hneg | hρ0
  · exact ⟨0, le_rfl, one_pos, fun z _ h => absurd ((norm_nonneg _).trans h) (not_le.2 hneg)⟩
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
  obtain ⟨w0, hw0, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
    ⟨0, by simpa using hρ0⟩ (hkd.continuousOn.mono hsub).norm
  refine ⟨‖k w0‖, norm_nonneg _, hk2 _ (hsub hw0), fun z hz h => ?_⟩
  have h5 : f (cay p z) = cay p (lg b z) := by simp only [hf, cinv_cay hp hz]
  rw [← h5, hfk, norm_mul, mul_comm]
  gcongr
  exact hmax (mem_closedBall_zero_iff.2 h)

lemma iter_contract {ρ : ℝ} (hρ : ρ < 1) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ z ∈ HH, ‖cay p z‖ ≤ ρ → ∀ n, ‖cay p ((lg b)^[n] z)‖ ≤ q ^ n * ‖cay p z‖ := by
  obtain ⟨q, h0, h1, h⟩ := B.contract hρ
  refine ⟨q, h0, h1, fun z hz hzρ n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : ‖cay p ((lg b)^[n] z)‖ ≤ ρ :=
      (ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1.le))).trans hzρ
    rw [Function.iterate_succ_apply']
    calc _ ≤ q * ‖cay p ((lg b)^[n] z)‖ := h _ (B.iter_mem hz n) h2
      _ ≤ q * (q ^ n * ‖cay p z‖) := by gcongr
      _ = _ := by ring

/-- The iterates of `log_b` converge to `p` in the whole upper half plane. -/
theorem tendsto_iter {z : ℂ} (hz : z ∈ HH) : Tendsto (fun n => (lg b)^[n] z) atTop (𝓝 p) := by
  have hp := B.p_mem
  obtain ⟨q, h0, h1, h⟩ := B.iter_contract (norm_cay_lt hp hz)
  have h2 : Tendsto (fun n => cay p ((lg b)^[n] z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (h z hz le_rfl) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const ‖cay p z‖
  have h3 : ContinuousAt (cinv p) 0 :=
    ((cinv_diff p).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have h4 := h3.tendsto.comp h2
  rw [cinv_zero] at h4
  exact h4.congr fun n => cinv_cay hp (B.iter_mem hz n)

end Base
end Levenstein
