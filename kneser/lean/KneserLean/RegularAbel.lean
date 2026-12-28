import KneserLean.Koenigs

/-! # The regular Abel function `α_p`: construction, functional equation, injectivity -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- `log ( (ln(z/p)) / (z/p - 1) )`, holomorphic on the upper half plane, `0` at `z = p` -/
noncomputable def gk (p z : ℂ) : ℂ := Complex.log (p * dslope Complex.log p z)

/-- the sum of the corrections along the orbit under `log_b` -/
noncomputable def GG (b : ℝ) (p z : ℂ) : ℂ := ∑' n : ℕ, gk p ((lg b)^[n] z)

/-- logarithm of the multiplier `λ = p ln b` -/
noncomputable def ll (b : ℝ) (p : ℂ) : ℂ := Complex.log (p * Real.log b)

/-- **The regular Abel function** at the fixed point `p`, `α_p = log χ / log λ`, where
`log χ(z) = log(z-p) + ∑ gk (log_b^[n] z)`. -/
noncomputable def regularAbel (b : ℝ) (p z : ℂ) : ℂ := (Complex.log (z - p) + GG b p z) / ll b p

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

lemma p_ne : p ≠ 0 := ne_zero_of_HH B.p_mem

lemma log_diffOn : DifferentiableOn ℂ Complex.log HH := fun _ hz =>
  (differentiableAt_id.clog (slit_of_HH hz)).differentiableWithinAt

lemma dslope_diffOn : DifferentiableOn ℂ (dslope Complex.log p) HH :=
  (differentiableOn_dslope (isOpen_HH.mem_nhds B.p_mem)).2 B.log_diffOn

lemma dslope_p : p * dslope Complex.log p p = 1 := by
  rw [dslope_same, (Complex.hasDerivAt_log (slit_of_HH B.p_mem)).deriv, mul_inv_cancel₀ B.p_ne]

lemma gk_p : gk p p = 0 := by rw [gk, B.dslope_p, Complex.log_one]

lemma dslope_slit {z : ℂ} (hz : z ∈ HH) : p * dslope Complex.log p z ∈ slitPlane := by
  rcases eq_or_ne z p with rfl | hne
  · rw [B.dslope_p]; exact one_mem_slitPlane
  have hz0 := ne_zero_of_HH hz
  obtain ⟨u, hu⟩ : ∃ u, u = Complex.log z - Complex.log p := ⟨_, rfl⟩
  have hexp : z = p * cexp u := by
    rw [hu, Complex.exp_sub, Complex.exp_log hz0, Complex.exp_log B.p_ne, mul_div_cancel₀ _ B.p_ne]
  have him : -π < u.im ∧ u.im < π := by
    have h1 := arg_HH hz; have h2 := arg_HH B.p_mem
    simp only [hu, Complex.sub_im, Complex.log_im]; constructor <;> linarith
  have he : cexp u - 1 ≠ 0 := by
    intro h; apply hne; rw [hexp, sub_eq_zero.1 h, mul_one]
  have hval : p * dslope Complex.log p z = u / (cexp u - 1) := by
    rw [dslope_of_ne _ hne, slope_def_field, ← hu]
    have : z - p = p * (cexp u - 1) := by rw [mul_sub, ← hexp, mul_one]
    rw [this]; field_simp [B.p_ne]
  set h := u / (cexp u - 1) with hh
  rw [hval]
  by_contra hns
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hns
  have hu2 : u = h * (cexp u - 1) := by rw [hh, div_mul_cancel₀ _ he]
  have hreal : h = (h.re : ℂ) := Complex.ext rfl (by simpa using hns.2)
  rw [hreal] at hu2
  have h1 : u.im = h.re * (Real.exp u.re * Real.sin u.im) := by
    have := congrArg Complex.im hu2
    rw [Complex.im_ofReal_mul, Complex.sub_im, Complex.exp_im, Complex.one_im, sub_zero] at this
    exact this
  have h2 : u.re = h.re * (Real.exp u.re * Real.cos u.im - 1) := by
    have := congrArg Complex.re hu2
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.exp_re, Complex.one_re] at this
    exact this
  have hs := hns.1
  have hE := Real.exp_pos u.re
  rcases lt_trichotomy u.im 0 with h3 | h3 | h3
  · have : Real.sin u.im < 0 := Real.sin_neg_of_neg_of_neg_pi_lt h3 him.1
    have h4 : 0 ≤ h.re * (Real.exp u.re * Real.sin u.im) :=
      mul_nonneg_of_nonpos_of_nonpos hs (mul_neg_of_pos_of_neg hE this).le
    linarith
  · rw [h3, Real.cos_zero, mul_one] at h2
    have hune : u.re ≠ 0 := by
      intro h0; apply he
      have : u = 0 := Complex.ext h0 h3
      rw [this]; simp
    rcases hune.lt_or_gt with h5 | h5
    · have : Real.exp u.re < 1 := Real.exp_lt_one_iff.2 h5
      nlinarith
    · have : 1 < Real.exp u.re := Real.one_lt_exp_iff.2 h5
      nlinarith
  · have : 0 < Real.sin u.im := Real.sin_pos_of_pos_of_lt_pi h3 him.2
    have h4 : h.re * (Real.exp u.re * Real.sin u.im) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs (mul_pos hE this).le
    linarith

lemma gk_diffOn : DifferentiableOn ℂ (gk p) HH :=
  (B.dslope_diffOn.const_mul p).clog fun _ hz => B.dslope_slit hz

/-- `e^{gk z} (z-p) = λ (log_b z - p)` -/
lemma gk_key {z : ℂ} (hz : z ∈ HH) :
    (z - p) * cexp (gk p z) = p * Real.log b * (lg b z - p) := by
  rw [gk, Complex.exp_log (slitPlane_ne_zero (B.dslope_slit hz))]
  have h := sub_smul_dslope Complex.log p z
  rw [smul_eq_mul] at h
  have h2 : (Real.log b : ℂ) * (lg b z - p) = Complex.log z - Complex.log p := by
    rw [B.log_p, lg]; have := B.L_ne; field_simp
  linear_combination p * h - p * h2

lemma gk_bound {ρ : ℝ} (hρ : ρ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z ∈ HH, ‖cay p z‖ ≤ ρ → ‖gk p z‖ ≤ C * ‖cay p z‖ := by
  have hp := B.p_mem
  rcases lt_or_ge ρ 0 with hneg | hρ0
  · exact ⟨0, le_rfl, fun z _ h => absurd ((norm_nonneg _).trans h) (not_le.2 hneg)⟩
  set f : ℂ → ℂ := fun w => gk p (cinv p w) with hf
  have hd : DifferentiableOn ℂ f (ball 0 1) :=
    B.gk_diffOn.comp (cinv_diff p) fun w hw => cinv_mem hp (mem_ball_zero_iff.1 hw)
  have h0 : f 0 = 0 := by simp only [hf, cinv_zero, B.gk_p]
  have hkd : DifferentiableOn ℂ (dslope f 0) (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd
  obtain ⟨w0, hw0, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
    ⟨0, by simpa using hρ0⟩ (hkd.continuousOn.mono (closedBall_subset_ball hρ)).norm
  refine ⟨‖dslope f 0 w0‖, norm_nonneg _, fun z hz h => ?_⟩
  have h5 : f (cay p z) = gk p z := by simp only [hf, cinv_cay hp hz]
  have h6 := sub_smul_dslope f 0 (cay p z)
  rw [h0, sub_zero, sub_zero, smul_eq_mul] at h6
  rw [← h5, ← h6, norm_mul, mul_comm]
  gcongr
  exact hmax (mem_closedBall_zero_iff.2 h)

/-- majorant of the series `GG` on `{|cay| ≤ ρ}` -/
lemma GG_major {ρ : ℝ} (hρ : ρ < 1) : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ z ∈ HH, ‖cay p z‖ ≤ ρ → ∀ n, ‖gk p ((lg b)^[n] z)‖ ≤ C * q ^ n := by
  obtain ⟨q, h0, h1, h⟩ := B.iter_contract hρ
  obtain ⟨C, hC, h2⟩ := B.gk_bound hρ
  refine ⟨C, q, hC, h0, h1, fun z hz hzρ n => ?_⟩
  have h3 := h z hz hzρ n
  have h4 : ‖cay p z‖ ≤ 1 := hzρ.trans hρ.le
  have h5 : q ^ n * ‖cay p z‖ ≤ q ^ n := mul_le_of_le_one_right (by positivity) h4
  have h6 : ‖cay p ((lg b)^[n] z)‖ ≤ ρ :=
    (h3.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1.le))).trans hzρ
  exact (h2 _ (B.iter_mem hz n) h6).trans (by gcongr; exact h3.trans h5)

lemma GG_summable {z : ℂ} (hz : z ∈ HH) : Summable fun n => gk p ((lg b)^[n] z) := by
  obtain ⟨C, q, _, h0, h1, h⟩ := B.GG_major (norm_cay_lt B.p_mem hz)
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left C) (h z hz le_rfl)

lemma GG_step {z : ℂ} (hz : z ∈ HH) : GG b p z = gk p z + GG b p (lg b z) := by
  rw [GG, (B.GG_summable hz).tsum_eq_zero_add]; rfl

lemma GG_p : GG b p p = 0 := by
  have : ∀ n, (lg b)^[n] p = p := fun n => Function.iterate_fixed B.lg_p n
  simp [GG, this, B.gk_p]

lemma iter_diffOn (n : ℕ) : DifferentiableOn ℂ ((lg b)^[n]) HH := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact DifferentiableOn.comp (t := HH)
      (fun z hz => (B.lg_diff (slit_of_HH hz)).differentiableWithinAt) ih fun z hz => B.iter_mem hz n

lemma GG_diffOn : DifferentiableOn ℂ (GG b p) HH := by
  intro z hz
  have hp := B.p_mem
  obtain ⟨ρ, h1, h2⟩ := exists_between (norm_cay_lt hp hz)
  obtain ⟨C, q, _, h0, h3, h⟩ := B.GG_major h2
  set U := {z | z ∈ HH ∧ ‖cay p z‖ < ρ} with hU
  have hUo : IsOpen U := by
    have hc : ContinuousOn (fun z => ‖cay p z‖) HH := fun z hz =>
      (cay_diff hp hz).continuousAt.norm.continuousWithinAt
    exact hc.isOpen_inter_preimage isOpen_HH isOpen_Iio
  have hd : DifferentiableOn ℂ (GG b p) U :=
    differentiableOn_tsum_of_summable_norm ((summable_geometric_of_lt_one h0 h3).mul_left C)
      (fun n => (B.gk_diffOn.comp (B.iter_diffOn n) fun z hz => B.iter_mem hz n).mono
        fun z hz => hz.1) hUo fun n z hz => h z hz.1 hz.2.le n
  exact (hd.differentiableAt (hUo.mem_nhds ⟨hz, h1⟩)).differentiableWithinAt

/-! ### The Schröder function is injective -/

/-- the Schröder function `χ` -/
lemma chi_step {z : ℂ} (hz : z ∈ HH) :
    (z - p) * cexp (GG b p z) = p * Real.log b * ((lg b z - p) * cexp (GG b p (lg b z))) := by
  rw [B.GG_step hz, Complex.exp_add]
  linear_combination cexp (GG b p (lg b z)) * B.gk_key hz

lemma lam_ne : p * (Real.log b : ℂ) ≠ 0 := mul_ne_zero B.p_ne B.L_ne

theorem chi_inj {z w : ℂ} (hz : z ∈ HH) (hw : w ∈ HH)
    (h : (z - p) * cexp (GG b p z) = (w - p) * cexp (GG b p w)) : z = w := by
  have hn : ∀ n, ((lg b)^[n] z - p) * cexp (GG b p ((lg b)^[n] z))
      = ((lg b)^[n] w - p) * cexp (GG b p ((lg b)^[n] w)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [B.chi_step (B.iter_mem hz n), B.chi_step (B.iter_mem hw n)] at ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact mul_left_cancel₀ B.lam_ne ih
  have hGd : DifferentiableAt ℂ (GG b p) p :=
    B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)
  have hst : HasStrictDerivAt (fun z => (z - p) * cexp (GG b p z)) 1 p := by
    have ha : AnalyticAt ℂ (fun z => (z - p) * cexp (GG b p z)) p := by
      have : AnalyticAt ℂ (GG b p) p := B.GG_diffOn.analyticAt (isOpen_HH.mem_nhds B.p_mem)
      fun_prop
    have h1 := ha.hasStrictDerivAt
    have h2 : deriv (fun z => (z - p) * cexp (GG b p z)) p = 1 := by
      have h3 : HasDerivAt (fun z => (z - p) * cexp (GG b p z))
          (1 * cexp (GG b p p) + (p - p) * (cexp (GG b p p) * deriv (GG b p) p)) p :=
        ((hasDerivAt_id p).sub_const p).mul hGd.hasDerivAt.cexp
      rw [h3.deriv, B.GG_p]; simp
    rwa [h2] at h1
  have hs := hst.eventually_left_inverse one_ne_zero
  have e1 := (B.tendsto_iter hz).eventually hs
  have e2 := (B.tendsto_iter hw).eventually hs
  obtain ⟨n, h1, h2⟩ := (e1.and e2).exists
  have h3 : (lg b)^[n] z = (lg b)^[n] w := by
    rw [← h1, ← h2]; exact congrArg _ (hn n)
  clear h1 h2 e1 e2
  induction n with
  | zero => exact h3
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h3
    exact ih (B.lg_inj (ne_zero_of_HH (B.iter_mem hz n)) (ne_zero_of_HH (B.iter_mem hw n)) h3)

end Base
end Levenstein
