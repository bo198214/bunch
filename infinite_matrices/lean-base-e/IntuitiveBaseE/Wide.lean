/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Layer

/-!
# The other scales: `n i * exp (a i) → ∞`

Now `w ^ n i → 0` inside and `w ^ (-n i) → 0` outside. The limit of `Q i` has the period `K - 2πi`
and is zero. The limits of `C i` and `H i` are joined to one function, whose square has the period
`2πi` and is zero, too.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem twist_ne {D : ℂ} (h0 : 0 < D.im) (h1 : D.re ^ 2 + D.im ^ 2 < 4 * Real.pi * D.im) :
    exp (stripTwist D 1 * D) * 1 ≠ 1 := by
  rw [mul_one]
  intro h
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  have h2 := congrArg im hn
  rw [mul_im, stripTwist_re, stripTwist_im] at h2
  have h3 : ((n : ℂ) * (2 * Real.pi * I)).im = n * (2 * Real.pi) := by simp
  rw [h3, norm_one, Real.log_one, zero_add] at h2
  have h4 : D.re ^ 2 + D.im ^ 2 = n * (4 * Real.pi * D.im) := by
    field_simp at h2
    linarith
  have h5 : 0 < 4 * Real.pi * D.im := by positivity
  have h6 : (0 : ℝ) < n := by
    by_contra! h
    nlinarith [sq_nonneg D.re, sq_pos_of_pos h0]
  have h7 : (n : ℝ) < 1 := by
    by_contra! h
    nlinarith
  have h8 : (0 : ℤ) < n := by exact_mod_cast h6
  have h9 : n < (1 : ℤ) := by exact_mod_cast h7
  omega

namespace Zoom
variable {s : WeldSystem} (z : Zoom s)

/-- The limit of `Q` -/
abbrev q : ℂ → ℂ := germLim z.t.l z.Q

theorem wide_germ {v : ℂ} (hv : v.im ∈ Ioo 0 (tipPeriod.im - Real.pi)) :
    GermBound z.t.l z.Q v ∧ ‖z.q v‖ ≤ z.K * Real.exp (tipPeriod.re / 4) * Real.exp (-v.re / 4) := by
  have hτ := tipPeriod_width
  have hd := tipPeriod_bounds.1.1
  have hπ := Real.pi_pos
  have hK := z.K_nonneg
  have low {v : ℂ} (hv : v.im ∈ Ioo (-2 * Real.pi) (-Real.pi)) :
      GermBound z.t.l z.Q v ∧ ‖z.q v‖ ≤ env z.K v := by
    obtain ⟨h1, h2⟩ := z.Q_germ (z.P_lower hv)
    refine ⟨h1, ?_⟩
    rw [q, h2]
    refine le_of_tendsto (z.P_lower hv).tendsto_const.norm ?_
    filter_upwards [prod_at_point (z.inner (v + fullTurn))] with i hi
    have h3 := (hi (by
      simp only [add_im, fullTurn_im]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)).2.1
    simpa [env] using h3
  rcases lt_or_ge v.im Real.pi with h | h
  · obtain ⟨h1, h2⟩ := z.Q_germ (z.P_upper ⟨hv.1, h⟩)
    refine ⟨h1, ?_⟩
    rw [q, h2]
    have h3 : ‖germLim z.t.l z.P v‖ ≤ env z.K v :=
      le_of_tendsto (z.P_upper ⟨hv.1, h⟩).tendsto_const.norm
        ((prod_at_point (z.inner v)).mono fun i hi => (hi ⟨hv.1.le, h.le⟩).1)
    refine h3.trans ?_
    rw [env]
    gcongr
    exact le_mul_of_one_le_right hK (Real.one_le_exp (by linarith))
  · obtain ⟨h1, h2⟩ := low (v := v - tipPeriod) (by
      rw [sub_im]; exact ⟨by linarith, by linarith [hv.2]⟩)
    refine ⟨z.Q_translate' h1, ?_⟩
    have h3 := z.lim_periodic (v - tipPeriod)
    rw [sub_add_cancel] at h3
    rw [q, h3]
    refine h2.trans (le_of_eq ?_)
    rw [env, mul_assoc, ← Real.exp_add, sub_re]
    ring_nf

variable (hz : Tendsto z.g.size z.g.filt atTop)
include hz

omit hz in
theorem C_power (v : ℂ) : ∀ᶠ i in (z.t.l : Filter ℕ),
    z.P i (v - fullTurn) - z.P i v - z.small i = z.C i v * z.g.power i v := by
  filter_upwards [prod_at_point (z.g.near_power v)] with i h
  rw [C, div_mul_cancel₀ _ h.2]

theorem wide_step {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) :
    z.q (v + (tipPeriod - fullTurn)) = z.q v := by
  have hτ := tipPeriod_width
  have hπ := Real.pi_pos
  have h1 : GermBound z.t.l z.P (v - fullTurn) := z.P_lower (by
    rw [sub_im, fullTurn_im]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have h2 := (((h1.tendsto_const.sub (z.P_upper hv).tendsto_const)).sub z.small_zero)
  have h3 : Tendsto (fun i => z.C i v * z.g.power i v) z.t.l (𝓝 0) := by
    have h4 : Tendsto (fun i => env z.K v * ‖z.g.power i v‖) z.t.l (𝓝 0) := by
      have h := (z.g.power_zero hz hv).norm.const_mul (env z.K v)
      rwa [norm_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [prod_at_point (z.inner v)] with i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hi ⟨hv.1.le, hv.2.le⟩).2.2 (norm_nonneg _)
  have h5 := tendsto_nhds_unique h2 (h3.congr' ((z.C_power v).mono fun i hi => hi.symm))
  rw [sub_zero, sub_eq_zero] at h5
  rw [show v + (tipPeriod - fullTurn) = (v - fullTurn) + tipPeriod by ring, q, z.lim_periodic,
    (z.Q_germ h1).2, (z.Q_germ (z.P_upper hv)).2, h5]

/-- The limit of `Q` is zero. -/
theorem wide_q {v : ℂ} (hv : v.im ∈ Ioo 0 (tipPeriod.im - Real.pi)) : z.q v = 0 := by
  have hτ := tipPeriod_width
  obtain ⟨⟨hd1, hd2⟩, hτ1, hτ2⟩ := tipPeriod_bounds
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have him : (tipPeriod - fullTurn).im = tipPeriod.im - 2 * Real.pi := by rw [sub_im, fullTurn_im]
  have hre : (tipPeriod - fullTurn).re = tipPeriod.re := by rw [sub_re, fullTurn_re, sub_zero]
  have h := twisted_strip_vanish (U := fun v => z.q v ^ 2) (D := tipPeriod - fullTurn) (m := 1)
    (a := 0) (b := tipPeriod.im - Real.pi) (C := (z.K * Real.exp (tipPeriod.re / 4)) ^ 2)
    (by rw [him]; linarith) (by rw [him]; linarith) one_ne_zero
    (fun v hv => (z.wide_germ hv).1.analyticAt.pow 2)
    (fun v hv hv' => by
      have h1 : (v + (tipPeriod - fullTurn)).im < tipPeriod.im - Real.pi := hv'.2
      have h2 : 0 < v.im := hv.1
      rw [add_im, him] at h1
      simp only [one_mul]
      rw [z.wide_step hz ⟨h2, by linarith⟩])
    (fun v hv => by
      rw [norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (z.wide_germ hv).2 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.exp_nat_mul (-v.re / 4) 2]
      congr 2; push_cast; ring)
    (twist_ne (by rw [him]; linarith) (by rw [him, hre]; nlinarith))
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (h hv)

theorem wide_P {v : ℂ} (hv : v.im ∈ Ioo 0 (tipPeriod.im - Real.pi)) :
    GermBound z.t.l z.P v ∧ Tendsto (fun i => z.P i v) z.t.l (𝓝 0) := by
  obtain ⟨h1, h2⟩ := z.P_germ (z.wide_germ hv).1
  exact ⟨h1, by rw [← z.wide_q hz hv, q, ← h2]; exact h1.tendsto_const⟩

theorem wide_Ps {v : ℂ} (hv : v.im ∈ Ioo (-1) 1) :
    GermBound z.t.l z.P (v - fullTurn) ∧ Tendsto (fun i => z.P i (v - fullTurn)) z.t.l (𝓝 0) := by
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have hτ1 := tipPeriod_bounds.2.1
  have h3 : (v - fullTurn + tipPeriod).im ∈ Ioo 0 (tipPeriod.im - Real.pi) := by
    rw [add_im, sub_im, fullTurn_im]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨h1, h2⟩ := z.P_germ (z.Q_translate (z.wide_germ h3).1)
  refine ⟨h1, ?_⟩
  rw [← z.wide_q hz h3, q, z.lim_periodic, ← h2]
  exact h1.tendsto_const

/-! ### The quotients -/

omit hz in
theorem H_germ {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) : GermBound z.t.l z.H v := by
  refine GermBound.of_majorant (z.H_diff v) (env_cont z.K).continuousAt ?_
  filter_upwards [z.outer v, z.near_Ioo hv] with p h1 h2
  exact (h1 ⟨h2.1.le, h2.2.le⟩).1

omit z hz in
private theorem small_div {x y w : ℂ} (hi : ‖y‖ ≤ 1) (hw : ‖w⁻¹‖ ≤ 1) {D : ℝ}
    (hx : ‖x‖ ≤ D) : ‖(x + y) / w‖ ≤ D + 1 ∧ ‖(x - y) / w‖ ≤ D + 1 := by
  constructor
  · rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans
      ((norm_add_le _ _).trans (add_le_add hx hi))
  · rw [div_eq_mul_inv, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans
      ((norm_sub_le _ _).trans (add_le_add hx hi))

omit hz in
private theorem C_first (i : ℕ) (v : ℂ) :
    z.C i v = (z.P i (v - fullTurn) - z.small i) / z.g.power i v - z.H i v := by
  rw [C, H]; ring

omit hz in
private theorem C_second (i : ℕ) (v : ℂ) :
    z.C i v = z.H i (v - fullTurn) - (z.P i v + z.small i) / z.g.power i v := by
  rw [C, H, TipZoom.power_sub]; ring

theorem C_germ {v : ℂ} (hv : v.im ∈ Ioo (-1) (Real.pi + 1)) : GermBound z.t.l z.C v := by
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have hτ1 := tipPeriod_bounds.2.1
  have hs : ∀ᶠ p in z.near v, ‖z.small p.1‖ ≤ 1 := tendsto_fst.eventually z.small_le
  have hK := z.K_nonneg
  rcases lt_or_ge v.im 1 with h | h
  · obtain ⟨D, hD⟩ := (z.wide_Ps hz ⟨hv.1, h⟩).1.prod_bound
    refine GermBound.of_majorant (z.C_diff v) (b := fun v => |D| + 1 + env z.K v)
      (continuous_const.add (env_cont z.K)).continuousAt ?_
    filter_upwards [z.inner v, z.outer v, (z.near_shift v).eventually hD, hs,
      z.near_Ioo ⟨hv.1, h⟩] with p h1 h2 h3 h4 h5
    have he := env_nonneg hK p.2
    rcases le_total 0 p.2.im with h6 | h6
    · exact (h1 ⟨h6, by linarith [h5.2]⟩).2.2.trans (by linarith [abs_nonneg D])
    · obtain ⟨h7, h8⟩ := h2 ⟨by linarith [h5.1], h6⟩
      rw [C_first]
      exact (norm_sub_le _ _).trans (add_le_add
        (small_div h4 h8 (h3.trans (le_abs_self D))).2 h7)
  · obtain ⟨D, hD⟩ := (z.wide_P hz (v := v) ⟨by linarith, by linarith [hv.2]⟩).1.prod_bound
    refine GermBound.of_majorant (z.C_diff v) (b := fun v => env z.K v + (|D| + 1))
      ((env_cont z.K).add continuous_const).continuousAt ?_
    filter_upwards [z.inner v, (z.near_shift v).eventually (z.outer _), hD, hs,
      z.near_Ioo (a := 0) (b := Real.pi + 1) ⟨by linarith, hv.2⟩] with p h1 h2 h3 h4 h5
    have he := env_nonneg hK p.2
    rcases le_total p.2.im Real.pi with h6 | h6
    · exact (h1 ⟨h5.1.le, h6⟩).2.2.trans (by linarith [abs_nonneg D])
    · obtain ⟨h7, h8⟩ := h2 (by
        simp only [sub_im, fullTurn_im]; exact ⟨by linarith, by linarith [h5.2]⟩)
      simp only [TipZoom.power_sub] at h7 h8
      rw [C_second]
      refine (norm_sub_le _ _).trans (add_le_add ?_
        (small_div h4 h8 (h3.trans (le_abs_self D))).1)
      simpa [env] using h7

theorem join_first {v : ℂ} (hv : v.im ∈ Ioo (-1) 0) :
    germLim z.t.l z.C v = -germLim z.t.l z.H v := by
  have hπ := Real.pi_gt_d4
  have h1 := (z.C_germ hz (v := v) ⟨hv.1, by linarith [hv.2]⟩).tendsto_const
  have h2 := ((((z.wide_Ps hz (v := v) ⟨hv.1, by linarith [hv.2]⟩).2.sub z.small_zero).mul
    (z.g.inv_power_zero hz (v := v) ⟨by linarith [hv.1], hv.2⟩))).sub
    (z.H_germ (v := v) ⟨by linarith [hv.1], hv.2⟩).tendsto_const
  rw [mul_zero, zero_sub] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun i => by rw [C_first, div_eq_mul_inv])

theorem join_second {v : ℂ} (hv : v.im ∈ Ioo Real.pi (Real.pi + 1)) :
    germLim z.t.l z.C v = germLim z.t.l z.H (v - fullTurn) := by
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have hτ1 := tipPeriod_bounds.2.1
  have h3 : (v - fullTurn).im ∈ Ioo (-Real.pi) 0 := by
    rw [sub_im, fullTurn_im]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have h1 := (z.C_germ hz (v := v) ⟨by linarith [hv.1], hv.2⟩).tendsto_const
  have h4 := z.g.inv_power_zero hz h3
  simp only [TipZoom.power_sub] at h4
  have h2 := (z.H_germ h3).tendsto_const.sub ((((z.wide_P hz (v := v) ⟨by linarith [hv.1],
    by linarith [hv.2]⟩).2.add z.small_zero).mul h4))
  rw [mul_zero, sub_zero] at h2
  exact tendsto_nhds_unique h1 (h2.congr fun i => by rw [C_second, div_eq_mul_inv])

omit hz in
private theorem H_lim_bd {v : ℂ} (hv : v.im ∈ Ioo (-Real.pi) 0) :
    ‖germLim z.t.l z.H v‖ ≤ env z.K v :=
  le_of_tendsto (z.H_germ hv).tendsto_const.norm
    ((prod_at_point (z.outer v)).mono fun _ hi => (hi ⟨hv.1.le, hv.2.le⟩).1)

private theorem C_lim_bd {v : ℂ} (hv : v.im ∈ Ioo (-1) (Real.pi + 1)) :
    ‖germLim z.t.l z.C v‖ ≤ env z.K v := by
  have hπ := Real.pi_gt_d4
  rcases lt_or_ge v.im 0 with h | h
  · rw [z.join_first hz ⟨hv.1, h⟩, norm_neg]
    exact z.H_lim_bd ⟨by linarith [hv.1], h⟩
  rcases le_or_gt v.im Real.pi with h' | h'
  · exact le_of_tendsto (z.C_germ hz hv).tendsto_const.norm
      ((prod_at_point (z.inner v)).mono fun _ hi => (hi ⟨h, h'⟩).2.2)
  · rw [z.join_second hz ⟨h', hv.2⟩]
    refine (z.H_lim_bd (v := v - fullTurn) (by
      rw [sub_im, fullTurn_im]; exact ⟨by linarith, by linarith [hv.2]⟩)).trans (le_of_eq ?_)
    simp [env]

theorem C_lim_zero {v : ℂ} (hv : v.im ∈ Ioo (-1) (Real.pi + 1)) : germLim z.t.l z.C v = 0 := by
  have hπ := Real.pi_gt_d4
  have hsq {b : ℂ} {v : ℂ} (h : ‖b‖ ≤ env z.K v) : ‖b ^ 2‖ ≤ z.K ^ 2 * Real.exp (-v.re / 2) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq ?_)
    rw [env, mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  let U : ℂ → ℂ := fun v => if -1 < v.im then germLim z.t.l z.C v ^ 2 else germLim z.t.l z.H v ^ 2
  have h := twisted_strip_vanish (U := U) (D := fullTurn) (m := 1) (a := -Real.pi)
    (b := Real.pi + 1) (C := z.K ^ 2) (by rw [fullTurn_im]; linarith)
    (by rw [fullTurn_im]; linarith) one_ne_zero (fun v hv => ?_) (fun v hv hv' => ?_)
    (fun v hv => ?_) (twist_ne (by rw [fullTurn_im]; linarith) (by
      rw [fullTurn_im, fullTurn_re]; nlinarith))
  · have h1 := h (show v ∈ horizontalStrip (-Real.pi) (Real.pi + 1) from
      ⟨by linarith [hv.1], hv.2⟩)
    simp only [U, if_pos hv.1] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp h1
  · obtain ⟨h1, h2⟩ : -Real.pi < v.im ∧ v.im < Real.pi + 1 := hv
    rcases lt_or_ge (-1) v.im with h3 | h3
    · refine ((z.C_germ hz ⟨h3, h2⟩).analyticAt.pow 2).congr ?_
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h3)] with w hw
      simp only [U, if_pos hw, Pi.pow_apply]
    · refine ((z.H_germ ⟨h1, by linarith⟩).analyticAt.pow 2).congr ?_
      filter_upwards [continuous_im.continuousAt.eventually
        (gt_mem_nhds (by linarith : v.im < 0))] with w hw
      by_cases h4 : -1 < w.im
      · simp only [U, if_pos h4, Pi.pow_apply, z.join_first hz ⟨h4, hw⟩, neg_sq]
      · simp only [U, if_neg h4, Pi.pow_apply]
  · obtain ⟨h1, h2⟩ : -Real.pi < (v + fullTurn).im ∧ (v + fullTurn).im < Real.pi + 1 := hv'
    obtain ⟨h3, h4⟩ : -Real.pi < v.im ∧ v.im < Real.pi + 1 := hv
    rw [add_im, fullTurn_im] at h1 h2
    have h5 : ¬ -1 < v.im := by linarith
    have h6 : -1 < (v + fullTurn).im := by rw [add_im, fullTurn_im]; linarith
    simp only [U, if_neg h5, if_pos h6, one_mul]
    rw [z.join_second hz (by rw [add_im, fullTurn_im]; exact ⟨by linarith, by linarith⟩),
      add_sub_cancel_right]
  · obtain ⟨h1, h2⟩ : -Real.pi < v.im ∧ v.im < Real.pi + 1 := hv
    by_cases h3 : -1 < v.im
    · simp only [U, if_pos h3]
      exact hsq (z.C_lim_bd hz ⟨h3, h2⟩)
    · simp only [U, if_neg h3]
      exact hsq (z.H_lim_bd ⟨h1, by linarith⟩)

omit hz in
private theorem power_one {v : ℂ} (hv : v.im = 0 ∨ v.im = Real.pi) :
    ∀ᶠ i in (z.t.l : Filter ℕ), ‖z.g.power i v‖ = 1 := by
  filter_upwards [prod_at_point (z.g.near_chart v)] with i h
  rw [TipZoom.power, norm_pow, TipZoom.W, h.1.axis, one_pow]
  rw [TipZoom.s, exp_im, TipZoom.q_im]
  rcases hv with h | h <;> simp [h]

/-- `P i → 0` and its companion also tends to zero on the two lines of the unit circle. -/
theorem wide_zero {v : ℂ} (hv : v.im = 0 ∨ v.im = Real.pi) :
    Tendsto (fun i => z.P i v) z.t.l (𝓝 0) ∧
      Tendsto (fun i => z.P i (v - fullTurn)) z.t.l (𝓝 0) := by
  have hπ := Real.pi_gt_d4
  have hπ' := Real.pi_lt_d4
  have hτ1 := tipPeriod_bounds.2.1
  have h0 : v.im ∈ Ioo (-1) (Real.pi + 1) := by
    rcases hv with h | h <;> rw [h] <;> constructor <;> linarith
  have h1 : Tendsto (fun i => z.P i (v - fullTurn) - z.P i v) z.t.l (𝓝 0) := by
    have h2 : Tendsto (fun i => z.C i v * z.g.power i v) z.t.l (𝓝 0) := by
      have h3 := (z.C_germ hz h0).tendsto_const.norm
      rw [z.C_lim_zero hz h0, norm_zero] at h3
      refine squeeze_zero_norm' ?_ h3
      filter_upwards [z.power_one hv] with i hi
      rw [norm_mul, hi, mul_one]
    have h4 := (h2.congr' ((z.C_power v).mono fun i hi => hi.symm)).add z.small_zero
    rw [add_zero] at h4
    exact h4.congr fun i => by ring
  rcases hv with h | h
  · have h2 := (z.wide_Ps hz (v := v) (by rw [h]; constructor <;> norm_num)).2
    refine ⟨?_, h2⟩
    have h3 := h2.sub h1
    rw [sub_zero] at h3
    exact h3.congr fun i => by ring
  · have h2 := (z.wide_P hz (v := v) (by rw [h]; constructor <;> linarith)).2
    refine ⟨h2, ?_⟩
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun i => by ring

omit hz in
/-- The result for all scales -/
theorem zoom_zero {v : ℂ} (hv : v.im = 0 ∨ v.im = Real.pi) :
    Tendsto (fun i => z.P i v) z.t.l (𝓝 0) ∧
      Tendsto (fun i => z.P i (v - fullTurn)) z.t.l (𝓝 0) := by
  by_cases h : ∃ m : ℝ, ∀ᶠ i in z.g.filt, z.g.size i ≤ m
  · obtain ⟨m, hm⟩ := h
    exact ⟨z.layer_zero hm v, z.layer_zero hm _⟩
  · push_neg at h
    refine z.wide_zero (tendsto_atTop.mpr fun m => ?_) hv
    exact (Ultrafilter.eventually_not.mpr (h m)).mono fun i hi => (not_le.mp hi).le

end Zoom
end
end IntuitiveBaseE
