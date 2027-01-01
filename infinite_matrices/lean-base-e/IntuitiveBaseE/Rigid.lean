/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Basic

/-!
# The limit is unique

Let `q` be holomorphic on the core, real on the real axis, `q 0 = 0`, `q (exp z) = q z + c`, with
the weight `|(w-u)(w-ū)|^(1/4)`. Then `q = c (kneser + 1)` near `0`.

Proof. Let `f` be the limit of the Julia systems, `f (exp z) = exp z * f z`. Then `h = f q'` is
invariant under `exp`, so `f (1 + h - h 0)` is a solution of the Julia equation, too. It has the
weight that is needed for Unal's uniqueness theorem (`WeldSystem.core_unique`): `f` has a zero
at the fixed point and `q'` is estimated by Cauchy's formula. Hence `h` is constant and
`q' = const / f = const * kneser'`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

/-- A solution of Abel's equation on the core -/
structure CoreAbel (s : WeldSystem) (c : ℝ) (q : ℂ → ℂ) : Prop where
  hol : AnalyticOnNhd ℂ q (core s)
  zero : q 0 = 0
  step : ∀ w : ℂ, ‖w‖ < 1 → q (exp (s.X w)) = q (s.X w) + c
  real : ∀ x : ℝ, (x : ℂ) ∈ core s → (q x).im = 0
  weight : ∃ B : ℝ, ∀ w : ℂ, ‖w‖ < 1 → ‖wt s w‖ * ‖q (s.X w)‖ ^ 4 ≤ B

variable {s : WeldSystem} {c : ℝ} {q f : ℂ → ℂ}

/-- The limit of the Julia systems -/
theorem exists_coreJulia (s : WeldSystem) : ∃ f, CoreJulia s.δ s.X f := by
  obtain ⟨B, hB, hb⟩ := s.charts.uniform_edge_bound s.strip
  obtain ⟨f, h1, h2, h3, h4, h5, -⟩ := core_ultrafilter_limit (s.charts.regular s.strip)
    s.charts.inside s.charts.zero (l := hyperfilter ℕ) (n := id)
    (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite) hB hb
  exact ⟨f, h1, h2, h3, h4, h5⟩

theorem im_pos_of_interior {w : ℂ} (hi : 0 < w.im) (hw : ‖w‖ < 1) :
    0 < (weldingMobius s.δ w).im := by
  have hδ := s.charts.lift.pos
  have hδ' := s.charts.lift.lt
  rw [weldingMobius_im]
  have h1 : w - conj (weldingUnit s.δ) ≠ 0 := by
    intro h
    have h2 := congrArg im (sub_eq_zero.mp h)
    rw [conj_im] at h2
    linarith [s.height]
  have h3 : 0 < normSq (w - conj (weldingUnit s.δ)) := normSq_pos.mpr h1
  have h4 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h5 := Real.sin_pos_of_pos_of_lt_pi hδ hδ'
  positivity

/-- The logarithmic coordinate in the interior -/
theorem X_eq_lift {w : ℂ} (hi : 0 < w.im) (hw : ‖w‖ < 1) :
    log (weldingMobius s.δ w) ∈ openUpperBand ∧
      s.X w = stripLift upperFixedPoint s.F (log (weldingMobius s.δ w)) ∧
      weldingMobius s.δ w ≠ 0 := by
  have hδ := s.charts.lift.pos
  have hδ' := s.charts.lift.lt
  have h1 := im_pos_of_interior (s := s) hi hw
  have h0 : weldingMobius s.δ w ≠ 0 := fun h => by rw [h] at h1; simp at h1
  have h2 : log (weldingMobius s.δ w) ∈ openUpperBand := by
    refine ⟨?_, ?_, ?_⟩
    · rw [log_re]
      exact Real.log_neg (norm_pos_iff.mpr h0) (weldingMobius_norm_lt_one hδ hδ' hi)
    · rw [log_im]
      exact (arg_nonneg_iff.mpr h1.le).lt_of_ne' fun h => h1.ne' (arg_eq_zero_iff.mp h).2
    · rw [log_im]
      exact (arg_le_pi _).lt_of_ne fun h => h1.ne' (arg_eq_pi_iff.mp h).2
  obtain ⟨v, h3, h4, h5, h6⟩ := s.charts.lift.upper_preimage h2
  rw [exp_log h0] at h5
  have hinv {x : ℂ} (hx : 0 < x.im) : weldingMobius s.δ (weldingMobius s.δ x) = x := by
    refine weldingMobius_invol (fun h => ?_) (weldingMobius_ne_conj hδ hδ' hx.le)
    rw [h, conj_im] at hx
    linarith [s.height]
  have h7 : v = w := by rw [← hinv h3, h5, hinv hi]
  rw [h7] at h6
  exact ⟨h2, (s.charts.xu w hi.le hw.le).trans h6, h0⟩

/-- The point of the disk with a given logarithmic coordinate -/
theorem exists_of_band (s : WeldSystem) {v : ℂ} (hv : v ∈ openUpperBand) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ 0 < w.im ∧ weldingMobius s.δ (exp v) = w ∧
      s.X w = stripLift upperFixedPoint s.F v := by
  obtain ⟨w, h1, h2, h3, h4⟩ := s.charts.lift.upper_preimage hv
  refine ⟨w, h2, h1, ?_, (s.charts.xu w h1.le h2.le).trans h4⟩
  rw [← h3]
  refine weldingMobius_invol (fun h => ?_)
    (weldingMobius_ne_conj s.charts.lift.pos s.charts.lift.lt h1.le)
  rw [h, conj_im] at h1
  linarith [s.height]

/-- `f q'` -/
def prodD (f q : ℂ → ℂ) (z : ℂ) : ℂ := f z * deriv q z

namespace CoreAbel
variable (hq : CoreAbel s c q) (hf : CoreJulia s.δ s.X f)
include hq

theorem raw_bound (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ a C : ℝ, 0 ≤ C ∧ ∀ v ∈ openUpperBand, v.re < a →
      d.raw v ∈ s.X '' ball (0 : ℂ) 1 ∧ ‖q (d.raw v)‖ ≤ C * Real.exp (-v.re / 4) := by
  have hδ := s.charts.lift.pos
  have hδ' := s.charts.lift.lt
  obtain ⟨B, hB⟩ := hq.weight
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans (hB 0 (by simp))
  obtain ⟨a, ha⟩ := exp_left_eventually (tipWindow_nhds hδ hδ')
  have hS : 0 < tipSep s.δ ^ 2 := pow_pos (tipSep_pos hδ hδ') 2
  refine ⟨min a d.A, 1 + B / tipSep s.δ ^ 2, by positivity, fun v hv hva => ?_⟩
  obtain ⟨w, h1, h2, h3, h4⟩ := exists_of_band s hv
  have hr : stripLift upperFixedPoint s.F v = d.raw v := d.chart v
    ⟨hv.1.le, by linarith [hv.2.1, Real.pi_pos], hv.2.2.le⟩ (hva.trans_le (min_le_right _ _))
  rw [hr] at h4
  refine ⟨⟨w, mem_ball_zero_iff.mpr h1, h4⟩, ?_⟩
  have h5 := (ha v (hva.trans_le (min_le_left _ _))).sep_weight
  rw [h3, norm_exp] at h5
  have h6 := hB w h1
  rw [h4] at h6
  have h7 : ‖q (d.raw v)‖ ^ 4 ≤ B / tipSep s.δ ^ 2 * Real.exp (-v.re / 4) ^ 4 := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (-v.re / 4) = -v.re by push_cast; ring,
      Real.exp_neg, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    calc _ = (Real.exp v.re * tipSep s.δ ^ 2) * ‖q (d.raw v)‖ ^ 4 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h5 (by positivity)).trans h6
  have h8 : 0 ≤ B / tipSep s.δ ^ 2 := by positivity
  have h9 : 1 + B / tipSep s.δ ^ 2 ≤ (1 + B / tipSep s.δ ^ 2) ^ 4 :=
    le_self_pow₀ (by linarith) (by norm_num)
  refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow]
  exact h7.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem flat_bound (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ a C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, v.im ∈ Icc (1 / 4) 2.9 → v.re < a →
      d.flat v ∈ s.X '' ball (0 : ℂ) 1 ∧ ‖q (d.flat v)‖ ≤ C * Real.exp (-v.re / 4) ∧
      ∃ v' ∈ openUpperBand, v'.re < v.re + 1 / 8 ∧ d.flat v = d.raw v' := by
  obtain ⟨a, C, hC, h⟩ := hq.raw_bound d
  have hb : ∀ᶠ s in 𝓝 (0 : ℂ), ‖d.back s‖ < 1 / 8 := by
    have h1 := d.back_hol.continuousAt.norm
    rw [ContinuousAt, d.back_zero, norm_zero] at h1
    exact h1.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a', ha'⟩ := exp_left_eventually (hb.and d.flat_raw)
  have hπ := Real.pi_gt_d4
  refine ⟨min (min a a' - 1 / 8) (-1), C * Real.exp (1 / 32), by positivity, fun v hv hva => ?_⟩
  have e1 : v.re < min a a' - 1 / 8 := hva.trans_le (min_le_left _ _)
  have e2 : v.re < -1 := hva.trans_le (min_le_right _ _)
  have e3 := min_le_left a a'
  have e4 := min_le_right a a'
  obtain ⟨h1, h2⟩ := ha' v (by linarith)
  have h3 := (abs_re_le_norm (d.back (exp v))).trans_lt h1
  have h4 := (abs_im_le_norm (d.back (exp v))).trans_lt h1
  rw [abs_lt] at h3 h4
  have h5 : v + d.back (exp v) ∈ openUpperBand := by
    refine ⟨?_, ?_, ?_⟩
    · rw [add_re]; linarith
    · rw [add_im]; linarith [hv.1]
    · rw [add_im]; linarith [hv.2]
  obtain ⟨h6, h7⟩ := h _ h5 (by rw [add_re]; linarith)
  rw [h2 v rfl]
  refine ⟨h6, h7.trans ?_, _, h5, by rw [add_re]; linarith, rfl⟩
  rw [mul_assoc, ← Real.exp_add, add_re]
  gcongr
  linarith

/-- `f q'` grows at most like `|w - u| ^ (-1/4)` on the middle part of the strip. -/
theorem prodD_flat (hf : CoreJulia s.δ s.X f) (d : TipForm (stripLift upperFixedPoint s.F)) :
    ∃ a C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, v.im ∈ Icc (1 / 2) 2.64 → v.re < a →
      d.flat v ∈ s.X '' ball (0 : ℂ) 1 ∧ ‖prodD f q (d.flat v)‖ ≤ C * Real.exp (-v.re / 4) := by
  obtain ⟨a, C, hC, h⟩ := hq.flat_bound d
  obtain ⟨Bf, hBf⟩ := hf.weight
  obtain ⟨a₁, C₁, hC₁, h₁⟩ := d.core_tip_bounded s.charts hf.hol hf.step hBf
  -- the derivative of ψ at small arguments
  have hψ : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ d.ψ t ∧
      ‖d.ψ t - upperFixedPoint‖ ≤ 4 * (‖deriv d.ψ t‖ * ‖t‖) := by
    have h0 : 0 < ‖deriv d.ψ 0‖ := norm_pos_iff.mpr d.reg
    have h1 := (analyticAt_dslope d.hol 0).continuousAt.norm
    rw [ContinuousAt, dslope_same] at h1
    filter_upwards [d.hol.eventually_analyticAt, h1.eventually (gt_mem_nhds
      (by linarith : ‖deriv d.ψ 0‖ < 2 * ‖deriv d.ψ 0‖)),
      d.hol.deriv.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self h0))] with t h2 h3 h4
    refine ⟨h2, ?_⟩
    have h5 := sub_smul_dslope d.ψ 0 t
    rw [sub_zero, smul_eq_mul, d.base] at h5
    rw [← h5, norm_mul]
    nlinarith [norm_nonneg t]
  obtain ⟨a₂, h₂⟩ := exp_mul_left_eventually (κ := tipLambda) (by linarith [tipLambda_re.1])
    (H := 4) (P := fun t => AnalyticAt ℂ d.ψ (t * d.g 0) ∧
      ‖d.ψ (t * d.g 0) - upperFixedPoint‖ ≤ 4 * (‖deriv d.ψ (t * d.g 0)‖ * ‖t * d.g 0‖)) (by
      have h1 : Tendsto (fun t : ℂ => t * d.g 0) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun t : ℂ => t * d.g 0 := by fun_prop
        exact h.tendsto' _ _ (by simp)
      exact h1.eventually hψ)
  have hl : 0 < ‖tipLambda‖ := norm_pos_iff.mpr tipLambda_ne
  refine ⟨min (min a a₁) a₂ - 1 / 4, C₁ * (4 / ‖tipLambda‖) * (C * Real.exp (1 / 16) / (1 / 4)),
    by positivity, fun v hv hva => ?_⟩
  have e1 := min_le_left (min a a₁) a₂
  have e2 := min_le_right (min a a₁) a₂
  have e3 := min_le_left a a₁
  have e4 := min_le_right a a₁
  have hv' : v.im ∈ Icc (1 / 4) 2.9 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨h3, -, v', h4, h5, h6⟩ := h v hv' (by linarith)
  refine ⟨h3, ?_⟩
  obtain ⟨h7, h8⟩ := h₂ v (by linarith) (by rw [abs_le]; constructor <;> linarith [hv.1, hv.2])
  have hfb : ‖f (d.flat v)‖ ≤ C₁ * ‖d.flat v - upperFixedPoint‖ := by
    rw [h6]; exact h₁ v' h4 (by linarith)
  -- the derivative of the coordinate
  have hflat : HasDerivAt d.flat (deriv d.ψ (exp (tipLambda * v) * d.g 0) *
      (exp (tipLambda * v) * d.g 0 * tipLambda)) v := by
    have h9 : HasDerivAt (fun v => exp (tipLambda * v) * d.g 0)
        (exp (tipLambda * v) * d.g 0 * tipLambda) v := by
      have h := ((hasDerivAt_id v).const_mul tipLambda).cexp.mul_const (d.g 0)
      convert h using 1
      simp; ring
    exact h7.differentiableAt.hasDerivAt.comp v h9
  have hcore : d.flat v ∈ core s := Or.inl h3
  have hcomp := (hq.hol _ hcore).differentiableAt.hasDerivAt.comp v hflat
  -- Cauchy's estimate
  have hdiff {x : ℂ} (hx : x ∈ closedBall v (1 / 4)) :
      DifferentiableAt ℂ (q ∘ d.flat) x ∧ ‖(q ∘ d.flat) x‖ ≤
        C * Real.exp (1 / 16) * Real.exp (-v.re / 4) := by
    rw [mem_closedBall, dist_eq] at hx
    have h9 := (abs_re_le_norm (x - v)).trans hx
    have h10 := (abs_im_le_norm (x - v)).trans hx
    rw [sub_re, abs_le] at h9
    rw [sub_im, abs_le] at h10
    have hxi : x.im ∈ Icc (1 / 4) 2.9 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨h11, h12, -⟩ := h x hxi (by linarith)
    obtain ⟨h13, -⟩ := h₂ x (by linarith) (by rw [abs_le]; constructor <;> linarith [hxi.1, hxi.2])
    have h14 : DifferentiableAt ℂ (fun v => exp (tipLambda * v) * d.g 0) x := by fun_prop
    refine ⟨(hq.hol _ (Or.inl h11)).differentiableAt.comp x (h13.differentiableAt.comp x h14), ?_⟩
    refine h12.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  have hcauchy := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (f := q ∘ d.flat) (c := v) (DifferentiableOn.diffContOnCl fun x hx => by
      rw [closure_ball _ (by norm_num)] at hx
      exact (hdiff hx).1.differentiableWithinAt)
    fun x hx => (hdiff (sphere_subset_closedBall hx)).2
  rw [hcomp.deriv, norm_mul] at hcauchy
  have h15 : ‖d.flat v - upperFixedPoint‖ ≤ 4 / ‖tipLambda‖ *
      ‖deriv d.ψ (exp (tipLambda * v) * d.g 0) * (exp (tipLambda * v) * d.g 0 * tipLambda)‖ := by
    refine h8.trans (le_of_eq ?_)
    simp only [norm_mul]
    field_simp
  rw [prodD, norm_mul]
  calc _ ≤ C₁ * (4 / ‖tipLambda‖ * ‖deriv d.ψ (exp (tipLambda * v) * d.g 0) *
        (exp (tipLambda * v) * d.g 0 * tipLambda)‖) * ‖deriv q (d.flat v)‖ := by
        gcongr; exact hfb.trans (by gcongr)
    _ = C₁ * (4 / ‖tipLambda‖) * (‖deriv q (d.flat v)‖ * ‖deriv d.ψ (exp (tipLambda * v) * d.g 0) *
        (exp (tipLambda * v) * d.g 0 * tipLambda)‖) := by ring
    _ ≤ C₁ * (4 / ‖tipLambda‖) * (C * Real.exp (1 / 16) * Real.exp (-v.re / 4) / (1 / 4)) := by
        gcongr
    _ = _ := by ring

/-- The derivative satisfies the differentiated equation. -/
theorem deriv_step {w : ℂ} (hw : ‖w‖ < 1) :
    deriv q (exp (s.X w)) * exp (s.X w) = deriv q (s.X w) := by
  have h1 := (hq.hol _ (exp_mem_core hw)).differentiableAt.hasDerivAt.comp (s.X w)
    (hasDerivAt_exp (s.X w))
  have h2 := (hq.hol _ (mem_core hw)).differentiableAt.hasDerivAt.add_const (c : ℂ)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_image (X_at hw) (eventually_ball hw)]
  rintro _ ⟨v, hv, rfl⟩
  exact hq.step v hv

include hf

theorem prodD_step {w : ℂ} (hw : ‖w‖ < 1) :
    prodD f q (exp (s.X w)) = prodD f q (s.X w) := by
  rw [prodD, prodD, hf.step _ (mem_img hw), ← hq.deriv_step hw]
  ring

/-- The bound of `f q'` near `u` -/
theorem prodD_tip : ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧ ∀ᶠ w in 𝓝[weldInterior] s.u,
    ‖prodD f q (s.X w)‖ ≤ C * Real.exp (-(log (weldingMobius s.δ w)).re / 4) ∧
      ‖f (s.X w)‖ ≤ C₁ * ‖s.X w - upperFixedPoint‖ := by
  let d := (s.strip.tipForm).some
  obtain ⟨a, C, hC, h⟩ := hq.prodD_flat hf d
  obtain ⟨a₁, h₁⟩ := d.flat_step
  obtain ⟨Bf, hBf⟩ := hf.weight
  obtain ⟨a₃, C₁, hC₁, h₃⟩ := d.core_tip_bounded s.charts hf.hol hf.step hBf
  have hcorr : ∀ᶠ s in 𝓝 (0 : ℂ), ‖d.corr s‖ < 1 / 10 ∧ d.g s ≠ 0 := by
    have h1 := d.corr_hol.continuousAt.norm
    rw [ContinuousAt, d.corr_zero, norm_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by norm_num))).and
      (d.unitHol.continuousAt.eventually_ne d.unit)
  obtain ⟨a₂, h₂⟩ := exp_left_eventually hcorr
  obtain ⟨⟨hd1, hd2⟩, hd3, hd4⟩ := tipDifferencePeriod_bounds
  have hπ := Real.pi_lt_d4
  refine ⟨C * Real.exp (1 / 4), C₁, by positivity, hC₁.le, ?_⟩
  have hlim : Tendsto (fun w => (log (weldingMobius s.δ w)).re) (𝓝[weldInterior] s.u) atBot := by
    have h3 : Tendsto (fun w => ‖weldingMobius s.δ w‖) (𝓝[weldInterior] s.u) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h4 := (weldingMobius_analyticAt s.charts.lift.pos s.charts.lift.lt
          s.height.le).continuousAt.norm.tendsto
        rw [weldingMobius_at_unit, norm_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact norm_pos_iff.mpr (X_eq_lift hw.1 hw.2).2.2
    simp_rw [log_re]
    exact Real.tendsto_log_nhdsGT_zero.comp h3
  filter_upwards [hlim.eventually (eventually_lt_atBot (min (min a a₁ - 1) (min a₂ d.A))),
    hlim.eventually (eventually_lt_atBot a₃),
    self_mem_nhdsWithin] with w hw hw3 hwi
  obtain ⟨hb, hX, -⟩ := X_eq_lift hwi.1 hwi.2
  have hX0 := hX
  set v := log (weldingMobius s.δ w)
  have e1 := min_le_left (min a a₁ - 1) (min a₂ d.A)
  have e2 := min_le_right (min a a₁ - 1) (min a₂ d.A)
  have e3 := min_le_left a a₁
  have e4 := min_le_right a a₁
  have e5 := min_le_left a₂ d.A
  have e6 := min_le_right a₂ d.A
  obtain ⟨h3, h4⟩ := h₂ v (by linarith)
  rw [d.chart v ⟨hb.1.le, by linarith [hb.2.1, Real.pi_pos], hb.2.2.le⟩ (by linarith)] at hX
  refine ⟨?_, by rw [hX]; exact h₃ v hb hw3⟩
  have hX' : s.X w = d.flat (v + d.corr (exp v)) := hX.trans (d.raw_flat h4)
  set v₁ := v + d.corr (exp v)
  have h5 := (abs_re_le_norm (d.corr (exp v))).trans_lt h3
  have h6 := (abs_im_le_norm (d.corr (exp v))).trans_lt h3
  rw [abs_lt] at h5 h6
  have h7 : v₁.re = v.re + (d.corr (exp v)).re := add_re _ _
  have h8 : v₁.im = v.im + (d.corr (exp v)).im := add_im _ _
  have h9 := hb.2.1
  have h10 := hb.2.2
  have fin {x : ℝ} (hx : v.re - 1 ≤ x) :
      C * Real.exp (-x / 4) ≤ C * Real.exp (1 / 4) * Real.exp (-v.re / 4) := by
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  rcases lt_or_ge v₁.im (1 / 2) with h11 | h11
  · obtain ⟨h12, h13⟩ := h (v₁ + tipDifferencePeriod)
      (by rw [add_im]; constructor <;> linarith) (by rw [add_re]; linarith)
    rw [(h₁ v₁ (by linarith) (by rw [abs_le]; constructor <;> linarith)).1, ← hX',
      hq.prodD_step hf hwi.2] at h13
    exact h13.trans (fin (by rw [add_re]; linarith))
  rcases le_or_gt v₁.im 2.64 with h12 | h12
  · obtain ⟨-, h13⟩ := h v₁ ⟨h11, h12⟩ (by linarith)
    rw [← hX'] at h13
    exact h13.trans (fin (by linarith))
  · obtain ⟨⟨w', h13, h14⟩, h15⟩ := h (v₁ - tipDifferencePeriod)
      (by rw [sub_im]; constructor <;> linarith) (by rw [sub_re]; linarith)
    have h16 := (h₁ (v₁ - tipDifferencePeriod) (by rw [sub_re]; linarith)
      (by rw [sub_im, abs_le]; constructor <;> linarith)).1
    rw [sub_add_cancel, ← hX'] at h16
    have h17 := hq.prodD_step hf (mem_ball_zero_iff.mp h13)
    rw [h14, ← h16] at h17
    rw [h17]
    exact h15.trans (fin (by rw [sub_re]; linarith))

/-- The second solution of the Julia equation -/
theorem second_solution :
    CoreJulia s.δ s.X (fun z => f z * (1 + prodD f q z - prodD f q 0)) := by
  have hhol : AnalyticOnNhd ℂ (fun z => f z * (1 + prodD f q z - prodD f q 0)) (core s) :=
    fun z hz => (hf.hol z hz).mul ((analyticAt_const.add
      ((hf.hol z hz).mul (hq.hol.deriv z hz))).sub analyticAt_const)
  have hstep {w : ℂ} (hw : ‖w‖ < 1) :
      f (exp (s.X w)) * (1 + prodD f q (exp (s.X w)) - prodD f q 0) =
        exp (s.X w) * (f (s.X w) * (1 + prodD f q (s.X w) - prodD f q 0)) := by
    rw [hq.prodD_step hf hw, hf.step _ (mem_img hw), mul_assoc]
  have hdr (x : ℝ) (hx : (x : ℂ) ∈ core s) : (deriv q x).im = 0 := by
    have h1 := (hq.hol _ hx).differentiableAt.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (q t).im) (deriv q x).im x :=
      imCLM.hasFDerivAt.comp_hasDerivAt x h1
    refine h2.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [continuous_ofReal.continuousAt.eventually (core_open.mem_nhds hx)] with t ht
    exact hq.real t ht
  have hreal (x : ℝ) (hx : (x : ℂ) ∈ core s) :
      (f x * (1 + prodD f q x - prodD f q 0)).im = 0 := by
    have h0 := hf.real 0 (by rw [ofReal_zero]; exact zero_mem)
    have h1 := hdr 0 (by rw [ofReal_zero]; exact zero_mem)
    rw [ofReal_zero] at h0 h1
    simp only [prodD, mul_im, add_im, sub_im, one_im, hf.real x hx, hdr x hx, h0, h1]
    ring
  refine ⟨hhol, by simp [hf.zero], ?_, hreal, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    exact hstep (mem_ball_zero_iff.mp hw)
  -- the weight
  set ft : ℂ → ℂ := fun z => f z * (1 + prodD f q z - prodD f q 0) with hft
  obtain ⟨B, hB⟩ := bounded_of_tip (s := s) (f := fun w => wt s w * ft (s.X w) ^ 2)
    (fun w hw => by
      rw [norm_mul, norm_mul, wt_conj, X_conj hw.le, symm_of_real hhol hreal (mem_core hw),
        ← map_pow, norm_conj])
    (by
      obtain ⟨C, C₁, hC, hC₁, h⟩ := hq.prodD_tip hf
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        s.charts.inside.continuousOn_ball
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
      refine ⟨4 * (C₁ * (M + ‖upperFixedPoint‖)) ^ 2 * (1 + ‖prodD f q 0‖ + C) ^ 2, ?_⟩
      filter_upwards [h, self_mem_nhdsWithin] with w ⟨h1, h2⟩ hw
      obtain ⟨hb, -, h0⟩ := X_eq_lift (s := s) hw.1 hw.2
      have h3 : ‖wt s w‖ ≤ 4 * Real.exp (log (weldingMobius s.δ w)).re := by
        rw [log_re, Real.exp_log (norm_pos_iff.mpr h0), weldingMobius_norm, wt, edgePoly, norm_mul]
        have h4 : 0 < ‖w - conj s.u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_tip hw.2.ne).2)
        have h5 : ‖w - conj s.u‖ ≤ 2 := (norm_sub_le _ _).trans (by
          rw [norm_conj, s.unit]; linarith [hw.2])
        rw [← mul_div_assoc, le_div_iff₀ h4]
        nlinarith [norm_nonneg (w - s.u), mul_nonneg (norm_nonneg (w - s.u))
          (sub_nonneg.mpr h5), mul_nonneg (mul_nonneg (norm_nonneg (w - s.u)) h4.le)
          (sub_nonneg.mpr h5)]
      set x := (log (weldingMobius s.δ w)).re
      have hx : x < 0 := hb.1
      have h6 : ‖f (s.X w)‖ ≤ C₁ * (M + ‖upperFixedPoint‖) := by
        refine h2.trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_right
          (hM w (mem_closedBall_zero_iff.mpr hw.2.le)) _)
      have h7 : 1 ≤ Real.exp (-x / 4) := Real.one_le_exp (by linarith)
      have h8 : ‖1 + prodD f q (s.X w) - prodD f q 0‖ ≤
          (1 + ‖prodD f q 0‖ + C) * Real.exp (-x / 4) := by
        have h9 : ‖1 + prodD f q (s.X w) - prodD f q 0‖ ≤ 1 + ‖prodD f q (s.X w)‖ + ‖prodD f q 0‖ :=
          (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (by simp)) _)
        have h10 := mul_le_mul_of_nonneg_left h7 (norm_nonneg (prodD f q 0))
        nlinarith
      have h11 : Real.exp x * Real.exp (-x / 4) ^ 2 ≤ 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_one_iff.mpr ?_
        push_cast; linarith
      rw [norm_mul, norm_pow, hft]
      simp only [norm_mul]
      calc _ ≤ (4 * Real.exp x) * ((C₁ * (M + ‖upperFixedPoint‖)) *
            ((1 + ‖prodD f q 0‖ + C) * Real.exp (-x / 4))) ^ 2 := by gcongr
        _ = 4 * (C₁ * (M + ‖upperFixedPoint‖)) ^ 2 * (1 + ‖prodD f q 0‖ + C) ^ 2 *
            (Real.exp x * Real.exp (-x / 4) ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h11)
    (fun b hb h1 h2 => by
      have hwc : ContinuousAt (wt s) b := (analyticAt_edgePoly s.δ b).continuousAt
      have hX : ContinuousAt s.X b :=
        ((s.charts.regular s.strip).xin b hb h1 h2).1.continuousAt
      have halt : s.X b ∈ core s ∨ exp (s.X b) ∈ core s := by
        rcases hb.lt_or_eq with h | h
        · exact Or.inl (mem_core h)
        · rcases (s.charts.strict_match_circle s.strip b h h1 h2).2 with h | h
          · exact Or.inr h.2
          · exact Or.inl h.2
      have bd {G : ℂ → ℂ} (hG : ContinuousAt G b)
          (he : ∀ w : ℂ, ‖w‖ < 1 → wt s w * ft (s.X w) ^ 2 = G w) :
          ∃ C, ∀ᶠ w in 𝓝 b, ‖w‖ < 1 → ‖wt s w * ft (s.X w) ^ 2‖ ≤ C := by
        refine ⟨‖G b‖ + 1, ?_⟩
        filter_upwards [hG.norm.eventually (ge_mem_nhds (lt_add_one _))] with w hw hw1
        rwa [he w hw1]
      rcases halt with h | h
      · exact bd (hwc.mul (((hhol _ h).continuousAt.comp hX).pow 2)) fun w _ => rfl
      · have h3 : ContinuousAt (fun w => exp (s.X w)) b := hX.cexp
        refine bd (G := fun w => wt s w * (ft (exp (s.X w)) / exp (s.X w)) ^ 2)
          (hwc.mul (((ContinuousAt.comp (f := fun w => exp (s.X w)) (hhol _ h).continuousAt
            h3).div h3 (exp_ne_zero _)).pow 2)) fun w hw => ?_
        have h4 : ft (exp (s.X w)) = exp (s.X w) * ft (s.X w) := hstep hw
        simp only [h4, mul_div_cancel_left₀ _ (exp_ne_zero _)])
  exact ⟨B, fun w hw => by
    have h := hB w hw
    rwa [norm_mul, norm_pow] at h⟩

omit hf in
/-- The solution is Kneser's. -/
theorem deriv_eq : ∃ k : ℂ, deriv q =ᶠ[𝓝 0] fun z => k * deriv kneser z := by
  obtain ⟨f, hf⟩ := exists_coreJulia s
  have h1 := s.core_unique hf
  have h2 := s.core_unique (hq.second_solution hf)
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < ‖upperFixedPoint‖ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by
      simp only [norm_zero]; linarith [upperFixedPoint_spec.one_lt]))
  have hne {z : ℂ} (hz : ‖z‖ < ‖upperFixedPoint‖) := kneser_chart.conformal z hz
  have h4 := hne (z := 1) (by rw [norm_one]; exact upperFixedPoint_spec.one_lt)
  refine ⟨prodD f q 0 / deriv kneser 1, ?_⟩
  filter_upwards [h1, h2, h3] with z h5 h6 h7
  have h8 := hne h7
  have h9 : f z = deriv kneser 1 / deriv kneser z := h5
  have h10 : f z ≠ 0 := by rw [h9]; exact div_ne_zero h4 h8
  have h11 : f z * (prodD f q z - prodD f q 0) = 0 := by linear_combination h6 - h5
  have h12 := sub_eq_zero.mp ((mul_eq_zero.mp h11).resolve_left h10)
  rw [← h12, prodD, h9]
  field_simp

end CoreAbel

/-- The domain of the convergence: the component of `0` of the core in the disk -/
def dom (s : WeldSystem) : Set ℂ := connectedComponentIn (core s ∩ ball 0 ‖upperFixedPoint‖) 0

theorem dom_open : IsOpen (dom s) := (core_open.inter isOpen_ball).connectedComponentIn

theorem dom_conn : IsPreconnected (dom s) := isPreconnected_connectedComponentIn

theorem dom_core : dom s ⊆ core s := fun _ h => (connectedComponentIn_subset _ _ h).1

theorem dom_disk : dom s ⊆ ball 0 ‖upperFixedPoint‖ :=
  fun _ h => (connectedComponentIn_subset _ _ h).2

theorem Icc_dom {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (x : ℂ) ∈ dom s := by
  have h1 : IsPreconnected (ofReal '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have h2 : ofReal '' Icc (0 : ℝ) 1 ⊆ core s ∩ ball 0 ‖upperFixedPoint‖ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨Preprint.core_covers s y hy, ?_⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hy.1]
    exact hy.2.trans_lt upperFixedPoint_spec.one_lt
  exact h1.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ h2 ⟨x, hx, rfl⟩

/-- Solutions of Abel's equation on the core are multiples of Kneser's. -/
theorem CoreAbel.eq_kneser (hq : CoreAbel s c q) :
    EqOn q (fun z => c * (kneser z + 1)) (dom s) := by
  obtain ⟨k, hk⟩ := hq.deriv_eq
  have h0 : (0 : ℂ) ∈ dom s := by
    have h := Icc_dom (s := s) (x := 0) ⟨le_rfl, zero_le_one⟩
    rwa [ofReal_zero] at h
  have h1 : (1 : ℂ) ∈ dom s := by
    have h := Icc_dom (s := s) (x := 1) ⟨zero_le_one, le_rfl⟩
    rwa [ofReal_one] at h
  have hkn : AnalyticOnNhd ℂ kneser (dom s) := fun z hz =>
    kneser_chart.holo z (mem_ball_zero_iff.mp (dom_disk hz))
  have hqa : AnalyticOnNhd ℂ q (dom s) := hq.hol.mono dom_core
  have hq0 := hq.zero
  have key : EqOn q (fun z => k * (kneser z + 1)) (dom s) := by
    have hga : AnalyticOnNhd ℂ (fun z => k * (kneser z + 1)) (dom s) := fun z hz =>
      analyticAt_const.mul ((hkn z hz).add analyticAt_const)
    refine hqa.eqOn_of_preconnected_of_eventuallyEq hga dom_conn h0 ?_
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hk.and (dom_open.mem_nhds h0))
    filter_upwards [ball_mem_nhds 0 hr] with z hz
    have hd : ∀ x ∈ ball (0 : ℂ) r, HasDerivWithinAt (fun z => q z - k * (kneser z + 1)) 0
        (ball 0 r) x := fun x hx => by
      obtain ⟨h2, h3⟩ := hb x hx
      have h4 := (hqa x h3).differentiableAt.hasDerivAt.sub
        (((hkn x h3).differentiableAt.hasDerivAt.add_const (1 : ℂ)).const_mul k)
      rw [h2, sub_self] at h4
      exact h4.hasDerivWithinAt
    have h5 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (by simp) (mem_ball_self hr) hz
    rw [zero_mul, norm_le_zero_iff, hq0, kneser_zero] at h5
    linear_combination h5
  have h2 : q 1 = k * (kneser 1 + 1) := key h1
  have h3 := hq.step 0 (by simp)
  rw [s.charts.zero, exp_zero, hq0, h2, kneser_chart.normal] at h3
  have h4 : k = c := by linear_combination h3
  rwa [h4] at key

end
end IntuitiveBaseE
