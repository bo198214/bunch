import ShishikuraLean.Periodic

/-!
# The functions `∂̄φ` are dense in the weighted `L²` space

A function orthogonal to all `∂̄φ` gives an entire function with period `1` that is square integrable
against `1/ρ`. Its Fourier coefficients vanish.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff NNReal Real

namespace Shishikura

/-- A continuous function with period 1 whose nonzero Fourier coefficients vanish is constant. -/
lemma const_of_fourier {g : ℝ → ℂ} (hg : Continuous g) (hp : Function.Periodic g 1)
    (h : ∀ n : ℤ, n ≠ 0 → ∫ x in (0:ℝ)..1, cexp (-(2 * π * I * n * x)) * g x = 0) (x : ℝ) :
    g x = g 0 := by
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let f : C(AddCircle (1:ℝ), ℂ) := ⟨hp.lift, continuous_coinduced_dom.2 hg⟩
  have hf : ∀ x : ℝ, f x = g x := fun x => rfl
  have hc : ∀ n : ℤ, n ≠ 0 → AddCircle.fourierCoeff f n = 0 := by
    intro n hn
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, div_one, one_smul]
    rw [← h n hn]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hf, AddCircle.fourier_coe_apply, smul_eq_mul]
    congr 2; push_cast; ring
  have hs : Summable (AddCircle.fourierCoeff f) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => hc n (by simpa using hn)
  have h1 : ∀ x : ℝ, g x = AddCircle.fourierCoeff f 0 := by
    intro x
    have h2 := AddCircle.hasSum_fourier_series_apply_of_summable hs (x : AddCircle (1:ℝ))
    have h3 := hasSum_single (f := fun i => AddCircle.fourierCoeff f i • AddCircle.fourier i (x : AddCircle (1:ℝ))) 0
      fun n hn => by rw [hc n hn, zero_smul]
    have h4 := h2.unique h3
    rw [hf] at h4
    simpa using h4
  rw [h1 x, h1 0]

/-- The Fourier coefficients of a periodic entire function on different horizontal lines. -/
lemma fourier_line {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hp : ∀ w, G (w + 1) = G w) (n : ℤ)
    (y : ℝ) : ∫ x in (0:ℝ)..1, cexp (-(2 * π * I * n * (x + y * I))) * G (x + y * I) =
      ∫ x in (0:ℝ)..1, cexp (-(2 * π * I * n * x)) * G x := by
  set f : ℂ → ℂ := fun w => cexp (-(2 * π * I * n * w)) * G w with hf
  have hfd : Differentiable ℂ f := by fun_prop
  have hfp : ∀ w, f (w + 1) = f w := fun w => by
    simp only [hf, hp]
    rw [show -(2 * π * I * n * (w + 1)) = -(2 * π * I * n * w) + (-n : ℤ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f 0 (1 + y * I) hfd.differentiableOn
  simp only [zero_re, zero_im, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, one_im, mul_im, zero_add, ofReal_zero, zero_mul] at h
  have h1 : ∀ t : ℝ, f (((1 : ℝ) : ℂ) + t * I) = f (t * I) := fun t => by
    rw [ofReal_one, add_comm, hfp]
  simp only [h1] at h
  have h2 : (∫ x in (0:ℝ)..1, f x) - ∫ x in (0:ℝ)..1, f (x + y * I) = 0 := by
    simpa using h
  exact (sub_eq_zero.1 h2).symm

/-- A periodic entire function that is square integrable on the strip against a weight that decays
slowly is constant. -/
lemma entire_const {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hp : ∀ w, G (w + 1) = G w)
    {σ : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hσ : ∀ y, C * Real.exp (-|y|) ≤ σ y)
    (hi : IntegrableOn (fun w : ℂ => σ w.im * ‖G w‖ ^ 2) S) : ∃ c, ∀ w, G w = c := by
  have hGc := hG.continuous
  -- integrability of the integrals over horizontal lines
  have hL : Integrable fun y : ℝ => ∫ x in (0:ℝ)..1, σ y * ‖G (x + y * I)‖ ^ 2 := by
    have hs : S = Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ univ) := by
      ext w; simp [S, Complex.measurableEquivRealProd_apply]
    have h1 : IntegrableOn (fun p : ℝ × ℝ => σ p.2 * ‖G (p.1 + p.2 * I)‖ ^ 2)
        (Ico (0:ℝ) 1 ×ˢ (univ : Set ℝ)) := by
      rw [← Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
        Complex.measurableEquivRealProd.measurableEmbedding, ← hs]
      refine hi.congr_fun (fun w _ => ?_) measurableSet_S
      simp [Complex.measurableEquivRealProd_apply, re_add_im]
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    refine h1.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    simp only []
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]
  have hcoef : ∀ n : ℤ, n ≠ 0 → ∫ x in (0:ℝ)..1, cexp (-(2 * π * I * n * x)) * G x = 0 := by
    intro n hn
    set c := ∫ x in (0:ℝ)..1, cexp (-(2 * π * I * n * x)) * G x with hc
    by_contra hc0
    have hbd : ∀ y : ℝ, ‖c‖ ^ 2 * Real.exp (-(4 * π * n * y)) ≤
        ∫ x in (0:ℝ)..1, ‖G (x + y * I)‖ ^ 2 := by
      intro y
      have h1 : ‖c‖ ≤ Real.exp (2 * π * n * y) * ∫ x in (0:ℝ)..1, ‖G (x + y * I)‖ := by
        rw [hc, ← fourier_line hG hp n y, ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [norm_mul, Complex.norm_exp]
        congr 2
        simp
      set J := ∫ x in (0:ℝ)..1, ‖G (x + y * I)‖ with hJ
      have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun x _ => norm_nonneg _
      have h4 : J ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖G (x + y * I)‖ ^ 2 := by
        have : 0 ≤ ∫ x in (0:ℝ)..1, (‖G (x + y * I)‖ - J) ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
        have e : ∫ x in (0:ℝ)..1, (‖G (x + y * I)‖ - J) ^ 2 =
            (∫ x in (0:ℝ)..1, ‖G (x + y * I)‖ ^ 2) - J ^ 2 := by
          have : ∀ x : ℝ, (‖G (x + y * I)‖ - J) ^ 2 =
            ‖G (x + y * I)‖ ^ 2 - 2 * J * ‖G (x + y * I)‖ + J ^ 2 := fun x => by ring
          simp only [this]
          rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
            intervalIntegral.integral_const_mul]
          · simp [← hJ]; ring
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
        linarith
      refine le_trans ?_ h4
      have h5 : ‖c‖ ^ 2 ≤ Real.exp (2 * π * n * y) ^ 2 * J ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖c‖ ^ 2 * Real.exp (-(4 * π * n * y))
          ≤ (Real.exp (2 * π * n * y) ^ 2 * J ^ 2) * Real.exp (-(4 * π * n * y)) :=
            mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
        _ = J ^ 2 * (Real.exp (2 * π * n * y) ^ 2 * Real.exp (-(4 * π * n * y))) := by ring
        _ = J ^ 2 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          rw [show ((2 : ℕ) : ℝ) * (2 * π * n * y) + -(4 * π * n * y) = 0 by push_cast; ring,
            Real.exp_zero, mul_one]
    -- on a half line the integrand is bounded below
    have hlow : ∀ y : ℝ, n * y ≤ 0 → C * ‖c‖ ^ 2 ≤
        ∫ x in (0:ℝ)..1, σ y * ‖G (x + y * I)‖ ^ 2 := by
      intro y hy
      rw [intervalIntegral.integral_const_mul]
      have hσy := hσ y
      have h1 : 1 ≤ Real.exp (-|y|) * Real.exp (-(4 * π * n * y)) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have h2 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have h3 : -(n * y) = |(n:ℝ)| * |y| := by rw [← abs_mul, abs_of_nonpos hy]
        have h4 : |y| ≤ |(n:ℝ)| * |y| := le_mul_of_one_le_left (abs_nonneg _) h2
        have h5 := Real.pi_gt_three
        have h6 : 0 ≤ |(n:ℝ)| * |y| := by positivity
        nlinarith
      have h0 : 0 ≤ C * Real.exp (-|y|) := by positivity
      calc C * ‖c‖ ^ 2 ≤ C * ‖c‖ ^ 2 * (Real.exp (-|y|) * Real.exp (-(4 * π * n * y))) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = (C * Real.exp (-|y|)) * (‖c‖ ^ 2 * Real.exp (-(4 * π * n * y))) := by ring
        _ ≤ σ y * _ := mul_le_mul hσy (hbd y) (by positivity) (h0.trans hσy)
    have hpos : 0 < C * ‖c‖ ^ 2 := by
      have := norm_pos_iff.2 hc0; positivity
    have hfin : volume {y : ℝ | (n : ℝ) * y ≤ 0} < ⊤ := by
      refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (hL.measure_norm_ge_lt_top hpos)
      exact (hlow y hy).trans (le_abs_self _)
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : ((n:ℤ) : ℝ) < 0 := by exact_mod_cast h
      have : Ici (0:ℝ) ⊆ {y : ℝ | (n : ℝ) * y ≤ 0} := fun y hy =>
        mul_nonpos_of_nonpos_of_nonneg h'.le hy
      have := (measure_mono this).trans_lt hfin
      simp at this
    · have h' : 0 < ((n:ℤ) : ℝ) := by exact_mod_cast h
      have : Iic (0:ℝ) ⊆ {y : ℝ | (n : ℝ) * y ≤ 0} := fun y hy =>
        mul_nonpos_of_nonneg_of_nonpos h'.le hy
      have := (measure_mono this).trans_lt hfin
      simp at this
  -- constant on the real axis, hence constant
  have hreal : ∀ x : ℝ, G x = G 0 := by
    intro x
    have := const_of_fourier (g := fun x : ℝ => G x) (by fun_prop)
      (fun x => by simpa using hp x) hcoef x
    simpa using this
  refine ⟨G 0, fun w => ?_⟩
  have h1 : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ (fun _ : ℂ => G 0) univ := analyticOnNhd_const
  refine congrFun (h1.eq_of_frequently_eq (z₀ := 0) h2 ?_) w
  have ht : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · rw [← ofReal_zero]
      exact (continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]; positivity
  exact ht.frequently (Eventually.of_forall fun n => hreal _).frequently

/-- The step from one end of the cylinder to the other. -/
noncomputable def step (w : ℂ) : ℂ := (Real.smoothTransition w.im : ℂ)

lemma isTest_step : IsTest step := by
  refine ⟨ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp imCLM.contDiff),
    fun w => by simp [step], 1, fun w hw => ?_⟩
  rcases lt_abs.1 hw with h | h
  · have : step =ᶠ[𝓝 w] fun _ => 1 := by
      have h' : w ∈ {z : ℂ | 1 < z.im} := h
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h'] with z hz
      simp [step, Real.smoothTransition.one_of_one_le (le_of_lt hz)]
    rw [this.fderiv_eq]; simp
  · have : step =ᶠ[𝓝 w] fun _ => 0 := by
      have h' : w ∈ {z : ℂ | z.im < 0} := by change w.im < 0; linarith
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h'] with z hz
      simp [step, Real.smoothTransition.zero_of_nonpos (le_of_lt hz)]
    rw [this.fderiv_eq]; simp

lemma hasDerivAt_hor {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (t + y * I)) (fderiv ℝ φ (x + y * I) 1) x :=
  (hφ (x + y * I)).hasFDerivAt.comp_hasDerivAt x
    ((ofRealCLM.hasDerivAt (x := x)).add_const (y * I))

lemma hasDerivAt_ver {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x + t * I)) (fderiv ℝ φ (x + y * I) I) y := by
  have h : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
    simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact (hφ (x + y * I)).hasFDerivAt.comp_hasDerivAt y h

lemma step_line (x y : ℝ) : step (x + y * I) = step (y * I) := by simp [step]

lemma integral_Db_step : ∫ w in S, Db step w = I / 2 := by
  obtain ⟨N, hN⟩ := isTest_step.supp_D
  have hs := isTest_step.smooth
  have hd := hs.differentiable (by simp)
  set M := max N 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  rw [integral_S (N := M) (contDiff_Db hs).continuous (by linarith)
    fun w hw => (hN w ((le_max_left _ _).trans_lt hw)).2]
  have h1 : ∀ x y : ℝ, Db step (x + y * I) = I / 2 * deriv (fun t : ℝ => step (t * I)) y := by
    intro x y
    have h2 := hasDerivAt_hor hd x y
    have h3 := hasDerivAt_ver hd x y
    simp only [step_line] at h2 h3
    rw [Db, h2.unique (hasDerivAt_const _ _), h3.deriv]; ring
  simp only [h1, intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_const_mul]
  have hc : ContDiff ℝ ∞ fun t : ℝ => step (t * I) :=
    hs.comp (ofRealCLM.contDiff.mul contDiff_const)
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hc.differentiable (by simp) t)
    ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp [step, Real.smoothTransition.one_of_one_le hM1,
    Real.smoothTransition.zero_of_nonpos (show -M ≤ 0 by linarith)]

variable {ε : ℝ} {ρ : ℝ → ℝ}

/-- Upper bound for weights. -/
lemma Weight.le_exp (W : Weight ε ρ) (hε : ε ≤ 1) (y : ℝ) : ρ y ≤ ρ 0 * Real.exp |y| := by
  have hd := W.smooth.differentiable (by simp)
  have hm : ∀ y, HasDerivAt (fun t => ρ t * Real.exp (-t))
      (deriv ρ y * Real.exp (-y) + ρ y * (Real.exp (-y) * -1)) y := fun y =>
    (hd y).hasDerivAt.mul ((hasDerivAt_neg y).exp)
  have hm' : ∀ y, HasDerivAt (fun t => ρ t * Real.exp t)
      (deriv ρ y * Real.exp y + ρ y * Real.exp y) y := fun y =>
    (hd y).hasDerivAt.mul (Real.hasDerivAt_exp y)
  have hb : ∀ y, |deriv ρ y| ≤ ρ y := fun y =>
    (W.deriv_le y).trans (by nlinarith [W.pos y])
  rcases le_total 0 y with h | h
  · have : Antitone fun t => ρ t * Real.exp (-t) := by
      apply antitone_of_deriv_nonpos (fun y => (hm y).differentiableAt)
      intro y; rw [(hm y).deriv]
      have := (abs_le.1 (hb y)).2
      nlinarith [Real.exp_pos (-y)]
    have := this h
    simp only [neg_zero, Real.exp_zero, mul_one] at this
    rw [abs_of_nonneg h]
    have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos y).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  · have : Monotone fun t => ρ t * Real.exp t := by
      apply monotone_of_deriv_nonneg (fun y => (hm' y).differentiableAt)
      intro y; rw [(hm' y).deriv]
      have := (abs_le.1 (hb y)).1
      nlinarith [Real.exp_pos y]
    have := this h
    simp only [Real.exp_zero, mul_one] at this
    rw [abs_of_nonpos h]
    have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (-y)).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2

lemma ae_shift {p : ℂ → Prop} (h : ∀ᵐ w, p w) : ∀ᵐ w : ℂ, p (w + 1) :=
  (measurePreserving_add_right volume (1:ℂ)).quasiMeasurePreserving.ae h

/-- A weakly holomorphic function on the cylinder in the dual weighted space vanishes. -/
lemma dual_zero (W : Weight ε ρ) (hε : ε ≤ 1) {s : ℂ → ℂ}
    (hs : ∀ N : ℝ, IntegrableOn s (S ∩ {w | |w.im| ≤ N}))
    (hs2 : IntegrableOn (fun w : ℂ => (ρ w.im)⁻¹ * ‖s w‖ ^ 2) S)
    (h : ∀ φ, IsTest φ → ∫ w in S, s w * Db φ w = 0) : ∀ᵐ w ∂(volume.restrict S), s w = 0 := by
  have hloc := locallyIntegrable_fold hs
  have hw : ∀ U, WeakHol (fun w => s (fold w)) U := fun U χ hχ hc _ => by
    rw [integral_unfold hs hχ hc, h _ (isTest_periodize hχ hc)]
  obtain ⟨G, hG, hGl⟩ := patch (g := fun w => s (fold w)) fun z => by
    obtain ⟨H, hH, hHe⟩ := weyl hloc (z₀ := z) one_pos (hw _)
    exact ⟨ball z (1 / 4), isOpen_ball, mem_ball_self (by norm_num), H, hH.continuousOn, hHe⟩
  have hGd : Differentiable ℂ G := by
    intro z
    obtain ⟨H, hH, hHe⟩ := weyl hloc (z₀ := z) one_pos (hw _)
    have hz : ball z (1 / 4) ∈ 𝓝 z := ball_mem_nhds _ (by norm_num)
    exact (hH.differentiableAt hz).congr_of_eventuallyEq
      ((hGl _ H isOpen_ball hH.continuousOn hHe).eventuallyEq_of_mem hz)
  have hGp : ∀ w, G (w + 1) = G w := by
    have h1 : (fun w => G (w + 1)) =ᵐ[volume] G := by
      have h2 : ∀ᵐ w : ℂ, s (fold (w + 1)) = G (w + 1) :=
        ae_shift (p := fun w => s (fold w) = G w) hG
      filter_upwards [hG, h2] with w e1 e2
      rw [← e2, ← e1, fold_add_one]
    have h3 : Continuous fun w => G (w + 1) := hGd.continuous.comp (by fun_prop)
    exact congrFun (Measure.eq_of_ae_eq h1 h3 hGd.continuous)
  have hsG : ∀ᵐ w ∂(volume.restrict S), s w = G w := by
    rw [ae_restrict_iff' measurableSet_S]
    filter_upwards [hG] with w hw hS
    rw [← hw, fold_of_mem hS]
  obtain ⟨c, hcG⟩ := entire_const hGd hGp (σ := fun y => (ρ y)⁻¹) (C := (ρ 0)⁻¹)
    (inv_pos.2 (W.pos 0))
    (fun y => by
      rw [Real.exp_neg, ← mul_inv]
      exact inv_anti₀ (W.pos y) (W.le_exp hε y))
    (hs2.congr (hsG.mono fun w hw => by simp only [hw]))
  have h1 := h step isTest_step
  rw [integral_congr_ae (g := fun w => c * Db step w)
    (hsG.mono fun w hw => by simp only [hw, hcG]), integral_const_mul, integral_Db_step] at h1
  have hc0 : c = 0 := by simpa using h1
  filter_upwards [hsG] with w hw
  rw [hw, hcG, hc0]

lemma nu_strip_lt (W : Weight ε ρ) (N : ℝ) : nu ρ {w : ℂ | |w.im| ≤ N} < ⊤ := by
  have hm : MeasurableSet {w : ℂ | |w.im| ≤ N} :=
    measurableSet_le (measurable_im.abs) measurable_const
  have hc : IsCompact (uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N) := isCompact_uIcc.reProdIm isCompact_uIcc
  have h1 : IntegrableOn (fun w : ℂ => ρ w.im) (uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N) :=
    (W.smooth.continuous.comp continuous_im).continuousOn.integrableOn_compact hc
  rw [nu, withDensity_apply _ hm, Measure.restrict_restrict hm]
  have h2 : {w : ℂ | |w.im| ≤ N} ∩ S ⊆ uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N := by
    rintro w ⟨h, h'⟩
    have h : |w.im| ≤ N := h
    have hN := (abs_nonneg _).trans h
    rw [abs_le] at h
    exact ⟨by rw [uIcc_of_le zero_le_one]; exact ⟨h'.1, h'.2.le⟩,
      by rw [uIcc_of_le (by linarith)]; exact h⟩
  exact (lintegral_mono_set h2).trans_lt h1.lintegral_lt_top

/-- **Density** of the functions `∂̄φ`. -/
theorem dense_Db (W : Weight ε ρ) (hε : ε ≤ 1) (b : L2 ρ) :
    b ∈ closure {b | ∃ p ∈ Gam0 ρ, p.2 = b} := by
  set P : Submodule ℂ (L2 ρ) := (Gam0 ρ).map (LinearMap.snd ℂ _ _) with hP
  have hPs : {b | ∃ p ∈ Gam0 ρ, p.2 = b} = (P : Set (L2 ρ)) := by ext; simp [hP]
  rw [hPs]
  suffices P.topologicalClosure = ⊤ by
    have h : b ∈ P.topologicalClosure := by rw [this]; trivial
    exact h
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro r hr
  have h0 : ∀ φ, IsTest φ → ∫ w in S, (ρ w.im * conj (r w)) * Db φ w = 0 := by
    intro φ hφ
    have h1 := hr ((hφ.memLp_Db W).toLp _) ⟨((hφ.memLp_Dw W).toLp _, (hφ.memLp_Db W).toLp _),
      ⟨φ, hφ, (hφ.memLp_Dw W).coeFn_toLp, (hφ.memLp_Db W).coeFn_toLp⟩, rfl⟩
    rw [L2.inner_def, integral_congr_ae (g := fun w => r w * conj (Db φ w))
      ((hφ.memLp_Db W).coeFn_toLp.mono fun w hw => by
        simp only [hw, RCLike.inner_apply]), integral_nu W] at h1
    have h2 := congrArg conj h1
    rw [← integral_conj, map_zero] at h2
    rw [← h2]
    congr 1; ext w
    simp only [real_smul, map_mul, conj_ofReal, conj_conj]; ring
  have hL : Integrable (fun w => ‖r w‖ ^ 2) (nu ρ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable r)).1 (Lp.memLp r)
  have h1 := dual_zero W hε (s := fun w => ρ w.im * conj (r w)) (fun N => ?_) ?_ h0
  · have h2 : ∀ᵐ w ∂nu ρ, r w = 0 := by
      filter_upwards [nu_ac ρ h1] with w hw
      have := (W.pos w.im).ne'
      simpa [this] using hw
    exact Lp.ext (EventuallyEq.trans h2 (Lp.coeFn_zero ℂ 2 (nu ρ)).symm)
  · -- local integrability
    have hm : MeasurableSet {w : ℂ | |w.im| ≤ N} :=
      measurableSet_le (measurable_im.abs) measurable_const
    have hfin : nu ρ {w : ℂ | |w.im| ≤ N} ≠ ⊤ := by
      exact (nu_strip_lt W N).ne
    have h2 : IntegrableOn (r : ℂ → ℂ) {w : ℂ | |w.im| ≤ N} (nu ρ) := by
      have : IsFiniteMeasure ((nu ρ).restrict {w : ℂ | |w.im| ≤ N}) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
      exact ((Lp.memLp r).restrict _).integrable (by norm_num)
    rw [← integrable_indicator_iff hm, integrable_nu W] at h2
    have h3 : IntegrableOn _ (S ∩ {w : ℂ | |w.im| ≤ N}) volume := h2.mono_set inter_subset_left
    have h4 := (conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h3
    refine h4.congr ?_
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_S.inter hm)]
    refine Eventually.of_forall fun w hw => ?_
    simp [indicator_of_mem hw.2]
  · rw [integrable_nu W] at hL
    refine hL.congr_fun (fun w _ => ?_) measurableSet_S
    have := (W.pos w.im).ne'
    simp only [smul_eq_mul, norm_mul, norm_real, RCLike.norm_conj, mul_pow, Real.norm_eq_abs,
      sq_abs]
    field_simp

end Shishikura
