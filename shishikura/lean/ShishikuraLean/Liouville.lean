import ShishikuraLean.Tools
import ShishikuraLean.Regular

/-!
# Liouville's theorem and limits at the ends of the cylinder
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

lemma weight_one : Weight 0 (fun _ => 1) := ⟨contDiff_const, fun _ => one_pos, by simp⟩

/-- A smooth cutoff function in `Im w`. -/
lemma exists_cutoff : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ y, |y| ≤ 1 → θ y = 1) ∧
    (∀ y, 2 ≤ |y| → θ y = 0) ∧ (∀ y, 0 ≤ θ y ∧ θ y ≤ 1) ∧ ∃ C, ∀ y, |deriv θ y| ≤ C := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, fun y hy => b.one_of_mem_closedBall (by simpa using hy),
    fun y hy => b.zero_of_le_dist (by simpa using hy), fun y => ⟨b.nonneg, b.le_one⟩, ?_⟩
  have h1 : Continuous (deriv b) := (b.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support b.hasCompactSupport.deriv
  exact ⟨C, fun y => hC y⟩

/-- Derivatives of a function of `Im w`. -/
lemma wirtinger_im {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (w : ℂ) :
    Dw (fun w => (θ w.im : ℂ)) w = -I / 2 * deriv θ w.im ∧
    Db (fun w => (θ w.im : ℂ)) w = I / 2 * deriv θ w.im := by
  have h1 : HasFDerivAt (fun w : ℂ => (θ w.im : ℂ))
      (ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv θ w.im)).comp imCLM)) w :=
    ofRealCLM.hasFDerivAt.comp w ((hθ w.im).hasDerivAt.hasFDerivAt.comp w imCLM.hasFDerivAt)
  constructor
  · rw [Dw, h1.fderiv]; simp; ring
  · rw [Db, h1.fderiv]; simp; ring

/-- The energy of a bounded solution on a bounded part of the cylinder is arbitrarily small. -/
lemma Beltrami.energy_cutoff (B : Beltrami μ k) {v : ℂ → ℂ} (h : IsSol μ v univ)
    (hp : ∀ w, v (w + 1) = v w) {M : ℝ} (hM : ∀ w, ‖v w‖ ≤ M) :
    ∃ C, ∀ N : ℝ, 1 ≤ N → ∫ w in S ∩ {w : ℂ | |w.im| ≤ N}, ‖Dw v w‖ ^ 2 ≤ C / N := by
  obtain ⟨θ, hθ, hθ1, hθ2, hθ01, C, hC⟩ := exists_cutoff
  have hv : ContDiff ℝ ∞ v := contDiffOn_univ.1 h.smooth
  have hvd := hv.differentiable (by simp)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ B.k_nonneg B.k_lt two_ne_zero
  set m := k ^ 2 with hm
  have hm0 : 0 ≤ m := sq_nonneg _
  set δ := (1 - m) / (2 * (1 + m)) with hδ
  have hδ0 : 0 < δ := by have : 0 < 1 - m := by linarith
                         positivity
  have hδm : (1 - δ) - (1 + δ) * m = (1 - m) / 2 := by
    rw [hδ]; field_simp; ring
  set c := (1 - m) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set D := (1 + 2 / δ) * (M * C) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D * 4 / c, fun N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  -- the cut off function
  set η : ℝ → ℝ := fun y => θ (y / N) with hη
  have hηs : ContDiff ℝ ∞ η := hθ.comp (contDiff_id.div_const N)
  have hη' : ∀ y, |deriv η y| ≤ C / N := by
    intro y
    have : deriv η y = deriv θ (y / N) * (1 / N) :=
      ((hθ.differentiable (by simp) _).hasDerivAt.comp y ((hasDerivAt_id y).div_const N)).deriv
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < 1 / N), div_eq_mul_one_div C N]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  have hη0 : ∀ y, 2 * N < |y| → η y = 0 := fun y hy => hθ2 _ (by
    rw [abs_div, abs_of_pos hN0, le_div_iff₀ hN0]; exact hy.le)
  have hη1 : ∀ y, |y| ≤ N → η y = 1 := fun y hy => hθ1 _ (by
    rw [abs_div, abs_of_pos hN0, div_le_one hN0]; exact hy)
  have hη0' : ∀ y, 2 * N < |y| → deriv η y = 0 := fun y hy => by
    have : η =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with t ht
      exact hη0 t ht
    rw [this.deriv_eq]; simp
  set φ : ℂ → ℂ := fun w => (η w.im : ℂ) * v w with hφ
  have hηc : ContDiff ℝ ∞ fun w : ℂ => (η w.im : ℂ) :=
    ofRealCLM.contDiff.comp (hηs.comp imCLM.contDiff)
  have hφt : IsTest φ := by
    refine ⟨hηc.mul hv, fun w => by simp [hφ, hp], 2 * N, fun w hw => ?_⟩
    have : φ =ᶠ[𝓝 w] fun _ => 0 := by
      have h' : w ∈ {w : ℂ | 2 * N < |w.im|} := hw
      filter_upwards [(isOpen_lt continuous_const
        (continuous_abs.comp continuous_im)).mem_nhds h'] with t ht
      simp [hφ, hη0 t.im ht]
    rw [this.fderiv_eq]; simp
  have hD1 : ∀ w, Dw φ w = η w.im * Dw v w + -I / 2 * deriv η w.im * v w ∧
      Db φ w = μ w * (η w.im * Dw v w) + I / 2 * deriv η w.im * v w := by
    intro w
    obtain ⟨a1, a2⟩ := wirtinger_mul (hηc.differentiable (by simp) w) (hvd w)
    obtain ⟨b1, b2⟩ := wirtinger_im (hηs.differentiable (by simp)) w
    have := h.eq w (mem_univ w)
    rw [hφ, a1, a2, b1, b2, this]
    exact ⟨by ring, by ring⟩
  have key := apriori hφt weight_one
  simp only [sub_zero, add_zero, one_mul] at key
  -- pointwise estimate
  set t : ℂ → ℝ := fun w => η w.im ^ 2 * ‖Dw v w‖ ^ 2 with ht
  set R : ℂ → ℝ := fun w => if |w.im| ≤ 2 * N then (M * C) ^ 2 / N ^ 2 else 0 with hR
  have hr : ∀ w (s : ℂ), ‖s‖ = 1 / 2 → ‖s * deriv η w.im * v w‖ ^ 2 ≤ R w := by
    intro w s hs
    by_cases hw : |w.im| ≤ 2 * N
    · simp only [hR, hw, if_true]
      rw [← div_pow, norm_mul, norm_mul, hs, norm_real, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := hη' w.im
      have h2 := hM w
      have h3 : |deriv η w.im| * ‖v w‖ ≤ C / N * M := mul_le_mul h1 h2 (norm_nonneg _)
        (by positivity)
      have h4 : 0 ≤ |deriv η w.im| * ‖v w‖ := by positivity
      calc 1 / 2 * |deriv η w.im| * ‖v w‖ = 1 / 2 * (|deriv η w.im| * ‖v w‖) := by ring
        _ ≤ |deriv η w.im| * ‖v w‖ := by linarith
        _ ≤ _ := h3
        _ = M * C / N := by ring
    · rw [not_le] at hw
      simp [hη0' _ hw, hR, not_le.2 hw]
  have hI : ‖I / 2‖ = 1 / 2 := by simp
  have hI' : ‖-I / 2‖ = 1 / 2 := by simp
  have young : ∀ a b : ℂ, (1 - δ) * ‖a‖ ^ 2 - 1 / δ * ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 ∧
      ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + 1 / δ) * ‖b‖ ^ 2 := by
    intro a b
    have h2 : 2 * ‖a‖ * ‖b‖ ≤ δ * ‖a‖ ^ 2 + 1 / δ * ‖b‖ ^ 2 := by
      have := sq_nonneg (δ * ‖a‖ - ‖b‖)
      have h3 : δ * ‖a‖ ^ 2 + 1 / δ * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ = 1 / δ * (δ * ‖a‖ - ‖b‖) ^ 2 := by
        field_simp; ring
      have h4 : 0 ≤ 1 / δ * (δ * ‖a‖ - ‖b‖) ^ 2 := by positivity
      linarith
    constructor
    · have h1 : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a + b‖ ^ 2 := by
        have := abs_norm_sub_norm_le a (-b)
        rw [norm_neg, sub_neg_eq_add] at this
        exact sq_le_sq' (by linarith [(abs_le.1 this).1]) (abs_le.1 this).2
      nlinarith [sq_nonneg ‖b‖]
    · have := norm_add_le a b
      have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith
  have hηv : ∀ w, ‖(η w.im : ℂ) * Dw v w‖ ^ 2 = t w := fun w => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have p1 : ∀ w, (1 - δ) * t w - 1 / δ * R w ≤ ‖Dw φ w‖ ^ 2 := by
    intro w
    rw [(hD1 w).1]
    refine le_trans ?_ (young _ _).1
    rw [hηv]
    have := mul_le_mul_of_nonneg_left (hr w _ hI') (by positivity : 0 ≤ 1 / δ)
    linarith
  have p2 : ∀ w, ‖Db φ w‖ ^ 2 ≤ (1 + δ) * m * t w + (1 + 1 / δ) * R w := by
    intro w
    rw [(hD1 w).2]
    refine (young _ _).2.trans ?_
    have h1 : ‖μ w * (η w.im * Dw v w)‖ ^ 2 ≤ m * t w := by
      rw [norm_mul, mul_pow, hηv]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (B.bound w) 2)
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
    have h3 := mul_le_mul_of_nonneg_left (hr w _ hI) (by positivity : 0 ≤ 1 + 1 / δ)
    linarith
  -- integrals
  have cD := (contDiff_Dw hv).continuous
  have cη : Continuous η := hηs.continuous
  have it : IntegrableOn t S := integrableOn_S (N := 2 * N) (by fun_prop)
    fun w hw => by simp [ht, hη0 _ hw]
  obtain ⟨N', hN'⟩ := hφt.supp_D
  have c1 := (contDiff_Dw hφt.smooth).continuous
  have c2 := (contDiff_Db hφt.smooth).continuous
  have i1 : IntegrableOn (fun w => ‖Dw φ w‖ ^ 2) S := integrableOn_S (N := N') (by fun_prop)
    fun w hw => by simp [(hN' w hw).1]
  have i2 : IntegrableOn (fun w => ‖Db φ w‖ ^ 2) S := integrableOn_S (N := N') (by fun_prop)
    fun w hw => by simp [(hN' w hw).2]
  set Q : Set ℂ := Ico (0:ℝ) 1 ×ℂ Icc (-(2 * N)) (2 * N) with hQ
  have hSQ : S ∩ {w : ℂ | |w.im| ≤ 2 * N} = Q := by
    ext w; simp only [S, hQ, mem_inter_iff, mem_ofPred_eq, abs_le, mem_reProdIm, mem_Ico, mem_Icc]
  have hm2 : MeasurableSet {w : ℂ | |w.im| ≤ 2 * N} :=
    measurableSet_le (measurable_im.abs) measurable_const
  have hvol : volume Q = ENNReal.ofReal (4 * N) := by
    have h1 : Q = Complex.measurableEquivRealProd ⁻¹' (Ico (0:ℝ) 1 ×ˢ Icc (-(2 * N)) (2 * N)) := by
      ext w; simp [hQ, mem_reProdIm, Complex.measurableEquivRealProd_apply]
    rw [h1, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hRind : R = {w : ℂ | |w.im| ≤ 2 * N}.indicator fun _ => (M * C) ^ 2 / N ^ 2 := by
    ext w; simp only [hR, indicator, mem_ofPred_eq]
  have iR : IntegrableOn R S := by
    rw [hRind, IntegrableOn, integrable_indicator_iff hm2, IntegrableOn,
      Measure.restrict_restrict hm2, inter_comm, hSQ]
    exact integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have vR : ∫ w in S, R w = 4 * ((M * C) ^ 2 / N) := by
    rw [hRind, setIntegral_indicator hm2, hSQ, setIntegral_const, Measure.real, hvol,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp
  have e1 : (1 - δ) * (∫ w in S, t w) - 1 / δ * (∫ w in S, R w) ≤ ∫ w in S, ‖Dw φ w‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (it.const_mul _) (iR.const_mul _)]
    exact integral_mono ((it.const_mul _).sub (iR.const_mul _)) i1 p1
  have e2 : ∫ w in S, ‖Db φ w‖ ^ 2 ≤
      (1 + δ) * m * (∫ w in S, t w) + (1 + 1 / δ) * ∫ w in S, R w := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (it.const_mul _) (iR.const_mul _)]
    exact integral_mono i2 ((it.const_mul _).add (iR.const_mul _)) p2
  have e3 : c * ∫ w in S, t w ≤ (1 + 2 / δ) * ∫ w in S, R w := by
    have h1 := e1.trans (key.trans e2)
    have h2 : (1 + 2 / δ) * ∫ w in S, R w =
      1 / δ * (∫ w in S, R w) + (1 + 1 / δ) * ∫ w in S, R w := by ring
    rw [h2, ← hδm]; linarith
  have e4 : ∫ w in S ∩ {w : ℂ | |w.im| ≤ N}, ‖Dw v w‖ ^ 2 ≤ ∫ w in S, t w := by
    have hm3 : MeasurableSet {w : ℂ | |w.im| ≤ N} :=
      measurableSet_le (measurable_im.abs) measurable_const
    have : ∫ w in S ∩ {w : ℂ | |w.im| ≤ N}, ‖Dw v w‖ ^ 2 = ∫ w in S ∩ {w : ℂ | |w.im| ≤ N}, t w :=
      setIntegral_congr_fun (measurableSet_S.inter hm3) fun w hw => by
        simp only [ht, hη1 _ hw.2, one_pow, one_mul]
    rw [this]
    exact setIntegral_mono_set it (Eventually.of_forall fun w => by positivity)
      (Eventually.of_forall fun w hw => hw.1)
  refine e4.trans ?_
  rw [vR] at e3
  rw [div_div, le_div_iff₀ (by positivity)]
  have : (1 + 2 / δ) * (4 * ((M * C) ^ 2 / N)) = D * 4 / N := by rw [hD]; ring
  rw [this, le_div_iff₀ hN0] at e3
  linarith

/-- **Liouville's theorem** on the cylinder. -/
theorem Beltrami.liouville (B : Beltrami μ k) {v : ℂ → ℂ} (h : IsSol μ v univ)
    (hp : ∀ w, v (w + 1) = v w) {M : ℝ} (hM : ∀ w, ‖v w‖ ≤ M) (w : ℂ) : v w = v 0 := by
  have hv : ContDiff ℝ ∞ v := contDiffOn_univ.1 h.smooth
  have cD := (contDiff_Dw hv).continuous
  obtain ⟨C, hC⟩ := B.energy_cutoff h hp hM
  have hint : ∀ N : ℝ, IntegrableOn (fun w => ‖Dw v w‖ ^ 2) (S ∩ {w : ℂ | |w.im| ≤ N}) := by
    intro N
    have := (cont_int (g := fun w => ((‖Dw v w‖ ^ 2 : ℝ) : ℂ)) (by fun_prop) N).re
    simpa only [RCLike.re_to_complex, ofReal_re] using this
  have hmS : ∀ N : ℝ, MeasurableSet (S ∩ {w : ℂ | |w.im| ≤ N}) := fun N =>
    measurableSet_S.inter (measurableSet_le (measurable_im.abs) measurable_const)
  have h0 : ∀ N : ℝ, ∫ w in S ∩ {w : ℂ | |w.im| ≤ N}, ‖Dw v w‖ ^ 2 = 0 := by
    intro N
    refine le_antisymm ?_ (integral_nonneg fun w => by positivity)
    have hlim : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with R hR
    refine le_trans ?_ (hC R ((le_max_right _ _).trans hR))
    refine setIntegral_mono_set (hint R) (Eventually.of_forall fun w => by positivity)
      (Eventually.of_forall fun w hw => ⟨hw.1, ?_⟩)
    exact (show |w.im| ≤ N from hw.2).trans ((le_max_left _ _).trans hR)
  have h1 : ∀ w ∈ interior S, Dw v w = 0 := by
    intro w hw
    have hSc : IsOpen (interior S ∩ {z : ℂ | |z.im| < |w.im| + 1}) :=
      isOpen_interior.inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
    have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun w => by positivity) (hint (|w.im| + 1))).1 (h0 (|w.im| + 1))
    have h3 : (Dw v) =ᵐ[volume.restrict (interior S ∩ {z : ℂ | |z.im| < |w.im| + 1})]
        fun _ => 0 := by
      refine ae_restrict_of_ae_restrict_of_subset (t := S ∩ {z : ℂ | |z.im| ≤ |w.im| + 1}) ?_
        (h2.mono fun z hz => by simpa using hz)
      exact fun z hz => ⟨interior_subset hz.1, (le_of_lt hz.2 : |z.im| ≤ _)⟩
    exact Measure.eqOn_open_of_ae_eq h3 hSc cD.continuousOn continuousOn_const
      ⟨hw, by change |w.im| < |w.im| + 1; linarith⟩
  have hin : ∀ w : ℂ, 0 < w.re → w.re < 1 → w ∈ interior S := by
    intro w h2 h3
    refine mem_interior.2 ⟨{w | 0 < w.re ∧ w.re < 1}, fun z hz => ⟨hz.1.le, hz.2⟩, ?_, h2, h3⟩
    have h4 : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
    have h5 : IsOpen {w : ℂ | w.re < 1} := isOpen_lt continuous_re continuous_const
    exact h4.inter h5
  -- locally constant at one point, hence constant
  have hz : ((1/2 : ℝ) : ℂ) ∈ interior S := hin _ (by simp) (by rw [ofReal_re]; norm_num)
  have h4 : ∀ᶠ w in 𝓝 ((1/2 : ℝ) : ℂ), v w = v ((1/2 : ℝ) : ℂ) := by
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 isOpen_interior _ hz
    filter_upwards [ball_mem_nhds _ hr] with w hw
    refine (convex_ball _ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (hv.differentiable (by simp)).differentiableOn (fun z hz => ?_) hw (mem_ball_self hr)
    rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz)
      (hv.differentiable (by simp) z), fderiv_eq_lin, h.eq z (mem_univ z), h1 z (hrS hz)]
    ext v; simp
  have h5 := B.identity h isOpen_univ isPreconnected_univ (mem_univ _) h4
  rw [h5 w (mem_univ _), h5 0 (mem_univ _)]

end Shishikura
