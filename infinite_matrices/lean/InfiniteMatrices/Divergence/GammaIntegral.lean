import Mathlib

/-!
# A Gamma integral with a complex scale, and periodisation

If `∑ j : ℤ, (exp(-c L^j a) - exp(-c L^j b))` does not depend on `c > 0`, then
`a^(-χ) = b^(-χ)` with `χ = 2πi / log L`. The reason is that the corresponding Fourier coefficient
is `Γ(χ) (a^(-χ) - b^(-χ))`, and `Γ` has no zeros.
-/

open Set Filter Topology MeasureTheory Asymptotics

namespace IntuitiveDivergence

theorem hasDerivAt_neg_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun z : ℂ => -(z * t)) (-(t : ℂ)) z := by
  simpa using ((hasDerivAt_id z).mul_const (t : ℂ)).fun_neg

open Complex in
theorem integrableOn_cpow_mul_exp {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(a * t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-a.re * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re - 1) (p := 1) (b := a.re)
      (by linarith) one_pos ha
    simpa using this
  refine Integrable.mono' h1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    intro t ht
    exact ((continuousAt_cpow_const (Or.inl (by simpa using ht))).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    simp

open Complex in
theorem differentiableOn_integral {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (fun a : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(a * t)))
      {a | 0 < a.re} := by
  intro a ha
  have ha : 0 < a.re := ha
  have hδ : 0 < a.re / 2 := by linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  have hint : ∀ {b : ℂ}, 0 < b.re →
      IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(b * t))) (Ioi 0) :=
    fun hb => integrableOn_cpow_mul_exp hs hb
  have hre : ∀ b ∈ Metric.ball a (a.re / 2), a.re / 2 < b.re := by
    intro b hb
    have h1 : |(b - a).re| < a.re / 2 :=
      (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hb)
    have := (abs_lt.1 h1).1
    rw [sub_re] at this; linarith
  have hbd : IntegrableOn (fun t : ℝ => t ^ s.re * Real.exp (-(a.re / 2) * t)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re) (p := 1) (b := a.re / 2)
      (by linarith) one_pos hδ
    simpa using this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun b (t : ℝ) => (t : ℂ) ^ (s - 1) * cexp (-(b * t)))
    (F' := fun b (t : ℝ) => (t : ℂ) ^ (s - 1) * (cexp (-(b * t)) * -(t : ℂ)))
    (bound := fun t : ℝ => t ^ s.re * Real.exp (-(a.re / 2) * t))
    (Metric.ball_mem_nhds a hδ) ?_ (hint ha) ?_ ?_ hbd ?_).2.differentiableAt
  · filter_upwards [Metric.ball_mem_nhds a hδ] with b hb
    exact (hint (hδ.trans (hre b hb))).aestronglyMeasurable
  · have h2 := (hint ha).aestronglyMeasurable.mul
      ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable
        (μ := volume.restrict (Ioi 0)))
    refine h2.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht b hb
    have ht : 0 < t := ht
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h3 : t ^ s.re = t ^ (s - 1).re * t := by
      rw [sub_re, one_re, Real.rpow_sub_one ht.ne']; field_simp
    rw [h3]
    have h4 : (-(b * (t : ℂ))).re ≤ -(a.re / 2) * t := by
      have := hre b hb
      simp; nlinarith
    have h5 := Real.exp_le_exp.2 h4
    calc _ = t ^ (s - 1).re * t * Real.exp (-(b * (t : ℂ))).re := by ring
      _ ≤ _ := by gcongr
  · refine Eventually.of_forall fun t b _ => ?_
    refine HasDerivAt.const_mul _ (hasDerivAt_neg_mul b t).cexp

open Complex in
theorem integral_cpow_mul_exp {s a : ℂ} (hs : 0 < s.re) (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(a * t)) = a ^ (-s) * Gamma s := by
  have hopen : IsOpen {a : ℂ | 0 < a.re} := isOpen_lt continuous_const continuous_re
  have hconv : IsPreconnected {a : ℂ | 0 < a.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have h1 := (differentiableOn_integral hs).analyticOnNhd hopen
  have h2 : AnalyticOnNhd ℂ (fun a : ℂ => a ^ (-s) * Gamma s) {a | 0 < a.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro a ha
    exact ((differentiableAt_id.cpow_const (Or.inl ha)).mul_const _).differentiableWithinAt
  have hreal : ∀ x : ℝ, 0 < x →
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-((x : ℂ) * t)) = (x : ℂ) ^ (-s) * Gamma s := by
    intro x hx
    rw [integral_cpow_mul_exp_neg_mul_Ioi hs hx, one_div, cpow_neg,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne)]
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hconv (z₀ := 1) (by simp) ?_ ha
  have hseq : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := continuous_ofReal.tendsto (1 : ℝ)
      rw [ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : 1 < x := hx
      simpa using hx.ne'
  refine hseq.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hreal x (zero_lt_one.trans hx)

/-- The difference of two exponentials. -/
noncomputable def expDiff (a b : ℂ) (t : ℝ) : ℂ := Complex.exp (-(a * t)) - Complex.exp (-(b * t))

theorem norm_exp_neg {a : ℂ} (t : ℝ) : ‖Complex.exp (-(a * t))‖ = Real.exp (-(a.re * t)) := by
  rw [Complex.norm_exp]; simp

theorem norm_expDiff_le {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖expDiff a b t‖ ≤ ‖a - b‖ * t := by
  have h1 : ∀ z ∈ {z : ℂ | 0 ≤ z.re}, HasDerivWithinAt (fun z => Complex.exp (-(z * t)))
      (Complex.exp (-(z * t)) * -(t : ℂ)) {z : ℂ | 0 ≤ z.re} z := by
    intro z _
    exact (hasDerivAt_neg_mul z t).cexp.hasDerivWithinAt
  have h2 := (convex_halfSpace_re_ge 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := t) h1 (fun z hz => by
      have hz : 0 ≤ z.re := hz
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht, norm_exp_neg]
      have : Real.exp (-(z.re * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith) (show b ∈ _ from hb.le) (show a ∈ _ from ha.le)
  rw [mul_comm]; exact h2

theorem norm_expDiff_le' {a b : ℂ} {δ : ℝ} (ha : δ ≤ a.re) (hb : δ ≤ b.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖expDiff a b t‖ ≤ 2 * Real.exp (-(δ * t)) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_neg, norm_exp_neg, two_mul]
  gcongr

theorem continuous_expDiff (a b : ℂ) : Continuous (expDiff a b) := by
  unfold expDiff; fun_prop

open Complex in
/-- The Mellin transform of `expDiff` on the imaginary axis. -/
theorem mellin_expDiff {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {s : ℂ} (hs : s.re = 0)
    (hs0 : s ≠ 0) : mellin (expDiff a b) s = (a ^ (-s) - b ^ (-s)) * Gamma s := by
  have h1 : ∀ z : ℂ, 0 < z.re →
      mellin (expDiff a b) z = (a ^ (-z) - b ^ (-z)) * Gamma z := by
    intro z hz
    rw [mellin, sub_mul, ← integral_cpow_mul_exp hz ha, ← integral_cpow_mul_exp hz hb,
      ← integral_sub (integrableOn_cpow_mul_exp hz ha) (integrableOn_cpow_mul_exp hz hb)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [expDiff, smul_eq_mul]; ring
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  set δ := min a.re b.re with hδ
  have hδ0 : 0 < δ := lt_min ha hb
  have hd : DifferentiableAt ℂ (mellin (expDiff a b)) s := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1)
      ((continuous_expDiff a b).locallyIntegrable.locallyIntegrableOn _) ?_ (by rw [hs]; norm_num)
      ?_ (by rw [hs]; norm_num)
    · have h2 : (fun t : ℝ => Real.exp (-δ * t)) =o[atTop] fun t : ℝ => t ^ (-1 : ℝ) :=
        isLittleO_exp_neg_mul_rpow_atTop hδ0 (-1)
      refine IsBigO.trans ?_ h2.isBigO
      refine IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
      exact norm_expDiff_le' (min_le_left _ _) (min_le_right _ _) ht
    · refine IsBigO.of_bound ‖a - b‖ ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg ht.le]
      exact norm_expDiff_le ha hb ht.le
  have hG : ContinuousAt (fun z : ℂ => (a ^ (-z) - b ^ (-z)) * Gamma z) s := by
    have hg : DifferentiableAt ℂ Gamma s := by
      refine differentiableAt_Gamma s fun m hm => ?_
      have h3 := congrArg Complex.re hm
      rw [hs] at h3
      simp at h3
      subst h3; simp at hm; exact hs0 hm
    refine ContinuousAt.mul (ContinuousAt.sub ?_ ?_) hg.continuousAt
    · exact continuousAt_id.neg.const_cpow (Or.inl ha0)
    · exact continuousAt_id.neg.const_cpow (Or.inl hb0)
  have hseq : Tendsto (fun ε : ℝ => s + ε) (𝓝[>] 0) (𝓝 s) := by
    have : Continuous fun ε : ℝ => s + (ε : ℂ) := by fun_prop
    have := this.tendsto 0
    simp only [ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hd.continuousAt.tendsto.comp hseq)
    ((hG.tendsto.comp hseq).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  exact (h1 _ (by simp [hs, hε])).symm

/-- The bound for the terms of the periodised series. -/
noncomputable def termBound (A δ L : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then A * L ^ n else 2 * Real.exp (-(δ * L ^ n))

theorem summable_termBound {A δ L : ℝ} (hδ : 0 < δ) (hL0 : 0 < L) (hL1 : L < 1) :
    Summable (termBound A δ L) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine ((summable_geometric_of_lt_one hL0.le hL1).mul_left A).congr fun n => ?_
    simp [termBound]
  · set s := L⁻¹ - 1 with hs
    have hs0 : 0 < s := sub_pos.2 (one_lt_inv₀ hL0 |>.2 hL1)
    have hb : ∀ n : ℕ, termBound A δ L (-((n : ℤ) + 1)) ≤ 2 * Real.exp (-(δ * s)) ^ n := by
      intro n
      have h0 : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      rw [termBound, ite_eq_right h0, ← Real.exp_natCast_mul]
      have h1 : (n : ℝ) * s ≤ L ^ (-((n : ℤ) + 1)) := by
        have h2 := one_add_mul_le_pow (a := s) (by linarith) (n + 1)
        have h3 : L ^ (-((n : ℤ) + 1)) = (1 + s) ^ (n + 1) := by
          rw [zpow_neg, ← inv_zpow, show L⁻¹ = 1 + s by rw [hs]; ring]
          exact_mod_cast rfl
        rw [h3]; push_cast at h2; linarith
      gcongr
      nlinarith
    refine Summable.of_nonneg_of_le (fun n => ?_) hb
      ((summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left 2)
    · have h0 : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      rw [termBound, ite_eq_right h0]; positivity
    · exact Real.exp_lt_one_iff.2 (by nlinarith)

/-- If the periodised sum is constant, then the first Fourier coefficient vanishes. -/
theorem cpow_eq_of_hasSum_const {a b l : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {L : ℝ} (hL0 : 0 < L)
    (hL1 : L < 1) (hsum : ∀ c : ℝ, 0 < c → HasSum (fun j : ℤ => expDiff a b (c * L ^ j)) l) :
    a ^ (-(2 * Real.pi * Complex.I / Real.log L)) =
      b ^ (-(2 * Real.pi * Complex.I / Real.log L)) := by
  have hlog : Real.log L < 0 := Real.log_neg hL0 hL1
  set Λ := -Real.log L with hΛ
  have hΛ0 : 0 < Λ := by linarith
  -- the function on the line whose periodisation is considered
  set g : C(ℝ, ℂ) := ⟨fun u => Complex.exp (2 * Real.pi * Complex.I * u) *
    expDiff a b (Real.exp (-(Λ * u))), by
      have := continuous_expDiff a b
      fun_prop⟩ with hg
  have hper : ∀ (n : ℤ) (u : ℝ), g (u + n) = Complex.exp (2 * Real.pi * Complex.I * u) *
      expDiff a b (Real.exp (-(Λ * u)) * L ^ n) := by
    intro n u
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((u + n : ℝ) : ℂ))
        = Complex.exp (2 * Real.pi * Complex.I * u) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    have h2 : Real.exp (-(Λ * (u + n))) = Real.exp (-(Λ * u)) * L ^ n := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hL0, ← Real.exp_add, hΛ]; ring_nf
    change Complex.exp (2 * Real.pi * Complex.I * ((u + n : ℝ) : ℂ)) * expDiff a b _ = _
    rw [h1, h2]
  set δ := min a.re b.re with hδ
  have hδ0 : 0 < δ := lt_min ha hb
  have hbound : ∀ (n : ℤ), ∀ u ∈ Icc (0 : ℝ) 1, ‖g (u + n)‖ ≤ termBound ‖a - b‖ (δ * L) L n := by
    intro n u hu
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hLn : 0 < L ^ n := zpow_pos hL0 n
    rw [hper, norm_mul, h1, one_mul, termBound]
    split_ifs with hn
    · refine (norm_expDiff_le ha hb (by positivity)).trans ?_
      have : Real.exp (-(Λ * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
      gcongr
      nlinarith
    · refine (norm_expDiff_le' (min_le_left _ _) (min_le_right _ _) (by positivity)).trans ?_
      have : L ≤ Real.exp (-(Λ * u)) := by
        rw [← Real.exp_log hL0]
        refine Real.exp_le_exp.2 ?_
        rw [hΛ]
        nlinarith [hu.2]
      gcongr 2 * Real.exp (-?_)
      rw [mul_assoc]
      gcongr
  have hnb : ∀ n, 0 ≤ termBound ‖a - b‖ (δ * L) L n := fun n =>
    (norm_nonneg _).trans (hbound n 0 (by simp))
  have hsb := summable_termBound (A := ‖a - b‖) (mul_pos hδ0 hL0) hL0 hL1
  have hint : Integrable g := by
    refine Real.integrable_of_summable_norm_Icc (Summable.of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_) hsb)
    refine (ContinuousMap.norm_le _ (hnb n)).2 fun u => ?_
    exact hbound n u.1 u.2
  have h1 := hint.hasSum_intervalIntegral_comp_add_int
  have h2 := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 1)
    (f := fun n : ℤ => g.comp (ContinuousMap.addRight (n : ℝ)))
    (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
      refine (ContinuousMap.norm_le _ (hnb n)).2 fun u => ?_
      refine hbound n u.1 ?_
      have := u.2
      rwa [← uIcc_of_le (zero_le_one (α := ℝ))]) hsb)
  have h3 : ∀ u : ℝ, ∑' n : ℤ, (g.comp (ContinuousMap.addRight (n : ℝ))) u
      = Complex.exp (2 * Real.pi * Complex.I * u) * l := by
    intro u
    have := ((hsum _ (Real.exp_pos (-(Λ * u)))).mul_left
      (Complex.exp (2 * Real.pi * Complex.I * u))).tsum_eq
    rw [← this]
    exact tsum_congr fun n => hper n u
  have h4 : ∫ u in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * u) * l = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex Complex.two_pi_I_ne_zero]
    simp
  simp only [h3] at h2
  rw [h4] at h2
  have h5 : ∫ u, g u = 0 := h1.unique h2
  -- identify the integral with a Mellin transform
  set s : ℂ := 2 * Real.pi * Complex.I / Real.log L with hs
  have hsre : s.re = 0 := by
    rw [hs, Complex.div_ofReal_re]; simp
  have hlc : (Real.log L : ℂ) ≠ 0 := by exact_mod_cast hlog.ne
  have hs0 : s ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero hlc
  have h6 : mellin (expDiff a b) s = 0 := by
    have h7 : mellin (expDiff a b) s
        = ∫ v : ℝ, Complex.exp (-s * v) * expDiff a b (Real.exp (-v)) := by
      rw [mellin_eq_fourier, Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [hsre, neg_zero, zero_mul, Real.exp_zero, one_smul, smul_eq_mul]
      congr 2
      have : s = s.im * Complex.I := by
        apply Complex.ext <;> simp [hsre]
      conv_rhs => rw [this]
      simp
      field_simp
    have h8 := Measure.integral_comp_mul_left
      (fun v : ℝ => Complex.exp (-s * v) * expDiff a b (Real.exp (-v))) Λ
    have h9 : (fun u : ℝ => Complex.exp (-s * ((Λ * u : ℝ) : ℂ)) *
        expDiff a b (Real.exp (-(Λ * u)))) = g := by
      funext u
      change _ = Complex.exp (2 * Real.pi * Complex.I * u) * _
      congr 2
      rw [hs, hΛ]; push_cast; field_simp
    rw [h9, h5] at h8
    rw [h7]
    rcases smul_eq_zero.1 h8.symm with h | h
    · exact absurd h (by positivity)
    · exact h
  rw [mellin_expDiff ha hb hsre hs0] at h6
  have hΓ : Complex.Gamma s ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    have h3 := congrArg Complex.re hm
    rw [hsre] at h3
    simp at h3
    subst h3; simp at hm; exact hs0 hm
  exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hΓ)

end IntuitiveDivergence
