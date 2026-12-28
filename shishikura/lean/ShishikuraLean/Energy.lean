import ShishikuraLean.Weyl

/-!
# The weighted energy estimate on the cylinder

For a smooth function `φ` with period `1` whose derivative vanishes for large `|Im w|`, the
integrals of `|∂φ|²` and `|∂̄φ|²` over the strip `0 ≤ Re w < 1` are equal. With a weight `ρ(Im w)`,
`|ρ'| ≤ ε ρ`, they are still comparable, with a factor close to `1`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- The fundamental strip of `w ↦ w + 1`. -/
def S : Set ℂ := {w | 0 ≤ w.re ∧ w.re < 1}

lemma measurableSet_S : MeasurableSet S :=
  (measurableSet_le measurable_const measurable_re).inter
    (measurableSet_lt measurable_re measurable_const)

/-- A positive smooth weight with `|ρ'| ≤ ε ρ`. -/
structure Weight (ε : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  pos : ∀ y, 0 < ρ y
  deriv_le : ∀ y, |deriv ρ y| ≤ ε * ρ y

/-- Smooth functions with period 1 that are locally constant near both ends of the cylinder. -/
structure IsTest (φ : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  per : ∀ w, φ (w + 1) = φ w
  supp : ∃ N : ℝ, ∀ w : ℂ, N < |w.im| → fderiv ℝ φ w = 0

section strip
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mk_eq (x y : ℝ) : (x : ℂ) + y * I = Complex.measurableEquivRealProd.symm (x, y) := by
  apply Complex.ext <;> simp

omit [NormedSpace ℝ E] in
lemma integrableOn_S {F : ℂ → E} (hF : Continuous F) {N : ℝ} (h0 : ∀ w : ℂ, N < |w.im| → F w = 0) :
    IntegrableOn F S := by
  have hc : IsCompact (uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N) := isCompact_uIcc.reProdIm isCompact_uIcc
  have h1 : IntegrableOn F (uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N) := hF.continuousOn.integrableOn_compact hc
  refine h1.of_forall_sdiff_eq_zero measurableSet_S fun w hw => h0 w ?_
  by_contra h
  apply hw.2
  rw [not_lt, abs_le] at h
  exact ⟨by rw [uIcc_of_le zero_le_one]; exact ⟨hw.1.1, hw.1.2.le⟩,
    by rw [uIcc_of_le (by linarith)]; exact h⟩

/-- Integrals over the strip as iterated integrals. -/
lemma integral_S {F : ℂ → E} (hF : Continuous F) {N : ℝ} (hN : 0 ≤ N)
    (h0 : ∀ w : ℂ, N < |w.im| → F w = 0) :
    ∫ w in S, F w = ∫ y in -N..N, ∫ x in (0:ℝ)..1, F (x + y * I) := by
  have hs : S = Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ univ) := by
    ext w; simp [S, Complex.measurableEquivRealProd_apply]
  have hm : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
  have hc : Continuous fun p : ℝ × ℝ => F (p.1 + p.2 * I) := by fun_prop
  have h1 : ∫ w in S, F w = ∫ p in Ico (0:ℝ) 1 ×ˢ (univ : Set ℝ), F (p.1 + p.2 * I) := by
    rw [hs, ← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine setIntegral_congr_fun ?_ fun w _ => ?_
    · exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod .univ)
    · simp [Complex.measurableEquivRealProd_apply, re_add_im]
  have h2 : ∫ p in Ico (0:ℝ) 1 ×ˢ (univ : Set ℝ), F (p.1 + p.2 * I) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioc (-N) N, F (p.1 + p.2 * I) := by
    have : ∫ p in Ico (0:ℝ) 1 ×ˢ (univ : Set ℝ), F (p.1 + p.2 * I) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Icc (-N) N, F (p.1 + p.2 * I) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ico.prod .univ)
        (Set.prod_mono subset_rfl (subset_univ _))
      intro p hp
      apply h0
      by_contra h
      apply hp.2
      rw [not_lt, abs_le] at h
      exact ⟨hp.1.1, by simpa using h⟩
    rw [this]
    apply setIntegral_congr_set
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (by rfl) Ioc_ae_eq_Icc.symm
  have hi : IntegrableOn (fun p : ℝ × ℝ => F (p.1 + p.2 * I)) (Ico (0:ℝ) 1 ×ˢ Ioc (-N) N)
      (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ioc_subset_Icc_self)
  have h3 : ∫ p in Ico (0:ℝ) 1 ×ˢ Ioc (-N) N, F (p.1 + p.2 * I) ∂(volume.prod volume) =
      ∫ p in Ioc (-N) N ×ˢ Ico (0:ℝ) 1, F (p.2 + p.1 * I) ∂(volume.prod volume) :=
    (setIntegral_prod_swap (Ico (0:ℝ) 1) (Ioc (-N) N) fun p : ℝ × ℝ => F (p.1 + p.2 * I)).symm
  have hi' : IntegrableOn (fun p : ℝ × ℝ => F (p.2 + p.1 * I)) (Ioc (-N) N ×ˢ Ico (0:ℝ) 1)
      (volume.prod volume) := hi.swap
  rw [h1, h2, Measure.volume_eq_prod, h3, setIntegral_prod _ hi', intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
  simp only []
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

end strip

section apriori
variable {φ : ℂ → ℂ} {ε : ℝ} {ρ : ℝ → ℝ}

lemma normsq_wirtinger (φ : ℂ → ℂ) (w : ℂ) :
    ‖Dw φ w‖ ^ 2 - ‖Db φ w‖ ^ 2 = (conj (fderiv ℝ φ w 1) * fderiv ℝ φ w I).im ∧
    ‖fderiv ℝ φ w 1‖ ^ 2 ≤ 2 * (‖Dw φ w‖ ^ 2 + ‖Db φ w‖ ^ 2) := by
  constructor
  · simp only [Dw, Db, Complex.sq_norm, normSq_apply]; simp; ring
  · have : fderiv ℝ φ w 1 = Dw φ w + Db φ w := by simp only [Dw, Db]; ring
    rw [this]
    have h := norm_add_le (Dw φ w) (Db φ w)
    nlinarith [norm_nonneg (Dw φ w + Db φ w), sq_nonneg (‖Dw φ w‖ - ‖Db φ w‖)]

/-- The point `x + iy` for the pair `(y, x)`. -/
noncomputable def pt : ℝ × ℝ →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I

lemma pt_apply (p : ℝ × ℝ) : pt p = p.2 + p.1 * I := by simp [pt]

lemma IsTest.per_fderiv (h : IsTest φ) (w : ℂ) : fderiv ℝ φ (w + 1) = fderiv ℝ φ w := by
  rw [← fderiv_translate]; congr 1; ext z; exact h.per z

/-- The divergence theorem on the cylinder. -/
lemma energy_identity (h : IsTest φ) (hρ : ContDiff ℝ ∞ ρ) {N : ℝ}
    (hN : ∀ w : ℂ, N ≤ |w.im| → fderiv ℝ φ w = 0) (hN0 : 0 ≤ N) :
    ∫ y in -N..N, ∫ x in (0:ℝ)..1, (ρ y * (conj (fderiv ℝ φ (x + y * I) 1) *
        (fderiv ℝ φ (x + y * I) I - fderiv ℝ φ (y * I) I)).im
      + deriv ρ y / 2 * (conj (fderiv ℝ φ (x + y * I) 1) *
        (φ (x + y * I) - φ (y * I))).im) = 0 := by
  set u : ℝ × ℝ → ℂ := fun p => φ (pt p) - φ (p.1 * I) with hu
  set A : ℝ × ℝ → ℂ := fun p => fderiv ℝ φ (pt p) 1 with hA
  set B : ℝ × ℝ → ℂ := fun p => fderiv ℝ φ (pt p) I - fderiv ℝ φ (p.1 * I) I with hB
  have hφ1 := continuous_fderiv_apply' h.smooth 1
  have hφ2 := continuous_fderiv_apply' h.smooth I
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) * I :=
    (ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
  have hus : ContDiff ℝ ∞ u := (h.smooth.comp pt.contDiff).sub (h.smooth.comp hl)
  have hAs : ContDiff ℝ ∞ A := hφ1.comp pt.contDiff
  have hBs : ContDiff ℝ ∞ B := (hφ2.comp pt.contDiff).sub (hφ2.comp hl)
  have hρs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 := hρ.comp contDiff_fst
  have hcj : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => conj (f p) :=
    fun hf => conjCLE.contDiff.comp hf
  have him : ∀ {f : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).im :=
    fun hf => imCLM.contDiff.comp hf
  set f : ℝ × ℝ → ℝ := fun p => ρ p.1 / 2 * (conj (A p) * u p).im with hf
  set g : ℝ × ℝ → ℝ := fun p => ρ p.1 / 2 * (conj (u p) * B p).im with hg
  have hfs : ContDiff ℝ ∞ f := (hρs.div_const _).mul (him ((hcj hAs).mul hus))
  have hgs : ContDiff ℝ ∞ g := (hρs.div_const _).mul (him ((hcj hus).mul hBs))
  have hfd := hfs.differentiable (by simp)
  have hgd := hgs.differentiable (by simp)
  have hφd := h.smooth.differentiable (by simp)
  -- derivatives in the two directions
  have hD2 : ∀ w v, HasFDerivAt (fun z => fderiv ℝ φ z v)
      ((fderiv ℝ (fderiv ℝ φ) w).flip v) w := by
    intro w v
    have h1 : DifferentiableAt ℝ (fderiv ℝ φ) w :=
      ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
    have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v w)
    simpa using this
  have hsymm : ∀ w, fderiv ℝ (fderiv ℝ φ) w I 1 = fderiv ℝ (fderiv ℝ φ) w 1 I := by
    intro w
    exact (h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)) I 1
  have hdiv : ∀ p : ℝ × ℝ, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) =
      ρ p.1 * (conj (A p) * B p).im + deriv ρ p.1 / 2 * (conj (A p) * u p).im := by
    rintro ⟨y, x⟩
    have ly : HasDerivAt (fun t : ℝ => ((t, x) : ℝ × ℝ)) (1, 0) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y x)
    have lx : HasDerivAt (fun t : ℝ => ((y, t) : ℝ × ℝ)) (0, 1) x :=
      (hasDerivAt_const x y).prodMk (hasDerivAt_id x)
    have e1 := ((hfd (y, x)).hasFDerivAt.comp_hasDerivAt y ly)
    have e2 := ((hgd (y, x)).hasFDerivAt.comp_hasDerivAt x lx)
    have py : HasDerivAt (fun t : ℝ => pt (t, x)) I y := by
      have := pt.hasFDerivAt.comp_hasDerivAt y ly
      rwa [show pt ((1, 0) : ℝ × ℝ) = I by simp [pt_apply]] at this
    have px : HasDerivAt (fun t : ℝ => pt (y, t)) 1 x := by
      have := pt.hasFDerivAt.comp_hasDerivAt x lx
      rwa [show pt ((0, 1) : ℝ × ℝ) = 1 by simp [pt_apply]] at this
    have p0 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
      simpa using (ofRealCLM.hasDerivAt (x := y)).mul_const I
    set w := pt (y, x) with hw
    have uy : HasDerivAt (fun t => u (t, x)) (B (y, x)) y :=
      ((hφd w).hasFDerivAt.comp_hasDerivAt y py).sub
        ((hφd (y * I)).hasFDerivAt.comp_hasDerivAt y p0)
    have ux : HasDerivAt (fun t => u (y, t)) (A (y, x)) x :=
      ((hφd w).hasFDerivAt.comp_hasDerivAt x px).sub_const (φ (y * I))
    have Ay : HasDerivAt (fun t => A (t, x)) (fderiv ℝ (fderiv ℝ φ) w I 1) y :=
      by
        have := (hD2 w 1).comp_hasDerivAt (f := fun t : ℝ => pt (t, x)) y py
        exact this
    have Bx : HasDerivAt (fun t => B (y, t)) (fderiv ℝ (fderiv ℝ φ) w 1 I) x :=
      by
        have := ((hD2 w I).comp_hasDerivAt (f := fun t : ℝ => pt (y, t)) x px).sub_const
          (fderiv ℝ φ (y * I) I)
        simpa [hB] using this
    rw [hsymm] at Ay
    set C := fderiv ℝ (fderiv ℝ φ) w 1 I
    have cj : ∀ {k : ℝ → ℂ} {k' : ℂ} {t : ℝ}, HasDerivAt k k' t →
        HasDerivAt (fun s => conj (k s)) (conj k') t := fun hk =>
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ hk
    have im' : ∀ {k : ℝ → ℂ} {k' : ℂ} {t : ℝ}, HasDerivAt k k' t →
        HasDerivAt (fun s => (k s).im) k'.im t := fun hk =>
      imCLM.hasFDerivAt.comp_hasDerivAt _ hk
    have r1 : HasDerivAt ρ (deriv ρ y) y := ((hρ.differentiable (by simp)) y).hasDerivAt
    have d1 := (r1.div_const 2).mul (im' ((cj Ay).mul uy))
    have d2 := (im' ((cj ux).mul Bx)).const_mul (ρ y / 2)
    have q1 := e1.unique d1
    have q2 := e2.unique d2
    rw [q1, q2]
    simp only [Pi.mul_apply, add_im, mul_im, conj_re, conj_im]
    ring
  have key := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) (-N) 0 N 1
    hfs.continuous.continuousOn hgs.continuous.continuousOn
    (fun p _ => (hfd p).hasFDerivAt) (fun p _ => (hgd p).hasFDerivAt) (by
      refine ContinuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
        (Continuous.continuousOn ?_)
      exact ((hfs.continuous_fderiv (by simp)).clm_apply continuous_const).add
        ((hgs.continuous_fderiv (by simp)).clm_apply continuous_const))
  have g0 : ∀ y : ℝ, g (y, 0) = 0 := fun y => by simp [hg, hu, pt_apply]
  have g1 : ∀ y : ℝ, g (y, 1) = 0 := fun y => by
    have : φ (1 + y * I) = φ (y * I) := by rw [add_comm]; exact h.per _
    simp [hg, hu, pt_apply, this]
  have f0 : ∀ y x : ℝ, |y| = N → f (y, x) = 0 := fun y x hy => by
    have : fderiv ℝ φ (pt (y, x)) = 0 := hN _ (by simp [pt_apply, hy])
    simp [hf, hA, this]
  simp only [hdiv, g0, g1, f0 N _ (abs_of_nonneg hN0), f0 (-N) _ (by rw [abs_neg, abs_of_nonneg hN0]),
    intervalIntegral.integral_zero, sub_zero, add_zero] at key
  simpa only [hA, hB, hu, pt_apply] using key

lemma IsTest.integral_x (h : IsTest φ) (y : ℝ) :
    ∫ x in (0:ℝ)..1, fderiv ℝ φ (x + y * I) 1 = 0 := by
  have hd := h.smooth.differentiable (by simp)
  have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => φ (t + y * I)) (fderiv ℝ φ (x + y * I) 1) x := by
    intro x
    exact (hd (x + y * I)).hasFDerivAt.comp_hasDerivAt x
      ((ofRealCLM.hasDerivAt (x := x)).add_const (y * I))
  have hc : Continuous fun x : ℝ => fderiv ℝ φ (x + y * I) 1 :=
    (continuous_fderiv_apply' h.smooth 1).continuous.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x) (hc.intervalIntegrable _ _)]
  have := h.per (y * I)
  simp [add_comm (1:ℂ), this]

/-- Poincaré's inequality on a horizontal line. -/
lemma IsTest.poincare (h : IsTest φ) (y : ℝ) :
    |∫ x in (0:ℝ)..1, (conj (fderiv ℝ φ (x + y * I) 1) * (φ (x + y * I) - φ (y * I))).im| ≤
      ∫ x in (0:ℝ)..1, ‖fderiv ℝ φ (x + y * I) 1‖ ^ 2 := by
  have hd := h.smooth.differentiable (by simp)
  have hφc := h.smooth.continuous
  set a : ℝ → ℂ := fun x => fderiv ℝ φ (x + y * I) 1 with ha
  have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => φ (t + y * I)) (a x) x := by
    intro x
    exact (hd (x + y * I)).hasFDerivAt.comp_hasDerivAt x
      ((ofRealCLM.hasDerivAt (x := x)).add_const (y * I))
  have hc : Continuous a :=
    (continuous_fderiv_apply' h.smooth 1).continuous.comp (by fun_prop)
  set J := ∫ x in (0:ℝ)..1, ‖a x‖ with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun x _ => norm_nonneg _
  have h2 : ∀ x ∈ Icc (0:ℝ) 1, ‖φ (x + y * I) - φ (y * I)‖ ≤ J := by
    intro x hx
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x)
      (hc.intervalIntegrable 0 x)
    simp only [ofReal_zero, zero_add] at this
    rw [← this]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ => norm_nonneg _) (hc.norm.intervalIntegrable _ _)
  have h3 : ∫ x in (0:ℝ)..1, ‖a x‖ * J = J ^ 2 := by
    rw [intervalIntegral.integral_mul_const]; ring
  have h4 : J ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖a x‖ ^ 2 := by
    have : 0 ≤ ∫ x in (0:ℝ)..1, (‖a x‖ - J) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
    have e : ∫ x in (0:ℝ)..1, (‖a x‖ - J) ^ 2 = (∫ x in (0:ℝ)..1, ‖a x‖ ^ 2) - J ^ 2 := by
      have : ∀ x, (‖a x‖ - J) ^ 2 = ‖a x‖ ^ 2 - 2 * J * ‖a x‖ + J ^ 2 := fun x => by ring
      simp only [this]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · simp [← hJ]; ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    linarith
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_trans ?_ h4)
  rw [← h3]
  have hc2 : Continuous fun x : ℝ => (conj (a x) * (φ (x + y * I) - φ (y * I))).im :=
    continuous_im.comp ((continuous_conj.comp hc).mul
      ((hφc.comp (by fun_prop)).sub continuous_const))
  refine intervalIntegral.integral_mono_on zero_le_one
    (hc2.norm.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (h2 x hx) (norm_nonneg _)

/-- The weighted energy estimate. -/
theorem apriori (h : IsTest φ) (W : Weight ε ρ) :
    (1 - ε) * ∫ w in S, ρ w.im * ‖Dw φ w‖ ^ 2 ≤ (1 + ε) * ∫ w in S, ρ w.im * ‖Db φ w‖ ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := h.supp
  set N := max N₀ 0 + 1 with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hN : ∀ w : ℂ, N ≤ |w.im| → fderiv ℝ φ w = 0 := fun w hw =>
    hN₀ w (by have := le_max_left N₀ 0; linarith)
  have c1 := (continuous_fderiv_apply' h.smooth 1).continuous
  have c2 := (continuous_fderiv_apply' h.smooth I).continuous
  have cw := (contDiff_Dw h.smooth).continuous
  have cb := (contDiff_Db h.smooth).continuous
  have cρ := W.smooth.continuous
  have cρ' : Continuous (deriv ρ) := W.smooth.continuous_deriv (by simp)
  have cφ := h.smooth.continuous
  have z1 : ∀ w : ℂ, N < |w.im| → Dw φ w = 0 := fun w hw => by simp [Dw, hN w hw.le]
  have z2 : ∀ w : ℂ, N < |w.im| → Db φ w = 0 := fun w hw => by simp [Db, hN w hw.le]
  have i1 : IntegrableOn (fun w : ℂ => ρ w.im * ‖Dw φ w‖ ^ 2) S :=
    integrableOn_S (N := N) (by fun_prop) fun w hw => by simp [z1 w hw]
  have i2 : IntegrableOn (fun w : ℂ => ρ w.im * ‖Db φ w‖ ^ 2) S :=
    integrableOn_S (N := N) (by fun_prop) fun w hw => by simp [z2 w hw]
  rw [← sub_nonpos, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i1.const_mul _) (i2.const_mul _),
    integral_S (N := N) (by fun_prop) hN0 fun w hw => by simp [z1 w hw, z2 w hw]]
  refine le_trans ?_ (energy_identity h W.smooth hN hN0).le
  apply intervalIntegral.integral_mono_on (by linarith)
  · apply Continuous.intervalIntegrable
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
  · apply Continuous.intervalIntegrable
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
  intro y _
  have him : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
  simp only [him]
  -- everything on one horizontal line
  have ii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun hf => hf.intervalIntegrable _ _
  have e0 : ∫ x in (0:ℝ)..1, (conj (fderiv ℝ φ (x + y * I) 1) * fderiv ℝ φ (y * I) I).im = 0 := by
    have hI := h.integral_x y
    have : ∀ x : ℝ, (conj (fderiv ℝ φ (x + y * I) 1) * fderiv ℝ φ (y * I) I).im =
        (imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (fderiv ℝ φ (y * I) I)).comp
          (conjCLE : ℂ →L[ℝ] ℂ))) (fderiv ℝ φ (x + y * I) 1) := fun x => by
      simp; ring
    simp only [this]
    rw [ContinuousLinearMap.intervalIntegral_comp_comm, hI, map_zero]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hP := (abs_le.1 (h.poincare y)).1
  have hP' := (abs_le.1 (h.poincare y)).2
  set P := ∫ x in (0:ℝ)..1, (conj (fderiv ℝ φ (x + y * I) 1) * (φ (x + y * I) - φ (y * I))).im
  set Q := ∫ x in (0:ℝ)..1, ‖fderiv ℝ φ (x + y * I) 1‖ ^ 2 with hQ
  set X := ∫ x in (0:ℝ)..1, ‖Dw φ (x + y * I)‖ ^ 2 with hX
  set Y := ∫ x in (0:ℝ)..1, ‖Db φ (x + y * I)‖ ^ 2 with hY
  have hQ' : Q ≤ 2 * (X + Y) := by
    rw [hX, hY, ← intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop))
      fun x _ => (normsq_wirtinger φ _).2
  have hXY : X - Y = ∫ x in (0:ℝ)..1,
      (conj (fderiv ℝ φ (x + y * I) 1) * fderiv ℝ φ (x + y * I) I).im := by
    rw [hX, hY, ← intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
    exact intervalIntegral.integral_congr fun x _ => (normsq_wirtinger φ _).1
  have hR : ∫ x in (0:ℝ)..1, (ρ y * (conj (fderiv ℝ φ (x + y * I) 1) *
        (fderiv ℝ φ (x + y * I) I - fderiv ℝ φ (y * I) I)).im
      + deriv ρ y / 2 * (conj (fderiv ℝ φ (x + y * I) 1) *
        (φ (x + y * I) - φ (y * I))).im) = ρ y * (X - Y) + deriv ρ y / 2 * P := by
    rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hXY]
    congr 2
    simp only [mul_sub, sub_im]
    rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop)), e0, sub_zero]
  have hL : ∫ x in (0:ℝ)..1, ((1 - ε) * (ρ y * ‖Dw φ (x + y * I)‖ ^ 2) -
      (1 + ε) * (ρ y * ‖Db φ (x + y * I)‖ ^ 2)) = (1 - ε) * (ρ y * X) - (1 + ε) * (ρ y * Y) := by
    rw [intervalIntegral.integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul]; rfl
  rw [hR]
  refine hL.le.trans ?_
  have hd := W.deriv_le y
  have hρ := W.pos y
  have hQ0 : 0 ≤ Q := intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hDP : |deriv ρ y * P| ≤ ε * ρ y * Q := by
    rw [abs_mul]
    exact mul_le_mul hd (h.poincare y) (abs_nonneg _) ((abs_nonneg _).trans hd)
  have hερ : 0 ≤ ε * ρ y := (abs_nonneg _).trans hd
  have h5 := (abs_le.1 hDP).1
  have h6 : ε * ρ y * Q ≤ ε * ρ y * (2 * (X + Y)) := mul_le_mul_of_nonneg_left hQ' hερ
  nlinarith

end apriori

end Shishikura
