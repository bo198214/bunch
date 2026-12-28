import ShishikuraLean.Basic

/-!
# Weyl's lemma for `∂̄`

A locally integrable function `g` with `∫ g ∂̄φ = 0` for all test functions `φ` supported in a disk
is almost everywhere equal to a holomorphic function on a smaller disk.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Convolution Real

namespace Shishikura

/-- Polar coordinates. -/
noncomputable def pol (p : ℝ × ℝ) : ℂ := p.1 * (Real.cos p.2 + Real.sin p.2 * I)

lemma continuous_pol : Continuous pol := by unfold pol; fun_prop

lemma norm_pol (p : ℝ × ℝ) : ‖pol p‖ = |p.1| := by
  rw [pol, ← Complex.polarCoord_symm_apply, Complex.norm_polarCoord_symm]

lemma integral_circle {f : ℂ → ℂ} {z : ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball z R)) :
    ∫ θ in Ioo (-π) π, f (z - pol (r, θ)) = (2 * π : ℝ) • f z := by
  have h1 : Real.circleAverage f z (-r) = f z := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    refine hf.mono ?_
    rw [abs_neg, abs_of_pos hr, closure_ball _ hr.ne']
    exact closedBall_subset_ball hrR
  rw [Real.circleAverage_def, inv_smul_eq_iff₀ (by positivity)] at h1
  rw [← h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hp : Function.Periodic (fun θ => f (circleMap z (-r) θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap z (-r) θ]
  have := hp.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  rw [← this]
  congr 1
  ext θ
  congr 1
  rw [pol, circleMap, Complex.exp_mul_I]
  push_cast; ring

lemma integral_polar (F : ℂ → ℂ) {s : ℝ} (hs : ∀ t, s < ‖t‖ → F t = 0) :
    ∫ t, F t = ∫ p in Ioc 0 s ×ˢ Ioo (-π) π, p.1 • F (pol p) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have : ∀ p, Complex.polarCoord.symm p = pol p := fun p => by
    rw [Complex.polarCoord_symm_apply, pol]
  simp only [this]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Ioo)
    (Set.prod_mono (fun x (hx : x ∈ Ioc 0 s) => hx.1) subset_rfl)
  intro p hp
  have h1 : 0 < p.1 := hp.1.1
  have h2 : s < p.1 := by
    by_contra h
    exact hp.2 ⟨⟨h1, not_lt.1 h⟩, hp.1.2⟩
  change p.1 • F (pol p) = 0
  rw [hs _ (by rwa [norm_pol, abs_of_pos h1]), smul_zero]

/-- Mean value property with a radial weight. -/
lemma integral_radial {κ : ℝ → ℝ} (hκc : Continuous κ) {s : ℝ} (hκ : ∀ r, s < r → κ r = 0)
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hs : s < R) (hf : DifferentiableOn ℂ f (ball z R)) :
    ∫ t, κ ‖t‖ • f (z - t) = (∫ t : ℂ, κ ‖t‖) • f z := by
  have key : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z R) →
      ∫ t, κ ‖t‖ • g (z - t) = (∫ r in Ioc 0 s, r * κ r) • ((2 * π : ℝ) • g z) := by
    intro g hg
    rw [integral_polar (s := s) _ fun t ht => by rw [hκ _ ht, zero_smul]]
    have hc : IntegrableOn (fun p : ℝ × ℝ => p.1 • (κ ‖pol p‖ • g (z - pol p)))
        (Ioc 0 s ×ˢ Ioo (-π) π) (volume.prod volume) := by
      refine IntegrableOn.mono_set (t := Icc 0 s ×ˢ Icc (-π) π) ?_
        (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
      apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hps := continuous_pol
      have h1 : Continuous fun p : ℝ × ℝ => κ ‖pol p‖ := hκc.comp hps.norm
      have h2 : ContinuousOn (fun p : ℝ × ℝ => g (z - pol p)) (Icc 0 s ×ˢ Icc (-π) π) := ?_
      · exact continuous_fst.continuousOn.smul (h1.continuousOn.smul h2)
      refine hg.continuousOn.comp (continuous_const.sub hps).continuousOn ?_
      intro p hp
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_pol, abs_of_nonneg hp.1.1]
      exact hp.1.2.trans_lt hs
    rw [Measure.volume_eq_prod, setIntegral_prod _ hc, ← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [norm_pol, abs_of_pos hr.1]
    rw [integral_smul, integral_smul, integral_circle hr.1 (hr.2.trans_lt hs) hg, smul_smul]
  have h1 := key (fun _ => 1) (differentiableOn_const _)
  rw [integral_smul_const] at h1
  rw [key f hf]
  have h2 : ((∫ t : ℂ, κ ‖t‖ : ℝ) : ℂ) = (∫ r in Ioc 0 s, r * κ r : ℝ) * (2 * π : ℝ) := by
    simpa using h1
  simp only [real_smul, h2]; ring

/-- `g` is weakly holomorphic on the disk `ball z₀ r`. -/
def WeakHol (g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ t, g t * Db φ t = 0

/-- Mollifying a weakly holomorphic function gives a holomorphic function. -/
lemma mollify {g : ℂ → ℂ} (hg : LocallyIntegrable g) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    {s : ℝ} (hs : ∀ t, s < ‖t‖ → η t = 0) {U : Set ℂ} (hw : WeakHol g U) {z : ℂ}
    (hz : closedBall z s ⊆ U) :
    DifferentiableAt ℂ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z := by
  have hsupp : Function.support η ⊆ closedBall 0 s := fun t ht => by
    by_contra h
    exact ht (hs t (by simpa using h))
  have hts : tsupport η ⊆ closedBall 0 s := closure_minimal hsupp isClosed_closedBall
  have hcs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hsupp
  have hd := hcs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hη.of_le (by simp)) hg z
  rw [differentiableAt_iff_Db hd.differentiableAt]
  have hf : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hap : ∀ v : ℂ, fderiv ℝ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z v =
      ∫ t, (fderiv ℝ η (z - t) v : ℂ) * g t := by
    intro v
    rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
    · simp [ContinuousLinearMap.precompL_apply]
    · have := (hcs.fderiv ℝ).convolutionExists_left
        (ContinuousLinearMap.precompL ℂ (ContinuousLinearMap.lsmul ℝ ℝ)) hf hg z
      exact this.integrable_swap
  have hint : ∀ v : ℂ, Integrable fun t => (fderiv ℝ η (z - t) v : ℂ) * g t := by
    intro v
    have hc : Continuous fun t => (fderiv ℝ η (z - t) v : ℂ) := by fun_prop
    have := hg.integrable_smul_left_of_hasCompactSupport hc ?_
    · simpa using this
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z s) ?_
      intro t ht
      have h1 : z - t ∈ closedBall (0 : ℂ) s := by
        apply hts
        by_contra h
        exact ht (by simp [fderiv_of_notMem_tsupport ℝ h])
      simpa [dist_eq_norm, norm_sub_rev] using h1
  set φ : ℂ → ℂ := fun t => (η (z - t) : ℂ) with hφ
  have hφd : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp (hη.comp (contDiff_const.sub contDiff_id))
  have hφs : tsupport φ ⊆ closedBall z s := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have : z - t ∈ closedBall (0 : ℂ) s := hsupp fun h => ht (by simp [hφ, h])
    simpa [dist_eq_norm, norm_sub_rev] using this
  have h0 := hw φ hφd (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z s)
    ((subset_tsupport _).trans hφs)) (hφs.trans hz)
  have hφf : ∀ t v, fderiv ℝ φ t v = -(fderiv ℝ η (z - t) v : ℂ) := by
    intro t v
    have h1 : HasFDerivAt (fun t : ℂ => z - t) (-ContinuousLinearMap.id ℝ ℂ) t :=
      (hasFDerivAt_id t).const_sub z
    have h2 := ofRealCLM.hasFDerivAt.comp t
      (((hη.differentiable (by simp)) (z - t)).hasFDerivAt.comp t h1)
    have h3 : fderiv ℝ φ t = _ := h2.fderiv
    rw [h3]; simp
  rw [Db, hap, hap, ← integral_const_mul, ← integral_add (hint 1) ((hint I).const_mul I),
    ← integral_div]
  rw [← neg_eq_zero, ← integral_neg, ← h0]
  congr 1
  ext t
  rw [Db, hφf, hφf]; ring

lemma convolution_swap3 {a b : ℂ → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) {g : ℂ → ℂ} (hg : LocallyIntegrable g) (t : ℂ) :
    (b ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g)) t =
    (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (b ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g)) t := by
  have key : ∀ {a b : ℂ → ℝ}, Continuous a → HasCompactSupport a → Continuous b →
      HasCompactSupport b →
      ((a ⋆[ContinuousLinearMap.mul ℝ ℝ] b) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) t =
      (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (b ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g)) t := by
    intro a b ha hac hb hbc
    have hgn : LocallyIntegrable fun x => ‖g x‖ := fun x => by
      obtain ⟨s, hs, h⟩ := hg x
      exact ⟨s, hs, h.norm⟩
    have hbn : HasCompactSupport fun x => ‖b x‖ := hbc.norm
    refine convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun x y z => by simp [mul_smul]) ha.aestronglyMeasurable hb.aestronglyMeasurable
      hg.aestronglyMeasurable ?_ ?_ ?_
    · exact Eventually.of_forall fun y => hac.convolutionExists_left _ ha hb.locallyIntegrable y
    · exact Eventually.of_forall fun y => hbn.convolutionExists_left _ hb.norm hgn y
    · refine hac.norm.convolutionExists_left _ ha.norm ?_ t
      exact (hbn.continuous_convolution_left _ hb.norm hgn).locallyIntegrable
  rw [← key hb hbc ha hac, ← key ha hac hb hbc]
  congr 1
  ext x
  rw [← convolution_flip]
  congr 1
  ext; simp

/-- **Weyl's lemma** for the operator `∂̄`. -/
theorem weyl {g : ℂ → ℂ} (hg : LocallyIntegrable g) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : WeakHol g (ball z₀ r)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball z₀ (r / 4)) ∧
      ∀ᵐ t, t ∈ ball z₀ (r / 4) → g t = G t := by
  -- a radial kernel
  set κ₀ : ℝ → ℝ := fun x => Real.smoothTransition (1 - (x / (r / 8)) ^ 2) with hκ₀
  have hκ₀c : Continuous κ₀ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hκ₀s : ∀ x, r / 8 < x → κ₀ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ x / (r / 8) := (one_le_div (by positivity)).2 hx.le
    nlinarith
  have hη₀ : ContDiff ℝ ∞ fun t : ℂ => κ₀ ‖t‖ := by
    have : (fun t : ℂ => κ₀ ‖t‖) =
        fun t : ℂ => Real.smoothTransition (1 - ‖t‖ ^ 2 / (r / 8) ^ 2) := by
      ext t; simp [hκ₀, div_pow]
    rw [this]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  have hpos : 0 < ∫ t : ℂ, κ₀ ‖t‖ := by
    refine (hη₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ?_ ?_ ?_)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / 8)) ?_
      intro t ht
      by_contra h
      exact ht (hκ₀s _ (by simpa using h))
    · exact fun t => Real.smoothTransition.nonneg _
    · simp [hκ₀]
  set c := ∫ t : ℂ, κ₀ ‖t‖
  set κ : ℝ → ℝ := fun x => c⁻¹ * κ₀ x with hκ
  have hκc : Continuous κ := by fun_prop
  have hκs : ∀ x, r / 8 < x → κ x = 0 := fun x hx => by simp [hκ, hκ₀s x hx]
  have hη : ContDiff ℝ ∞ fun t : ℂ => κ ‖t‖ := contDiff_const.mul hη₀
  have hκc' : Continuous fun t : ℂ => κ ‖t‖ := by fun_prop
  have hκ1 : ∫ t : ℂ, κ ‖t‖ = 1 := by
    simp only [hκ]; rw [integral_const_mul]; exact inv_mul_cancel₀ hpos.ne'
  have hκcs : HasCompactSupport fun t : ℂ => κ ‖t‖ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / 8)) fun t ht => by
      by_contra h
      exact ht (hκs _ (by simpa using h))
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
  set G := (fun t : ℂ => κ ‖t‖) ⋆[L] g with hG
  refine ⟨G, fun z hz => (mollify hg hη (s := r / 8) (fun t ht => hκs _ ht) hw
    ?_).differentiableWithinAt, ?_⟩
  · refine closedBall_subset_ball' ?_
    rw [mem_ball] at hz; linarith
  -- a sequence of mollifiers
  let φ : ℕ → ContDiffBump (0 : ℂ) := fun n =>
    ⟨r / 16 / (n + 1), r / 8 / (n + 1), by positivity, by
      gcongr; linarith⟩
  have hφ0 : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (r / 8) |>.comp (tendsto_add_atTop_nat 1)
      |>.congr fun n => by simp [φ]
  have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φ) (K := 2) hφ0 (Eventually.of_forall fun n => by
      simp only [φ]; apply le_of_eq; ring) hg
  filter_upwards [h1] with t ht htb
  have hGc : Continuous G := (hκcs.contDiff_convolution_left L (n := 0)
    (hη.of_le (by simp)) hg).continuous
  have h2 : Tendsto (fun n => ((φ n).normed volume ⋆[L] G) t) atTop (𝓝 (G t)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hφ0 hGc t
  refine tendsto_nhds_unique ht (h2.congr fun n => ?_)
  -- the two mollifications commute, and the radial one does not change holomorphic functions
  have hn : (φ n).rOut ≤ r / 8 := by
    simp only [φ]
    apply div_le_self (by positivity)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hnc : Continuous ((φ n).normed volume : ℂ → ℝ) := (φ n).continuous_normed
  have hncs : HasCompactSupport ((φ n).normed volume : ℂ → ℝ) := (φ n).hasCompactSupport_normed
  set gn := (φ n).normed volume ⋆[L] g with hgn
  have hhol : DifferentiableOn ℂ gn (ball t (r / 4)) := by
    intro z hz
    refine (mollify hg ((φ n).contDiff_normed) (s := r / 8) (fun x hx => ?_) hw
      ?_).differentiableWithinAt
    · have : x ∉ Function.support ((φ n).normed volume : ℂ → ℝ) := by
        rw [(φ n).support_normed_eq]; simp; linarith
      simpa using this
    · refine closedBall_subset_ball' ?_
      rw [mem_ball] at hz htb
      have := dist_triangle z t z₀
      linarith
  have h3 : ((fun t : ℂ => κ ‖t‖) ⋆[L] gn) t = gn t := by
    have := integral_radial hκc hκs (show r / 8 < r / 4 by linarith) hhol
    rw [hκ1, one_smul] at this
    simpa [convolution_def, L] using this
  rw [← h3]
  exact (convolution_swap3 hnc hncs hκc' hκcs hg t).symm

end Shishikura
