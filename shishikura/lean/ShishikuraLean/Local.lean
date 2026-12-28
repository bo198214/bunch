import ShishikuraLean.Weyl
import ShishikuraLean.Chart

/-!
# Local regularity

A weakly closed form `A dw + B dw̄` with `B = μ A + f` is locally the differential of a smooth
function, if `f = ∂̄q - μ ∂q` with a smooth function `q`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- Integration by parts: the form `dφ` is weakly closed. -/
lemma ibp {φ χ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ w, (Dw φ w * Db χ w - Db φ w * Dw χ w) = 0 := by
  have hφd := hφ.differentiable (by simp)
  have key : ∀ v v' : ℂ, ∫ w, fderiv ℝ φ w v * fderiv ℝ χ w v' =
      -∫ w, φ w * fderiv ℝ (fderiv ℝ χ) w v v' := by
    intro v v'
    have hg : ContDiff ℝ ∞ fun w => fderiv ℝ χ w v' := continuous_fderiv_apply' hχ v'
    have hgc : HasCompactSupport fun w => fderiv ℝ χ w v' := by
      refine hc.mono' fun w hw => ?_
      by_contra h
      exact hw (by simp [fderiv_of_notMem_tsupport ℝ h])
    have hD : ∀ w, fderiv ℝ (fun w => fderiv ℝ χ w v') w v = fderiv ℝ (fderiv ℝ χ) w v v' := by
      intro w
      have h1 : DifferentiableAt ℝ (fderiv ℝ χ) w :=
        ((hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w
      have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v' w)
      rw [this.fderiv]; simp
    have hg'c : HasCompactSupport fun w => fderiv ℝ (fun w => fderiv ℝ χ w v') w v := by
      refine hgc.mono' fun w hw => ?_
      by_contra h
      exact hw (by simp [fderiv_of_notMem_tsupport ℝ h])
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
      (f := φ) (g := fun w => fderiv ℝ χ w v') (v := v) ?_ ?_ ?_
      (fun w _ => hφd w) (fun w _ => hg.differentiable (by simp) w)
    · simp only [hD] at h
      rw [h, neg_neg]
    · exact ((continuous_fderiv_apply' hφ v).continuous.mul
        hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    · exact (hφ.continuous.mul
        (continuous_fderiv_apply' hg v).continuous).integrable_of_hasCompactSupport hg'c.mul_left
    · exact (hφ.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hi : ∀ v v' : ℂ, Integrable fun w => fderiv ℝ φ w v * fderiv ℝ χ w v' := by
    intro v v'
    refine ((continuous_fderiv_apply' hφ v).continuous.mul
      (continuous_fderiv_apply' hχ v').continuous).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.mul_left (hc.mono' fun w hw => ?_)
    by_contra h
    exact hw (by simp [fderiv_of_notMem_tsupport ℝ h])
  have h1 : ∀ w, Dw φ w * Db χ w - Db φ w * Dw χ w =
      I / 2 * (fderiv ℝ φ w 1 * fderiv ℝ χ w I - fderiv ℝ φ w I * fderiv ℝ χ w 1) := by
    intro w; simp only [Dw, Db]; ring
  simp only [h1]
  rw [integral_const_mul, integral_sub (hi 1 I) (hi I 1), key, key]
  have hsymm : ∀ w, fderiv ℝ (fderiv ℝ χ) w 1 I = fderiv ℝ (fderiv ℝ χ) w I 1 := fun w =>
    (hχ.contDiffAt.isSymmSndFDerivAt (by simp)) 1 I
  simp [hsymm]

/-- Weakly closed forms. -/
def WeakClosed (A B : ℂ → ℂ) : Prop :=
  ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∫ w, (A w * Db χ w - B w * Dw χ w) = 0

/-- A smooth function near a point extends to a smooth function on the plane. -/
lemma extend_smooth {q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O) {z : ℂ}
    (hz : z ∈ O) : ∃ Q : ℂ → ℂ, ContDiff ℝ ∞ Q ∧ ∃ r > 0, ball z r ⊆ O ∧ EqOn Q q (ball z r) := by
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO z hz
  let θ : ContDiffBump z := ⟨R / 4, R / 2, by positivity, by linarith⟩
  refine ⟨fun w => (θ w : ℂ) * q w, ?_, R / 4, by positivity,
    (ball_subset_ball (by linarith)).trans hRO, fun w hw => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ O
    · exact (ofRealCLM.contDiff.comp θ.contDiff).contDiffAt.mul (hq.contDiffAt (hO.mem_nhds hw))
    · have h1 : w ∉ tsupport (θ : ℂ → ℝ) := by
        rw [θ.tsupport_eq]
        exact fun h => hw (hRO (closedBall_subset_ball (by simp only [θ]; linarith) h))
      have : (fun w => (θ w : ℂ) * q w) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with t ht
        simp [ht]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · have := θ.one_of_mem_closedBall (x := w) (ball_subset_closedBall hw)
    simp [this]

variable {μ : ℂ → ℂ} {k : ℝ}

/-- The coefficient `A` in a chart: `(A/∂e) ∘ e⁻¹` on the image of a disk. -/
noncomputable def push (e : OpenPartialHomeomorph ℂ ℂ) (A : ℂ → ℂ) (D : Set ℂ) : ℂ → ℂ :=
  (e '' D).indicator fun y => A (e.symm y) / Dw e (e.symm y)

section chart
variable {e : OpenPartialHomeomorph ℂ ℂ}

lemma IsChart.hasFDerivAt (he : IsChart μ e) {w : ℂ} (hw : w ∈ e.source) :
    HasFDerivAt e (lin (Dw e w) (Db e w)) w :=
  hasFDerivAt_lin ((he.smooth.contDiffAt (e.open_source.mem_nhds hw)).differentiableAt (by simp))

lemma IsChart.det (B : Beltrami μ k) (he : IsChart μ e) {w : ℂ} (hw : w ∈ e.source) :
    |(lin (Dw e w) (Db e w)).det| = ‖Dw e w‖ ^ 2 - ‖Db e w‖ ^ 2 := by
  rw [det_lin, abs_of_pos]
  have := B.lt (he.ne w hw) (he.eq w hw)
  exact sub_pos.2 (pow_lt_pow_left₀ this (norm_nonneg _) two_ne_zero)

lemma continuousOn_aux {a b : ℂ → ℂ} {K : Set ℂ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (h0 : ∀ w ∈ K, a w ≠ 0) :
    ContinuousOn (fun w => ((‖a w‖ ^ 2 - ‖b w‖ ^ 2 : ℝ) : ℂ) / a w) K := by
  have h1 : ContinuousOn (fun w => ‖a w‖ ^ 2 - ‖b w‖ ^ 2) K :=
    (ha.norm.pow 2).sub (hb.norm.pow 2)
  have h2 : ContinuousOn (fun w => ((‖a w‖ ^ 2 - ‖b w‖ ^ 2 : ℝ) : ℂ)) K :=
    continuous_ofReal.comp_continuousOn h1
  exact h2.div₀ ha h0

lemma push_integrable (B : Beltrami μ k) (he : IsChart μ e) {A : ℂ → ℂ} (hA : LocallyIntegrable A)
    {z : ℂ} {R : ℝ} (hRe : closedBall z R ⊆ e.source) : Integrable (push e A (ball z R)) := by
  have hDe : ball z R ⊆ e.source := ball_subset_closedBall.trans hRe
  have hcfd : ContinuousOn (fderiv ℝ e) e.source :=
    he.smooth.continuousOn_fderiv_of_isOpen e.open_source (by simp)
  have hcw : ContinuousOn (Dw e) e.source := by
    unfold Dw
    exact ((hcfd.clm_apply continuousOn_const).sub
      (continuousOn_const.mul (hcfd.clm_apply continuousOn_const))).div_const _
  have hcb : ContinuousOn (Db e) e.source := by
    unfold Db
    exact ((hcfd.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hcfd.clm_apply continuousOn_const))).div_const _
  have hTo : IsOpen (e '' ball z R) := e.isOpen_image_of_subset_source isOpen_ball hDe
  have hDf : ∀ w ∈ ball z R, HasFDerivWithinAt e (lin (Dw e w) (Db e w)) (ball z R) w :=
    fun w hw => (he.hasFDerivAt (hDe hw)).hasFDerivWithinAt
  rw [push, integrable_indicator_iff hTo.measurableSet,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball hDf
      (e.injOn.mono hDe)]
  have hc : ContinuousOn (fun w => ((‖Dw e w‖ ^ 2 - ‖Db e w‖ ^ 2 : ℝ) : ℂ) / Dw e w)
      (closedBall z R) := by
    exact continuousOn_aux (hcw.mono hRe) (hcb.mono hRe) fun w hw => he.ne w (hRe hw)
  have h1 := (hA.integrableOn_isCompact (isCompact_closedBall z R)).continuousOn_mul hc
    (isCompact_closedBall z R)
  refine (h1.mono_set ball_subset_closedBall).congr_fun (fun w hw => ?_) measurableSet_ball
  simp only [he.det B (hDe hw), e.left_inv (hDe hw), real_smul]
  ring

lemma push_weakHol (B : Beltrami μ k) (he : IsChart μ e) {A A' : ℂ → ℂ} (hcl : WeakClosed A A')
    {z : ℂ} {R : ℝ} (hDe : ball z R ⊆ e.source)
    (hAA : ∀ᵐ w, w ∈ ball z R → A' w = μ w * A w) {U : Set ℂ} (hUT : U ⊆ e '' ball z R) :
    WeakHol (push e A (ball z R)) U := by
  set D := ball z R with hD
  set T := e '' D with hT
  have hTo : IsOpen T := e.isOpen_image_of_subset_source isOpen_ball hDe
  have hTt : T ⊆ e.target := by rintro _ ⟨w, hw, rfl⟩; exact e.map_source (hDe hw)
  have hinj : InjOn e D := e.injOn.mono hDe
  have hDf : ∀ w ∈ D, HasFDerivWithinAt e (lin (Dw e w) (Db e w)) D w := fun w hw =>
    (he.hasFDerivAt (hDe hw)).hasFDerivWithinAt
  intro X hX hXc hXs
  set K := e.symm '' tsupport X with hK
  have hXT : tsupport X ⊆ T := hXs.trans hUT
  have hKc : IsCompact K := hXc.isCompact.image_of_continuousOn
    (e.continuousOn_symm.mono (hXT.trans hTt))
  have hKD : K ⊆ D := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hXT hy
    rwa [e.left_inv (hDe hw)]
  set χ : ℂ → ℂ := D.indicator (X ∘ e) with hχ
  have hχD : EqOn χ (X ∘ e) D := fun w hw => indicator_of_mem hw _
  have hχ0 : ∀ w, w ∉ K → χ w = 0 := by
    intro w hw
    by_cases h : w ∈ D
    · rw [hχD h, Function.comp_apply]
      by_contra h0
      exact hw ⟨e w, subset_tsupport _ h0, e.left_inv (hDe h)⟩
    · exact indicator_of_notMem h _
  have hχc : HasCompactSupport χ := HasCompactSupport.intro hKc hχ0
  have hχs : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases h : w ∈ D
    · have h1 : ContDiffAt ℝ ∞ (X ∘ e) w := hX.contDiffAt.comp w
        (he.smooth.contDiffAt (e.open_source.mem_nhds (hDe h)))
      exact h1.congr_of_eventuallyEq (hχD.eventuallyEq_of_mem (isOpen_ball.mem_nhds h))
    · have h1 : Kᶜ ∈ 𝓝 w := hKc.isClosed.isOpen_compl.mem_nhds fun h' => h (hKD h')
      exact contDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_of_mem h1 fun t ht => hχ0 t ht)
  have h0 := hcl χ hχs hχc
  have hts : tsupport χ ⊆ D := (closure_minimal (fun w hw => by
    by_contra h; exact hw (hχ0 w h)) hKc.isClosed).trans hKD
  have h2 : ∫ w, (A w * Db χ w - A' w * Dw χ w) = ∫ w in D, (A w * Db χ w - A' w * Dw χ w) := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero .univ (subset_univ _) fun w hw => ?_
    have hw' : w ∉ tsupport χ := fun h => hw.2 (hts h)
    simp [Dw, Db, fderiv_of_notMem_tsupport ℝ hw']
  have h3 : ∫ y, push e A D y * Db X y =
      ∫ y in T, A (e.symm y) / Dw e (e.symm y) * Db X y := by
    rw [← integral_indicator hTo.measurableSet]
    congr 1; ext y
    by_cases hy : y ∈ T
    · simp [push, ← hT, hy]
    · simp [push, ← hT, hy]
  rw [h3, hT, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hDf hinj,
    ← h0, h2]
  refine setIntegral_congr_ae measurableSet_ball ?_
  filter_upwards [hAA] with w hw hwD
  have hwe := hDe hwD
  have hev := hχD.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwD)
  obtain ⟨e1, e2⟩ := wirtinger_comp (f := X) (g := e) (w := w)
    (hX.differentiable (by simp) _) (he.hasFDerivAt hwe).differentiableAt
  rw [hw hwD, Dw_congr hev, Db_congr hev, e1, e2, he.det B hwe]
  simp only [e.left_inv hwe, real_smul]
  have ha := he.ne w hwe
  have hb := he.eq w hwe
  have n1 := Complex.mul_conj' (Dw e w)
  have n2 := Complex.mul_conj' (Db e w)
  push_cast
  rw [← n1, ← n2]
  have : A w / Dw e w * Dw e w = A w := div_mul_cancel₀ _ ha
  rw [hb]
  field_simp
  ring

end chart

/-- The homogeneous case. -/
lemma local_hol (B : Beltrami μ k) {A A' : ℂ → ℂ} (hA : LocallyIntegrable A)
    (hcl : WeakClosed A A') {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hAA : ∀ᵐ w, w ∈ ball z s → A' w = μ w * A w) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ ball z s ∧ ∃ v, IsSol μ v W ∧ ∀ᵐ w, w ∈ W → A w = Dw v w := by
  obtain ⟨e, he, hze, hes⟩ := B.exists_chart z (ball_mem_nhds z hs)
  obtain ⟨R, hR, hRe⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.open_source.mem_nhds hze)
  have hDe : ball z R ⊆ e.source := ball_subset_closedBall.trans hRe
  have hTo : IsOpen (e '' ball z R) := e.isOpen_image_of_subset_source isOpen_ball hDe
  have hTt : e '' ball z R ⊆ e.target := by
    rintro _ ⟨w, hw, rfl⟩; exact e.map_source (hDe hw)
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hTo _ (mem_image_of_mem e (mem_ball_self hR))
  obtain ⟨g, hg, hGg⟩ := weyl (push_integrable B he hA hRe).locallyIntegrable hr
    (push_weakHol B he hcl hDe (hAA.mono fun w hw h => hw (hes (hDe h))) hrT)
  set Q := ball (e z) (r / 4) with hQ
  have hQT : Q ⊆ e '' ball z R := (ball_subset_ball (by linarith)).trans hrT
  obtain ⟨P, hP⟩ := hg.isExactOn_ball
  set W := ball z R ∩ e ⁻¹' Q with hW
  have hWo : IsOpen W := by
    have := e.isOpen_inter_preimage (s := Q) isOpen_ball
    have h2 : W = ball z R ∩ (e.source ∩ e ⁻¹' Q) := by
      ext w; exact ⟨fun h => ⟨h.1, hDe h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h2]; exact isOpen_ball.inter this
  have hWe : W ⊆ e.source := fun w hw => hDe hw.1
  have hPd : DifferentiableOn ℂ P Q := fun y hy => (hP y hy).differentiableAt.differentiableWithinAt
  refine ⟨W, hWo, ⟨mem_ball_self hR, (mem_ball_self (by linarith) : e z ∈ ball (e z) (r / 4))⟩, hWe.trans hes, P ∘ e,
    (he.isSol.comp e.open_source isOpen_ball hPd).mono fun w hw => ⟨hWe hw, hw.2⟩, ?_⟩
  -- transfer of the null set
  have hnull : volume {y | y ∈ Q ∧ push e A (ball z R) y ≠ g y} = 0 := by
    have : {y | y ∈ Q ∧ push e A (ball z R) y ≠ g y} = {y | ¬(y ∈ Q → push e A (ball z R) y = g y)} := by ext; simp
    rw [this]; exact hGg
  have hnull' : volume (e.symm '' {y | y ∈ Q ∧ push e A (ball z R) y ≠ g y}) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ hnull
    exact fun y hy => ((he.symm.contDiffAt (e.open_target.mem_nhds
      (hTt (hQT hy.1)))).differentiableAt (by simp)).differentiableWithinAt
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull'] with w hw hwW
  have h1 : push e A (ball z R) (e w) = g (e w) := by
    by_contra h
    exact hw ⟨e w, ⟨hwW.2, h⟩, e.left_inv (hWe hwW)⟩
  rw [push, indicator_of_mem (hQT hwW.2)] at h1
  simp only [e.left_inv (hWe hwW)] at h1
  have hP1 := (hP (e w) hwW.2).lin
  have h2 := (wirtinger_comp (f := P) (g := e) hP1.differentiableAt
    (he.hasFDerivAt (hWe hwW)).differentiableAt).1
  rw [h2, hP1.wirtinger.1, hP1.wirtinger.2, ← h1, div_mul_cancel₀ _ (he.ne w (hWe hwW))]
  ring

/-- **Local regularity.** -/
theorem local_exact (B : Beltrami μ k) {A A' f : ℂ → ℂ} (hA : LocallyIntegrable A)
    (hA' : LocallyIntegrable A') (hcl : WeakClosed A A') (hAA : ∀ᵐ w, A' w = μ w * A w + f w)
    {z : ℂ} {O : Set ℂ} (hO : IsOpen O) (hz : z ∈ O) {q : ℂ → ℂ} (hq : ContDiffOn ℝ ∞ q O)
    (hf : ∀ w ∈ O, Db q w - μ w * Dw q w = f w) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ ∃ v, ContDiffOn ℝ ∞ v W ∧
      (∀ᵐ w, w ∈ W → A w = Dw v w) ∧ ∀ᵐ w, w ∈ W → A' w = Db v w := by
  obtain ⟨Q, hQ, s, hs, hsO, hQq⟩ := extend_smooth hO hq hz
  have c1 := (contDiff_Dw hQ).continuous
  have c2 := (contDiff_Db hQ).continuous
  have hQd := hQ.differentiable (by simp)
  have hcl' : WeakClosed (fun w => A w - Dw Q w) (fun w => A' w - Db Q w) := by
    intro χ hχ hc
    have d1 : HasCompactSupport (Db χ) := hc.mono' ((subset_tsupport _).trans (tsupport_Db χ))
    have d2 : HasCompactSupport (Dw χ) := hc.mono' ((subset_tsupport _).trans (tsupport_Dw χ))
    have m1 := (contDiff_Db hχ).continuous
    have m2 := (contDiff_Dw hχ).continuous
    have i1 : Integrable fun w => A w * Db χ w := by
      simpa [mul_comm] using hA.integrable_smul_left_of_hasCompactSupport m1 d1
    have i2 : Integrable fun w => A' w * Dw χ w := by
      simpa [mul_comm] using hA'.integrable_smul_left_of_hasCompactSupport m2 d2
    have i3 : Integrable fun w => Dw Q w * Db χ w - Db Q w * Dw χ w :=
      ((c1.mul m1).integrable_of_hasCompactSupport d1.mul_left).sub
        ((c2.mul m2).integrable_of_hasCompactSupport d2.mul_left)
    have h1 : ∀ w, (A w - Dw Q w) * Db χ w - (A' w - Db Q w) * Dw χ w =
        (A w * Db χ w - A' w * Dw χ w) - (Dw Q w * Db χ w - Db Q w * Dw χ w) := fun w => by ring
    simp only [h1]
    have i4 : Integrable fun w => A w * Db χ w - A' w * Dw χ w := i1.sub i2
    rw [integral_sub i4 i3, hcl χ hχ hc, ibp hQ hχ hc, sub_zero]
  obtain ⟨W, hW, hzW, hWs, v, hv, hvA⟩ := local_hol B (hA.sub c1.locallyIntegrable) hcl' hs (by
    filter_upwards [hAA] with w hw hws
    have hev := hQq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hws)
    have := hf w (hsO hws)
    rw [Pi.sub_apply, hw, Dw_congr hev, Db_congr hev, ← this]; ring)
  refine ⟨W, hW, hzW, fun w => v w + Q w, hv.smooth.add hQ.contDiffOn, ?_, ?_⟩
  · filter_upwards [hvA] with w hw hwW
    rw [(wirtinger_add (hv.diffAt hW hwW) (hQd w)).1, ← hw hwW, Pi.sub_apply]; ring
  · filter_upwards [hvA, hAA] with w hw hw2 hwW
    have hws := hWs hwW
    have hev := hQq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hws)
    have h1 := hf w (hsO hws)
    rw [(wirtinger_add (hv.diffAt hW hwW) (hQd w)).2, hv.eq w hwW, ← hw hwW, Pi.sub_apply, hw2,
      ← h1, Dw_congr hev, Db_congr hev]; ring

end Shishikura
