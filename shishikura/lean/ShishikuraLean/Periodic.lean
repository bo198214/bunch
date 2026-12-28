import ShishikuraLean.Solver

/-!
# Periodic functions, periodization of test functions, and gluing of local representatives
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Shishikura

/-- The point of the strip `S` that differs from `w` by an integer. -/
noncomputable def fold (w : ℂ) : ℂ := w - (⌊w.re⌋ : ℤ)

lemma fold_mem (w : ℂ) : fold w ∈ S := by
  simp only [fold, S, mem_ofPred_eq, sub_re, intCast_re]
  exact ⟨by linarith [Int.floor_le w.re], by linarith [Int.lt_floor_add_one w.re]⟩

lemma fold_of_mem {w : ℂ} (h : w ∈ S) : fold w = w := by
  have : ⌊w.re⌋ = 0 := Int.floor_eq_zero_iff.2 h
  simp [fold, this]

lemma fold_add_int (w : ℂ) (n : ℤ) : fold (w + n) = fold w := by
  simp [fold]

lemma fold_add_one (w : ℂ) : fold (w + 1) = fold w := by
  simpa using fold_add_int w 1

@[simp] lemma fold_im (w : ℂ) : (fold w).im = w.im := by simp [fold]

lemma measurable_fold : Measurable fold := by
  unfold fold
  exact measurable_id.sub ((measurable_of_countable (fun n : ℤ => (n : ℂ))).comp
    (Int.measurable_floor.comp measurable_re))

/-- A function with period 1 is invariant under integers. -/
lemma per_int {α : Type*} {f : ℂ → α} (h : ∀ w, f (w + 1) = f w) (w : ℂ) (n : ℤ) :
    f (w + n) = f w := by
  have h1 : Function.Periodic f 1 := h
  have := h1.int_mul n w
  simpa using this

lemma per_fold {α : Type*} {f : ℂ → α} (h : ∀ w, f (w + 1) = f w) (w : ℂ) : f (fold w) = f w := by
  have := per_int h w (-⌊w.re⌋)
  simpa [fold, sub_eq_add_neg] using this

/-- The strip `n ≤ Re w < n + 1`. -/
def Sn (n : ℤ) : Set ℂ := {w | ⌊w.re⌋ = n}

lemma measurableSet_Sn (n : ℤ) : MeasurableSet (Sn n) :=
  (Int.measurable_floor.comp measurable_re) (measurableSet_singleton n)

lemma preimage_Sn (n : ℤ) : (fun w : ℂ => w + n) ⁻¹' Sn n = S := by
  ext w
  simp only [Sn, S, mem_preimage, mem_ofPred_eq, add_re, intCast_re, Int.floor_add_intCast]
  rw [add_eq_right, Int.floor_eq_zero_iff]; rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma setIntegral_Sn (F : ℂ → E) (n : ℤ) : ∫ w in Sn n, F w = ∫ w in S, F (w + n) := by
  rw [← preimage_Sn n]
  exact ((measurePreserving_add_right volume (n : ℂ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) F _).symm

omit [NormedSpace ℝ E] in
lemma integrableOn_Sn (F : ℂ → E) (n : ℤ) (T : Set ℂ) :
    IntegrableOn F (Sn n ∩ T) ↔
      IntegrableOn (fun w => F (w + n)) (S ∩ (fun w : ℂ => w + n) ⁻¹' T) := by
  rw [← preimage_Sn n, ← preimage_inter]
  exact ((measurePreserving_add_right volume (n : ℂ)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _)).symm

/-- The integral over the plane is a finite sum of integrals over the strip. -/
lemma integral_plane {F : ℂ → E} (hF : Integrable F) (J : Finset ℤ)
    (hJ : ∀ w, ⌊w.re⌋ ∉ J → F w = 0) : ∫ w, F w = ∑ n ∈ J, ∫ w in S, F (w + n) := by
  have h1 : ∫ w, F w = ∫ w in ⋃ n ∈ J, Sn n, F w := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero .univ (subset_univ _) fun w hw => ?_
    apply hJ
    intro h
    exact hw.2 (mem_iUnion₂.2 ⟨_, h, rfl⟩)
  rw [h1, integral_biUnion_finset _ (fun n _ => measurableSet_Sn n) ?_
    (fun n _ => hF.integrableOn)]
  · simp only [setIntegral_Sn]
  · intro n _ m _ hnm
    exact disjoint_left.2 fun w (h1 : _ = _) (h2 : _ = _) => hnm (h1.symm.trans h2)

omit [NormedSpace ℝ E] in
lemma locallyIntegrable_fold {r : ℂ → E}
    (hr : ∀ N : ℝ, IntegrableOn r (S ∩ {w | |w.im| ≤ N})) :
    LocallyIntegrable fun w => r (fold w) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : K ⊆ ⋃ n ∈ Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1), (Sn n ∩ {w | |w.im| ≤ R}) := by
    intro w hw
    have h1 : ‖w‖ ≤ R := by simpa using hR hw
    have h2 := (abs_re_le_norm w).trans h1
    have h3 := (abs_im_le_norm w).trans h1
    refine mem_iUnion₂.2 ⟨⌊w.re⌋, ?_, rfl, h3⟩
    rw [abs_le] at h2
    have h4 := Int.le_ceil R
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · have : ((⌊w.re⌋ : ℤ) : ℝ) ≤ (⌈R⌉ + 1 : ℤ) := by
        push_cast; linarith [Int.floor_le w.re]
      exact_mod_cast this
  refine IntegrableOn.mono_set ?_ hsub
  rw [integrableOn_finset_iUnion]
  intro n _
  rw [integrableOn_Sn]
  have : (S ∩ (fun w : ℂ => w + n) ⁻¹' {w | |w.im| ≤ R}) = S ∩ {w | |w.im| ≤ R} := by
    ext w; simp
  rw [this]
  refine (hr R).congr_fun (fun w hw => ?_) (measurableSet_S.inter ?_)
  · simp only [fold_add_int, fold_of_mem hw.1]
  · exact measurableSet_le (measurable_im.abs) measurable_const

end

/-- The periodization of a compactly supported function. -/
noncomputable def periodize (χ : ℂ → ℂ) (w : ℂ) : ℂ := ∑ᶠ n : ℤ, χ (w + n)

/-- The integers needed for the periodization near the strip. -/
lemma exists_window {χ : ℂ → ℂ} (hχ : HasCompactSupport χ) :
    ∃ M : ℤ, ∀ w : ℂ, χ w ≠ 0 → |w.re| < M := by
  obtain ⟨R, hR⟩ := hχ.isBounded.subset_closedBall 0
  refine ⟨⌈R⌉ + 1, fun w hw => ?_⟩
  have h1 : ‖w‖ ≤ R := by simpa using hR (subset_tsupport _ hw)
  have := (abs_re_le_norm w).trans h1
  push_cast
  linarith [Int.le_ceil R]

lemma periodize_eq {χ : ℂ → ℂ} {M : ℤ} (hM : ∀ w : ℂ, χ w ≠ 0 → |w.re| < M) (K : ℤ) {w : ℂ}
    (hw : |w.re| < K) : periodize χ w = ∑ n ∈ Finset.Icc (-(M + K)) (M + K), χ (w + n) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  have h1 := hM _ hn
  simp only [add_re, intCast_re] at h1
  rw [abs_lt] at h1 hw
  rw [Finset.coe_Icc, mem_Icc]
  constructor
  · have : ((-(M + K) : ℤ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ ((M + K : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma eventually_periodize {χ : ℂ → ℂ} {M : ℤ} (hM : ∀ w : ℂ, χ w ≠ 0 → |w.re| < M) (K : ℤ)
    {w : ℂ} (hw : |w.re| < K) :
    periodize χ =ᶠ[𝓝 w] fun w => ∑ n ∈ Finset.Icc (-(M + K)) (M + K), χ (w + n) := by
  have : {w : ℂ | |w.re| < K} ∈ 𝓝 w :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hw
  filter_upwards [this] with z hz using periodize_eq hM K hz

lemma isTest_periodize {χ : ℂ → ℂ} (hs : ContDiff ℝ ∞ χ) (hχ : HasCompactSupport χ) :
    IsTest (periodize χ) := by
  obtain ⟨M, hM⟩ := exists_window hχ
  have hK : ∀ w : ℂ, |w.re| < ((⌈|w.re|⌉ + 1 : ℤ) : ℝ) := fun w => by
    push_cast; linarith [Int.le_ceil |w.re|]
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, fun w => ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (eventually_periodize hM _ (hK w))
    exact (ContDiff.sum fun n _ => hs.comp (contDiff_id.add contDiff_const)).contDiffAt
  · unfold periodize
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun n : ℤ => χ (w + n))]
    congr 1; ext n
    simp only [Equiv.coe_addRight]; push_cast; congr 1; ring
  · obtain ⟨R, hR⟩ := hχ.isBounded.subset_closedBall 0
    refine ⟨R, fun w hw => ?_⟩
    have : periodize χ =ᶠ[𝓝 w] fun _ => 0 := by
      have : {w : ℂ | R < |w.im|} ∈ 𝓝 w := (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hw
      filter_upwards [this] with z hz
      unfold periodize
      rw [← finsum_zero (α := ℤ)]
      congr 1; ext n
      by_contra h
      have h1 : ‖z + n‖ ≤ R := by simpa using hR (subset_tsupport _ h)
      have h2 := (abs_im_le_norm _).trans h1
      simp only [add_im, intCast_im, add_zero] at h2
      exact absurd hz (not_lt.2 h2)
    rw [this.fderiv_eq]; simp

lemma wirtinger_sum {ι : Type*} (J : Finset ι) {f : ι → ℂ → ℂ} {w : ℂ}
    (hf : ∀ i ∈ J, DifferentiableAt ℝ (f i) w) :
    Dw (fun z => ∑ i ∈ J, f i z) w = ∑ i ∈ J, Dw (f i) w ∧
    Db (fun z => ∑ i ∈ J, f i z) w = ∑ i ∈ J, Db (f i) w := by
  have h : fderiv ℝ (fun z => ∑ i ∈ J, f i z) w = ∑ i ∈ J, fderiv ℝ (f i) w := fderiv_fun_sum hf
  simp only [Dw, Db, h, _root_.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div, and_self]

/-- Unfolding: the integral of a periodic function against `Dχ`, `D = ∂` or `D = ∂̄`. -/
lemma integral_unfold_aux {D : (ℂ → ℂ) → ℂ → ℂ} {r : ℂ → ℂ} (hr : ∀ N : ℝ, IntegrableOn r (S ∩ {w | |w.im| ≤ N}))
    {χ : ℂ → ℂ} (hχ : HasCompactSupport χ) (hc : Continuous (D χ))
    (hDt : tsupport (D χ) ⊆ tsupport χ) (hDcongr : ∀ {f g : ℂ → ℂ} {w : ℂ}, f =ᶠ[𝓝 w] g → D f w = D g w)
    (hDsum : ∀ (J : Finset ℤ) (w : ℂ), D (fun z => ∑ n ∈ J, χ (z + n)) w = ∑ n ∈ J, D χ (w + n)) :
    ∫ w, r (fold w) * D χ w = ∫ w in S, r w * D (periodize χ) w := by
  obtain ⟨M, hM⟩ := exists_window hχ
  have hDs : HasCompactSupport (D χ) := hχ.mono' ((subset_tsupport _).trans hDt)
  have hint : Integrable fun w => r (fold w) * D χ w := by
    have := (locallyIntegrable_fold hr).integrable_smul_left_of_hasCompactSupport hc hDs
    simpa [mul_comm] using this
  have hts : ∀ w ∈ tsupport χ, |w.re| ≤ M := by
    have hcl : IsClosed {w : ℂ | |w.re| ≤ M} := isClosed_le (by fun_prop) (by fun_prop)
    exact fun w hw => closure_minimal (fun z hz => (hM z hz).le) hcl hw
  rw [integral_plane hint (Finset.Icc (-(M + 2)) (M + 2)) ?_]
  · rw [← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_S fun w hw => ?_
      have hw2 : |w.re| < ((2 : ℤ) : ℝ) := by
        rw [abs_lt]; push_cast; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp only [fold_add_int, fold_of_mem hw]
      rw [hDcongr (eventually_periodize hM 2 hw2), hDsum, Finset.mul_sum]
    · intro n _
      have h1 : Integrable fun w : ℂ => r (fold (w + n)) * D χ (w + n) := hint.comp_add_right _
      exact h1.integrableOn
  · intro w hw
    rw [show D χ w = 0 from ?_, mul_zero]
    by_contra h
    have h1 := hts w (hDt (subset_tsupport _ h))
    apply hw
    rw [abs_le] at h1
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · have : ((⌊w.re⌋ : ℤ) : ℝ) ≤ (M + 2 : ℤ) := by
        push_cast; linarith [Int.floor_le w.re]
      exact_mod_cast this

lemma integral_unfold {r : ℂ → ℂ} (hr : ∀ N : ℝ, IntegrableOn r (S ∩ {w | |w.im| ≤ N}))
    {χ : ℂ → ℂ} (hs : ContDiff ℝ ∞ χ) (hχ : HasCompactSupport χ) :
    ∫ w, r (fold w) * Db χ w = ∫ w in S, r w * Db (periodize χ) w :=
  integral_unfold_aux hr hχ (contDiff_Db hs).continuous (tsupport_Db χ) Db_congr fun J w => by
    rw [(wirtinger_sum J (f := fun (n : ℤ) z => χ (z + n)) fun n _ => ((hs.differentiable (by simp)).comp (by fun_prop)) w).2]
    simp only [Db_translate]

lemma integral_unfold' {r : ℂ → ℂ} (hr : ∀ N : ℝ, IntegrableOn r (S ∩ {w | |w.im| ≤ N}))
    {χ : ℂ → ℂ} (hs : ContDiff ℝ ∞ χ) (hχ : HasCompactSupport χ) :
    ∫ w, r (fold w) * Dw χ w = ∫ w in S, r w * Dw (periodize χ) w :=
  integral_unfold_aux hr hχ (contDiff_Dw hs).continuous (tsupport_Dw χ) Dw_congr fun J w => by
    rw [(wirtinger_sum J (f := fun (n : ℤ) z => χ (z + n)) fun n _ => ((hs.differentiable (by simp)).comp (by fun_prop)) w).1]
    simp only [Dw_translate]

/-- Local continuous representatives fit together. -/
lemma patch {g : ℂ → ℂ} (h : ∀ z, ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ H : ℂ → ℂ, ContinuousOn H U ∧
      ∀ᵐ t, t ∈ U → g t = H t) :
    ∃ G : ℂ → ℂ, (∀ᵐ t, g t = G t) ∧ ∀ (U : Set ℂ) (H : ℂ → ℂ), IsOpen U → ContinuousOn H U →
      (∀ᵐ t, t ∈ U → g t = H t) → EqOn G H U := by
  choose U hUo hzU H hHc hH using h
  have key : ∀ (V : Set ℂ) (K : ℂ → ℂ), IsOpen V → ContinuousOn K V →
      (∀ᵐ t, t ∈ V → g t = K t) → EqOn (fun z => H z z) K V := by
    intro V K hV hK hgK z hz
    have ho := (hUo z).inter hV
    have : EqOn (H z) K (U z ∩ V) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho ((hHc z).mono inter_subset_left)
        (hK.mono inter_subset_right)
      rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
      filter_upwards [hH z, hgK] with t h1 h2 ht
      rw [← h1 ht.1, h2 ht.2]
    exact this ⟨hzU z, hz⟩
  refine ⟨fun z => H z z, ?_, key⟩
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds fun z => (hUo z).mem_nhds (hzU z)
  have := (ae_ball_iff hTc).2 fun z _ => hH z
  filter_upwards [this] with t ht
  obtain ⟨z, hz, htz⟩ := mem_iUnion₂.1 (hT ▸ mem_univ t)
  exact (ht z hz htz).trans (key (U z) (H z) (hUo z) (hHc z) (hH z) htz).symm

end Shishikura
