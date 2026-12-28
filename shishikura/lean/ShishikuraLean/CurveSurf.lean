import ShishikuraLean.EndMake

/-!
# The glued surface of an admissible curve
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O D : Set ℂ}

/-- A neighborhood of an interior point of the curve on which the gluing works. -/
lemma Adm.exists_nbhd (A : Adm F p q γ γ' O) (R : Rgn F γ D) (hne : ∀ z ∈ O, _root_.deriv F z ≠ 0)
    (s : Sides F γ γ' D) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {W : Set ℂ} (hW : W ∈ 𝓝 (γ t)) :
    ∃ U, IsOpen U ∧ γ t ∈ U ∧ U ⊆ W ∧ (∀ z ∈ U, z ∈ γ '' Ioo 0 1 ∨
      (z ∈ D ∧ F z ∉ D ∧ F z ∉ JC F γ) ∨ (F z ∈ D ∧ z ∉ D ∧ z ∉ JC F γ)) := by
  obtain ⟨a1, a2⟩ := A.arc₁ hne
  have ht' := Ioo_subset_Icc_self ht
  have hFc : ContinuousAt F (γ t) := (A.hasDerivF ht').continuousAt
  have hW' : W ∩ (O ∩ (F ⁻¹' {z | z ∉ γ '' Icc 0 1} ∩ {z | z ∉ (F ∘ γ) '' Icc 0 1})) ∈ 𝓝 (γ t) :=
    inter_mem hW (inter_mem (A.opn.mem_nhds (A.sub ht')) (inter_mem
      (hFc.preimage_mem_nhds (A.locJ.2 t ht)) (A.locJ.1 t ht)))
  obtain ⟨N, b1, b2, b3, b4, b5, b6⟩ := a1.box' R.opn R.cl A.locJ'.1 ht hW'
  -- the sides are free of the curves
  have hJ : ∀ σ : ℝ, σ ≠ 0 → Disjoint (N σ) (JC F γ) := by
    intro σ hσ
    rw [disjoint_left]
    rintro z hz (h | h)
    · exact disjoint_left.1 (b3 σ hσ) hz h
    · exact (b2 σ hz).2.2.2 h
  have hFJ : ∀ σ : ℝ, σ ≠ 0 → Disjoint (F '' N σ) (JC F γ) := by
    intro σ hσ
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h | ⟨u, hu, h⟩)
    · exact (b2 σ hz).2.2.1 h
    · exact disjoint_left.1 (b3 σ hσ) hz ⟨u, hu, A.injF (A.sub hu) (b2 σ hz).2.1 h⟩
  have hFN : ∀ σ : ℝ, IsPreconnected (F '' N σ) := fun σ =>
    (b1 σ).image _ (A.hol.continuousOn.mono fun z hz => (b2 σ hz).2.1)
  -- a point of each side, and its image
  have hpt : ∀ σ : ℝ, σ ≠ 0 →
      ((OnSide (F ∘ γ) (fun t => _root_.deriv F (γ t) * γ' t) D σ t → ∃ z ∈ N σ, F z ∈ D) ∧
      (¬ OnSide (F ∘ γ) (fun t => _root_.deriv F (γ t) * γ' t) D σ t → ∃ z ∈ N σ, F z ∉ D)) := by
    intro σ hσ
    have hγ0 := a1.ne t ht
    have hF0 := hne _ (A.sub ht')
    have e1 := Arc.line_deriv (γ t) (σ * I * γ' t)
    have e2 : HasDerivAt (fun ε : ℝ => F (γ t + ε * (σ * I * γ' t)))
        (_root_.deriv F (γ t) * (σ * I * γ' t)) 0 := by
      have e3 : HasDerivAt F (_root_.deriv F (γ t)) (γ t + ((0:ℝ):ℂ) * (σ * I * γ' t)) := by
        simpa using A.hasDerivF ht'
      exact e3.comp (0:ℝ) e1
    have hpos : 0 < σ * (σ * I * γ' t / γ' t).im := by
      rw [mul_div_cancel_right₀ _ hγ0]
      simpa using mul_self_pos.2 hσ
    have h1 := b5.self_of_nhds σ _ _ e1 (by simp) hpos
    have h2 := a2.robust R.opn R.cl A.locJ'.2 hσ ht e2 (by simp) (by
      rw [mul_div_mul_left _ _ hF0]; exact hpos)
    constructor
    · intro h
      obtain ⟨ε, h3, h4⟩ := (h1.and (h2.1 h)).exists
      exact ⟨_, h3, h4⟩
    · intro h
      obtain ⟨ε, h3, h4⟩ := (h1.and (h2.2 h)).exists
      exact ⟨_, h3, h4⟩
  have hl := b6.self_of_nhds 1 one_ne_zero
  have hr := b6.self_of_nhds (-1) (by norm_num)
  have hlF : F '' N 1 ⊆ D := by
    obtain ⟨z, h1, h2⟩ := (hpt 1 one_ne_zero).1 (s.lF t ht)
    exact (R.sub_or (hFN 1) (hFJ 1 one_ne_zero)).resolve_right fun h =>
      disjoint_left.1 h (mem_image_of_mem F h1) h2
  have hrF : Disjoint (F '' N (-1)) D := by
    obtain ⟨z, h1, h2⟩ := (hpt (-1) (by norm_num)).2 (s.rF t ht)
    exact (R.sub_or (hFN (-1)) (hFJ (-1) (by norm_num))).resolve_left fun h =>
      h2 (h (mem_image_of_mem F h1))
  refine ⟨interior (γ '' Ioo 0 1 ∪ N 1 ∪ N (-1)) ∩ interior W, isOpen_interior.inter isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.2 b4, mem_interior_iff_mem_nhds.2 hW⟩,
    inter_subset_right.trans interior_subset, ?_⟩
  rintro z ⟨hz, -⟩
  rcases interior_subset hz with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨hlF (mem_image_of_mem F h), disjoint_left.1 (hl.2 (s.l t ht)) h,
      disjoint_left.1 (hJ 1 one_ne_zero) h⟩)
  · exact Or.inr (Or.inl ⟨hr.1 (s.r t ht) h, disjoint_left.1 hrF (mem_image_of_mem F h),
      disjoint_left.1 (hFJ (-1) (by norm_num)) (mem_image_of_mem F h)⟩)

/-- **The glued surface.** -/
theorem Adm.exists_surf (A : Adm F p q γ γ' O) (R : Rgn F γ D) (hne : ∀ z ∈ O, _root_.deriv F z ≠ 0)
    (s : Sides F γ γ' D) {H : Set ℂ} (hH : H = (D ∪ JC F γ) \ {p, q}) :
    ∃ V, V ⊆ O ∧ Surf F p q H V ∧ GG F H V = γ '' Ioo 0 1 := by
  set Γ := γ '' Icc 0 1 with hΓ
  set Γ' := (F ∘ γ) '' Icc 0 1 with hΓ'
  have hΓc : IsClosed Γ := (isCompact_Icc.image_of_continuousOn A.contγ).isClosed
  have hΓc' : IsClosed Γ' := (isCompact_Icc.image_of_continuousOn A.contFγ).isClosed
  have hpΓ : p ∈ Γ := ⟨1, Adm.mem01.2, A.at1⟩
  have hqΓ : q ∈ Γ := ⟨0, Adm.mem01.1, A.at0⟩
  have hpΓ' : p ∈ Γ' := ⟨1, Adm.mem01.2, A.Fat1⟩
  have hqΓ' : q ∈ Γ' := ⟨0, Adm.mem01.1, A.Fat0⟩
  set W : Set ℂ := {z | z ∈ O ∧ infDist z Γ < infDist z Γ' ∧ infDist (F z) Γ' < infDist (F z) Γ}
    with hW
  have hWn : ∀ t ∈ Ioo (0:ℝ) 1, W ∈ 𝓝 (γ t) := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hFc : ContinuousAt F (γ t) := (A.hasDerivF ht').continuousAt
    have h1 : γ t ∉ Γ' := (A.locJ.1 t ht).self_of_nhds
    have h2 : F (γ t) ∉ Γ := (A.locJ.2 t ht).self_of_nhds
    have h3 : {z | infDist z Γ < infDist z Γ'} ∈ 𝓝 (γ t) := by
      refine (isOpen_lt (continuous_infDist_pt Γ) (continuous_infDist_pt Γ')).mem_nhds ?_
      show infDist (γ t) Γ < infDist (γ t) Γ'
      rw [infDist_zero_of_mem (mem_image_of_mem γ ht')]
      exact (hΓc'.notMem_iff_infDist_pos ⟨p, hpΓ'⟩).1 h1
    have h4 : F ⁻¹' {z | infDist z Γ' < infDist z Γ} ∈ 𝓝 (γ t) := by
      refine hFc.preimage_mem_nhds ((isOpen_lt (continuous_infDist_pt Γ')
        (continuous_infDist_pt Γ)).mem_nhds ?_)
      show infDist (F (γ t)) Γ' < infDist (F (γ t)) Γ
      rw [infDist_zero_of_mem (show F (γ t) ∈ Γ' from mem_image_of_mem (F ∘ γ) ht')]
      exact (hΓc.notMem_iff_infDist_pos ⟨p, hpΓ⟩).1 h2
    filter_upwards [A.opn.mem_nhds (A.sub ht'), h3, h4] with z a b c using ⟨a, b, c⟩
  have hex := fun t : Ioo (0:ℝ) 1 => A.exists_nbhd R hne s t.2 (hWn t t.2)
  choose U hU1 hU2 hU3 hU4 using hex
  set V := ⋃ t, U t with hV
  have hVW : V ⊆ W := iUnion_subset hU3
  have hVO : V ⊆ O := hVW.trans fun z hz => hz.1
  have hVo : IsOpen V := isOpen_iUnion hU1
  have hV4 : ∀ z ∈ V, z ∈ γ '' Ioo 0 1 ∨ (z ∈ D ∧ F z ∉ D ∧ F z ∉ JC F γ) ∨
      (F z ∈ D ∧ z ∉ D ∧ z ∉ JC F γ) := by
    intro z hz
    obtain ⟨t, ht⟩ := mem_iUnion.1 hz
    exact hU4 t z ht
  have hγV : γ '' Ioo 0 1 ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩; exact mem_iUnion.2 ⟨⟨t, ht⟩, hU2 ⟨t, ht⟩⟩
  have hpV : ∀ x, x ∈ Γ → x ∈ Γ' → x ∉ V ∧ x ∉ F '' V := by
    intro x h1 h2
    constructor
    · intro h
      have := (hVW h).2.1
      rw [infDist_zero_of_mem h1, infDist_zero_of_mem h2] at this
      exact lt_irrefl _ this
    · rintro ⟨y, hy, rfl⟩
      have := (hVW hy).2.2
      rw [infDist_zero_of_mem h1, infDist_zero_of_mem h2] at this
      exact lt_irrefl _ this
  have hpp := hpV p hpΓ hpΓ'
  have hqq := hpV q hqΓ hqΓ'
  have hDpq : ∀ z ∈ D, z ∉ ({p, q} : Set ℂ) := by
    rintro z hz (rfl | h)
    · exact disjoint_left.1 R.disj hz A.pJ
    · rw [mem_singleton_iff] at h
      exact disjoint_left.1 R.disj hz (h ▸ A.qJ)
  have hDH : D ⊆ H := fun z hz => by rw [hH]; exact ⟨Or.inl hz, hDpq z hz⟩
  have hγH : γ '' Ioo 0 1 ⊆ H := by
    intro z hz
    rw [hH]
    refine ⟨Or.inr (Or.inl (image_mono Ioo_subset_Icc_self hz)), ?_⟩
    rintro (rfl | h)
    · exact hpp.1 (hγV hz)
    · rw [mem_singleton_iff] at h; exact hqq.1 (h ▸ hγV hz)
  have hFγH : (F ∘ γ) '' Ioo 0 1 ⊆ H := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 : F (γ t) ∈ F '' V := mem_image_of_mem F (hγV (mem_image_of_mem γ ht))
    rw [hH]
    refine ⟨Or.inr (Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩), ?_⟩
    rintro (h | h)
    · rw [Function.comp_apply] at h; exact hpp.2 (h ▸ h1)
    · rw [mem_singleton_iff, Function.comp_apply] at h; exact hqq.2 (h ▸ h1)
  have hHJ : ∀ z ∈ H, z ∈ D ∪ JC F γ := fun z hz => by rw [hH] at hz; exact hz.1
  have hGG : GG F H V = γ '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases hV4 z h1 with h | ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩
      · exact h
      · exact absurd (hHJ _ h3) (not_or.2 ⟨h4, h5⟩)
      · exact absurd (hHJ _ h2) (not_or.2 ⟨h4, h5⟩)
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hγV (mem_image_of_mem γ ht), hγH (mem_image_of_mem γ ht),
        hFγH (mem_image_of_mem (F ∘ γ) ht)⟩
  have h01 : ∀ t ∈ Icc (0:ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hins : insert p (insert q H) = D ∪ JC F γ := by
    rw [hH]
    ext z
    simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inr A.pJ
      · exact Or.inr A.qJ
      · exact h.1
    · intro h
      by_cases h1 : z = p
      · exact Or.inl h1
      by_cases h2 : z = q
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h, by simp [h1, h2]⟩)
  refine ⟨V, hVO, ?_, hGG⟩
  constructor
  · exact A.pq
  · rw [hins]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset ?_)
      (R.bdd.union A.compact.isBounded)
    rw [closure_union, A.compact.isClosed.closure_eq]
    exact union_subset R.cl subset_union_right
  · rw [hH]; exact fun h => h.2 (by simp)
  · rw [hH]; exact fun h => h.2 (by simp)
  · exact hVo
  · exact A.hol.mono hVO
  · exact fun z hz => hne z (hVO hz)
  · exact A.injF.mono hVO
  · intro z hz h
    have h1 := (hVW hz).2.2
    have h2 := (hVW h).2.1
    linarith
  · intro z hz
    rcases hV4 z hz with h | h | h
    · exact Or.inl (hγH h)
    · exact Or.inl (hDH h.1)
    · exact Or.inr (hDH h.1)
  · intro z hz
    rcases hHJ z hz with h | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl (mem_of_superset (R.opn.mem_nhds h) hDH)
    · right; left
      rw [hH] at hz
      rcases h01 t ht with rfl | rfl | h
      · exact absurd (by rw [A.at0]; simp) hz.2
      · exact absurd (by rw [A.at1]; simp) hz.2
      · exact hγV (mem_image_of_mem γ h)
    · right; right
      rw [hH] at hz
      rcases h01 t ht with rfl | rfl | h
      · exact absurd (by rw [A.Fat0]; simp) hz.2
      · exact absurd (by rw [A.Fat1]; simp) hz.2
      · exact mem_image_of_mem F (hγV (mem_image_of_mem γ h))
  · rw [hGG]
    have h1 : γ '' Ioo 0 1 ⊆ (fun z : ℂ => γ z.re) '' {z : ℂ | z.im = 0 ∧ z.re ∈ Ioo (0:ℝ) 1} := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(t:ℂ), ⟨by simp, by simpa using ht⟩, by simp⟩
    refine measure_mono_null h1 ?_
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ ?_
    · intro z hz
      exact ((A.hasDeriv hz.2).differentiableAt.comp z
        reCLM.differentiableAt).differentiableWithinAt
    · refine measure_mono_null (t := {z : ℂ | z.im = 0}) (fun z hz => hz.1) ?_
      have h2 := Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker imLm) (by
        intro h
        have h3 : I ∈ LinearMap.ker imLm := h ▸ Submodule.mem_top
        rw [LinearMap.mem_ker] at h3
        simp at h3)
      refine measure_mono_null (fun z hz => ?_) h2
      rw [SetLike.mem_coe, LinearMap.mem_ker]; exact hz
  · exact hpp.1
  · exact hqq.1
  · exact hpp.2
  · exact hqq.2
  · rw [hGG]
    refine (closure_minimal (image_mono Ioo_subset_Icc_self) hΓc).trans ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases h01 t ht with rfl | rfl | h
    · right; left; exact A.at0
    · left; exact A.at1
    · right; right; exact hγV (mem_image_of_mem γ h)
  · rw [hGG, ← image_comp]
    refine (closure_minimal (image_mono Ioo_subset_Icc_self) hΓc').trans ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases h01 t ht with rfl | rfl | h
    · right; left; exact A.Fat0
    · left; exact A.Fat1
    · right; right; exact mem_image_of_mem F (hγV (mem_image_of_mem γ h))

end Shishikura
