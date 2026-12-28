import ShishikuraLean.Basic

/-!
# Local solutions of the Beltrami equation

`Beltrami μ k`: a coefficient with period `1`, `|μ| ≤ k < 1`, such that `∂̄H = μ ∂H` has a local
solution with `∂H ≠ 0` at each point. Such local solutions are used as charts: other solutions are
holomorphic in these charts.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- A Beltrami coefficient on the cylinder with local solutions. -/
structure Beltrami (μ : ℂ → ℂ) (k : ℝ) : Prop where
  per : ∀ w, μ (w + 1) = μ w
  cont : Continuous μ
  k_nonneg : 0 ≤ k
  k_lt : k < 1
  bound : ∀ w, ‖μ w‖ ≤ k
  chart : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H O ∧
    ∀ w ∈ O, Dw H w ≠ 0 ∧ Db H w = μ w * Dw H w

/-- Smooth solutions of the Beltrami equation. -/
structure IsSol (μ v : ℂ → ℂ) (O : Set ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ v O
  eq : ∀ w ∈ O, Db v w = μ w * Dw v w

/-- A chart: a local diffeomorphism that solves the Beltrami equation. -/
structure IsChart (μ : ℂ → ℂ) (e : OpenPartialHomeomorph ℂ ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ e e.source
  symm : ContDiffOn ℝ ∞ e.symm e.target
  ne : ∀ w ∈ e.source, Dw e w ≠ 0
  eq : ∀ w ∈ e.source, Db e w = μ w * Dw e w

variable {μ : ℂ → ℂ} {k : ℝ}

/-- The inverse of `v ↦ a v + b v̄` for `|a| ≠ |b|`. -/
noncomputable def linEquiv (a b : ℂ) (h : ‖b‖ ^ 2 ≠ ‖a‖ ^ 2) : ℂ ≃L[ℝ] ℂ :=
  have h0 : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 h.symm
  have ha := Complex.mul_conj' a
  have hb := Complex.mul_conj' b
  ContinuousLinearEquiv.ofContinuousLinearMap (lin a b)
    (lin (conj a / (‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ)) (-b / (‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ)))
    (by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, lin_apply, map_add,
        map_mul, conj_conj, map_div₀, map_neg, conj_ofReal]
      field_simp
      push_cast
      linear_combination v * ha - v * hb)
    (by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, lin_apply, map_add,
        map_mul, conj_conj]
      field_simp
      push_cast
      linear_combination v * ha - v * hb)

lemma linEquiv_coe (a b : ℂ) (h : ‖b‖ ^ 2 ≠ ‖a‖ ^ 2) :
    (linEquiv a b h : ℂ →L[ℝ] ℂ) = lin a b := rfl

lemma Beltrami.lt (B : Beltrami μ k) {a b w : ℂ} (ha : a ≠ 0) (h : b = μ w * a) : ‖b‖ < ‖a‖ := by
  rw [h, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 ha) ((B.bound w).trans_lt B.k_lt)

lemma Beltrami.sq_ne (B : Beltrami μ k) {a b w : ℂ} (ha : a ≠ 0) (h : b = μ w * a) :
    ‖b‖ ^ 2 ≠ ‖a‖ ^ 2 :=
  (pow_lt_pow_left₀ (B.lt ha h) (norm_nonneg _) two_ne_zero).ne

theorem Beltrami.exists_chart (B : Beltrami μ k) (z : ℂ) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∃ e, IsChart μ e ∧ z ∈ e.source ∧ e.source ⊆ U := by
  obtain ⟨O, hO, hz, H, hH, hHe⟩ := B.chart z
  have hHa : ∀ w ∈ O, ContDiffAt ℝ ∞ H w := fun w hw => hH.contDiffAt (hO.mem_nhds hw)
  have hd : ∀ w ∈ O, DifferentiableAt ℝ H w := fun w hw => (hHa w hw).differentiableAt (by simp)
  have hne : ∀ w ∈ O, ‖Db H w‖ ^ 2 ≠ ‖Dw H w‖ ^ 2 := fun w hw =>
    B.sq_ne (hHe w hw).1 (hHe w hw).2
  have hf : ∀ w (hw : w ∈ O), HasFDerivAt H (linEquiv _ _ (hne w hw) : ℂ →L[ℝ] ℂ) w :=
    fun w hw => by rw [linEquiv_coe]; exact hasFDerivAt_lin (hd w hw)
  let e₀ := (hHa z hz).toOpenPartialHomeomorph H (hf z hz) (by simp)
  have he₀ : ⇑e₀ = H := (hHa z hz).toOpenPartialHomeomorph_coe (hf z hz) (by simp)
  have hz₀ : z ∈ e₀.source := (hHa z hz).mem_toOpenPartialHomeomorph_source (hf z hz) (by simp)
  set V := O ∩ interior U with hV
  have hVo : IsOpen V := hO.inter isOpen_interior
  let e := e₀.restr V
  have he : ⇑e = H := by simp [e, he₀]
  have hes : e.source = e₀.source ∩ V := by simp [e, hVo.interior_eq]
  have hsO : e.source ⊆ O := by rw [hes]; exact fun w hw => hw.2.1
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [he]; exact hH.mono hsO
  · intro y hy
    have hw : e.symm y ∈ O := hsO (e.map_target hy)
    refine (e.contDiffAt_symm hy (f₀' := linEquiv _ _ (hne _ hw)) ?_ ?_).contDiffWithinAt
    · rw [he]; exact hf _ hw
    · rw [he]; exact hHa _ hw
  · rw [he]; exact fun w hw => (hHe w (hsO hw)).1
  · rw [he]; exact fun w hw => (hHe w (hsO hw)).2
  · rw [hes]; exact ⟨hz₀, hz, mem_interior_iff_mem_nhds.2 hU⟩
  · rw [hes]; exact fun w hw => interior_subset hw.2.2

lemma IsSol.mono {v : ℂ → ℂ} {O O' : Set ℂ} (h : IsSol μ v O) (hO : O' ⊆ O) : IsSol μ v O' :=
  ⟨h.smooth.mono hO, fun w hw => h.eq w (hO hw)⟩

lemma IsSol.contDiffAt {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O) {w : ℂ}
    (hw : w ∈ O) : ContDiffAt ℝ ∞ v w := h.smooth.contDiffAt (hO.mem_nhds hw)

lemma IsSol.diffAt {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O) {w : ℂ}
    (hw : w ∈ O) : DifferentiableAt ℝ v w := (h.contDiffAt hO hw).differentiableAt (by simp)

lemma IsSol.congr {v v' : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O)
    (he : EqOn v' v O) : IsSol μ v' O := by
  refine ⟨h.smooth.congr he, fun w hw => ?_⟩
  have := he.eventuallyEq_of_mem (hO.mem_nhds hw)
  rw [Db_congr this, Dw_congr this, h.eq w hw]

/-- Being a solution is a local property. -/
lemma isSol_of_local {v : ℂ → ℂ} {O : Set ℂ}
    (h : ∀ w ∈ O, ∃ O', IsOpen O' ∧ w ∈ O' ∧ IsSol μ v O') : IsSol μ v O := by
  constructor
  · intro w hw
    obtain ⟨O', hO', hw', h'⟩ := h w hw
    exact (h'.contDiffAt hO' hw').contDiffWithinAt
  · intro w hw
    obtain ⟨O', hO', hw', h'⟩ := h w hw
    exact h'.eq w hw'

/-- Holomorphic functions of solutions are solutions. -/
lemma IsSol.comp {v V : ℂ → ℂ} {O T : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O) (hT : IsOpen T)
    (hV : DifferentiableOn ℂ V T) : IsSol μ (V ∘ v) (O ∩ v ⁻¹' T) := by
  have hVs : ContDiffOn ℝ ∞ V T := (hV.contDiffOn hT).restrict_scalars ℝ
  refine ⟨hVs.comp (h.smooth.mono inter_subset_left) fun w hw => hw.2, fun w hw => ?_⟩
  have h1 : DifferentiableAt ℝ V (v w) := (hVs.contDiffAt (hT.mem_nhds hw.2)).differentiableAt
    (by simp)
  have h2 : Db V (v w) = 0 :=
    (differentiableAt_iff_Db h1).1 (hV.differentiableAt (hT.mem_nhds hw.2))
  obtain ⟨e1, e2⟩ := wirtinger_comp h1 (h.diffAt hO hw.1)
  rw [e1, e2, h2, h.eq w hw.1]; ring

/-- Solutions are holomorphic in charts. -/
lemma IsChart.hol {e : OpenPartialHomeomorph ℂ ℂ} (he : IsChart μ e) (B : Beltrami μ k)
    {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O) :
    DifferentiableOn ℂ (v ∘ e.symm) (e.target ∩ e.symm ⁻¹' O) := by
  intro y hy
  apply DifferentiableAt.differentiableWithinAt
  set w := e.symm y with hw
  have hws : w ∈ e.source := e.map_target hy.1
  have hsd : DifferentiableAt ℝ e.symm y :=
    (he.symm.contDiffAt (e.open_target.mem_nhds hy.1)).differentiableAt (by simp)
  have hvd : DifferentiableAt ℝ (v ∘ e.symm) y := (h.diffAt hO hy.2).comp y hsd
  have hed : DifferentiableAt ℝ e w :=
    (he.smooth.contDiffAt (e.open_source.mem_nhds hws)).differentiableAt (by simp)
  rw [differentiableAt_iff_Db hvd]
  have hew : e w = y := e.right_inv hy.1
  have hcong : (v ∘ e.symm) ∘ e =ᶠ[𝓝 w] v := by
    filter_upwards [e.open_source.mem_nhds hws] with z hz
    simp [e.left_inv hz]
  obtain ⟨e1, e2⟩ := wirtinger_comp (f := v ∘ e.symm) (g := e) (w := w) (by rw [hew]; exact hvd) hed
  rw [Dw_congr hcong, hew] at e1
  rw [Db_congr hcong, hew] at e2
  have h3 := h.eq w hy.2
  rw [e1, e2, he.eq w hws] at h3
  have ha := he.ne w hws
  set a := Dw e w
  set b := Db (v ∘ e.symm) y
  have h4 : b * (conj a * (1 - μ w * conj (μ w))) = 0 := by
    rw [map_mul] at h3; linear_combination h3
  have h5 : 1 - μ w * conj (μ w) ≠ 0 := by
    rw [Complex.mul_conj', sub_ne_zero]
    have h6 := (B.bound w).trans_lt B.k_lt
    have h7 : ‖μ w‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) h6 two_ne_zero
    exact_mod_cast h7.ne'
  simpa [ha, h5] using h4

lemma IsChart.isSol {e : OpenPartialHomeomorph ℂ ℂ} (he : IsChart μ e) : IsSol μ e e.source :=
  ⟨he.smooth, he.eq⟩

/-- A function that is holomorphic in a chart is a solution. -/
lemma IsChart.sol_of_hol {e : OpenPartialHomeomorph ℂ ℂ} (he : IsChart μ e)
    {v : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (h : DifferentiableOn ℂ (v ∘ e.symm) (e.target ∩ e.symm ⁻¹' O)) :
    IsSol μ v (e.source ∩ O) := by
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.isOpen_inter_preimage_symm hO
  have h1 := he.isSol.comp e.open_source hT h
  have hsub : e.source ∩ O ⊆ e.source ∩ e ⁻¹' (e.target ∩ e.symm ⁻¹' O) := fun w hw =>
    ⟨hw.1, e.map_source hw.1, by rw [mem_preimage, e.left_inv hw.1]; exact hw.2⟩
  exact (h1.mono hsub).congr (e.open_source.inter hO) fun w hw => by simp [e.left_inv hw.1]

lemma IsSol.add {u v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ u O) (h' : IsSol μ v O) (hO : IsOpen O) :
    IsSol μ (fun w => u w + v w) O := by
  refine ⟨h.smooth.add h'.smooth, fun w hw => ?_⟩
  obtain ⟨e1, e2⟩ := wirtinger_add (h.diffAt hO hw) (h'.diffAt hO hw)
  rw [e1, e2, h.eq w hw, h'.eq w hw]; ring

lemma IsSol.mul {u v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ u O) (h' : IsSol μ v O) (hO : IsOpen O) :
    IsSol μ (fun w => u w * v w) O := by
  refine ⟨h.smooth.mul h'.smooth, fun w hw => ?_⟩
  obtain ⟨e1, e2⟩ := wirtinger_mul (h.diffAt hO hw) (h'.diffAt hO hw)
  rw [e1, e2, h.eq w hw, h'.eq w hw]; ring

lemma isSol_const (c : ℂ) (O : Set ℂ) : IsSol μ (fun _ => c) O :=
  ⟨contDiffOn_const, fun w _ => by simp [wirtinger_const]⟩

lemma IsSol.sub_const {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O) (c : ℂ) :
    IsSol μ (fun w => v w - c) O := by
  simpa [sub_eq_add_neg] using h.add (isSol_const (-c) O) hO

lemma IsSol.inv {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) (hO : IsOpen O)
    (h0 : ∀ w ∈ O, v w ≠ 0) : IsSol μ (fun w => (v w)⁻¹) O :=
  (h.comp hO isOpen_compl_singleton (V := fun z => z⁻¹) (T := {0}ᶜ)
    (differentiableOn_inv)).mono fun w hw => ⟨hw, h0 w hw⟩

lemma IsSol.translate {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O) {a : ℂ}
    (ha : ∀ w, μ (w + a) = μ w) : IsSol μ (fun w => v (w + a)) ((fun w => w + a) ⁻¹' O) := by
  refine ⟨h.smooth.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hw, fun w hw => ?_⟩
  rw [Dw_translate, Db_translate, h.eq _ hw, ha]

end Shishikura
