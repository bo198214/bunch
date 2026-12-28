import ShishikuraLean.Uniform

/-!
# Abel functions from a quasiconformal parametrization

Let `h` be a smooth injective quasiconformal map on the strip `-δ < Re w < 1 + δ` that satisfies
`h (w + 1) = F (h w)` near the line `Re w = 0`. Then `F` has an injective holomorphic Abel function
on the image of `h`. Nothing is assumed about the distance of `F` from a translation.
-/

open Complex Metric Set Filter Topology ComplexConjugate
open scoped ContDiff

namespace Shishikura

/-- The strip around `0 ≤ Re w ≤ 1`. -/
def UU (δ : ℝ) : Set ℂ := {w | -δ < w.re ∧ w.re < 1 + δ}

lemma isOpen_UU (δ : ℝ) : IsOpen (UU δ) :=
  IsOpen.inter (s := {w : ℂ | -δ < w.re}) (t := {w : ℂ | w.re < 1 + δ})
    (isOpen_lt continuous_const continuous_re) (isOpen_lt continuous_re continuous_const)

lemma cont_shift {r : ℂ → ℂ} {c z : ℂ} (h : ContinuousAt r (z + c)) :
    ContinuousAt (fun w => r (w + c)) z :=
  ContinuousAt.comp (f := fun w : ℂ => w + c) h (continuous_add_const c).continuousAt

/-- A quasiconformal parametrization of the region between a curve and its image under `F`. -/
structure Param (F h : ℂ → ℂ) (k δ : ℝ) : Prop where
  k_nonneg : 0 ≤ k
  k_lt : k < 1
  pos : 0 < δ
  le_one : δ ≤ 1
  smooth : ContDiffOn ℝ ∞ h (UU δ)
  inj : InjOn h (UU δ)
  ne : ∀ w ∈ UU δ, Dw h w ≠ 0
  bound : ∀ w ∈ UU δ, ‖Db h w‖ ≤ k * ‖Dw h w‖
  hol : ∀ w : ℂ, |w.re| < δ → DifferentiableAt ℂ F (h w)
  glue : ∀ w : ℂ, |w.re| < δ → h (w + 1) = F (h w)

namespace Param

variable {F h : ℂ → ℂ} {k δ : ℝ} (P : Param F h k δ)
include P

lemma mem_left {w : ℂ} (hw : |w.re| < δ) : w ∈ UU δ :=
  ⟨(abs_lt.1 hw).1, by linarith [(abs_lt.1 hw).2]⟩

lemma mem_right {w : ℂ} (hw : |w.re| < δ) : w + 1 ∈ UU δ := by
  have := abs_lt.1 hw
  exact ⟨by simp; linarith [P.le_one, P.pos], by simp; linarith⟩

lemma diffAt {w : ℂ} (hw : w ∈ UU δ) : DifferentiableAt ℝ h w :=
  (P.smooth.contDiffAt ((isOpen_UU δ).mem_nhds hw)).differentiableAt (by simp)

/-- The dilatation is compatible with the gluing. -/
lemma ratio {w : ℂ} (hw : |w.re| < δ) : Db h (w + 1) / Dw h (w + 1) = Db h w / Dw h w := by
  have h1 : IsOpen {w : ℂ | |w.re| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h2 : (fun z => h (z + 1)) =ᶠ[𝓝 w] F ∘ h := by
    filter_upwards [h1.mem_nhds hw] with z hz using P.glue z hz
  have h3 := (P.hol w hw).hasDerivAt.lin.comp w (hasFDerivAt_lin (P.diffAt (P.mem_left hw)))
  rw [lin_comp] at h3
  have h4 := h3.wirtinger
  have e1 : Dw h (w + 1) = deriv F (h w) * Dw h w := by
    rw [← Dw_translate, Dw_congr h2, h4.1]; ring
  have e2 : Db h (w + 1) = deriv F (h w) * Db h w := by
    rw [← Db_translate, Db_congr h2, h4.2]; ring
  have h5 : deriv F (h w) ≠ 0 := fun h0 =>
    P.ne _ (P.mem_right hw) (by rw [e1, h0, zero_mul])
  rw [e1, e2, mul_div_mul_left _ _ h5]

lemma ratio_fold {w : ℂ} (hw : w ∈ UU δ) :
    Db h (fold w) / Dw h (fold w) = Db h w / Dw h w := by
  obtain ⟨h1, h2⟩ := hw
  have := P.le_one
  rcases lt_or_ge w.re 0 with h0 | h0
  · have hf : ⌊w.re⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have e : fold w = w + 1 := by simp [fold, hf]
    rw [e, P.ratio (abs_lt.2 ⟨h1, by linarith [P.pos]⟩)]
  rcases lt_or_ge w.re 1 with h' | h'
  · rw [fold_of_mem ⟨h0, h'⟩]
  · have hw1 : (w - 1).re = w.re - 1 := by simp
    rcases h'.eq_or_lt with h3 | h3
    all_goals
      have hr := P.ratio (w := w - 1) (abs_lt.2 ⟨by rw [hw1]; linarith [P.pos],
        by rw [hw1]; linarith⟩)
      rw [sub_add_cancel] at hr
      have hf : ⌊w.re⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have e : fold w = w - 1 := by simp [fold, hf]
      rw [e, hr]

/-- The dilatation, continued with period `1`. -/
theorem beltrami : Beltrami (fun w => Db h (fold w) / Dw h (fold w)) k := by
  set μ : ℂ → ℂ := fun w => Db h (fold w) / Dw h (fold w) with hμ
  have hf : ∀ w : ℂ, fold w ∈ UU δ := fun w =>
    ⟨by linarith [(fold_mem w).1, P.pos], by linarith [(fold_mem w).2, P.pos]⟩
  have hper : ∀ w, μ (w + 1) = μ w := fun w => by simp only [hμ, fold_add_one]
  have hmem : ∀ z : ℂ, z ∈ (fun w : ℂ => w + ((-⌊z.re⌋ : ℤ) : ℂ)) ⁻¹' UU δ := fun z => by
    have := hf z
    rw [mem_preimage]; push_cast; rwa [fold, sub_eq_add_neg] at this
  have hop : ∀ z : ℂ, IsOpen ((fun w : ℂ => w + ((-⌊z.re⌋ : ℤ) : ℂ)) ⁻¹' UU δ) := fun z =>
    (isOpen_UU δ).preimage (by fun_prop)
  have hc : ContinuousOn μ (UU δ) := by
    obtain ⟨c1, c2⟩ := continuousOn_wirtinger (isOpen_UU δ) P.smooth
    exact (c2.div₀ c1 P.ne).congr fun w hw => P.ratio_fold hw
  refine ⟨hper, ?_, P.k_nonneg, P.k_lt, fun w => ?_, fun z => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 := cont_shift (hc.continuousAt ((isOpen_UU δ).mem_nhds (hmem z)))
    exact h1.congr (Eventually.of_forall fun w => per_int hper w (-⌊z.re⌋))
  · simp only [hμ]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (P.ne _ (hf w)))]
    exact P.bound _ (hf w)
  · refine ⟨_, hop z, hmem z, fun w => h (w + ((-⌊z.re⌋ : ℤ) : ℂ)), ?_, fun w hw => ?_⟩
    · exact P.smooth.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hw
    · rw [Dw_translate, Db_translate]
      refine ⟨P.ne _ hw, ?_⟩
      have e : μ w = Db h (w + ((-⌊z.re⌋ : ℤ) : ℂ)) / Dw h (w + ((-⌊z.re⌋ : ℤ) : ℂ)) :=
        (per_int hper w (-⌊z.re⌋)).symm.trans (P.ratio_fold hw)
      rw [e, div_mul_cancel₀ _ (P.ne _ hw)]

/-- **Existence of an Abel function from a quasiconformal parametrization.** -/
theorem exists_abel : ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (h '' UU δ) ∧ InjOn Φ (h '' UU δ) ∧
    (∀ w : ℂ, |w.re| < δ → Φ (F (h w)) = Φ (h w) + 1) ∧
    ∀ ζ : ℂ, ∃ w : ℂ, 0 ≤ w.re ∧ w.re < 1 ∧ ∃ n : ℤ, Φ (h w) = ζ + n := by
  have B := P.beltrami
  set μ : ℂ → ℂ := fun w => Db h (fold w) / Dw h (fold w) with hμ
  obtain ⟨Ψ, hΨ, hΨb, -, hΨ1⟩ := B.exists_solution
  set J := Function.invFunOn h (UU δ) with hJ
  have hJh : ∀ w ∈ UU δ, J (h w) = w := fun w hw => P.inj.leftInvOn_invFunOn hw
  have heq : ∀ w ∈ UU δ, Db h w = μ w * Dw h w := fun w hw => by
    have : μ w = Db h w / Dw h w := P.ratio_fold hw
    rw [this, div_mul_cancel₀ _ (P.ne _ hw)]
  refine ⟨Ψ ∘ J, ?_, ?_, fun w hw => ?_, fun ζ => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hs : ∀ w ∈ UU δ, ContDiffAt ℝ ∞ h w := fun w hw =>
      P.smooth.contDiffAt ((isOpen_UU δ).mem_nhds hw)
    have hne : ∀ w ∈ UU δ, ‖Db h w‖ ^ 2 ≠ ‖Dw h w‖ ^ 2 := fun w hw =>
      B.sq_ne (P.ne _ hw) (heq _ hw)
    have hf : ∀ w (hw : w ∈ UU δ), HasFDerivAt h (linEquiv _ _ (hne w hw) : ℂ →L[ℝ] ℂ) w :=
      fun w hw => by rw [linEquiv_coe]; exact hasFDerivAt_lin (P.diffAt hw)
    let e₀ := (hs z hz).toOpenPartialHomeomorph h (hf z hz) (by simp)
    have he₀ : ⇑e₀ = h := (hs z hz).toOpenPartialHomeomorph_coe (hf z hz) (by simp)
    have hz₀ : z ∈ e₀.source := (hs z hz).mem_toOpenPartialHomeomorph_source (hf z hz) (by simp)
    let e := e₀.restr (UU δ)
    have he : ⇑e = h := by simp [e, he₀]
    have hes : e.source = e₀.source ∩ UU δ := by simp [e, (isOpen_UU δ).interior_eq]
    have hsO : e.source ⊆ UU δ := by rw [hes]; exact fun w hw => hw.2
    have hc : IsChart μ e := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [he]; exact P.smooth.mono hsO
      · intro y hy
        have hw : e.symm y ∈ UU δ := hsO (e.map_target hy)
        refine (e.contDiffAt_symm hy (f₀' := linEquiv _ _ (hne _ hw)) ?_ ?_).contDiffWithinAt
        · rw [he]; exact hf _ hw
        · rw [he]; exact hs _ hw
      · rw [he]; exact fun w hw => P.ne w (hsO hw)
      · rw [he]; exact fun w hw => heq w (hsO hw)
    have h1 := hc.hol B hΨ isOpen_univ
    rw [preimage_univ, inter_univ] at h1
    have h2 : h z ∈ e.target := by
      have : e z ∈ e.target := e.map_source (by rw [hes]; exact ⟨hz₀, hz⟩)
      rwa [he] at this
    have h3 := h1.differentiableAt (e.open_target.mem_nhds h2)
    refine (h3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [e.open_target.mem_nhds h2] with y hy
    have h4 : h (e.symm y) = y := by rw [← he]; exact e.right_inv hy
    have h5 := hJh _ (hsO (e.map_target hy))
    rw [h4] at h5
    simp only [Function.comp_apply, h5]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    simp only [Function.comp_apply, hJh _ hz, hJh _ hw] at h
    rw [hΨb.1 h]
  · simp only [Function.comp_apply]
    rw [← P.glue w hw, hJh _ (P.mem_right hw), hJh _ (P.mem_left hw), hΨ1]
  · obtain ⟨v, hv⟩ := hΨb.2 ζ
    have hf : fold v ∈ UU δ :=
      ⟨by linarith [(fold_mem v).1, P.pos], by linarith [(fold_mem v).2, P.pos]⟩
    refine ⟨fold v, (fold_mem v).1, (fold_mem v).2, -⌊v.re⌋, ?_⟩
    have hint : ∀ (n : ℤ) w, Ψ (w + n) = Ψ w + n := by
      intro n w
      have := per_int (f := fun w => Ψ w - w) (fun w => by simp only [hΨ1]; ring) w n
      linear_combination this
    simp only [Function.comp_apply, hJh _ hf]
    have e : fold v = v + ((-⌊v.re⌋ : ℤ) : ℂ) := by simp [fold, sub_eq_add_neg]
    rw [e, hint, hv]

end Param

end Shishikura
