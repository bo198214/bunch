import ShishikuraLean.Uniform
import ShishikuraLean.Strip

/-!
# The quasiconformal map

`h` maps the strip `0 ≤ Re w ≤ 1` onto the region between the line `ℓ = {Re z = a}` and `F ℓ`,
with `h (w + 1) = F (h w)` near the line `Re w = 0`. It is the interpolation between `w ↦ a + w`
and `w ↦ F (a + w - 1)`, and it satisfies `|∂̄h| ≤ (5/7) |∂h|`.
-/

open Complex Metric Set Filter Topology ComplexConjugate
open scoped ContDiff NNReal

namespace Shishikura

/-- The data of the construction: a line `Re z = a` and a smooth step `χ`. -/
structure Setup (F : ℂ → ℂ) (b₁ b₂ : ℂ) (a : ℝ) (χ : ℝ → ℝ) : Prop extends Near F b₁ b₂ where
  left : b₁.re + 3 / 4 < a
  right : a + 5 / 4 < b₂.re
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  zero : ∀ x, x ≤ 13 / 50 → χ x = 0
  one : ∀ x, 37 / 50 ≤ x → χ x = 1
  mem : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1
  slope : ∀ x, |deriv χ x| ≤ 5 / 2

theorem Near.exists_setup {F : ℂ → ℂ} {b₁ b₂ : ℂ} (N : Near F b₁ b₂) :
    ∃ a χ, Setup F b₁ b₂ a χ := by
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_step
  have := N.wide
  exact ⟨(b₁.re + b₂.re) / 2 - 1 / 4, χ, N, by linarith, by linarith, h1, h2, h3, h4, h5⟩

/-- The projection to the strip `1/4 ≤ Re w ≤ 5/4`. -/
noncomputable def cl (w : ℂ) : ℂ := (max (1 / 4) (min w.re (5 / 4)) : ℝ) + w.im * I

@[simp] lemma cl_re (w : ℂ) : (cl w).re = max (1 / 4) (min w.re (5 / 4)) := by simp [cl]
@[simp] lemma cl_im (w : ℂ) : (cl w).im = w.im := by simp [cl]

lemma cl_of_mem {w : ℂ} (h1 : 1 / 4 ≤ w.re) (h2 : w.re ≤ 5 / 4) : cl w = w := by
  apply Complex.ext
  · rw [cl_re, min_eq_left h2, max_eq_right h1]
  · rw [cl_im]

lemma cl_lip (w w' : ℂ) : ‖cl w - cl w'‖ ≤ ‖w - w'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  have h : |max (1 / 4) (min w.re (5 / 4)) - max (1 / 4) (min w'.re (5 / 4))| ≤ |w.re - w'.re| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  have h2 := sq_le_sq.2 h
  simp only [sub_re, sub_im, cl_re, cl_im]
  nlinarith

/-- The error term on the strip. -/
noncomputable def ee (F : ℂ → ℂ) (a : ℝ) (w : ℂ) : ℂ := F (a + cl w - 1) - (a + cl w)

/-- The quasiconformal map. -/
noncomputable def hh (F : ℂ → ℂ) (a : ℝ) (χ : ℝ → ℝ) (w : ℂ) : ℂ := a + w + χ w.re * ee F a w

namespace Setup

variable {F : ℂ → ℂ} {b₁ b₂ : ℂ} {a : ℝ} {χ : ℝ → ℝ} (D : Setup F b₁ b₂ a χ)
include D

lemma mem_Q {z : ℂ} (h1 : a - 3 / 4 ≤ z.re) (h2 : z.re ≤ a + 5 / 4) : z ∈ Q b₁ b₂ :=
  strip_Q (by linarith [D.left]) (by linarith [D.right])

lemma cl_mem (w : ℂ) : (a : ℂ) + cl w - 1 ∈ Q b₁ b₂ := by
  have h1 : 1 / 4 ≤ (cl w).re := by rw [cl_re]; exact le_max_left _ _
  have h2 : (cl w).re ≤ 5 / 4 := by
    rw [cl_re]; exact max_le (by norm_num) (min_le_right _ _)
  refine D.mem_Q ?_ ?_ <;> simp only [sub_re, add_re, ofReal_re, one_re] <;> linarith

lemma ee_le (w : ℂ) : ‖ee F a w‖ ≤ 1 / 4 := by
  have := D.est _ (D.cl_mem w)
  rw [sub_add_cancel] at this
  exact this.le

lemma lip_strip {z z' : ℂ} (h1 : a - 3 / 4 ≤ z.re) (h2 : z.re ≤ a + 5 / 4)
    (h1' : a - 3 / 4 ≤ z'.re) (h2' : z'.re ≤ a + 5 / 4) :
    ‖(F z' - z') - (F z - z)‖ ≤ 1 / 4 * ‖z' - z‖ := by
  refine D.lip (s := re ⁻¹' Icc (a - 3 / 4) (a + 5 / 4)) ?_ (fun z hz => D.mem_Q hz.1 hz.2)
    ⟨h1, h2⟩ ⟨h1', h2'⟩
  exact (convex_Icc _ _).linear_preimage reLm

lemma ee_lip (w w' : ℂ) : ‖ee F a w - ee F a w'‖ ≤ 1 / 4 * ‖w - w'‖ := by
  have hm : ∀ w : ℂ, 1 / 4 ≤ (cl w).re ∧ (cl w).re ≤ 5 / 4 := fun w =>
    ⟨by rw [cl_re]; exact le_max_left _ _, by
      rw [cl_re]; exact max_le (by norm_num) (min_le_right _ _)⟩
  have h := D.lip_strip (z := a + cl w' - 1) (z' := a + cl w - 1)
    (by simp only [sub_re, add_re, ofReal_re, one_re]; linarith [(hm w').1])
    (by simp only [sub_re, add_re, ofReal_re, one_re]; linarith [(hm w').2])
    (by simp only [sub_re, add_re, ofReal_re, one_re]; linarith [(hm w).1])
    (by simp only [sub_re, add_re, ofReal_re, one_re]; linarith [(hm w).2])
  have e1 : ee F a w - ee F a w' = (F (a + cl w - 1) - (a + cl w - 1)) -
      (F (a + cl w' - 1) - (a + cl w' - 1)) := by simp only [ee]; ring
  have e2 : (a : ℂ) + cl w - 1 - (a + cl w' - 1) = cl w - cl w' := by ring
  rw [e2] at h
  rw [e1]
  exact h.trans (mul_le_mul_of_nonneg_left (cl_lip w w') (by norm_num))

omit D in
lemma ee_eq {w : ℂ} (h1 : 1 / 4 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    ee F a w = F (a + w - 1) - (a + w) := by rw [ee, cl_of_mem h1 h2]

lemma chi_lip (x y : ℝ) : |χ x - χ y| ≤ 5 / 2 * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun x _ => D.smooth.differentiable (by simp) x) (fun x _ => D.slope x) (mem_univ y)
    (mem_univ x)

/-- `h` is a small Lipschitz perturbation of a translation. -/
lemma hh_lip (w w' : ℂ) : ‖hh F a χ w - hh F a χ w' - (w - w')‖ ≤ 7 / 8 * ‖w - w'‖ := by
  have e1 : hh F a χ w - hh F a χ w' - (w - w') =
      χ w.re * (ee F a w - ee F a w') + ((χ w.re - χ w'.re : ℝ) : ℂ) * ee F a w' := by
    simp only [hh]; push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (D.mem _).1]
  have h1 : χ w.re * ‖ee F a w - ee F a w'‖ ≤ 1 * (1 / 4 * ‖w - w'‖) :=
    mul_le_mul (D.mem _).2 (D.ee_lip w w') (norm_nonneg _) zero_le_one
  have h2 : |χ w.re - χ w'.re| * ‖ee F a w'‖ ≤ (5 / 2 * ‖w - w'‖) * (1 / 4) := by
    refine mul_le_mul ((D.chi_lip _ _).trans ?_) (D.ee_le w') (norm_nonneg _) (by positivity)
    have := abs_re_le_norm (w - w')
    rw [sub_re] at this
    linarith
  linarith

/-- `h` as a homeomorphism of the plane. -/
lemma exists_homeo : ∃ H : ℂ ≃ₜ ℂ, ⇑H = hh F a χ := by
  have h1 : ApproximatesLinearOn (hh F a χ)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (7 / 8 : ℝ≥0) := by
    intro w _ w' _
    simpa using D.hh_lip w w'
  refine ⟨h1.toHomeomorph _ (Or.inr ?_), rfl⟩
  have : ‖(((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
    simpa using (ContinuousLinearMap.nnnorm_id (𝕜 := ℝ) (E := ℂ))
  rw [this, inv_one, ← NNReal.coe_lt_coe]
  norm_num

lemma hh_left {w : ℂ} (h : w.re ≤ 13 / 50) : hh F a χ w = a + w := by
  simp [hh, D.zero _ h]

lemma hh_right {w : ℂ} (h1 : 37 / 50 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    hh F a χ w = F (a + w - 1) := by
  rw [hh, D.one _ h1, ee_eq (by linarith) h2]; push_cast; ring

/-- The functional equation. -/
lemma hh_add_one {w : ℂ} (h1 : -(1 / 4) ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    hh F a χ (w + 1) = F (hh F a χ w) := by
  rw [D.hh_left (w := w) (by linarith), D.hh_right (by simp; linarith) (by simp; linarith)]
  congr 1; ring

lemma hh_re (w : ℂ) : |(hh F a χ w).re - (a + w.re)| ≤ 1 / 4 := by
  have h1 : hh F a χ w - (a + w) = χ w.re * ee F a w := by simp only [hh]; ring
  have h2 := abs_re_le_norm (hh F a χ w - (a + w))
  rw [h1, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (D.mem _).1, ← h1] at h2
  simp only [sub_re, add_re, ofReal_re] at h2
  refine h2.trans ?_
  nlinarith [D.ee_le w, D.mem w.re, norm_nonneg (ee F a w)]

lemma re_lt_iff (w : ℂ) : (hh F a χ w).re < a ↔ w.re < 0 := by
  by_cases h : w.re ≤ 13 / 50
  · rw [D.hh_left h]; simp
  · have := abs_le.1 (D.hh_re w)
    constructor
    · intro h1; linarith [this.1]
    · intro h1; linarith

/-- The key estimate that separates the regions left and right of `F ℓ`. -/
lemma key {u w : ℂ} (h1 : -(3 / 4) ≤ u.re) (h2 : u.re ≤ 1 / 4)
    (h : F (a + u) = hh F a χ w) : w = u + 1 ∨ u.re < 0 ∧ w.re < 1 ∨ 0 ≤ u.re ∧ 1 ≤ w.re := by
  have e1 : ee F a (u + 1) = F (a + u) - (a + (u + 1)) := by
    rw [ee_eq (by simp; linarith) (by simp; linarith)]; congr 2; ring
  set t := χ w.re with ht
  have e2 : w - (u + 1) = (1 - t : ℝ) * ee F a (u + 1) - (t : ℂ) * (ee F a w - ee F a (u + 1)) := by
    have : F (a + u) = a + w + t * ee F a w := h
    push_cast
    linear_combination -(1:ℂ) * e1 - this
  have h3 := D.mem w.re
  rw [← ht] at h3
  have e3 : ‖w - (u + 1)‖ ≤ (1 - t) * (1 / 4) + t * (1 / 4 * ‖w - (u + 1)‖) := by
    have h4 := norm_sub_le ((1 - t : ℝ) * ee F a (u + 1))
      ((t : ℂ) * (ee F a w - ee F a (u + 1)))
    rw [← e2, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h3.1, abs_of_nonneg (by linarith : 0 ≤ 1 - t)] at h4
    have h5 := mul_le_mul_of_nonneg_left (D.ee_le (u + 1)) (by linarith : 0 ≤ 1 - t)
    have h6 := mul_le_mul_of_nonneg_left (D.ee_lip w (u + 1)) h3.1
    linarith
  by_cases hw : 37 / 50 ≤ w.re
  · left
    have h7 : t = 1 := D.one _ hw
    rw [h7] at e3
    have : ‖w - (u + 1)‖ = 0 := by linarith [norm_nonneg (w - (u + 1))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · right; left
    rw [not_le] at hw
    refine ⟨?_, by linarith⟩
    by_contra hu
    rw [not_lt] at hu
    have h8 := (abs_re_le_norm (w - (u + 1)))
    simp only [sub_re, add_re, one_re] at h8
    have h9 := (neg_abs_le (w.re - (u.re + 1)))
    have h10 : 13 / 50 < ‖w - (u + 1)‖ := by linarith
    nlinarith

lemma key' {u w : ℂ} (h1 : -(3 / 4) ≤ u.re) (h2 : u.re ≤ 1 / 4)
    (h : F (a + u) = hh F a χ w) : 1 ≤ w.re ↔ 0 ≤ u.re := by
  rcases D.key h1 h2 h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]; simp
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> assumption

/-- Points left of `ℓ` are mapped to the left of `F ℓ`. -/
lemma forward_lt {z w : ℂ} (hz : z ∈ Q b₁ b₂) (h : z.re < a) (hw : F z = hh F a χ w) :
    w.re < 1 := by
  by_contra h1
  rw [not_lt] at h1
  have h2 := abs_le.1 (D.hh_re w)
  have h3 := abs_lt.1 (D.re_im hz).1
  rw [hw] at h3
  have := (D.key' (u := z - a) (by simp; linarith [h2.1, h3.2]) (by simp; linarith)
    (by rw [add_sub_cancel]; exact hw)).1 h1
  simp at this; linarith

/-- Points right of `ℓ` are mapped to the right of `F ℓ`. -/
lemma forward_ge {z w : ℂ} (hz : z ∈ Q b₁ b₂) (h : a ≤ z.re) (hw : F z = hh F a χ w) :
    1 ≤ w.re := by
  by_contra h1
  rw [not_le] at h1
  by_cases h2 : 37 / 50 ≤ w.re
  · rw [D.hh_right h2 (by linarith)] at hw
    have h3 := D.injOn hz (D.mem_Q (by simp; linarith) (by simp; linarith)) hw
    rw [h3] at h; simp at h; linarith
  · rw [not_le] at h2
    have h3 := abs_le.1 (D.hh_re w)
    have h4 := abs_lt.1 (D.re_im hz).1
    rw [hw] at h4
    have := (D.key' (u := z - a) (by simp; linarith) (by simp; linarith [h3.2, h4.1])
      (by rw [add_sub_cancel]; exact hw)).2 (by simpa using h)
    linarith

/-- Points right of `F ℓ` have a preimage right of `ℓ`. -/
lemma backward {w : ℂ} (h : 1 ≤ w.re) (hw : hh F a χ w ∈ Q b₁ b₂) :
    ∃ y ∈ Q b₁ b₂, a ≤ y.re ∧ F y = hh F a χ w := by
  have h2 := abs_le.1 (D.hh_re w)
  obtain ⟨y, hy, hy'⟩ := D.exists_preimage hw (by linarith [h2.1, D.left])
  refine ⟨y, hy, ?_, hy'⟩
  by_contra h3
  exact absurd (D.forward_lt hy (not_le.1 h3) hy') (not_lt.2 h)

/-! ### Derivatives -/

omit D in
/-- The strip on which `h` is used. -/
def U₀ : Set ℂ := {w | -(1 / 4) < w.re ∧ w.re < 5 / 4}

omit D in
lemma isOpen_U₀ : IsOpen U₀ :=
  IsOpen.inter (s := {w : ℂ | -(1 / 4) < w.re}) (t := {w : ℂ | w.re < 5 / 4})
    (isOpen_lt continuous_const continuous_re) (isOpen_lt continuous_re continuous_const)

omit D in
lemma wirtinger_re {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (w : ℂ) :
    Dw (fun w => (θ w.re : ℂ)) w = 1 / 2 * ((deriv θ w.re : ℝ) : ℂ) ∧
    Db (fun w => (θ w.re : ℂ)) w = 1 / 2 * ((deriv θ w.re : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun w : ℂ => (θ w.re : ℂ))
      (ofRealCLM.comp (((ContinuousLinearMap.toSpanSingleton ℝ (deriv θ w.re))).comp reCLM)) w :=
    ofRealCLM.hasFDerivAt.comp w
      ((hθ w.re).hasDerivAt.hasFDerivAt.comp w reCLM.hasFDerivAt)
  apply HasFDerivAt.wirtinger
  convert h1 using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : v + conj v = 2 * v.re := by rw [add_conj]; push_cast; ring
  simp only [lin_apply, ContinuousLinearMap.comp_apply, reCLM_apply, ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  push_cast
  linear_combination (1 / 2 * ((deriv θ w.re : ℝ) : ℂ)) * h2

/-- Smoothness and the bound for the dilatation. -/
lemma hh_deriv {w : ℂ} (hw : w ∈ U₀) : ContDiffAt ℝ ∞ (hh F a χ) w ∧ Dw (hh F a χ) w ≠ 0 ∧
    ‖Db (hh F a χ) w‖ ≤ 5 / 7 * ‖Dw (hh F a χ) w‖ ∧
    (w.re < 13 / 50 ∨ 37 / 50 < w.re → Db (hh F a χ) w = 0) := by
  have hl : ∀ w : ℂ, w.re < 13 / 50 → hh F a χ =ᶠ[𝓝 w] fun w => (a : ℂ) + w := by
    intro w hw
    have : IsOpen {w : ℂ | w.re < 13 / 50} := isOpen_lt continuous_re continuous_const
    filter_upwards [this.mem_nhds hw] with z hz using D.hh_left (le_of_lt hz)
  by_cases h : w.re < 13 / 50
  · have h1 := hl w h
    have h2 := wirtinger_add (f := fun _ => (a : ℂ)) (g := fun z => z) (w := w)
      (differentiableAt_const _) differentiableAt_id
    have h3 : Dw (hh F a χ) w = 1 := by
      rw [Dw_congr h1, h2.1, (wirtinger_const _ _).1, (wirtinger_id w).1, zero_add]
    have h4 : Db (hh F a χ) w = 0 := by
      rw [Db_congr h1, h2.2, (wirtinger_const _ _).2, (wirtinger_id w).2, zero_add]
    refine ⟨(contDiffAt_const.add contDiffAt_id).congr_of_eventuallyEq h1, by simp [h3],
      by rw [h3, h4]; norm_num, fun _ => h4⟩
  · rw [not_lt] at h
    set g : ℂ → ℂ := fun w => F (a + w - 1) - (a + w) with hg
    have hO : IsOpen {w : ℂ | 1 / 4 < w.re ∧ w.re < 5 / 4} :=
      IsOpen.inter (s := {w : ℂ | 1 / 4 < w.re}) (t := {w : ℂ | w.re < 5 / 4})
        (isOpen_lt continuous_const continuous_re) (isOpen_lt continuous_re continuous_const)
    have hwO : w ∈ {w : ℂ | 1 / 4 < w.re ∧ w.re < 5 / 4} := ⟨by linarith, hw.2⟩
    have hmQ : ∀ z ∈ {w : ℂ | 1 / 4 < w.re ∧ w.re < 5 / 4}, (a : ℂ) + z - 1 ∈ Q b₁ b₂ :=
      fun z hz => D.mem_Q (by simp; linarith [hz.1]) (by simp; linarith [hz.2])
    have hgd : ∀ z ∈ {w : ℂ | 1 / 4 < w.re ∧ w.re < 5 / 4},
        HasDerivAt g (deriv F (a + z - 1) - 1) z := by
      intro z hz
      have h1 : HasDerivAt (fun z : ℂ => (a : ℂ) + z - 1) 1 z :=
        ((hasDerivAt_id z).const_add _).sub_const _
      have h2 := (D.diffAt (hmQ z hz)).hasDerivAt.comp z h1
      rw [mul_one] at h2
      exact h2.sub ((hasDerivAt_id z).const_add _)
    have hgs : ContDiffAt ℝ ∞ g w := by
      have : DifferentiableOn ℂ g {w : ℂ | 1 / 4 < w.re ∧ w.re < 5 / 4} :=
        fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt
      exact ((this.contDiffOn (n := ∞) hO).contDiffAt (hO.mem_nhds hwO)).restrict_scalars ℝ
    have heq : hh F a χ =ᶠ[𝓝 w] fun w => ((a : ℂ) + w) + (χ w.re : ℂ) * g w := by
      filter_upwards [hO.mem_nhds hwO] with z hz
      rw [hh, ee_eq hz.1.le hz.2.le]
    have hχd := D.smooth.differentiable (by simp)
    have hχs : ContDiff ℝ ∞ fun w : ℂ => (χ w.re : ℂ) :=
      ofRealCLM.contDiff.comp (D.smooth.comp reCLM.contDiff)
    have hsm : ContDiffAt ℝ ∞ (hh F a χ) w :=
      ((contDiffAt_const.add contDiffAt_id).add (hχs.contDiffAt.mul hgs)).congr_of_eventuallyEq heq
    have d1 := (hgd w hwO).lin.wirtinger
    have d2 := wirtinger_re hχd w
    have d3 := wirtinger_mul (f := fun w : ℂ => (χ w.re : ℂ)) (g := g) (w := w)
      (hχs.differentiable (by simp) w) (hgs.differentiableAt (by simp))
    have d4 := wirtinger_add (f := fun _ => (a : ℂ)) (g := fun z => z) (w := w)
      (differentiableAt_const _) differentiableAt_id
    have d5 := wirtinger_add (f := fun w : ℂ => (a : ℂ) + w) (g := fun w => (χ w.re : ℂ) * g w)
      (w := w) ((differentiableAt_const _).add differentiableAt_id)
      ((hχs.differentiable (by simp) w).mul (hgs.differentiableAt (by simp)))
    have e1 : Dw (hh F a χ) w =
        1 + (1 / 2 * ((deriv χ w.re : ℝ) : ℂ) * g w + χ w.re * (deriv F (a + w - 1) - 1)) := by
      rw [Dw_congr heq, d5.1, d4.1, d3.1, d2.1, d1.1, (wirtinger_const _ _).1, (wirtinger_id w).1]
      ring
    have e2 : Db (hh F a χ) w = 1 / 2 * ((deriv χ w.re : ℝ) : ℂ) * g w := by
      rw [Db_congr heq, d5.2, d4.2, d3.2, d2.2, d1.2, (wirtinger_const _ _).2, (wirtinger_id w).2]
      ring
    have hgn : ‖g w‖ ≤ 1 / 4 := by
      have := D.est _ (hmQ w hwO)
      rw [sub_add_cancel] at this
      exact this.le
    have n1 : ‖1 / 2 * ((deriv χ w.re : ℝ) : ℂ) * g w‖ ≤ 5 / 16 := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      have h1 := D.slope w.re
      calc 1 / 2 * |deriv χ w.re| * ‖g w‖ ≤ 1 / 2 * (5 / 2) * (1 / 4) := by gcongr
        _ = 5 / 16 := by norm_num
    have n2 : ‖(χ w.re : ℂ) * (deriv F (a + w - 1) - 1)‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (D.mem _).1]
      calc χ w.re * ‖deriv F (a + w - 1) - 1‖ ≤ 1 * (1 / 4) :=
            mul_le_mul (D.mem _).2 (D.der _ (hmQ w hwO)).le (norm_nonneg _) zero_le_one
        _ = 1 / 4 := by norm_num
    have n3 : 7 / 16 ≤ ‖Dw (hh F a χ) w‖ := by
      rw [e1]
      have h1 := norm_sub_le_norm_add (1:ℂ)
        (1 / 2 * ((deriv χ w.re : ℝ) : ℂ) * g w + χ w.re * (deriv F (a + w - 1) - 1))
      have h2 := norm_add_le (1 / 2 * ((deriv χ w.re : ℝ) : ℂ) * g w)
        (χ w.re * (deriv F (a + w - 1) - 1))
      rw [norm_one] at h1
      linarith
    refine ⟨hsm, fun h0 => ?_, ?_, fun h' => ?_⟩
    · rw [h0, norm_zero] at n3; linarith
    · rw [e2]; linarith
    · have h1 : 37 / 50 < w.re := h'.resolve_left (not_lt.2 h)
      have h2 : deriv χ w.re = 0 := by
        have : χ =ᶠ[𝓝 w.re] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with x hx using D.one x (le_of_lt hx)
        rw [this.deriv_eq, deriv_const]
      rw [e2, h2]; simp

end Setup

end Shishikura
