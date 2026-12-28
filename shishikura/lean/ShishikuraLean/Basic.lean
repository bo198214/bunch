import Mathlib

/-!
# The operators `∂` and `∂̄`

`Dw f = ∂f/∂w` and `Db f = ∂f/∂w̄` for real differentiable `f : ℂ → ℂ`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- `∂f/∂w = (f_x - i f_y)/2`. -/
noncomputable def Dw (f : ℂ → ℂ) (w : ℂ) : ℂ := (fderiv ℝ f w 1 - I * fderiv ℝ f w I) / 2

/-- `∂f/∂w̄ = (f_x + i f_y)/2`. -/
noncomputable def Db (f : ℂ → ℂ) (w : ℂ) : ℂ := (fderiv ℝ f w 1 + I * fderiv ℝ f w I) / 2

/-- The real linear map `v ↦ a v + b v̄`. -/
noncomputable def lin (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • (ContinuousLinearMap.id ℝ ℂ) + b • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma lin_apply (a b v : ℂ) : lin a b v = a * v + b * conj v := by simp [lin]

lemma clm_eq_lin (L : ℂ →L[ℝ] ℂ) : L = lin ((L 1 - I * L I) / 2) ((L 1 + I * L I) / 2) := by
  have h : ∀ v : ℂ, L v = v.re * L 1 + v.im * L I := by
    intro v
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [re_add_im]]
    rw [map_add, map_smul, map_smul]; simp
  ext v
  rw [h v, lin_apply]
  apply Complex.ext <;> simp <;> ring

lemma lin_inj {a b c d : ℂ} (h : lin a b = lin c d) : a = c ∧ b = d := by
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) h
  simp only [lin_apply, map_one, mul_one, conj_I] at h1 h2
  have h3 : a - b = c - d := by
    apply mul_right_cancel₀ I_ne_zero; linear_combination h2
  exact ⟨by linear_combination (h1 + h3) / 2, by linear_combination (h1 - h3) / 2⟩

lemma fderiv_eq_lin (f : ℂ → ℂ) (w : ℂ) : fderiv ℝ f w = lin (Dw f w) (Db f w) := clm_eq_lin _

lemma fderiv_apply_eq (f : ℂ → ℂ) (w v : ℂ) :
    fderiv ℝ f w v = Dw f w * v + Db f w * conj v := by rw [fderiv_eq_lin, lin_apply]

lemma hasFDerivAt_lin {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    HasFDerivAt f (lin (Dw f w) (Db f w)) w := fderiv_eq_lin f w ▸ hf.hasFDerivAt

lemma _root_.HasFDerivAt.wirtinger {f : ℂ → ℂ} {w a b : ℂ} (h : HasFDerivAt f (lin a b) w) :
    Dw f w = a ∧ Db f w = b := lin_inj (by rw [← fderiv_eq_lin, h.fderiv])

lemma differentiableAt_iff_Db {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w) :
    DifferentiableAt ℂ f w ↔ Db f w = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  simp only [hf, true_and, Db]
  constructor
  · intro h
    rw [h, smul_eq_mul, ← mul_assoc, I_mul_I]; ring
  · intro h
    have : fderiv ℝ f w 1 + I * fderiv ℝ f w I = 0 := by simpa using h
    rw [smul_eq_mul]
    linear_combination (-I) * this + fderiv ℝ f w I * I_mul_I

lemma _root_.HasDerivAt.lin {f : ℂ → ℂ} {w a : ℂ} (h : HasDerivAt f a w) :
    HasFDerivAt f (lin a 0) w := by
  have := h.hasFDerivAt.restrictScalars ℝ
  convert this using 1
  ext v; simp [mul_comm]

lemma lin_comp (a b c d : ℂ) :
    (lin a b).comp (lin c d) = lin (a * c + b * conj d) (a * d + b * conj c) := by
  ext v; simp; ring

/-- Chain rule for a composition `f ∘ g`. -/
lemma wirtinger_comp {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f (g w))
    (hg : DifferentiableAt ℝ g w) :
    Dw (f ∘ g) w = Dw f (g w) * Dw g w + Db f (g w) * conj (Db g w) ∧
    Db (f ∘ g) w = Dw f (g w) * Db g w + Db f (g w) * conj (Dw g w) := by
  have := (hasFDerivAt_lin hf).comp w (hasFDerivAt_lin hg)
  rw [lin_comp] at this
  exact this.wirtinger

lemma wirtinger_mul {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    Dw (fun z => f z * g z) w = Dw f w * g w + f w * Dw g w ∧
    Db (fun z => f z * g z) w = Db f w * g w + f w * Db g w := by
  have := (hasFDerivAt_lin hf).mul (hasFDerivAt_lin hg)
  apply HasFDerivAt.wirtinger
  convert this using 1
  ext v; simp; ring

lemma wirtinger_add {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    Dw (fun z => f z + g z) w = Dw f w + Dw g w ∧
    Db (fun z => f z + g z) w = Db f w + Db g w := by
  have := (hasFDerivAt_lin hf).add (hasFDerivAt_lin hg)
  apply HasFDerivAt.wirtinger
  convert this using 1
  ext v; simp; ring

lemma wirtinger_sub {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    Dw (fun z => f z - g z) w = Dw f w - Dw g w ∧
    Db (fun z => f z - g z) w = Db f w - Db g w := by
  have := (hasFDerivAt_lin hf).sub (hasFDerivAt_lin hg)
  apply HasFDerivAt.wirtinger
  convert this using 1
  ext v; simp; ring

lemma wirtinger_id (w : ℂ) : Dw (fun z => z) w = 1 ∧ Db (fun z => z) w = 0 := by
  apply HasFDerivAt.wirtinger
  have h : lin 1 0 = ContinuousLinearMap.id ℝ ℂ := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  rw [h]
  exact hasFDerivAt_id (𝕜 := ℝ) w

lemma wirtinger_const (c w : ℂ) : Dw (fun _ => c) w = 0 ∧ Db (fun _ => c) w = 0 := by
  simp [Dw, Db]

lemma Dw_congr {f g : ℂ → ℂ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) : Dw f w = Dw g w := by
  simp [Dw, h.fderiv_eq]

lemma Db_congr {f g : ℂ → ℂ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) : Db f w = Db g w := by
  simp [Db, h.fderiv_eq]

lemma continuous_fderiv_apply' {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℂ) :
    ContDiff ℝ ∞ (fun w => fderiv ℝ f w v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma contDiff_Dw {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Dw f) := by
  unfold Dw
  exact ((continuous_fderiv_apply' hf 1).sub
    (contDiff_const.mul (continuous_fderiv_apply' hf I))).div_const _

lemma contDiff_Db {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Db f) := by
  unfold Db
  exact ((continuous_fderiv_apply' hf 1).add
    (contDiff_const.mul (continuous_fderiv_apply' hf I))).div_const _

lemma fderiv_translate (f : ℂ → ℂ) (a w : ℂ) :
    fderiv ℝ (fun z => f (z + a)) w = fderiv ℝ f (w + a) := fderiv_comp_add_right a

lemma Dw_translate (f : ℂ → ℂ) (a w : ℂ) : Dw (fun z => f (z + a)) w = Dw f (w + a) := by
  simp [Dw, fderiv_translate]

lemma Db_translate (f : ℂ → ℂ) (a w : ℂ) : Db (fun z => f (z + a)) w = Db f (w + a) := by
  simp [Db, fderiv_translate]

lemma tsupport_Dw (f : ℂ → ℂ) : tsupport (Dw f) ⊆ tsupport f := by
  refine closure_minimal (fun w hw => ?_) (isClosed_tsupport f)
  by_contra h
  exact hw (by simp [Dw, fderiv_of_notMem_tsupport ℝ h])

lemma tsupport_Db (f : ℂ → ℂ) : tsupport (Db f) ⊆ tsupport f := by
  refine closure_minimal (fun w hw => ?_) (isClosed_tsupport f)
  by_contra h
  exact hw (by simp [Db, fderiv_of_notMem_tsupport ℝ h])

/-- The Jacobian determinant is `|∂f|² - |∂̄f|²`. -/
lemma det_lin (a b : ℂ) : (lin a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  have : (lin a b).det = LinearMap.det (lin a b : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [this, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

end Shishikura
