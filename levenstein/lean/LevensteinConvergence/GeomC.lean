import LevensteinConvergence.BaseE
import LevensteinConvergence.Region

/-! # Where the arguments of the corrected polynomial lie, base `e` -/

open Complex Set
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- centres for the coordinates of `w₀` and `e^{w₀}`, in units `10⁻⁵` -/
noncomputable def k0 : ℂ := ((-32275 : ℤ) + (62116 : ℤ) * I) / (100000 : ℤ)
noncomputable def k1 : ℂ := ((41879 : ℤ) + (56101 : ℤ) * I) / (100000 : ℤ)

def resOK (k : ℕ) : Bool :=
  let r1 := yi 100000 41879 56101 k
  let r0 := yi 100000 (-32275) 62116 k
  let d := 10 * 100000 ^ (k + 3)
  decide ((r1.1 - r0.1) * (r1.1 - r0.1) + (r1.2 - r0.2) * (r1.2 - r0.2) ≤ d * d)

lemma res_ok : ∀ k < 12, resOK k = true := by decide +kernel
lemma Lk_le : ∀ k < 12, Lk k ≤ 4 := by decide +kernel

lemma res_center {k : ℕ} (hk : k < 12) : ‖yk k k1 - yk k k0‖ ≤ 1 / 10000 := by
  have h := res_ok k hk
  simp only [resOK, decide_eq_true_eq] at h
  have h1 := norm_int_le (by positivity) h
  rw [k0, k1, yi_sound (by norm_num), yi_sound (by norm_num), ← sub_div, norm_div]
  have e : ‖(100000 * ((100000 : ℤ) : ℂ) ^ (k + 3))‖ = 100000 * 100000 ^ (k + 3) := by
    rw [norm_mul, norm_pow]; norm_num
  rw [e, div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · congr 1; push_cast; ring
  · push_cast; ring

lemma norm_le_re_im {z : ℂ} {a b : ℝ} (h1 : |z.re| ≤ a) (h2 : |z.im| ≤ b) : ‖z‖ ≤ a + b :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add h1 h2)

lemma k0_norm : ‖k0‖ ≤ 0.7005 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [k0]; norm_num
lemma k1_norm : ‖k1‖ ≤ 0.7005 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [k1]; norm_num

/-- a point near `(x+iy)/T` in the normalized coordinate -/
lemma coord_near {p : ℂ} (B : Base (Real.exp 1) p) {z k : ℂ} {x y : ℤ}
    (hz : ‖z - cx x y‖ ≤ 27000 / (T : ℝ))
    (h1 : |(x - PX) / (T : ℝ) - 0.8 * (PY / (T : ℝ)) * k.re| ≤ 1e-4)
    (h2 : |y / (T : ℝ) - 0.8 * (PY / (T : ℝ)) * k.im| ≤ 1e-4) (hk : ‖k‖ ≤ 1) :
    ‖(z - p.re) / ((0.8 * p.im : ℝ) : ℂ) - k‖ ≤ 2.2e-4 := by
  obtain ⟨d1, -⟩ := im_bounds B
  have hd : 1.337 ≤ p.im := le_trans (by norm_num) d1
  have hr : (0 : ℝ) < 0.8 * p.im := by positivity
  have hrc : ((0.8 * p.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (z - p.re) / ((0.8 * p.im : ℝ) : ℂ) - k
      = ((z - cx x y) + (cx x y - ((PX / (T : ℝ) : ℝ) : ℂ) - ((0.8 * (PY / (T : ℝ)) : ℝ) : ℂ) * k)
        + (((PX / (T : ℝ) - p.re : ℝ) : ℂ) + ((0.8 * (PY / (T : ℝ) - p.im) : ℝ) : ℂ) * k))
        / ((0.8 * p.im : ℝ) : ℂ) := by
    rw [eq_div_iff hrc, sub_mul, div_mul_cancel₀ _ hrc]; push_cast; ring
  have h3 : ‖cx x y - ((PX / (T : ℝ) : ℝ) : ℂ) - ((0.8 * (PY / (T : ℝ)) : ℝ) : ℂ) * k‖ ≤ 1e-4 + 1e-4 := by
    refine norm_le_re_im ?_ ?_
    · refine le_trans (le_of_eq ?_) h1
      congr 1
      simp only [cx, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
    · refine le_trans (le_of_eq ?_) h2
      congr 1
      simp only [cx, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im]; ring
  have h4 : ‖((PX / (T : ℝ) - p.re : ℝ) : ℂ) + ((0.8 * (PY / (T : ℝ) - p.im) : ℝ) : ℂ) * k‖
      ≤ 64 / (T : ℝ) + 64 / (T : ℝ) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact re_near B
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have := im_near B
      calc _ ≤ |0.8| * (64 / (T : ℝ)) * 1 := by gcongr
        _ ≤ _ := by norm_num
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ hr]
  refine (norm_add₃_le.trans (add_le_add (add_le_add hz h3) h4)).trans ?_
  have : (2.2e-4 : ℝ) * (0.8 * 1.337) ≤ 2.2e-4 * (0.8 * p.im) := by gcongr
  refine le_trans ?_ this
  norm_num

section
variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

/-- the coordinates of the two ends of the curve -/
lemma ends_near {w0 : ℂ} (h : w0 ∈ w0e.D) :
    ‖(w0 - p.re) / ((0.8 * p.im : ℝ) : ℂ) - k0‖ ≤ 2.2e-4 ∧
    ‖(cexp w0 - p.re) / ((0.8 * p.im : ℝ) : ℂ) - k1‖ ≤ 2.2e-4 := by
  have hT := T_pos
  have h1 : ‖w0 - cx (-29231010) 713460218‖ ≤ 24939 / (T : ℝ) := by
    have := Ent.mem_D.1 h; simpa [w0e, Ent.pt] using this
  constructor
  · refine coord_near B (h1.trans (by gcongr; norm_num)) ?_ ?_ (k0_norm.trans (by norm_num))
    · simp [k0]; rw [abs_le]; constructor <;> norm_num
    · simp [k0]; rw [abs_le]; constructor <;> norm_num
  · have h2 := exp_ball h1 (by norm_num)
    have h3 : ‖cexp (cx (-29231010) 713460218)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hT.le
    have h4 := expok_sound q1_ok
    simp only [w0q1] at h4
    have h5 : ‖cexp w0 - cx 822600392 644325454‖ ≤ 27000 / (T : ℝ) := by
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cexp (cx (-29231010) 713460218)) _
        _ ≤ 1 * (24939 / (T : ℝ) / (1 - 24939 / (T : ℝ))) + 16 / (T : ℝ) :=
          add_le_add (h2.trans (mul_le_mul_of_nonneg_right h3 (by norm_num))) h4
        _ ≤ _ := by norm_num
    refine coord_near B h5 ?_ ?_ (k1_norm.trans (by norm_num))
    · simp [k1]; rw [abs_le]; constructor <;> norm_num
    · simp [k1]; rw [abs_le]; constructor <;> norm_num

lemma re_bounds : 0.318 ≤ p.re ∧ p.re ≤ 0.3182 := by
  have h := abs_le.1 (re_near B)
  have e1 : (PX : ℝ) / (T : ℝ) = 341591103 / 1073741824 := by norm_num
  have e2 : (64 : ℝ) / (T : ℝ) = 64 / 1073741824 := by norm_num
  rw [e1, e2] at h
  constructor <;> linarith
lemma im_bounds' : 1.3372 ≤ p.im ∧ p.im ≤ 1.3373 := by
  obtain ⟨h1, h2⟩ := im_bounds B
  exact ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩

/-- images under `exp` in the inner disk -/
lemma img_exp {z : ℂ} (hz : ‖z - p.re‖ = 0.8 * p.im) (hi : 0 < z.im)
    (h : ‖cexp z - p.re‖ ≤ 0.56 * p.im) :
    -0.264 * p.im ≤ (cexp z).re - p.re ∧ (cexp z).re - p.re ≤ 0.344 * p.im ∧ 0 ≤ (cexp z).im := by
  obtain ⟨r1, r2⟩ := re_bounds B
  obtain ⟨d1, d2⟩ := im_bounds' B
  have hsq : (z.re - p.re) ^ 2 + z.im ^ 2 = (0.8 * p.im) ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi1 : z.im ≤ 1.07 := by nlinarith [sq_nonneg (z.re - p.re)]
  have hπ := Real.pi_gt_three
  have hcos : 0 ≤ Real.cos z.im := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hE := Real.exp_pos z.re
  have hre : (cexp z).re = Real.exp z.re * Real.cos z.im := Complex.exp_re z
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ (cexp z).re := by rw [hre]; positivity
    nlinarith
  · by_contra hc
    push Not at hc
    have hbig : 0.777 ≤ (cexp z).re := by nlinarith
    have hE1 : Real.exp z.re ≤ 1.0672 := by
      rw [← Complex.norm_exp]
      calc ‖cexp z‖ = ‖(cexp z - p.re) + p.re‖ := by congr 1; ring
        _ ≤ 0.56 * p.im + |p.re| := (norm_add_le _ _).trans (by
            rw [Complex.norm_real, Real.norm_eq_abs]; gcongr)
        _ ≤ _ := by rw [abs_of_pos (by linarith)]; linarith
    have hE2 : 0.777 ≤ Real.exp z.re := by
      rw [hre] at hbig; nlinarith [Real.cos_le_one z.im]
    have h1 : z.re ≤ 0.0672 := by linarith [Real.add_one_le_exp z.re]
    have h2 : -0.288 ≤ z.re := by
      have h3 := Real.add_one_le_exp (-z.re)
      rw [Real.exp_neg] at h3
      have h4 : (Real.exp z.re)⁻¹ ≤ (0.777 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hE2
      norm_num at h4; linarith
    have h3 : 0.77 ≤ z.im ^ 2 := by nlinarith
    have h4 : 0.87 ≤ z.im := by nlinarith
    have h5 : Real.cos z.im ≤ Real.cos 0.87 :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h4
    have h6 : Real.cos 0.87 ≤ 0.67 := by
      have := (abs_le.1 (Real.cos_bound (x := 0.87) (by rw [abs_of_pos] <;> norm_num))).2
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.87)] at this
      norm_num at this ⊢; linarith
    rw [hre] at hbig
    nlinarith
  · rw [Complex.exp_im]
    exact mul_nonneg hE.le (Real.sin_nonneg_of_nonneg_of_le_pi hi.le (by linarith))

/-- images under `log` in the inner disk -/
lemma img_log {z : ℂ} (hz : ‖z - p.re‖ = 0.8 * p.im) (hi : 0 < z.im)
    (h : ‖Complex.log z - p.re‖ ≤ 0.56 * p.im) :
    -0.264 * p.im ≤ (Complex.log z).re - p.re ∧ (Complex.log z).re - p.re ≤ 0.344 * p.im ∧
      0 ≤ (Complex.log z).im := by
  obtain ⟨r1, r2⟩ := re_bounds B
  obtain ⟨d1, d2⟩ := im_bounds' B
  have hsq : (z.re - p.re) ^ 2 + z.im ^ 2 = (0.8 * p.im) ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have harg : z.arg ≤ 0.75 := by
    have := (le_abs_self _).trans ((Complex.abs_im_le_norm (Complex.log z - p.re)).trans h)
    simp only [Complex.sub_im, Complex.log_im, Complex.ofReal_im, sub_zero] at this
    linarith
  have hre0 : 0 ≤ z.re := by
    have h1 : |z.arg| ≤ π / 2 := by
      rw [abs_of_nonneg (Complex.arg_nonneg_iff.2 hi.le)]; linarith [Real.pi_gt_three]
    exact (Complex.abs_arg_le_pi_div_two_iff.1 h1)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hi)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 0.97 ≤ ‖z‖ := by
      refine le_of_sq_le_sq ?_ hz0.le
      rw [hn2]; nlinarith
    have h2 : -0.031 ≤ Real.log ‖z‖ := by
      have := Real.one_sub_inv_le_log_of_pos hz0
      have h3 : ‖z‖⁻¹ ≤ (0.97 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      norm_num at h3 ⊢; linarith
    rw [Complex.log_re]; nlinarith
  · have h1 : ‖z‖ ≤ 1.389 := by
      calc ‖z‖ = ‖(z - p.re) + p.re‖ := by congr 1; ring
        _ ≤ 0.8 * p.im + |p.re| := (norm_add_le _ _).trans (by
            rw [hz, Complex.norm_real, Real.norm_eq_abs])
        _ ≤ _ := by rw [abs_of_pos (by linarith)]; linarith
    rw [Complex.log_re]
    have := Real.log_le_sub_one_of_pos hz0
    nlinarith
  · rw [Complex.log_im]; exact Complex.arg_nonneg_iff.2 hi.le

end
end Num
end Levenstein
