import LevensteinConvergence.Kneser

/-!
# Verified numerics for base `e`

Points are pairs of integers in units of `2^{-30}`. All tests are decided by the kernel with integer
arithmetic; the theorems in this file translate a passed test into an analytic estimate.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- the unit `2^{30}` -/
abbrev T : ℤ := 1073741824

noncomputable def cx (x y : ℤ) : ℂ := ⟨x / (T : ℝ), y / (T : ℝ)⟩

lemma cx_eq (x y : ℤ) : cx x y = ((x : ℂ) + y * I) / (T : ℂ) := by
  apply Complex.ext <;> simp [cx, Complex.div_re, Complex.div_im, Complex.normSq] <;> field_simp

lemma T_pos : (0 : ℝ) < (T : ℝ) := by norm_num

lemma norm_int (u v : ℤ) : ‖(u : ℂ) + v * I‖ ^ 2 = ((u * u + v * v : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp

lemma norm_int_le {u v : ℤ} {d : ℤ} (hd : 0 ≤ d) (h : u * u + v * v ≤ d * d) :
    ‖(u : ℂ) + v * I‖ ≤ d := by
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ hd'
  rw [norm_int]; have : ((u * u + v * v : ℤ) : ℝ) ≤ ((d * d : ℤ) : ℝ) := by exact_mod_cast h
  refine this.trans (le_of_eq ?_); push_cast; ring

lemma le_norm_int {u v : ℤ} {d : ℤ} (h : d * d ≤ u * u + v * v) :
    (d : ℝ) ≤ ‖(u : ℂ) + v * I‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_int]; have : ((d * d : ℤ) : ℝ) ≤ ((u * u + v * v : ℤ) : ℝ) := by exact_mod_cast h
  refine le_trans (le_of_eq ?_) this; push_cast; ring

lemma norm_cx (x y : ℤ) : ‖cx x y‖ = ‖(x : ℂ) + y * I‖ / (T : ℝ) := by
  rw [cx_eq, norm_div]; congr 1; simp

lemma cx_sub (x y a b : ℤ) : cx x y - cx a b = cx (x - a) (y - b) := by
  rw [cx_eq, cx_eq, cx_eq]; push_cast; ring

lemma norm_cx_le {x y d : ℤ} (hd : 0 ≤ d) (h : x * x + y * y ≤ d * d) :
    ‖cx x y‖ ≤ d / (T : ℝ) := by
  rw [norm_cx]; exact div_le_div_of_nonneg_right (norm_int_le hd h) T_pos.le

lemma le_norm_cx {x y d : ℤ} (h : d * d ≤ x * x + y * y) : d / (T : ℝ) ≤ ‖cx x y‖ := by
  rw [norm_cx]; exact div_le_div_of_nonneg_right (le_norm_int h) T_pos.le

/-! ### The exponential function -/

/-- Horner scheme for the Taylor polynomial of `exp` at `(x+iy)/T`: numerator and denominator -/
def H (x y : ℤ) : ℕ → ℕ → ℤ × ℤ × ℤ
  | 0, _ => (1, 0, 1)
  | n + 1, k =>
    let r := H x y n (k + 1)
    let D := k * T * r.2.2
    (D + (x * r.1 - y * r.2.1), x * r.2.1 + y * r.1, D)

noncomputable def hor (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n + 1, k => 1 + z / k * hor z n (k + 1)

lemma H_sound (x y : ℤ) (n : ℕ) : ∀ k : ℕ, 0 < k → 0 < (H x y n k).2.2 ∧
    ((H x y n k).1 : ℂ) + (H x y n k).2.1 * I = (H x y n k).2.2 * hor (cx x y) n k := by
  induction n with
  | zero => intro k _; simp [H, hor]
  | succ n ih =>
    intro k hk
    obtain ⟨h1, h2⟩ := ih (k + 1) k.succ_pos
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hT : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
    refine ⟨?_, ?_⟩
    · simp only [H]; have : (0 : ℤ) < k := by exact_mod_cast hk
      have hT' : (0 : ℤ) < T := by norm_num
      positivity
    · simp only [H, hor]
      rw [cx_eq] at h2 ⊢
      have e : (k : ℂ) * (T : ℂ) * ((H x y n (k + 1)).2.2 : ℂ)
          * (1 + ((x : ℂ) + y * I) / (T : ℂ) / k * hor (((x : ℂ) + y * I) / (T : ℂ)) n (k + 1))
          = k * (T : ℂ) * ((H x y n (k + 1)).2.2 : ℂ)
            + (x + y * I) * (((H x y n (k + 1)).2.2 : ℂ)
              * hor (((x : ℂ) + y * I) / (T : ℂ)) n (k + 1)) := by
        field_simp
      push_cast at e h2 ⊢
      rw [e, ← h2]
      linear_combination (-(y : ℂ) * ((H x y n (k + 1)).2.1 : ℂ)) * I_mul_I

lemma hor_sum (z : ℂ) : hor z 19 1 = ∑ m ∈ Finset.range 20, z ^ m / m.factorial := by
  simp only [hor, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- test for `|exp((x+iy)/T) - (a+ib)/T| ≤ 16/T` -/
def expok (x y a b : ℤ) : Bool :=
  let r := H x y 19 1
  let u := r.1 * T - a * r.2.2
  let v := r.2.1 * T - b * r.2.2
  decide (x * x + y * y ≤ (3 * T) * (3 * T)) && decide (u * u + v * v ≤ (8 * r.2.2) * (8 * r.2.2))

lemma expok_sound {x y a b : ℤ} (h : expok x y a b = true) :
    ‖cexp (cx x y) - cx a b‖ ≤ 16 / (T : ℝ) := by
  simp only [expok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := H_sound x y 19 1 one_pos
  set r := H x y 19 1
  have hz : ‖cx x y‖ ≤ 3 := by
    refine (norm_cx_le (by norm_num) h1).trans (le_of_eq ?_); norm_num
  have h5 : ‖cexp (cx x y) - hor (cx x y) 19 1‖ ≤ 8 / (T : ℝ) := by
    rw [hor_sum]
    refine (Complex.exp_bound' (n := 20) ?_).trans ?_
    · norm_num; linarith
    · have : ‖cx x y‖ ^ 20 ≤ 3 ^ 20 := by gcongr
      calc ‖cx x y‖ ^ 20 / (Nat.factorial 20 : ℝ) * 2 ≤ 3 ^ 20 / (Nat.factorial 20 : ℝ) * 2 := by gcongr
        _ ≤ _ := by norm_num [Nat.factorial]
  have hD : (0 : ℝ) < r.2.2 := by exact_mod_cast h3
  have hD' : (r.2.2 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hT : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
  have h6 : ‖hor (cx x y) 19 1 - cx a b‖ ≤ 8 / (T : ℝ) := by
    have e : hor (cx x y) 19 1 - cx a b
        = (((r.1 * T - a * r.2.2 : ℤ) : ℂ) + ((r.2.1 * T - b * r.2.2 : ℤ) : ℂ) * I)
          / ((r.2.2 : ℂ) * (T : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero hD' hT), cx_eq a b]
      have : ((r.1 * T - a * r.2.2 : ℤ) : ℂ) + ((r.2.1 * T - b * r.2.2 : ℤ) : ℂ) * I
          = (r.1 + r.2.1 * I) * (T : ℂ) - (a + b * I) * r.2.2 := by push_cast; ring
      rw [this, h4]; field_simp
    have h7 := norm_int_le (by positivity) h2
    rw [e, norm_div, norm_mul, div_le_div_iff₀ (by positivity) T_pos]
    have e2 : ‖(r.2.2 : ℂ)‖ = r.2.2 := by
      rw [Complex.norm_intCast, abs_of_pos hD]
    have e3 : ‖((T : ℤ) : ℂ)‖ = (T : ℝ) := by rw [Complex.norm_intCast, abs_of_pos T_pos]
    rw [e2, e3]
    push_cast at h7 ⊢
    nlinarith [T_pos]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (hor (cx x y) 19 1) _
    _ ≤ 8 / (T : ℝ) + 8 / (T : ℝ) := add_le_add h5 h6
    _ = _ := by ring

/-! ### Logarithms -/

/-- a logarithm `s` of `w` is close to `l` if `w` is close to `e^l` and the branch is right -/
lemma log_near {s l w : ℂ} {δ ε : ℝ} (hs : cexp s = w) (hw : ‖w - cexp l‖ ≤ δ)
    (hε : δ ≤ ε * (‖cexp l‖ - δ)) (hδ : δ < ‖cexp l‖) (hb : |s.im - l.im| + ε < 2 * π) :
    ‖s - l‖ ≤ ε := by
  have h0 : 0 < ‖cexp l‖ - δ := sub_pos.2 hδ
  have h1 : 0 < ‖cexp l‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hw
  set u := w / cexp l - 1 with hu
  have hun : ‖u‖ ≤ δ / ‖cexp l‖ := by
    have : u = (w - cexp l) / cexp l := by rw [hu]; field_simp
    rw [this, norm_div]; gcongr
  have hu1 : ‖u‖ < 1 := hun.trans_lt ((div_lt_one h1).2 hδ)
  have hv : ‖Complex.log (1 + u)‖ ≤ ε := by
    have h2 := Complex.norm_log_one_add_le hu1
    have h3 : 0 < 1 - ‖u‖ := sub_pos.2 hu1
    have h4 : ‖u‖ * (‖cexp l‖) ≤ δ := by rwa [le_div_iff₀ h1] at hun
    have h5 : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 + ‖u‖ ≤ ‖u‖ / (1 - ‖u‖) := by
      rw [← sub_nonneg]
      have : ‖u‖ / (1 - ‖u‖) - (‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 + ‖u‖) = ‖u‖ ^ 2 / (2 * (1 - ‖u‖)) := by
        field_simp; ring
      rw [this]; positivity
    refine h2.trans (h5.trans ?_)
    rw [div_le_iff₀ h3]
    have hε0 : 0 ≤ ε := by
      by_contra h; rw [not_le] at h; nlinarith
    have h6 : ‖u‖ * ‖cexp l‖ ≤ ε * (1 - ‖u‖) * ‖cexp l‖ := by nlinarith
    exact le_of_mul_le_mul_right h6 h1
  have hw0 : w ≠ 0 := by rw [← hs]; exact Complex.exp_ne_zero _
  have he : cexp (s - l) = cexp (Complex.log (1 + u)) := by
    have : 1 + u = w / cexp l := by rw [hu]; ring
    rw [this, Complex.exp_log (div_ne_zero hw0 (Complex.exp_ne_zero _)), Complex.exp_sub, hs]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [Complex.sub_im, Complex.add_im] at him
  have e : ((n : ℂ) * (2 * π * I)).im = n * (2 * π) := by simp
  rw [e] at him
  have h7 := (Complex.abs_im_le_norm (Complex.log (1 + u))).trans hv
  have hπ := Real.pi_pos
  have h8 : |(n : ℝ) * (2 * π)| < 2 * π := by
    have : (n : ℝ) * (2 * π) = (s.im - l.im) - (Complex.log (1 + u)).im := by linarith
    rw [this]; exact (abs_sub _ _).trans_lt (by linarith)
  have h9 : |(n : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h8; nlinarith
  have h10 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h9
    exact Int.abs_lt_one_iff.1 this
  rw [hn, h10]; simpa using hv

/-- the argument of a number near `1` -/
lemma arg_near {u : ℂ} (hu : ‖u‖ < 1) : |(1 + u).arg| ≤ π / 2 * ‖u‖ := by
  have hre : 0 < (1 + u).re := by
    have := (abs_le.1 (Complex.abs_re_le_norm u)).1; simp; linarith
  have h1 : |(1 + u).arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 hre.le
  have hne : (0 : ℝ) < ‖1 + u‖ := norm_pos_iff.2 fun h => by rw [h] at hre; simp at hre
  have h2 := Real.mul_le_sin (abs_nonneg _) h1
  have h3 : Real.sin |(1 + u).arg| ≤ ‖u‖ := by
    have e : Real.sin |(1 + u).arg| = |Real.sin (1 + u).arg| := by
      rcases abs_cases (1 + u).arg with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi h' (by rw [h] at h1; linarith [Real.pi_pos])
      · rw [h, Real.sin_neg, abs_of_nonpos]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h'.le (by rw [h] at h1; linarith [Real.pi_pos])
    rw [e, Complex.sin_arg, abs_div, abs_of_pos hne, div_le_iff₀ hne]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    nlinarith [sq_nonneg (u.re + u.re ^ 2 + u.im ^ 2)]
  have hπ := Real.pi_pos
  have h4 := h2.trans h3
  calc |(1 + u).arg| = π / 2 * (2 / π * |(1 + u).arg|) := by field_simp
    _ ≤ _ := by gcongr

end Num
end Levenstein
