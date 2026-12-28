import LevensteinConvergence.Renorm
import LevensteinConvergence.Eval

/-!
# The bound for the corrected iteration, base `e`

For `|x| ≤ 0.71`, `-0.33 ≤ Re x ≤ 0.43`, `0 ≤ Im x` the corrected polynomial is at most `0.85 ‖q‖`.
The numbers `Ac`, `Bc` need no justification: they only have to pass the tests.
-/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein
namespace Num

/-- approximate coefficients of `x`, `x²` in the correction of `x^{k+3}`, in units `10⁻⁵` -/
def Ac (k : ℕ) : ℤ :=
  [-91668, -8203, 14694, -2194, 14364, 7075, -8689, -2900, 477, -1150, 1383, 1513].getD k 0
def Bc (k : ℕ) : ℤ :=
  [12520, -41542, -4077, -5365, -6153, 10769, 5247, -3015, -395, -844, -1532, 763].getD k 0

/-- `x^{k+3} - A_k x - B_k x²` -/
noncomputable def yk (k : ℕ) (x : ℂ) : ℂ :=
  x ^ (k + 3) - ((Ac k / 100000 : ℝ) : ℂ) * x - ((Bc k / 100000 : ℝ) : ℂ) * x ^ 2

/-- `10⁵ g^{k+3} · yk k ((a+ib)/g)` -/
def yi (g a b : ℤ) (k : ℕ) : ℤ × ℤ :=
  let r := ipw a b (k + 3)
  (100000 * r.1 - Ac k * g ^ (k + 2) * a - Bc k * g ^ (k + 1) * (a * a - b * b),
   100000 * r.2 - Ac k * g ^ (k + 2) * b - Bc k * g ^ (k + 1) * (2 * a * b))

lemma yi_sound {g : ℤ} (hg : g ≠ 0) (a b : ℤ) (k : ℕ) :
    yk k (((a : ℂ) + b * I) / g)
      = (((yi g a b k).1 : ℂ) + (yi g a b k).2 * I) / (100000 * (g : ℂ) ^ (k + 3)) := by
  have h := ipw_sound a b (k + 3)
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  rw [yk, div_pow, ← h, eq_div_iff (by positivity)]
  simp only [yi]
  push_cast
  have e : (g : ℂ) ^ (k + 3) = g ^ (k + 1) * g ^ 2 := by ring
  have e2 : (g : ℂ) ^ (k + 2) = g ^ (k + 1) * g := by ring
  rw [e, e2]
  have h0 : (g : ℂ) ^ (k + 1) ≠ 0 := by positivity
  field_simp
  linear_combination (-(Bc k : ℂ) * b ^ 2 * g ^ (k + 1)) * I_sq

def cellSum (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => cellSum a b n +
      ((yi 100 a b n).1 * (yi 100 a b n).1 + (yi 100 a b n).2 * (yi 100 a b n).2) * 10000 ^ (12 - (n + 1))

lemma cellSum_sound (a b : ℤ) (n : ℕ) (hn : n ≤ 12) :
    ∑ k ∈ range n, ‖yk k (((a : ℂ) + b * I) / 100)‖ ^ 2 = cellSum a b n / (10 ^ 66 : ℝ) := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih =>
    have h100 := yi_sound (g := 100) (by norm_num) a b n
    push_cast at h100
    rw [sum_range_succ, ih (by omega), h100, norm_div, div_pow, norm_int, cellSum]
    have e1 : ‖(100000 * 100 ^ (n + 3) : ℂ)‖ ^ 2 = 100000 ^ 2 * 10000 ^ (n + 3) := by
      rw [norm_mul, norm_pow]; norm_num
      rw [mul_pow, ← pow_mul, mul_comm (n + 3) 2, pow_mul]; norm_num
    have e2 : (10 : ℝ) ^ 66 = 100000 ^ 2 * 10000 ^ (n + 3) * 10000 ^ (12 - (n + 1)) := by
      rw [mul_assoc, ← pow_add, show n + 3 + (12 - (n + 1)) = 14 by omega]; norm_num
    rw [e1, e2]
    have h1 : (0 : ℝ) < 10000 ^ (n + 3) := by positivity
    have h2 : (0 : ℝ) < 10000 ^ (12 - (n + 1)) := by positivity
    push_cast
    generalize (10000 : ℝ) ^ (n + 3) = s at *
    generalize (10000 : ℝ) ^ (12 - (n + 1)) = t at *
    field_simp

def cellOK (i j : ℕ) : Bool :=
  let a : ℤ := 2 * i - 32
  let b : ℤ := 2 * j + 1
  decide (5244 < a * a + b * b) || decide (100 * cellSum a b 12 ≤ 50 * 10 ^ 66)

set_option maxRecDepth 100000 in
lemma cells_ok : ∀ i < 38, ∀ j < 37, cellOK i j = true := by decide +kernel

lemma pick {x : ℝ} {n : ℕ} (hn : 0 < n) (h0 : 0 ≤ x) (h1 : x ≤ n) :
    ∃ i < n, |x - i - 1 / 2| ≤ 1 / 2 := by
  by_cases h : ⌊x⌋₊ < n
  · refine ⟨_, h, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one x]
  · have h2 : (n : ℝ) ≤ x := (Nat.le_floor_iff h0).1 (not_lt.1 h)
    have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    refine ⟨n - 1, by omega, ?_⟩
    rw [e, abs_le]; constructor <;> linarith

/-- Lipschitz constants of `yk` on `|x| ≤ 0.73` -/
def Lk (k : ℕ) : ℚ := (k + 3) * (73 / 100) ^ (k + 2) + |(Ac k : ℚ)| / 100000 + 146 / 100 * |(Bc k : ℚ)| / 100000

lemma yk_lip (k : ℕ) {x y : ℂ} (hx : ‖x‖ ≤ 0.73) (hy : ‖y‖ ≤ 0.73) :
    ‖yk k x - yk k y‖ ≤ (Lk k : ℝ) * ‖x - y‖ := by
  have e : yk k x - yk k y = (x ^ (k + 2 + 1) - y ^ (k + 2 + 1))
      + (-((Ac k / 100000 : ℝ) : ℂ) * (x - y) + -((Bc k / 100000 : ℝ) : ℂ) * ((x + y) * (x - y))) := by
    simp only [yk]; ring
  rw [e]
  have h1 := pow_diff hx hy (k + 2)
  have h2 : ‖x + y‖ ≤ 1.46 := (norm_add_le _ _).trans (by linarith)
  refine (norm_add_le _ _).trans ((add_le_add h1 (norm_add_le _ _)).trans ?_)
  simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 100000)]
  have h3 : ‖x + y‖ * ‖x - y‖ ≤ 1.46 * ‖x - y‖ := by gcongr
  calc _ ≤ ((k + 2 : ℕ) + 1) * 0.73 ^ (k + 2) * ‖x - y‖ + (|(Ac k : ℝ)| / 100000 * ‖x - y‖
        + |(Bc k : ℝ)| / 100000 * (1.46 * ‖x - y‖)) := by gcongr
    _ = _ := by rw [Lk]; push_cast; ring

lemma Lk_sum : ∑ k ∈ range 12, Lk k ^ 2 ≤ 22 := by decide +kernel

lemma region_sum {x : ℂ} (hx : ‖x‖ ≤ 0.71) (h1 : -0.33 ≤ x.re) (h2 : x.re ≤ 0.43) (h3 : 0 ≤ x.im) :
    ∑ k ∈ range 12, ‖yk k x‖ ^ 2 ≤ 0.61 := by
  have h4 : x.im ≤ 0.71 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hx)
  obtain ⟨i, hi, hi'⟩ := pick (x := 50 * x.re + 16.5) (n := 38) (by norm_num) (by linarith)
    (by push_cast; linarith)
  obtain ⟨j, hj, hj'⟩ := pick (x := 50 * x.im) (n := 37) (by norm_num) (by linarith)
    (by push_cast; linarith)
  set a : ℤ := 2 * i - 32 with ha
  set b : ℤ := 2 * j + 1 with hb
  set c : ℂ := ((a : ℂ) + b * I) / 100 with hc
  have cre : c.re = a / 100 := by simp [hc]
  have cim : c.im = b / 100 := by simp [hc]
  have d1 : |x.re - c.re| ≤ 1 / 100 := by
    rw [cre, ha]; push_cast; rw [abs_le] at hi' ⊢; constructor <;> linarith
  have d2 : |x.im - c.im| ≤ 1 / 100 := by
    rw [cim, hb]; push_cast; rw [abs_le] at hj' ⊢; constructor <;> linarith
  have hd : ‖x - c‖ ≤ 0.01415 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have := abs_mul_abs_self (x.re - c.re)
    have := abs_mul_abs_self (x.im - c.im)
    nlinarith [abs_nonneg (x.re - c.re), abs_nonneg (x.im - c.im)]
  have hcn : ‖c‖ ≤ 0.72415 := by
    calc ‖c‖ = ‖x - (x - c)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have hcell := cells_ok i hi j hj
  simp only [cellOK, Bool.or_eq_true, decide_eq_true_eq] at hcell
  have hsum : ∑ k ∈ range 12, ‖yk k c‖ ^ 2 ≤ 0.5 := by
    rcases hcell with h | h
    · exfalso
      have h5 : ‖c‖ ^ 2 = ((a * a + b * b : ℤ) : ℝ) / 10000 := by
        rw [Complex.sq_norm, Complex.normSq_apply, cre, cim]; push_cast; ring
      have h6 : (5244 : ℝ) < ((a * a + b * b : ℤ) : ℝ) := by exact_mod_cast h
      nlinarith [norm_nonneg c]
    · rw [cellSum_sound _ _ _ le_rfl, div_le_iff₀ (by positivity)]
      have : (100 * cellSum a b 12 : ℝ) ≤ 50 * 10 ^ 66 := by exact_mod_cast h
      linarith
  have hk : ∀ k, ‖yk k x‖ ^ 2 ≤ 1.15 * ‖yk k c‖ ^ 2 + 7.7 * ((Lk k : ℝ) ^ 2 * 0.01415 ^ 2) := by
    intro k
    have h5 := yk_lip k (hx.trans (by norm_num)) (hcn.trans (by norm_num : (0.72415 : ℝ) ≤ 0.73))
    have hL : (0 : ℝ) ≤ Lk k := by
      have : (0 : ℚ) ≤ Lk k := by unfold Lk; positivity
      exact_mod_cast this
    have h6 : ‖yk k x‖ ≤ ‖yk k c‖ + Lk k * 0.01415 := by
      calc ‖yk k x‖ = ‖yk k c + (yk k x - yk k c)‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact h5.trans (by gcongr))
    calc _ ≤ (‖yk k c‖ + Lk k * 0.01415) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (0.15 * ‖yk k c‖ - Lk k * 0.01415)]
  refine (sum_le_sum fun k _ => hk k).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
  have hL : ∑ k ∈ range 12, (Lk k : ℝ) ^ 2 ≤ 22 := by exact_mod_cast Lk_sum
  nlinarith

end Num

namespace Data
open Levenstein.Num
variable {D : Data}

lemma cA_lin (h : D.det ≠ 0) (r t : ℝ) (d : ℂ) : D.cA (r * D.du + t * D.dv + d) = r + D.cA d := by
  have e : (conj (r * D.du + t * D.dv + d) * D.dv).im = r * D.det + (conj d * D.dv).im := by
    simp only [det, map_add, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [cA, e, cA, add_div, mul_div_assoc, div_self h, mul_one]
lemma cB_lin (h : D.det ≠ 0) (r t : ℝ) (d : ℂ) : D.cB (r * D.du + t * D.dv + d) = t + D.cB d := by
  have e : (conj D.du * (r * D.du + t * D.dv + d)).im = t * D.det + (conj D.du * d).im := by
    simp only [det, Complex.mul_im, Complex.add_im,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [cB, e, cB, add_div, mul_div_assoc, div_self h, mul_one]

/-- sum of a finite and a geometric part -/
lemma split_sum {f : ℕ → ℝ} {S C x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hC : 0 ≤ C)
    (hf : ∀ k, 0 ≤ f k) (h1 : ∑ k ∈ range 12, f k ≤ S) (h2 : ∀ k, 12 ≤ k → f k ≤ C * x ^ (k + 3))
    (N : ℕ) : ∑ k ∈ range N, f k ≤ S + C * x ^ 15 / (1 - x) := by
  have h3 : ∑ k ∈ range N, f k ≤ ∑ k ∈ range (12 + N), f k :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k _ _ => hf k
  refine h3.trans ?_
  rw [sum_range_add]
  refine add_le_add h1 ((sum_le_sum fun k _ => h2 (12 + k) (by omega)).trans ?_)
  have e : ∀ k, C * x ^ (12 + k + 3) = C * x ^ 15 * x ^ k := fun k => by ring
  simp_rw [e]
  rw [← mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one hx hx1]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one hx hx1).sum_le_tsum _ fun _ _ => by positivity) (by positivity)

lemma Ac_big {k : ℕ} (h : 12 ≤ k) : Ac k = 0 ∧ Bc k = 0 := by
  constructor <;> simp [Ac, Bc, List.getD_eq_getElem?_getD, h]

/-- The estimate for the corrected polynomial at one point. -/
theorem corr0_bound (hdet : 0.6 ≤ |D.det|) (h0 : ‖D.X (D.w 0)‖ ≤ 0.71)
    (h1 : ‖D.X (D.expb (D.w 0))‖ ≤ 0.71)
    (hres : ∀ k < 12, ‖yk k (D.X (D.expb (D.w 0))) - yk k (D.X (D.w 0))‖ ≤ 1 / 500)
    {z : ℂ} (hx : ‖D.X z‖ ≤ 0.71) (hr1 : -0.33 ≤ (D.X z).re) (hr2 : (D.X z).re ≤ 0.43)
    (hr3 : 0 ≤ (D.X z).im) {n : ℕ} (hn : 0 < n) (q : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖D.corr0 (D.poly q) z‖ ≤ 0.85 * ‖q‖ := by
  have hd0 : D.det ≠ 0 := by rintro h; rw [h] at hdet; norm_num at hdet
  set x0 := D.X (D.w 0) with hx0
  set x1 := D.X (D.expb (D.w 0)) with hx1
  set x := D.X z with hxd
  -- the coefficients as a sequence
  obtain ⟨N, hN⟩ : ∃ N, 2 * n = N + 2 := ⟨2 * n - 2, by omega⟩
  set c : ℕ → ℝ := fun m => if h : m < 2 * n then q ⟨m, h⟩ else 0 with hc
  have hpoly : ∀ u, D.poly q u = c 0 * D.X u + c 1 * D.X u ^ 2
      + ∑ k ∈ range N, (c (k + 2) : ℂ) * D.X u ^ (k + 3) := by
    intro u
    have : D.poly q u = ∑ m ∈ range (2 * n), (c m : ℂ) * D.X u ^ (m + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => (c m : ℂ) * D.X u ^ (m + 1))]
      exact sum_congr rfl fun m _ => by simp [hc]
    rw [this, hN, sum_range_succ', sum_range_succ']
    simp only [zero_add, pow_one]; ring
  have hnorm : ∑ k ∈ range N, c (k + 2) ^ 2 ≤ ‖q‖ ^ 2 := by
    have : ‖q‖ ^ 2 = ∑ m ∈ range (2 * n), c m ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun m => c m ^ 2)]
      exact sum_congr rfl fun m _ => by simp [hc]
    rw [this, hN, sum_range_succ', sum_range_succ']
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c (0 + 1))]
  have hCS : ∀ (y : ℕ → ℂ) (M : ℝ), 0 ≤ M → ∑ k ∈ range N, ‖y k‖ ^ 2 ≤ M ^ 2 →
      ‖∑ k ∈ range N, (c (k + 2) : ℂ) * y k‖ ≤ M * ‖q‖ := by
    intro y M hM hy
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ (∑ k ∈ range N, |c (k + 2)| * ‖y k‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ k ∈ range N, |c (k + 2)| ^ 2) * ∑ k ∈ range N, ‖y k‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ‖q‖ ^ 2 * M ^ 2 := by simp_rw [sq_abs]; gcongr
      _ = _ := by ring
  have hbig : ∀ k, 12 ≤ k → ∀ u, yk k u = u ^ (k + 3) := by
    intro k hk u; simp [yk, Ac_big hk]
  set R : ℕ → ℂ := fun k => yk k x1 - yk k x0 with hR
  set P := ∑ k ∈ range N, (c (k + 2) : ℂ) * R k with hP
  set α : ℝ := ∑ k ∈ range N, c (k + 2) * (Ac k / 100000) with hα
  set β : ℝ := ∑ k ∈ range N, c (k + 2) * (Bc k / 100000) with hβ
  have hdec : ∀ u : ℂ, ∑ k ∈ range N, (c (k + 2) : ℂ) * u ^ (k + 3)
      = ∑ k ∈ range N, (c (k + 2) : ℂ) * yk k u + α * u + β * u ^ 2 := by
    intro u
    rw [hα, hβ]; push_cast
    rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [yk]; push_cast; ring
  have hjump : -D.jump (D.poly q) = ((-(c 0 + α) : ℝ) : ℂ) * D.du + ((-(c 1 + β) : ℝ) : ℂ) * D.dv + -P := by
    have hP' : P = ∑ k ∈ range N, (c (k + 2) : ℂ) * yk k x1 - ∑ k ∈ range N, (c (k + 2) : ℂ) * yk k x0 := by
      rw [hP, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by simp only [hR]; ring
    rw [jump, hpoly, hpoly, hdec, hdec, hP', du, dv]; push_cast; ring
  have key : D.corr0 (D.poly q) z = ∑ k ∈ range N, (c (k + 2) : ℂ) * yk k x
      + D.cA (-P) * x + D.cB (-P) * x ^ 2 := by
    rw [corr0, shift, hjump, cA_lin hd0, cB_lin hd0, hpoly, hdec]; push_cast; ring
  have b1 : ‖∑ k ∈ range N, (c (k + 2) : ℂ) * yk k x‖ ≤ 0.79 * ‖q‖ := by
    refine hCS _ _ (by norm_num) ((split_sum (f := fun k => ‖yk k x‖ ^ 2) (x := 0.71 ^ 2) (C := 1)
      (by norm_num) (by norm_num) (by norm_num) (fun _ => by positivity)
      (region_sum hx hr1 hr2 hr3) (fun k hk => ?_) N).trans (by norm_num))
    simp only [hbig k hk, norm_pow, one_mul]
    rw [← pow_mul, mul_comm, pow_mul]; gcongr
  have b2 : ‖P‖ ≤ 0.02 * ‖q‖ := by
    refine hCS _ _ (by norm_num) ((split_sum (f := fun k => ‖R k‖ ^ 2) (x := 0.71 ^ 2) (C := 4)
      (S := 12 * (1 / 500) ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (fun _ => by positivity) ?_ (fun k hk => ?_) N).trans
        (by norm_num))
    · calc _ ≤ ∑ k ∈ range 12, ((1 : ℝ) / 500) ^ 2 := sum_le_sum fun k hk => by
            gcongr; exact hres k (mem_range.1 hk)
        _ = _ := by simp
    · simp only [hR, hbig k hk]
      have : ‖x1 ^ (k + 3) - x0 ^ (k + 3)‖ ≤ 2 * 0.71 ^ (k + 3) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, norm_pow, two_mul]; gcongr
      have e : (4 : ℝ) * (0.71 ^ 2) ^ (k + 3) = (2 * 0.71 ^ (k + 3)) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k + 3)]; norm_num
      rw [e]; gcongr
  have hq := norm_nonneg q
  have hdu : ‖D.du‖ ≤ 1.42 := (norm_sub_le _ _).trans (by linarith)
  have hdv : ‖D.dv‖ ≤ 1.01 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow]; nlinarith [norm_nonneg x0, norm_nonneg x1]
  have b3 : ‖(D.cA (-P) : ℂ) * x‖ ≤ 0.02 * ‖q‖ * (1.01 / 0.6) * 0.71 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((cA_le _).trans ?_) hx (norm_nonneg _) (by positivity)
    rw [norm_neg]; gcongr
  have b4 : ‖(D.cB (-P) : ℂ) * x ^ 2‖ ≤ 0.02 * ‖q‖ * (1.42 / 0.6) * 0.71 ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    refine mul_le_mul ((cB_le _).trans ?_) (by gcongr) (by positivity) (by positivity)
    rw [norm_neg]; gcongr
  rw [key]
  refine (norm_add₃_le.trans (add_le_add (add_le_add b1 b3) b4)).trans ?_
  nlinarith

end Data
end Levenstein
