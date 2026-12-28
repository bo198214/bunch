import LevensteinConvergence.Error

/-!
# The iteration of `sexpinit`

Before every step the program corrects the first two coefficients (`renormr`) such that
`α(b^{w₀}) = α(w₀) + 1` holds at the starting point `w₀` of the curve. The numbers `n`, `Q` may change
from step to step. `Corrected` are the estimates needed; `sexpinit_error` is the resulting recursion.
-/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein
namespace Data
variable (D : Data)

/-- `x(b^{w₀}) - x(w₀)` -/
noncomputable def du : ℂ := D.X (D.expb (D.w 0)) - D.X (D.w 0)
/-- `x(b^{w₀})² - x(w₀)²` -/
noncomputable def dv : ℂ := D.X (D.expb (D.w 0)) ^ 2 - D.X (D.w 0) ^ 2
/-- determinant of the 2×2 system for the correction -/
noncomputable def det : ℝ := (conj D.du * D.dv).im
/-- the real solution `(a₁, a₂)` of `a₁ du + a₂ dv = d` -/
noncomputable def cA (d : ℂ) : ℝ := (conj d * D.dv).im / D.det
noncomputable def cB (d : ℂ) : ℝ := (conj D.du * d).im / D.det
/-- `f(b^{w₀}) - f(w₀)` -/
noncomputable def jump (f : ℂ → ℂ) : ℂ := f (D.expb (D.w 0)) - f (D.w 0)
/-- `f + a₁ x + a₂ x²` such that the jump increases by `d` -/
noncomputable def shift (d : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z + D.cA d * D.X z + D.cB d * D.X z ^ 2
/-- The correction `renormr`: `f(b^{w₀}) = f(w₀) + 1` afterwards. -/
noncomputable def corr (f : ℂ → ℂ) : ℂ → ℂ := D.shift (1 - D.jump f) f
/-- the linear part of the correction -/
noncomputable def corr0 (f : ℂ → ℂ) : ℂ → ℂ := D.shift (-D.jump f) f

/-- One step of `sexpinit`: correct, compute the right hand sides, interpolate at `2n'` points. -/
noncomputable def cstep (Q n' : ℕ) {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin (2 * n')) :=
  WithLp.toLp 2 fun m =>
    proj n' (fun j => D.rhs Q (D.corr (D.approx q)) (D.node n' j) - D.Lf (D.node n' j)) m

/-- The geometric hypotheses for the corrected iteration. -/
structure Corrected (κ : ℝ) : Prop where
  r_pos : 0 < D.r
  ρ_nonneg : 0 ≤ D.ρ
  ρ_lt : D.ρ < 1
  κ_nonneg : 0 ≤ κ
  κ_lt : κ < 1
  curve : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D.X (D.w t)‖ ≤ 1
  start : ‖D.X (D.expb (D.w 0))‖ ≤ 1
  det_ne : D.det ≠ 0
  boundE : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → D.CondE z →
    ∀ (n : ℕ) (q : EuclideanSpace ℝ (Fin (2 * n))), 0 < n →
      ‖D.corr0 (D.poly q) (D.expb z)‖ ≤ κ * ‖q‖
  boundL : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → D.CondL z →
    ∀ (n : ℕ) (q : EuclideanSpace ℝ (Fin (2 * n))), 0 < n →
      ‖D.corr0 (D.poly q) (D.logb z)‖ ≤ κ * ‖q‖
  theta : ∃ s k : ℝ, 0 ≤ s ∧ s < 1 ∧ 0 ≤ k ∧
    (∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (n : ℕ) (q : EuclideanSpace ℝ (Fin (2 * n))), 0 < n →
      ‖D.corr0 (D.poly q) (D.w t)‖ ≤ k * ‖q‖) ∧
    k ^ 2 / (1 - s ^ 2) ≤ κ ^ 2

variable {D}

lemma cAB_solve (h : D.det ≠ 0) (d : ℂ) : (D.cA d : ℂ) * D.du + D.cB d * D.dv = d := by
  have e : D.det = D.du.re * D.dv.im - D.du.im * D.dv.re := by
    simp only [det, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h' := h
  rw [e] at h'
  apply Complex.ext
  · simp only [cA, cB, e, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h']; ring
  · simp only [cA, cB, e, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h']; ring

lemma cA_sub (d d' : ℂ) : D.cA d - D.cA d' = D.cA (d - d') := by
  simp only [cA, map_sub, sub_mul, Complex.sub_im]; ring
lemma cB_sub (d d' : ℂ) : D.cB d - D.cB d' = D.cB (d - d') := by
  simp only [cB, mul_sub, Complex.sub_im]; ring
lemma cA_zero : D.cA 0 = 0 := by simp [cA]
lemma cB_zero : D.cB 0 = 0 := by simp [cB]
lemma cA_le (d : ℂ) : |D.cA d| ≤ ‖d‖ * (‖D.dv‖ / |D.det|) := by
  rw [cA, abs_div, ← mul_div_assoc]
  gcongr
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
lemma cB_le (d : ℂ) : |D.cB d| ≤ ‖d‖ * (‖D.du‖ / |D.det|) := by
  rw [cB, abs_div, ← mul_div_assoc]
  gcongr
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, mul_comm]

/-- the corrected function has the correct jump -/
lemma jump_shift (h : D.det ≠ 0) (d : ℂ) (f : ℂ → ℂ) : D.jump (D.shift d f) = D.jump f + d := by
  conv_rhs => rw [← cAB_solve h d]
  simp only [jump, shift, du, dv]; ring

lemma corr_sub {f g : ℂ → ℂ} (z : ℂ) :
    D.corr f z - D.corr g z = D.corr0 (fun z => f z - g z) z := by
  have e1 := cA_sub (D := D) (1 - D.jump f) (1 - D.jump g)
  have e2 := cB_sub (D := D) (1 - D.jump f) (1 - D.jump g)
  have e3 : (1 - D.jump f) - (1 - D.jump g) = -D.jump fun z => f z - g z := by
    simp only [jump]; ring
  rw [e3] at e1 e2
  simp only [corr, corr0, shift, ← e1, ← e2]; push_cast; ring

/-- the exact function is not changed -/
lemma corr_exact {Φ : ℂ → ℂ} (h : D.jump Φ = 1) : D.corr Φ = Φ := by
  funext z; simp [corr, shift, h, cA_zero, cB_zero]

/-- crude bound for the correction of a small function -/
lemma corr0_small {κ : ℝ} (G : D.Corrected κ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (g : ℂ → ℂ) (τ : ℝ),
    (∀ z, ‖D.X z‖ ≤ 1 → ‖g z‖ ≤ τ) → ∀ z, ‖D.X z‖ ≤ 1 → ‖D.corr0 g z‖ ≤ K * τ := by
  set a := ‖D.dv‖ / |D.det|
  set b := ‖D.du‖ / |D.det|
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  refine ⟨1 + 2 * (a + b), by linarith, fun g τ hg z hz => ?_⟩
  have hτ : 0 ≤ τ := (norm_nonneg _).trans (hg z hz)
  have hj : ‖-D.jump g‖ ≤ 2 * τ := by
    rw [norm_neg, jump]
    refine (norm_sub_le _ _).trans ?_
    linarith [hg _ G.start, hg _ (G.curve 0 (by simp))]
  have h1 := (cA_le (-D.jump g)).trans (mul_le_mul_of_nonneg_right hj ha)
  have h2 := (cB_le (-D.jump g)).trans (mul_le_mul_of_nonneg_right hj hb)
  have h3 : ‖(D.cA (-D.jump g) : ℂ) * D.X z‖ ≤ 2 * τ * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans h1
  have h4 : ‖(D.cB (-D.jump g) : ℂ) * D.X z ^ 2‖ ≤ 2 * τ * b := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans h2
  calc ‖D.corr0 g z‖ ≤ τ + 2 * τ * a + 2 * τ * b :=
        norm_add₃_le.trans (add_le_add (add_le_add (hg z hz) h3) h4)
    _ = _ := by ring

/-- the two right hand sides after the correction differ by at most `κ ‖q - q'‖` -/
lemma crhs_bound {κ : ℝ} (G : D.Corrected κ) {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n)
    (q q' : EuclideanSpace ℝ (Fin (2 * n))) {z : ℂ} (hz : ‖z - D.c‖ = D.r) (hz' : 0 < z.im)
    {f f' : ℂ → ℂ} (hff : ∀ z, f z - f' z = D.corr0 (D.poly (q - q')) z) :
    ‖D.rhs Q f z - D.rhs Q f' z‖ ≤ κ * ‖q - q'‖ := by
  unfold rhs
  split_ifs with h1 h2
  · rw [sub_sub_sub_cancel_right, hff]; exact G.boundE z hz hz' h1 n _ hn
  · rw [add_sub_add_right_eq_sub, hff]; exact G.boundL z hz hz' h2 n _ hn
  · obtain ⟨s, k, hs0, hs, hk0, hη, hk, hκ⟩ := G.theta
    have hy := hη z hz hz' h1 h2
    have h3 : 0 < 1 - s ^ 2 := by nlinarith
    have e : (D.αp z + ∑ k ∈ range Q, D.θcoef Q f k * D.η z ^ k)
        - (D.αp z + ∑ k ∈ range Q, D.θcoef Q f' k * D.η z ^ k)
        = ∑ k ∈ range Q, (1 / (Q : ℂ) * ∑ i ∈ range Q,
            D.corr0 (D.poly (q - q')) (D.w (mid Q i)) * conj (ep k (mid Q i))) * D.η z ^ k := by
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      have h5 : ∑ i ∈ range Q, D.corr0 (D.poly (q - q')) (D.w (mid Q i)) * conj (ep k (mid Q i))
          = ∑ i ∈ range Q, (f (D.w (mid Q i)) - f' (D.w (mid Q i))) * conj (ep k (mid Q i)) :=
        sum_congr rfl fun i _ => by rw [hff]
      rw [h5, ← sub_mul, θcoef, θcoef, ← mul_sub, ← sum_sub_distrib]
      congr 3; funext i; ring
    rw [e]
    refine le_of_sq_le_sq ((theta_bound hQ _ hy hs).trans ?_)
      (mul_nonneg G.κ_nonneg (norm_nonneg _))
    have h4 : 1 / (Q : ℝ) * ∑ i ∈ range Q, ‖D.corr0 (D.poly (q - q')) (D.w (mid Q i))‖ ^ 2
        ≤ (k * ‖q - q'‖) ^ 2 := mean_le hQ fun i hi => by
      gcongr; exact hk _ (Set.Ioo_subset_Icc_self (mid_mem hi)) n _ hn
    calc _ ≤ (k * ‖q - q'‖) ^ 2 / (1 - s ^ 2) := by gcongr
      _ = k ^ 2 / (1 - s ^ 2) * ‖q - q'‖ ^ 2 := by ring
      _ ≤ κ ^ 2 * ‖q - q'‖ ^ 2 := by gcongr
      _ = _ := by ring

/-- If `f` is near the exact function `Φ`, so are the right hand sides. -/
lemma rhs_near (hr : 0 < D.r) (hρ : D.ρ < 1)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D.X (D.w t)‖ ≤ 1) {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ}
    (E : Exact D Φ qs cs) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1)
    (hη : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ s)
    {f : ℂ → ℂ} {τ : ℝ} (hf : ∀ z, ‖D.X z‖ ≤ 1 → ‖Φ z - f z‖ ≤ τ)
    {Q : ℕ} (hQ : 0 < Q) {z : ℂ} (hz : ‖z - D.c‖ = D.r) (hz' : 0 < z.im) :
    ‖D.rhs Q f z - Φ z‖ ≤ (1 + (√(1 - s ^ 2))⁻¹) * (τ + ∑' k, ‖cs (k + Q)‖) := by
  have h3 : 0 < 1 - s ^ 2 := by nlinarith
  set S := (√(1 - s ^ 2))⁻¹ with hS
  have hS0 : 0 ≤ S := by positivity
  set τ' := ∑' k, ‖cs (k + Q)‖ with hτ'
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hf _ (hc 0 (by simp)))
  have hτ0' : 0 ≤ τ' := tsum_nonneg fun _ => norm_nonneg _
  have hin : ∀ u : ℂ, ‖u - D.c‖ ≤ D.ρ * D.r → ‖D.X u‖ ≤ 1 := by
    intro u hu
    rw [X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr]
    exact hu.trans (mul_le_of_le_one_left hr.le hρ.le)
  have h2τ : τ ≤ (1 + S) * (τ + τ') := by nlinarith [mul_nonneg hS0 (add_nonneg hτ0 hτ0')]
  unfold rhs
  split_ifs with h1 h2
  · have : f (D.expb z) - 1 - Φ z = -(Φ (D.expb z) - f (D.expb z)) := by
      rw [E.eqE z hz hz' h1]; ring
    rw [this, norm_neg]; exact (hf _ (hin _ h1)).trans h2τ
  · have : f (D.logb z) + 1 - Φ z = -(Φ (D.logb z) - f (D.logb z)) := by
      rw [E.eqL z hz hz' h2]; ring
    rw [this, norm_neg]; exact (hf _ (hin _ h2)).trans h2τ
  · have hy := hη z hz hz' h1 h2
    have hy1 : ‖D.η z‖ ≤ 1 := hy.trans hs.le
    set g : ℕ → ℂ := fun i => (∑ l ∈ range Q, cs l * ep l (mid Q i))
      - (f (D.w (mid Q i)) - D.a0 - mid Q i) with hg
    have hgb : ∀ i ∈ range Q, ‖g i‖ ≤ τ + τ' := by
      intro i hi
      have hm := Set.Ioo_subset_Icc_self (mid_mem (mem_range.1 hi))
      have a1 := hf _ (hc _ hm)
      have a2 := tail_bound (a := fun k => cs k * ep k (mid Q i)) E.summable_c (fun k => by
        rw [norm_mul, norm_ep, mul_one]) Q
      have : g i = (Φ (D.w (mid Q i)) - f (D.w (mid Q i)))
          - ((∑' k, cs k * ep k (mid Q i)) - ∑ l ∈ range Q, cs l * ep l (mid Q i)) := by
        simp only [hg]; rw [E.curve _ hm]; ring
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add a1 a2)
    have hdiff : ∀ k ∈ range Q, (cs k - D.θcoef Q f k) * D.η z ^ k
        = (1 / (Q : ℂ) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))) * D.η z ^ k := by
      intro k hk
      congr 1
      rw [← dft_exact cs (mem_range.1 hk), θcoef, ← mul_sub, ← sum_sub_distrib]
      congr 1; exact sum_congr rfl fun i _ => by simp only [hg]; ring
    have b1 : ‖∑ k ∈ range Q, (cs k - D.θcoef Q f k) * D.η z ^ k‖ ≤ S * (τ + τ') := by
      rw [sum_congr rfl hdiff]
      refine le_of_sq_le_sq ((theta_bound hQ g hy hs).trans ?_) (by positivity)
      have : 1 / (Q : ℝ) * ∑ i ∈ range Q, ‖g i‖ ^ 2 ≤ (τ + τ') ^ 2 :=
        mean_le hQ fun i hi => by gcongr; exact hgb i (mem_range.2 hi)
      calc _ ≤ (τ + τ') ^ 2 / (1 - s ^ 2) := by gcongr
        _ = (S * (τ + τ')) ^ 2 := by
          rw [mul_pow, hS, inv_pow, Real.sq_sqrt h3.le]; ring
    have b2 := tail_bound (a := fun k => cs k * D.η z ^ k) E.summable_c (fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy1)) Q
    have : D.αp z + ∑ k ∈ range Q, D.θcoef Q f k * D.η z ^ k - Φ z
        = -((∑' k, cs k * D.η z ^ k) - ∑ k ∈ range Q, cs k * D.η z ^ k)
          - ∑ k ∈ range Q, (cs k - D.θcoef Q f k) * D.η z ^ k := by
      rw [E.eqΘ z hz hz' h1 h2]; simp_rw [sub_mul]; rw [sum_sub_distrib]; ring
    rw [this]
    calc _ ≤ τ' + S * (τ + τ') :=
          (norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le b2) b1)
      _ ≤ _ := by nlinarith

/-- **One step of `sexpinit`.** The error is multiplied by at most `κ`, up to the tails of the exact
power series and `θ` series. The numbers of sample points before and after the step are arbitrary. -/
theorem cstep_error {κ : ℝ} (G : D.Corrected κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Φ : ℂ → ℂ) (qs : ℕ → ℝ) (cs : ℕ → ℂ), Exact D Φ qs cs → D.jump Φ = 1 →
      ∀ Q n n' : ℕ, 0 < Q → 0 < n → 0 < n' → ∀ q : EuclideanSpace ℝ (Fin (2 * n)),
      ‖D.cstep Q n' q - trunc qs n'‖ ≤ κ * ‖q - trunc qs n‖ +
        K * (∑' m, |qs (m + 2 * n)| + ∑' m, |qs (m + 2 * n')| + ∑' k, ‖cs (k + Q)‖) := by
  obtain ⟨s, k, hs0, hs, -, hη, -, -⟩ := G.theta
  obtain ⟨K1, hK1, hsm⟩ := corr0_small G
  set S := (√(1 - s ^ 2))⁻¹
  have hS0 : 0 ≤ S := by positivity
  refine ⟨(1 + S) * K1, by positivity, fun Φ qs cs E hj Q n n' hQ hn hn' q => ?_⟩
  set τ := ∑' m, |qs (m + 2 * n)|
  set τ₁ := ∑' m, |qs (m + 2 * n')|
  set τ' := ∑' k, ‖cs (k + Q)‖
  have h0 : 0 ≤ τ := tsum_nonneg fun _ => abs_nonneg _
  have h1 : 0 ≤ τ₁ := tsum_nonneg fun _ => abs_nonneg _
  have h2 : 0 ≤ τ' := tsum_nonneg fun _ => norm_nonneg _
  have hf : ∀ z, ‖D.X z‖ ≤ 1 → ‖Φ z - D.corr (D.approx (trunc qs n)) z‖ ≤ K1 * τ := by
    intro z hz
    conv_lhs => rw [← corr_exact hj, corr_sub]
    exact hsm _ τ (fun z hz => trunc_err E n hz) z hz
  have hB : 0 ≤ κ * ‖q - trunc qs n‖ + (1 + S) * K1 * (τ + τ₁ + τ') :=
    add_nonneg (mul_nonneg G.κ_nonneg (norm_nonneg _)) (by positivity)
  refine le_of_sq_le_sq ?_ hB
  have e : D.cstep Q n' q - trunc qs n' = WithLp.toLp 2 fun m : Fin (2 * n') =>
      proj n' (fun j => D.rhs Q (D.corr (D.approx q)) (D.node n' j)
        - D.approx (trunc qs n') (D.node n' j)) m := by
    ext m
    have h1 := proj_poly G.r_pos.ne' hn' (trunc qs n') m
    rw [PiLp.sub_apply, ← h1]
    simp only [cstep, proj_sub]
    congr 1; ext j; simp only [approx]; ring
  rw [e, norm_proj hn']
  refine mean_le hn' fun j hj' => ?_
  obtain ⟨hz, hz'⟩ := node_circle G.r_pos hj'
  set z := D.node n' j
  have hXz : ‖D.X z‖ ≤ 1 := by
    rw [X, norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos,
      div_self G.r_pos.ne']
  have b1 := crhs_bound G hQ hn q (trunc qs n) hz hz' (f := D.corr (D.approx q))
    (f' := D.corr (D.approx (trunc qs n))) fun z => by
      rw [corr_sub]; congr 1; funext z; rw [← poly_sub]; simp only [approx]; ring
  have b2 := rhs_near G.r_pos G.ρ_lt G.curve E hs0 hs hη hf hQ hz hz'
  have b3 := trunc_err E n' hXz
  gcongr
  calc _ = ‖(D.rhs Q (D.corr (D.approx q)) z - D.rhs Q (D.corr (D.approx (trunc qs n))) z)
        + (D.rhs Q (D.corr (D.approx (trunc qs n))) z - Φ z)
        + (Φ z - D.approx (trunc qs n') z)‖ := by congr 1; ring
    _ ≤ κ * ‖q - trunc qs n‖ + (1 + S) * (K1 * τ + τ') + τ₁ :=
        norm_add₃_le.trans (add_le_add (add_le_add b1 b2) b3)
    _ ≤ _ := by
      have c1 : τ' ≤ K1 * τ' := le_mul_of_one_le_left h2 hK1
      have c2 : 1 ≤ (1 + S) * K1 := by nlinarith
      have c3 : τ₁ ≤ (1 + S) * K1 * τ₁ := le_mul_of_one_le_left h1 c2
      nlinarith [mul_le_mul_of_nonneg_left c1 (by positivity : (0:ℝ) ≤ 1 + S)]

end Data
end Levenstein
