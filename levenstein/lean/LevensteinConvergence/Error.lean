import LevensteinConvergence.Algorithm

/-!
# Error estimate

`Exact D Φ` says that `Φ` satisfies the equations of the algorithm exactly, with a full power series
and a full `θ` series. The solution of the truncated equations then differs from the truncated power
series of `Φ` by the tails of the two series only.
-/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein
namespace Data

/-- `Φ` satisfies the equations (E), (L), (Θ) exactly.  `qs m` is the coefficient of `x^(m+1)`,
`cs k` the coefficient of `η^k`. -/
structure Exact (D : Data) (Φ : ℂ → ℂ) (qs : ℕ → ℝ) (cs : ℕ → ℂ) : Prop where
  summable_q : Summable fun m => |qs m|
  summable_c : Summable fun k => ‖cs k‖
  series : ∀ z, ‖D.X z‖ ≤ 1 → Φ z = D.Lf z + ∑' m, (qs m : ℂ) * D.X z ^ (m + 1)
  eqE : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → D.CondE z → Φ z = Φ (D.expb z) - 1
  eqL : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → D.CondL z → Φ z = Φ (D.logb z) + 1
  eqΘ : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z →
    Φ z = D.αp z + ∑' k, cs k * D.η z ^ k
  curve : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ (D.w t) = D.a0 + t + ∑' k, cs k * ep k t

variable {D : Data}

/-- the truncated power series -/
noncomputable def trunc (qs : ℕ → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun m => qs m

lemma tail_bound {a : ℕ → ℂ} {A : ℕ → ℝ} (hA : Summable A) (h : ∀ k, ‖a k‖ ≤ A k) (N : ℕ) :
    ‖(∑' k, a k) - ∑ k ∈ range N, a k‖ ≤ ∑' k, A (k + N) := by
  have ha : Summable a := Summable.of_norm_bounded hA h
  have hs := (summable_nat_add_iff N).2 hA
  rw [← ha.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact tsum_of_norm_bounded hs.hasSum fun k => h _

/-- error of the truncated power series -/
lemma trunc_err {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ} (E : Exact D Φ qs cs) (n : ℕ) {z : ℂ}
    (hz : ‖D.X z‖ ≤ 1) : ‖Φ z - D.approx (trunc qs n) z‖ ≤ ∑' m, |qs (m + 2 * n)| := by
  have h := tail_bound (a := fun m => (qs m : ℂ) * D.X z ^ (m + 1)) E.summable_q (fun m => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) (2 * n)
  have e : D.poly (trunc qs n) z = ∑ m ∈ range (2 * n), (qs m : ℂ) * D.X z ^ (m + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (qs m : ℂ) * D.X z ^ (m + 1))]; rfl
  rw [E.series z hz, approx, e, add_sub_add_left_eq_sub]; exact h

/-- The discrete Fourier transform with `Q` points reproduces the first `Q` coefficients. -/
lemma dft_exact {Q : ℕ} (cs : ℕ → ℂ) {k : ℕ} (hk : k < Q) :
    1 / (Q : ℂ) * ∑ i ∈ range Q, (∑ l ∈ range Q, cs l * ep l (mid Q i)) * conj (ep k (mid Q i))
      = cs k := by
  have hQ : (Q : ℂ) ≠ 0 := by have : Q ≠ 0 := by omega
                              exact_mod_cast this
  have : ∑ i ∈ range Q, (∑ l ∈ range Q, cs l * ep l (mid Q i)) * conj (ep k (mid Q i))
      = ∑ l ∈ range Q, cs l * ∑ i ∈ range Q, conj (ep k (mid Q i)) * ep l (mid Q i) := by
    simp_rw [sum_mul, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  rw [this, sum_congr rfl fun l hl => by rw [orth_full hk (mem_range.1 hl)]]
  simp [hk]; field_simp

lemma X_le {κ : ℝ} (G : D.Geometry κ) {u : ℂ} (hu : ‖u - D.c‖ ≤ D.ρ * D.r) : ‖D.X u‖ ≤ 1 := by
  rw [X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos, div_le_one G.r_pos]
  exact hu.trans (mul_le_of_le_one_left G.r_pos.le G.ρ_lt.le)

/-- Residual of the truncated exact solution at one sample point. -/
lemma residual_point {κ : ℝ} (G : D.Geometry κ) {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ}
    (E : Exact D Φ qs cs) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1)
    (hη : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ s)
    {Q n : ℕ} (hQ : 0 < Q) {z : ℂ} (hz : ‖z - D.c‖ = D.r) (hz' : 0 < z.im) :
    ‖D.rhs Q (D.approx (trunc qs n)) z - D.approx (trunc qs n) z‖
      ≤ (1 + (√(1 - s ^ 2))⁻¹) * (∑' m, |qs (m + 2 * n)| + ∑' k, ‖cs (k + Q)‖) := by
  have h3 : 0 < 1 - s ^ 2 := by nlinarith
  set S := (√(1 - s ^ 2))⁻¹ with hS
  have hS1 : 1 ≤ S := by
    rw [hS, one_le_inv₀ (Real.sqrt_pos.2 h3)]; exact Real.sqrt_le_one.2 (by nlinarith)
  set τ := ∑' m, |qs (m + 2 * n)| with hτ
  set τ' := ∑' k, ‖cs (k + Q)‖ with hτ'
  have hτ0 : 0 ≤ τ := tsum_nonneg fun _ => abs_nonneg _
  have hτ0' : 0 ≤ τ' := tsum_nonneg fun _ => norm_nonneg _
  set f := D.approx (trunc qs n) with hf
  have hXz : ‖D.X z‖ ≤ 1 := by
    rw [X, norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos,
      div_self G.r_pos.ne']
  have t1 : ‖Φ z - f z‖ ≤ τ := trunc_err E n hXz
  have h2τ : τ + τ ≤ (1 + S) * (τ + τ') := by nlinarith [mul_nonneg (sub_nonneg.2 hS1) hτ0]
  unfold rhs
  split_ifs with h1 h2
  · have t2 : ‖Φ (D.expb z) - f (D.expb z)‖ ≤ τ := trunc_err E n (X_le G h1)
    have : f (D.expb z) - 1 - f z = (Φ z - f z) - (Φ (D.expb z) - f (D.expb z)) := by
      rw [E.eqE z hz hz' h1]; ring
    rw [this]
    exact (norm_sub_le _ _).trans ((add_le_add t1 t2).trans h2τ)
  · have t2 : ‖Φ (D.logb z) - f (D.logb z)‖ ≤ τ := trunc_err E n (X_le G h2)
    have : f (D.logb z) + 1 - f z = (Φ z - f z) - (Φ (D.logb z) - f (D.logb z)) := by
      rw [E.eqL z hz hz' h2]; ring
    rw [this]
    exact (norm_sub_le _ _).trans ((add_le_add t1 t2).trans h2τ)
  · have hy := hη z hz hz' h1 h2
    have hy1 : ‖D.η z‖ ≤ 1 := hy.trans hs.le
    set g : ℕ → ℂ := fun i => (∑ l ∈ range Q, cs l * ep l (mid Q i))
      - (f (D.w (mid Q i)) - D.a0 - mid Q i) with hg
    have hgb : ∀ i ∈ range Q, ‖g i‖ ≤ τ + τ' := by
      intro i hi
      have hm := Set.Ioo_subset_Icc_self (mid_mem (mem_range.1 hi))
      have a1 := trunc_err E n (G.curve _ hm).le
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
    have : D.αp z + ∑ k ∈ range Q, D.θcoef Q f k * D.η z ^ k - f z
        = (Φ z - f z) - ((∑' k, cs k * D.η z ^ k) - ∑ k ∈ range Q, cs k * D.η z ^ k)
          - ∑ k ∈ range Q, (cs k - D.θcoef Q f k) * D.η z ^ k := by
      rw [E.eqΘ z hz hz' h1 h2]; simp_rw [sub_mul]; rw [sum_sub_distrib]; ring
    rw [this]
    calc _ ≤ τ + τ' + S * (τ + τ') :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 b2)) b1)
      _ = _ := by ring

/-- **Theorem 5, part 2.** The solution differs from the truncated power series of `Φ` by at most a
constant times the tails of the power series and of the `θ` series. -/
theorem solution_error {κ : ℝ} (G : D.Geometry κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Φ : ℂ → ℂ) (qs : ℕ → ℝ) (cs : ℕ → ℂ), Exact D Φ qs cs →
      ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q →
      ‖q - trunc qs n‖ ≤ K * (∑' m, |qs (m + 2 * n)| + ∑' k, ‖cs (k + Q)‖) := by
  obtain ⟨s, M, hs, hη, -, -⟩ := G.theta
  have hη' : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z →
    ‖D.η z‖ ≤ max s 0 := fun z a b c d => (hη z a b c d).trans (le_max_left _ _)
  have hs1 : max s 0 < 1 := max_lt hs one_pos
  have hs0 : 0 ≤ max s 0 := le_max_right _ _
  set S := (√(1 - (max s 0) ^ 2))⁻¹
  have hS0 : 0 ≤ S := by positivity
  have hκ : 0 < 1 - κ := sub_pos.2 G.κ_lt
  refine ⟨(1 + S) / (1 - κ), by positivity, fun Φ qs cs E Q n hQ hn q hq => ?_⟩
  set B := ∑' m, |qs (m + 2 * n)| + ∑' k, ‖cs (k + Q)‖
  have hB : 0 ≤ B := add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
  have key : ‖D.iter Q (trunc qs n) - trunc qs n‖ ≤ (1 + S) * B := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : D.iter Q (trunc qs n) - trunc qs n = WithLp.toLp 2 fun m : Fin (2 * n) =>
        proj n (fun j => D.rhs Q (D.approx (trunc qs n)) (D.node n j)
          - D.approx (trunc qs n) (D.node n j)) m := by
      ext m
      have h1 := proj_poly G.r_pos.ne' hn (trunc qs n) m
      rw [PiLp.sub_apply, ← h1]
      simp only [iter, proj_sub]
      congr 1; ext j; simp only [approx]; ring
    rw [e, norm_proj hn]
    refine mean_le hn fun j hj => ?_
    obtain ⟨hz, hz'⟩ := node_circle G.r_pos hj
    have := residual_point G E hs0 hs1 hη' (n := n) hQ hz hz'
    gcongr
  have hfix := (isSolution_iff G.r_pos.ne' hn q).1 hq
  have h1 : ‖q - trunc qs n‖ ≤ κ * ‖q - trunc qs n‖ + (1 + S) * B := by
    calc _ = ‖(D.iter Q q - D.iter Q (trunc qs n)) + (D.iter Q (trunc qs n) - trunc qs n)‖ := by
          rw [hfix]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (iter_contraction G hQ hn _ _) key)
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]; linarith

lemma geom_tail {a : ℕ → ℝ} {C σ : ℝ} (ha0 : ∀ k, 0 ≤ a k) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (h : ∀ k, a k ≤ C * σ ^ k) (N : ℕ) : ∑' k, a (k + N) ≤ C / (1 - σ) * σ ^ N := by
  have hs := (summable_geometric_of_lt_one hσ hσ1).mul_left (C * σ ^ N)
  have h' : ∀ k, a (k + N) ≤ C * σ ^ N * σ ^ k := fun k => (h _).trans_eq (by ring)
  calc _ ≤ ∑' k, C * σ ^ N * σ ^ k :=
        (Summable.of_nonneg_of_le (fun _ => ha0 _) h' hs).tsum_le_tsum h' hs
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hσ hσ1]; ring

/-- **Theorem 5, part 3.** If the coefficients of the exact solution `Φ` decrease geometrically, the
approximations converge to `Φ`, uniformly on each smaller disk and geometrically in `n` and `Q`. -/
theorem convergence {κ : ℝ} (G : D.Geometry κ) {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ}
    (E : Exact D Φ qs cs) {C R' σ : ℝ} (hR : 0 ≤ R') (hR1 : R' < 1) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (hq : ∀ m, |qs m| ≤ C * R' ^ m) (hc : ∀ k, ‖cs k‖ ≤ C * σ ^ k) {δ : ℝ} (hδ : δ < 1) :
    ∃ K : ℝ, ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q →
      ∀ z, ‖D.X z‖ ≤ δ → ‖D.approx q z - Φ z‖ ≤ K * (R' ^ (2 * n) + σ ^ Q) := by
  obtain ⟨K, hK0, hK⟩ := solution_error G
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hq 0)
  have hR2 : 0 < 1 - R' := sub_pos.2 hR1
  have hσ2 : 0 < 1 - σ := sub_pos.2 hσ1
  set A := C / (1 - R') + C / (1 - σ) with hA
  have hA0 : 0 ≤ A := by positivity
  have hδ' : max δ 0 < 1 := max_lt hδ one_pos
  have hδ0 : 0 ≤ max δ 0 := le_max_right _ _
  set k := √((max δ 0) ^ 2 / (1 - (max δ 0) ^ 2))
  have h1 : 0 < 1 - (max δ 0) ^ 2 := by nlinarith
  refine ⟨(k * K + 1) * A, fun Q n hQ hn q hsol z hz => ?_⟩
  have hz' : ‖D.X z‖ ≤ max δ 0 := hz.trans (le_max_left _ _)
  have t1 := geom_tail (fun m => abs_nonneg (qs m)) hR hR1 hq (2 * n)
  have t2 := geom_tail (fun k => norm_nonneg (cs k)) hσ hσ1 hc Q
  have hpR : 0 ≤ R' ^ (2 * n) := by positivity
  have hpσ : 0 ≤ σ ^ Q := by positivity
  have hsum : ∑' m, |qs (m + 2 * n)| + ∑' k, ‖cs (k + Q)‖ ≤ A * (R' ^ (2 * n) + σ ^ Q) := by
    have a1 : 0 ≤ C / (1 - R') := by positivity
    have a2 : 0 ≤ C / (1 - σ) := by positivity
    rw [hA]; nlinarith [mul_nonneg a1 hpσ, mul_nonneg a2 hpR]
  have e1 := hK Φ qs cs E Q n hQ hn q hsol
  have e2 := trunc_err E n (hz'.trans hδ'.le)
  have e3 : ‖D.poly (q - trunc qs n) z‖ ≤ k * ‖q - trunc qs n‖ := by
    refine le_of_sq_le_sq ((poly_bound _ (hz'.trans_lt hδ')).trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    gcongr
  have e4 : D.approx q z - Φ z = D.poly (q - trunc qs n) z - (Φ z - D.approx (trunc qs n) z) := by
    rw [← poly_sub]; simp only [approx]; ring
  have hτc : 0 ≤ ∑' k, ‖cs (k + Q)‖ := tsum_nonneg fun _ => norm_nonneg _
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  rw [e4]
  calc _ ≤ k * (K * (A * (R' ^ (2 * n) + σ ^ Q))) + A * (R' ^ (2 * n) + σ ^ Q) := by
        refine (norm_sub_le _ _).trans (add_le_add (e3.trans ?_) (e2.trans (by linarith)))
        gcongr; exact e1.trans (by gcongr)
    _ = _ := by ring

end Data
end Levenstein
