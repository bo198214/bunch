import LevensteinConvergence.Parseval

/-!
# Levenstein's algorithm (`fatou.gp`) as a system of equations

`Data` holds the base `b`, the fixed point `p`, the regular Abel function `αp` at `p`, the curve `w`
and the two radii `R`, `ρ`. `IsSolution` are the equations of the program, `iter` one step of the iteration.
-/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein

structure Data where
  /-- the base -/
  b : ℝ
  /-- the fixed point of `z ↦ b^z` in the upper half plane -/
  p : ℂ
  /-- the regular Abel function at `p` -/
  αp : ℂ → ℂ
  /-- the curve on which the `θ` coefficients are computed -/
  w : ℝ → ℂ
  /-- radius of the sampling circle relative to `Im p` (`ctr`) -/
  R : ℝ
  /-- radius of the inner circle relative to the sampling circle (`ir`) -/
  ρ : ℝ

namespace Data
variable (D : Data)

/-- `z ↦ b^z` -/
noncomputable def expb (z : ℂ) : ℂ := cexp (z * Real.log D.b)
/-- the principal branch of `log_b` -/
noncomputable def logb (z : ℂ) : ℂ := Complex.log z / Real.log D.b
/-- the multiplier `λ = p ln b` -/
noncomputable def lam : ℂ := D.p * Real.log D.b
/-- centre of the sampling circle -/
noncomputable def c : ℝ := D.p.re
/-- radius of the sampling circle -/
noncomputable def r : ℝ := D.R * D.p.im
/-- the normalized coordinate `x = (z-c)/r` -/
noncomputable def X (z : ℂ) : ℂ := (z - D.c) / D.r
/-- the `j`-th sample point `c + r e^{πi(2j+1)/(2n)}`; those with `j < n` are in the upper half plane -/
noncomputable def node (n j : ℕ) : ℂ := D.c + D.r * ep 1 (mid (2 * n) j)
noncomputable def a0 : ℂ := D.αp (D.w 0)
/-- `η(z) = e^{2πi(α_p(z)-a₀)}` -/
noncomputable def η (z : ℂ) : ℂ := cexp (2 * π * I * (D.αp z - D.a0))

/-- equation (E) is used: `b^z` is in the inner disk -/
def CondE (z : ℂ) : Prop := ‖D.expb z - D.c‖ ≤ D.ρ * D.r
/-- equation (L) is used: `log_b z` is in the inner disk -/
def CondL (z : ℂ) : Prop := ‖D.logb z - D.c‖ ≤ D.ρ * D.r

/-- the `θ` coefficient `c_k`, computed from `α` at `Q` points of the curve -/
noncomputable def θcoef (Q : ℕ) (α : ℂ → ℂ) (k : ℕ) : ℂ :=
  1 / (Q : ℂ) * ∑ i ∈ range Q, (α (D.w (mid Q i)) - D.a0 - mid Q i) * conj (ep k (mid Q i))

open Classical in
/-- right hand side of the equation used at `z`: (E), (L) or (Θ) -/
noncomputable def rhs (Q : ℕ) (α : ℂ → ℂ) (z : ℂ) : ℂ :=
  if D.CondE z then α (D.expb z) - 1
  else if D.CondL z then α (D.logb z) + 1
  else D.αp z + ∑ k ∈ range Q, D.θcoef Q α k * D.η z ^ k

/-- the logarithmic part `L` -/
noncomputable def Lf (z : ℂ) : ℂ :=
  Complex.log (z - D.p) / Complex.log D.lam
    + Complex.log (z - conj D.p) / Complex.log (conj D.lam)

/-- `q(z) = ∑ q_m x^m`, `1 ≤ m ≤ 2n`, with real coefficients -/
noncomputable def poly {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) (z : ℂ) : ℂ :=
  ∑ m : Fin (2 * n), (q m : ℂ) * D.X z ^ ((m : ℕ) + 1)

/-- the approximation `L + q` of the Abel function -/
noncomputable def approx {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) (z : ℂ) : ℂ :=
  D.Lf z + D.poly q z

/-- The equations of the program at the sample points in the upper half plane. -/
def IsSolution (Q : ℕ) {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) : Prop :=
  ∀ j < n, D.approx q (D.node n j) = D.rhs Q (D.approx q) (D.node n j)

/-- One step of the iteration: the right hand sides, computed from the old `q`, are interpolated. -/
noncomputable def iter (Q : ℕ) {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) :
    EuclideanSpace ℝ (Fin (2 * n)) :=
  WithLp.toLp 2 fun m =>
    proj n (fun j => D.rhs Q (D.approx q) (D.node n j) - D.Lf (D.node n j)) m

/-- The geometric hypotheses (Lemma 3 of the article), with the resulting factor `κ`. -/
structure Geometry (κ : ℝ) : Prop where
  r_pos : 0 < D.r
  ρ_nonneg : 0 ≤ D.ρ
  ρ_lt : D.ρ < 1
  κ_nonneg : 0 ≤ κ
  κ_lt : κ < 1
  /-- `ρ²/(1-ρ²) ≤ κ²` -/
  inner : D.ρ ^ 2 / (1 - D.ρ ^ 2) ≤ κ ^ 2
  /-- the curve stays in the open sampling disk -/
  curve : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D.X (D.w t)‖ < 1
  /-- `M/(1-s²) ≤ κ²`, where `s` bounds `|η|` on the arc with equation (Θ) -/
  theta : ∃ s M : ℝ, s < 1 ∧
    (∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ s) ∧
    (∀ Q : ℕ, 0 < Q → 1 / (Q : ℝ) * ∑ i ∈ range Q,
      ‖D.X (D.w (mid Q i))‖ ^ 2 / (1 - ‖D.X (D.w (mid Q i))‖ ^ 2) ≤ M) ∧
    M / (1 - s ^ 2) ≤ κ ^ 2

variable {D}

lemma X_node (hr : D.r ≠ 0) (n j : ℕ) : D.X (D.node n j) = ep 1 (mid (2 * n) j) := by
  have : (D.r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [X, node]; field_simp; ring

lemma mid_mem {Q i : ℕ} (hi : i < Q) : mid Q i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have : (i : ℝ) + 1 ≤ Q := by exact_mod_cast hi
  constructor
  · unfold mid; positivity
  · unfold mid; rw [div_lt_one (by positivity)]; linarith

/-- the nodes used lie on the upper half of the sampling circle -/
lemma node_circle (hr : 0 < D.r) {n j : ℕ} (hj : j < n) :
    ‖D.node n j - D.c‖ = D.r ∧ 0 < (D.node n j).im := by
  constructor
  · simp [node, norm_ep, abs_of_pos hr]
  · have h : ep 1 (mid (2 * n) j) = cexp ((2 * π * mid (2 * n) j : ℝ) * I) := by
      rw [ep]; congr 1; push_cast; ring
    have h2 : (D.node n j).im = D.r * Real.sin (2 * π * mid (2 * n) j) := by
      rw [node, h, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    rw [h2]
    refine mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · have := (mid_mem (Q := 2 * n) (i := j) (by omega)).1; positivity
    · have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
      have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have : 2 * mid (2 * n) j < 1 := by
        unfold mid; push_cast; rw [mul_div_assoc', div_lt_one (by positivity)]; linarith
      nlinarith [Real.pi_pos]

lemma poly_sub {n : ℕ} (q q' : EuclideanSpace ℝ (Fin (2 * n))) (z : ℂ) :
    D.poly q z - D.poly q' z = D.poly (q - q') z := by
  simp only [poly, ← sum_sub_distrib]; refine sum_congr rfl fun m _ => ?_; simp; ring

lemma sum_geom_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ m : Fin N, (x ^ ((m : ℕ) + 1)) ^ 2 ≤ x ^ 2 / (1 - x ^ 2) := by
  have h1 : x ^ 2 < 1 := by nlinarith
  have : ∀ m : Fin N, (x ^ ((m : ℕ) + 1)) ^ 2 = x ^ 2 * (x ^ 2) ^ (m : ℕ) := by intro m; ring
  simp_rw [this, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun m => (x ^ 2) ^ m), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← tsum_geometric_of_lt_one (by positivity) h1]
  exact (summable_geometric_of_lt_one (by positivity) h1).sum_le_tsum _ (fun _ _ => by positivity)

/-- `|q(z)|² ≤ |x|²/(1-|x|²) ‖q‖²` -/
lemma poly_bound {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) {z : ℂ} (hz : ‖D.X z‖ < 1) :
    ‖D.poly q z‖ ^ 2 ≤ ‖D.X z‖ ^ 2 / (1 - ‖D.X z‖ ^ 2) * ‖q‖ ^ 2 := by
  have h1 : ‖D.poly q z‖ ≤ ∑ m : Fin (2 * n), ‖q m‖ * ‖D.X z‖ ^ ((m : ℕ) + 1) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    simp
  calc ‖D.poly q z‖ ^ 2 ≤ (∑ m : Fin (2 * n), ‖q m‖ * ‖D.X z‖ ^ ((m : ℕ) + 1)) ^ 2 := by gcongr
    _ ≤ (∑ m : Fin (2 * n), ‖q m‖ ^ 2) * ∑ m : Fin (2 * n), (‖D.X z‖ ^ ((m : ℕ) + 1)) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ m : Fin (2 * n), ‖q m‖ ^ 2) * (‖D.X z‖ ^ 2 / (1 - ‖D.X z‖ ^ 2)) := by
        gcongr; exact sum_geom_le (norm_nonneg _) hz _
    _ = _ := by rw [EuclideanSpace.norm_sq_eq]; ring

/-- Cauchy-Schwarz and Bessel for a truncated `θ` series -/
lemma theta_bound {Q : ℕ} (hQ : 0 < Q) (g : ℕ → ℂ) {y : ℂ} {s : ℝ} (hy : ‖y‖ ≤ s) (hs : s < 1) :
    ‖∑ k ∈ range Q, (1 / (Q : ℂ) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))) * y ^ k‖ ^ 2
      ≤ (1 / (Q : ℝ) * ∑ i ∈ range Q, ‖g i‖ ^ 2) / (1 - s ^ 2) := by
  have hs0 : 0 ≤ s := (norm_nonneg y).trans hy
  have h1 : s ^ 2 < 1 := by nlinarith
  set u : ℕ → ℂ := fun k => 1 / (Q : ℂ) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i)) with hu
  have hb := bessel_full hQ g
  calc ‖∑ k ∈ range Q, u k * y ^ k‖ ^ 2 ≤ (∑ k ∈ range Q, ‖u k‖ * s ^ k) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_pow]; gcongr
    _ ≤ (∑ k ∈ range Q, ‖u k‖ ^ 2) * ∑ k ∈ range Q, (s ^ k) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (1 / (Q : ℝ) * ∑ i ∈ range Q, ‖g i‖ ^ 2) * (1 - s ^ 2)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one (by positivity) h1]
        simp_rw [← pow_mul, mul_comm _ 2, pow_mul]
        exact (summable_geometric_of_lt_one (by positivity) h1).sum_le_tsum _
          (fun _ _ => by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm

/-- The right hand sides for two approximations differ by at most `κ ‖q-q'‖` at each sample point. -/
lemma rhs_bound {κ : ℝ} (G : D.Geometry κ) {Q n : ℕ} (hQ : 0 < Q)
    (q q' : EuclideanSpace ℝ (Fin (2 * n))) {z : ℂ} (hz : ‖z - D.c‖ = D.r) (hz' : 0 < z.im)
    {f f' : ℂ → ℂ} (hff : ∀ z, f z - f' z = D.poly (q - q') z) :
    ‖D.rhs Q f z - D.rhs Q f' z‖ ^ 2 ≤ κ ^ 2 * ‖q - q'‖ ^ 2 := by
  have hin : ∀ u : ℂ, ‖u - D.c‖ ≤ D.ρ * D.r →
      ‖D.poly (q - q') u‖ ^ 2 ≤ κ ^ 2 * ‖q - q'‖ ^ 2 := by
    intro u hu
    have hX : ‖D.X u‖ ≤ D.ρ := by
      rw [X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos,
        div_le_iff₀ G.r_pos]; exact hu
    have hlt := hX.trans_lt G.ρ_lt
    refine (poly_bound _ hlt).trans ?_
    gcongr
    refine le_trans ?_ G.inner
    have := G.ρ_nonneg; have := G.ρ_lt
    have : 0 < 1 - D.ρ ^ 2 := by nlinarith
    gcongr
  unfold rhs
  split_ifs with h1 h2
  · rw [sub_sub_sub_cancel_right, hff]; exact hin _ h1
  · rw [add_sub_add_right_eq_sub, hff]; exact hin _ h2
  · obtain ⟨s, M, hs, hη, hM, hκ⟩ := G.theta
    have hy := hη z hz hz' h1 h2
    have hs0 : 0 ≤ s := (norm_nonneg _).trans hy
    have h3 : 0 < 1 - s ^ 2 := by nlinarith
    have e : (D.αp z + ∑ k ∈ range Q, D.θcoef Q f k * D.η z ^ k)
        - (D.αp z + ∑ k ∈ range Q, D.θcoef Q f' k * D.η z ^ k)
        = ∑ k ∈ range Q, (1 / (Q : ℂ) * ∑ i ∈ range Q,
            D.poly (q - q') (D.w (mid Q i)) * conj (ep k (mid Q i))) * D.η z ^ k := by
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← sub_mul, θcoef, θcoef, ← mul_sub, ← sum_sub_distrib]
      congr 2; refine sum_congr rfl fun i _ => ?_
      rw [← hff]; ring
    rw [e]
    refine (theta_bound hQ _ hy hs).trans ?_
    have h4 : 1 / (Q : ℝ) * ∑ i ∈ range Q, ‖D.poly (q - q') (D.w (mid Q i))‖ ^ 2
        ≤ M * ‖q - q'‖ ^ 2 := by
      calc _ ≤ 1 / (Q : ℝ) * ∑ i ∈ range Q, ‖D.X (D.w (mid Q i))‖ ^ 2 /
              (1 - ‖D.X (D.w (mid Q i))‖ ^ 2) * ‖q - q'‖ ^ 2 := by
            gcongr with i hi
            exact poly_bound _ (G.curve _ (Set.Ioo_subset_Icc_self (mid_mem (mem_range.1 hi))))
        _ = (1 / (Q : ℝ) * ∑ i ∈ range Q, ‖D.X (D.w (mid Q i))‖ ^ 2 /
              (1 - ‖D.X (D.w (mid Q i))‖ ^ 2)) * ‖q - q'‖ ^ 2 := by rw [← sum_mul]; ring
        _ ≤ _ := by gcongr; exact hM Q hQ
    calc _ ≤ M * ‖q - q'‖ ^ 2 / (1 - s ^ 2) := by gcongr
      _ = M / (1 - s ^ 2) * ‖q - q'‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

lemma proj_sub (n : ℕ) (g g' : ℕ → ℂ) (m : ℕ) :
    proj n g m - proj n g' m = proj n (fun j => g j - g' j) m := by
  simp only [proj, ← mul_sub, ← sum_sub_distrib, ← Complex.sub_re]

/-- norm of the interpolation: `‖C g‖² = (1/n) ∑ |g_j|²` -/
lemma norm_proj {n : ℕ} (hn : 0 < n) (g : ℕ → ℂ) :
    ‖(WithLp.toLp 2 fun m : Fin (2 * n) => proj n g m : EuclideanSpace ℝ (Fin (2 * n)))‖ ^ 2
      = 1 / (n : ℝ) * ∑ j ∈ range n, ‖g j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← parseval_half hn]; simp

lemma mean_le {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ} {B : ℝ} (h : ∀ j < n, g j ≤ B) :
    1 / (n : ℝ) * ∑ j ∈ range n, g j ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∑ j ∈ range n, g j ≤ n * B := by
    refine (sum_le_card_nsmul _ _ B fun j hj => h j (mem_range.1 hj)).trans_eq (by simp)
  rw [one_div, inv_mul_le_iff₀ hn']; exact this

/-- **Theorem 2 of the article (contraction).** One step of the iteration is a contraction with factor `κ` in the
`ℓ²` norm of the coefficients, for every number `2n` of sample points and every number `Q` of `θ` terms. -/
theorem iter_contraction {κ : ℝ} (G : D.Geometry κ) {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n)
    (q q' : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖D.iter Q q - D.iter Q q'‖ ≤ κ * ‖q - q'‖ := by
  have h : ‖D.iter Q q - D.iter Q q'‖ ^ 2 ≤ (κ * ‖q - q'‖) ^ 2 := by
    have e : D.iter Q q - D.iter Q q' = WithLp.toLp 2 fun m : Fin (2 * n) => proj n (fun j =>
        D.rhs Q (D.approx q) (D.node n j) - D.rhs Q (D.approx q') (D.node n j)) m := by
      ext m
      simp only [iter, PiLp.sub_apply, proj_sub]
      congr 1; ext j; ring
    rw [e, norm_proj hn, mul_pow]
    refine mean_le hn fun j hj => ?_
    obtain ⟨h1, h2⟩ := node_circle G.r_pos hj
    exact rhs_bound G hQ q q' h1 h2 fun z => by simp only [approx]; rw [← poly_sub]; ring
  exact le_of_sq_le_sq h (mul_nonneg G.κ_nonneg (norm_nonneg _))

/-- interpolation reproduces polynomials -/
lemma proj_poly (hr : D.r ≠ 0) {n : ℕ} (hn : 0 < n) (q : EuclideanSpace ℝ (Fin (2 * n)))
    (m : Fin (2 * n)) : proj n (fun j => D.poly q (D.node n j)) m = q m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : ∀ j, (conj (ep ((m : ℕ) + 1) (mid (2 * n) j)) * D.poly q (D.node n j)).re
      = ∑ l : Fin (2 * n), q l * (conj (ep ((m : ℕ) + 1) (mid (2 * n) j)) *
          ep ((l : ℕ) + 1) (mid (2 * n) j)).re := by
    intro j
    simp only [poly, X_node hr, ep_one_pow, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← Complex.re_ofReal_mul]; congr 1; ring
  simp only [proj, h]
  rw [sum_comm]
  simp_rw [← mul_sum, orth_half m.2 (Fin.is_lt _)]
  rw [sum_eq_single m]
  · simp; field_simp
  · intro l _ hl
    rw [ite_eq_right (fun h => hl (Fin.ext h.symm)), mul_zero]
  · simp

/-- The solutions of the program's equations are exactly the fixed points of the iteration. -/
theorem isSolution_iff (hr : D.r ≠ 0) {Q n : ℕ} (hn : 0 < n)
    (q : EuclideanSpace ℝ (Fin (2 * n))) : D.IsSolution Q q ↔ D.iter Q q = q := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h; ext m
    rw [← proj_poly hr hn q m]
    simp only [iter, proj]
    congr 1; refine sum_congr rfl fun j hj => ?_
    rw [← h j (mem_range.1 hj), approx, add_sub_cancel_left]
  · intro h
    set g : ℕ → ℂ := fun j => D.rhs Q (D.approx q) (D.node n j) - D.Lf (D.node n j)
      - D.poly q (D.node n j) with hg
    have h0 : ∀ m : Fin (2 * n), proj n g m = 0 := by
      intro m
      rw [hg, ← proj_sub, proj_poly hr hn, sub_eq_zero]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) => v m) h
    have h1 := parseval_half hn g
    simp only [h0] at h1
    have h2 : ∑ j ∈ range n, ‖g j‖ ^ 2 = 0 := by
      have : (1 / (n : ℝ)) ≠ 0 := by positivity
      simpa [this, hn.ne'] using h1.symm
    intro j hj
    have h3 := (sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 j (mem_range.2 hj)
    have h4 : g j = 0 := by simpa using h3
    simp only [hg] at h4
    rw [approx]; linear_combination -h4

/-- **Theorem 5, part 1.** The equations have exactly one solution, and the iteration converges to it from every
start; the error is multiplied by at most `κ` in every step. -/
theorem exists_unique_solution {κ : ℝ} (G : D.Geometry κ) {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) :
    ∃ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q ∧ (∀ q', D.IsSolution Q q' → q' = q) ∧
      ∀ (q₀ : EuclideanSpace ℝ (Fin (2 * n))) (k : ℕ),
        ‖(D.iter Q)^[k] q₀ - q‖ ≤ κ ^ k * ‖q₀ - q‖ := by
  have hc : ContractingWith ⟨κ, G.κ_nonneg⟩ (D.iter Q (n := n)) :=
    ⟨by exact_mod_cast G.κ_lt, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact iter_contraction G hQ hn x y⟩
  have hfix : D.iter Q (hc.fixedPoint) = hc.fixedPoint := hc.fixedPoint_isFixedPt
  refine ⟨hc.fixedPoint, (isSolution_iff G.r_pos.ne' hn _).2 hfix, fun q' h' =>
    hc.fixedPoint_unique ((isSolution_iff G.r_pos.ne' hn _).1 h'), fun q₀ k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc _ = ‖D.iter Q ((D.iter Q)^[k] q₀) - D.iter Q hc.fixedPoint‖ := by rw [hfix]
      _ ≤ κ * ‖(D.iter Q)^[k] q₀ - hc.fixedPoint‖ := iter_contraction G hQ hn _ _
      _ ≤ κ * (κ ^ k * ‖q₀ - hc.fixedPoint‖) := by gcongr; exact G.κ_nonneg
      _ = _ := by ring

end Data
end Levenstein
