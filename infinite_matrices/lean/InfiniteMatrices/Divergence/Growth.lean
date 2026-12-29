import InfiniteMatrices.Divergence.Error

/-!
# Exponential growth if an orbit leaves the disc `|x| ≤ |p|`

The values `P_N(x) - P_N(p)` are, up to small terms, the sums `∑ i, ((f^i x / p)^N - 1)`.
If a point of the orbit satisfies `|f^i x| > |p|`, then these sums grow exponentially.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-! ### Elementary lemmas -/

theorem norm_pow_sub_one_le {z : ℂ} {W : ℝ} (hz : ‖z‖ ≤ W) (hW : 1 ≤ W) (N : ℕ) :
    ‖z ^ N - 1‖ ≤ N * W ^ N * ‖z - 1‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : z ^ (N + 1) - 1 = z * (z ^ N - 1) + (z - 1) := by ring
    have hW0 : 0 ≤ W := zero_le_one.trans hW
    rw [h1]
    calc _ ≤ ‖z‖ * ‖z ^ N - 1‖ + ‖z - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ W * (N * W ^ N * ‖z - 1‖) + W ^ (N + 1) * ‖z - 1‖ := by
          have h2 : 1 ≤ W ^ (N + 1) := one_le_pow₀ hW
          have h3 := norm_nonneg (z - 1)
          gcongr
          nlinarith
      _ = _ := by push_cast; ring

/-- Exponential sums with frequencies on the unit circle do not tend to zero. -/
theorem coeff_eq_zero_of_tendsto (S : Finset ℂ) : ∀ (a : ℂ → ℂ), (∀ z ∈ S, ‖z‖ = 1) →
    Tendsto (fun N : ℕ => ∑ z ∈ S, a z * z ^ N) atTop (𝓝 0) → ∀ z ∈ S, a z = 0 := by
  induction S using Finset.induction_on with
  | empty => intro a _ _ z hz; simp at hz
  | insert s S hs ih =>
    intro a h1 ht
    have h2 : Tendsto (fun N : ℕ => ∑ z ∈ S, (a z * (z - s)) * z ^ N) atTop (𝓝 0) := by
      have h3 := ((tendsto_add_atTop_iff_nat 1).2 ht).sub (ht.const_mul s)
      rw [mul_zero, sub_zero] at h3
      refine h3.congr fun N => ?_
      rw [Finset.sum_insert hs, Finset.sum_insert hs, mul_add, Finset.mul_sum]
      rw [show ∀ A B C D : ℂ, A + B - (C + D) = (A - C) + (B - D) by intros; ring,
        ← Finset.sum_sub_distrib]
      rw [show a s * s ^ (N + 1) - s * (a s * s ^ N) = 0 by ring, zero_add]
      exact Finset.sum_congr rfl fun z _ => by ring
    have h4 : ∀ z ∈ S, a z = 0 := by
      intro z hz
      have h5 := ih _ (fun z hz => h1 z (Finset.mem_insert_of_mem hz)) h2 z hz
      rcases mul_eq_zero.1 h5 with h | h
      · exact h
      · rw [sub_eq_zero] at h; subst h; exact absurd hz hs
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · have h6 : Tendsto (fun N : ℕ => ‖a z * z ^ N‖) atTop (𝓝 0) := by
        rw [← norm_zero (E := ℂ)]
        refine (ht.congr fun N => ?_).norm
        rw [Finset.sum_insert hs, Finset.sum_eq_zero fun y hy => by rw [h4 y hy, zero_mul],
          add_zero]
      have h7 : ∀ N : ℕ, ‖a z * z ^ N‖ = ‖a z‖ := fun N => by
        rw [norm_mul, norm_pow, h1 z (Finset.mem_insert_self _ _), one_pow, mul_one]
      simp only [h7] at h6
      exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h6)
    · exact h4 z hz

theorem not_tendsto_sum_pow {I : Finset ℕ} (hI : I.Nonempty) (w : ℕ → ℂ)
    (hw : ∀ i ∈ I, ‖w i‖ = 1) : ¬ Tendsto (fun N : ℕ => ∑ i ∈ I, w i ^ N) atTop (𝓝 0) := by
  intro ht
  obtain ⟨i, hi⟩ := hI
  have h1 := coeff_eq_zero_of_tendsto (I.image w) (fun z => ((I.filter fun j => w j = z).card : ℂ))
    (by simpa using hw) (ht.congr fun N => by
      rw [Finset.sum_comp (fun z : ℂ => z ^ N) w]; simp [nsmul_eq_mul]) (w i)
    (Finset.mem_image_of_mem w hi)
  rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h1
  exact Finset.notMem_empty i (h1 ▸ Finset.mem_filter.2 ⟨hi, rfl⟩)

/-- A finite family of numbers less than `W` is bounded away from `W`. -/
theorem exists_lt_bound (S : Finset ℕ) (g : ℕ → ℝ) {W W' : ℝ} (hW' : W' < W)
    (hg : ∀ i ∈ S, g i < W) : ∃ W₁ < W, W' ≤ W₁ ∧ ∀ i ∈ S, g i ≤ W₁ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨W', hW', le_rfl, by simp⟩
  | insert s S _ ih =>
    obtain ⟨W₁, h1, h2, h3⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine ⟨max W₁ (g s), max_lt h1 (hg s (Finset.mem_insert_self _ _)),
      h2.trans (le_max_left _ _), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_max_right _ _
    · exact (h3 i hi).trans (le_max_left _ _)

/-- A sequence with limit `1` and a value above `1` has a maximum. -/
theorem exists_max {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 1)) {j : ℕ} (hj : 1 < g j) :
    ∃ i, 1 < g i ∧ ∀ k, g k ≤ g i := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hg.eventually_lt_const hj)
  have hjn : j < n := by
    by_contra h; exact lt_irrefl _ (hn j (not_lt.1 h))
  obtain ⟨i, _, hi⟩ := (Finset.range n).exists_max_image g ⟨j, Finset.mem_range.2 hjn⟩
  have hji := hi j (Finset.mem_range.2 hjn)
  refine ⟨i, hj.trans_le hji, fun k => ?_⟩
  by_cases hk : k < n
  · exact hi k (Finset.mem_range.2 hk)
  · exact (hn k (not_lt.1 hk)).le.trans hji

/-! ### The truncated Abel equation -/

/-- `P` is a solution of the `N × N` system of the intuitive method for `f` at `x₀`: a polynomial
of degree at most `N` with `P(x₀) = 0`, for which `P(f(x)) - P(x)` agrees with `1` in the Taylor
coefficients of order `0, …, N - 1` at `x₀`. -/
structure IsIntuitive (f : ℂ → ℂ) (x₀ : ℂ) (N : ℕ) (P : ℂ[X]) : Prop where
  deg : P.natDegree ≤ N
  zero : P.eval x₀ = 0
  abel : (fun x => P.eval (f x) - P.eval x - 1) =O[𝓝 x₀] fun x => (x - x₀) ^ N

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

theorem tendsto_iter {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) :
    Tendsto (fun k => f^[k] x) atTop (𝓝 p) := by
  obtain ⟨C, q, _, hq0, hq1, hgeo⟩ := h.exists_geometric
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) (hgeo x hx) this

theorem tendsto_iter_div {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) :
    Tendsto (fun k => ‖f^[k] x / p‖) atTop (𝓝 1) := by
  have := ((h.tendsto_iter hx).div_const p).norm
  rwa [div_self h.hp0, norm_one] at this

theorem one_le_of_bound {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) {W : ℝ}
    (hW : ∀ i, ‖f^[i] x / p‖ ≤ W) : 1 ≤ W :=
  le_of_tendsto' (h.tendsto_iter_div hx) hW

theorem exists_geometric_div : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ k : ℕ, ‖f^[k] x / p - 1‖ ≤ C * q ^ k := by
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  refine ⟨C / ‖p‖, q, by positivity, hq0, hq1, fun x hx k => ?_⟩
  have : f^[k] x / p - 1 = (f^[k] x - p) / p := by field_simp [h.hp0]
  rw [this, norm_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hgeo x hx k) hp.le

/-- Up to an exponentially small relative error, `P_N(x) - P_N(p) = ∑ i, ((f^i x / p)^N - 1)`. -/
theorem exists_sum : ∃ (K : ℝ) (N₀ : ℕ), 0 < K ∧ ∀ N ≥ N₀, ∀ P : ℂ[X], IsIntuitive f 0 N P →
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ W : ℝ, (∀ i, ‖f^[i] x / p‖ ≤ W) →
    ∃ s : ℂ, HasSum (fun i => (f^[i] x / p) ^ N - 1) s ∧
      ‖P.eval x - P.eval p - s‖ ≤ K * (r / R) ^ N * W ^ N := by
  obtain ⟨K, N₀, hK, herr⟩ := h.exists_error
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  obtain ⟨C', q', hC', hq0', hq1', hgeo'⟩ := h.exists_geometric_div
  have hr := h.r_pos
  have hR := h.R_pos
  have hq1i : 0 < 1 - q := sub_pos.2 hq1
  refine ⟨K * (C * (1 - q)⁻¹), N₀, by positivity, fun N hN P hP x hx W hW => ?_⟩
  have hW1 := h.one_le_of_bound hx hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hs : Summable fun i => (f^[i] x / p) ^ N - 1 := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0'.le hq1').mul_left (N * W ^ N * C')) fun i => ?_
    refine (norm_pow_sub_one_le (hW i) hW1 N).trans ?_
    rw [mul_assoc _ C']
    exact mul_le_mul_of_nonneg_left (hgeo' x hx i) (by positivity)
  set E : ℂ → ℂ := fun x => 1 + P.eval x - P.eval (f x) with hE
  have hO : (fun x => P.eval (f x) - P.eval x - 1) =O[𝓝 0] fun x => x ^ N := by
    simpa using hP.abel
  have hd : ∀ i, ‖E (f^[i] x) - (f^[i] x / p) ^ N‖ ≤ K * (r / R) ^ N * W ^ N * (C * q ^ i) := by
    intro i
    have h1 := herr N hN P 1 hP.deg hO _ (h.iter_mem hx i)
    rw [one_mul, norm_one, mul_one] at h1
    refine h1.trans ?_
    calc _ ≤ K * (r / R) ^ N * (C * q ^ i) * W ^ N := by
          gcongr
          · exact hgeo x hx i
          · exact hW i
      _ = _ := by ring
  have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left C |>.mul_left
    (K * (r / R) ^ N * W ^ N)
  have hs2 : Summable fun i => E (f^[i] x) - (f^[i] x / p) ^ N :=
    Summable.of_norm_bounded hg.summable hd
  have hs3 : HasSum (fun i => E (f^[i] x) - 1) (P.eval x - P.eval p) := by
    have h2 : Summable fun i => E (f^[i] x) - 1 := (hs2.add hs).congr fun i => by ring
    have h3 : ∀ k, ∑ i ∈ Finset.range k, (E (f^[i] x) - 1) = P.eval x - P.eval (f^[k] x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']; simp only [hE]; ring
    have h4 := h2.hasSum.tendsto_sum_nat
    simp only [h3] at h4
    have h5 : Tendsto (fun k => P.eval x - P.eval (f^[k] x)) atTop
        (𝓝 (P.eval x - P.eval p)) :=
      tendsto_const_nhds.sub ((P.continuous.tendsto p).comp (h.tendsto_iter hx))
    rw [← tendsto_nhds_unique h4 h5]; exact h2.hasSum
  refine ⟨_, hs.hasSum, ?_⟩
  have h6 := (hs3.sub hs.hasSum).norm_le_of_bounded hg fun i => by
    rw [show E (f^[i] x) - 1 - ((f^[i] x / p) ^ N - 1) = E (f^[i] x) - (f^[i] x / p) ^ N by ring]
    exact hd i
  refine h6.trans (le_of_eq (by ring))

omit h in
/-- The sum over the indices outside `I` is of smaller exponential order. -/
theorem norm_sum_sub_le {C q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hgeo : ∀ k : ℕ, ‖f^[k] x / p - 1‖ ≤ C * q ^ k) (I : Finset ℕ) {W : ℝ} (hW1 : 1 ≤ W)
    (hW : ∀ i ∉ I, ‖f^[i] x / p‖ ≤ W) (hC : 0 < C) {N : ℕ} {s : ℂ}
    (hs : HasSum (fun i => (f^[i] x / p) ^ N - 1) s) :
    ‖s - ∑ i ∈ I, ((f^[i] x / p) ^ N - 1)‖ ≤ N * W ^ N * (C * (1 - q)⁻¹) := by
  have h1 : HasSum (fun i => if i ∈ I then (f^[i] x / p) ^ N - 1 else 0)
      (∑ i ∈ I, ((f^[i] x / p) ^ N - 1)) := by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := I)
      (f := fun i => if i ∈ I then (f^[i] x / p) ^ N - 1 else 0) (fun i hi => by simp [hi])
    rwa [Finset.sum_congr rfl fun i hi => ite_eq_left hi] at this
  refine (hs.sub h1).norm_le_of_bounded
    (((hasSum_geometric_of_lt_one hq0.le hq1).mul_left C).mul_left (N * W ^ N)) fun i => ?_
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  by_cases hi : i ∈ I
  · simp only [hi, ite_true, sub_self, norm_zero]; positivity
  · simp only [hi, ite_false, sub_zero]
    exact (norm_pow_sub_one_le (hW i hi) hW1 N).trans
      (mul_le_mul_of_nonneg_left (hgeo i) (by positivity))

/-- If the orbit of `x` goes further out than `|p|` and than the orbit of `y`, then
`P_N(x) - P_N(y)` does not converge. -/
theorem not_tendsto_of_max {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive f 0 N (P N))
    {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) (hy : y ∈ closedBall (0 : ℂ) r) {i₀ : ℕ} {W₀ : ℝ}
    (hmax : ∀ i, ‖f^[i] x / p‖ ≤ ‖f^[i₀] x / p‖) (hyW : ∀ i, ‖f^[i] y / p‖ ≤ W₀)
    (hW₀ : W₀ < ‖f^[i₀] x / p‖) (l : ℂ) :
    ¬ Tendsto (fun N => (P N).eval x - (P N).eval y) atTop (𝓝 l) := by
  intro hl
  obtain ⟨K, N₀, hK, hsum⟩ := h.exists_sum
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric_div
  set W := ‖f^[i₀] x / p‖ with hWdef
  have hW₀1 : 1 ≤ W₀ := h.one_le_of_bound hy hyW
  have hW1 : 1 < W := hW₀1.trans_lt hW₀
  have hWpos : 0 < W := zero_lt_one.trans hW1
  have hr := h.r_pos
  have hR := h.R_pos
  -- finitely many indices above the level `(1 + W) / 2`
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((h.tendsto_iter_div hx).eventually_lt_const (show (1 : ℝ) < (1 + W) / 2 by linarith))
  set I := (Finset.range n).filter fun i => ‖f^[i] x / p‖ = W with hI
  have hi₀ : i₀ ∈ I := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, rfl⟩
    by_contra hcon
    have := hn i₀ (not_lt.1 hcon)
    linarith
  obtain ⟨W₁, hW₁W, hW₁, hW₁I⟩ := exists_lt_bound
    ((Finset.range n).filter fun i => ‖f^[i] x / p‖ ≠ W) (fun i => ‖f^[i] x / p‖)
    (W := W) (W' := max W₀ ((1 + W) / 2)) (max_lt hW₀ (by linarith)) (fun i hi =>
      lt_of_le_of_ne (hmax i) (Finset.mem_filter.1 hi).2)
  have hW₁1 : 1 ≤ W₁ := hW₀1.trans ((le_max_left _ _).trans hW₁)
  have hW₁0 : 0 ≤ W₁ := zero_le_one.trans hW₁1
  have hxI : ∀ i ∉ I, ‖f^[i] x / p‖ ≤ W₁ := by
    intro i hi
    by_cases hin : i < n
    · refine hW₁I i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, fun hc => hi ?_⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hin, hc⟩
    · exact (hn i (not_lt.1 hin)).le.trans ((le_max_right _ _).trans hW₁)
  have hyI : ∀ i ∉ (∅ : Finset ℕ), ‖f^[i] y / p‖ ≤ W₁ := fun i _ =>
    (hyW i).trans ((le_max_left _ _).trans hW₁)
  -- the normalised leading terms tend to zero
  refine not_tendsto_sum_pow ⟨i₀, hi₀⟩ (fun i => f^[i] x / p / W) (fun i hi => ?_) ?_
  · rw [norm_div, (Finset.mem_filter.1 hi).2, Complex.norm_real, Real.norm_of_nonneg hWpos.le,
      div_self hWpos.ne']
  set A := C * (1 - q)⁻¹ with hA
  have hρ0 : 0 ≤ r / R := by positivity
  have hρ1 : r / R < 1 := (div_lt_one hR).2 h.hrR
  have hθ0 : 0 ≤ W₁ / W := by positivity
  have hθ1 : W₁ / W < 1 := (div_lt_one hWpos).2 hW₁W
  have hWi0 : 0 ≤ W⁻¹ := by positivity
  have hWi1 : W⁻¹ < 1 := inv_lt_one_of_one_lt₀ hW1
  -- the bound that tends to zero
  have hb : Tendsto (fun N : ℕ => ‖(P N).eval x - (P N).eval y‖ * W⁻¹ ^ N + 2 * K * (r / R) ^ N
      + 2 * A * (N * (W₁ / W) ^ N) + I.card * W⁻¹ ^ N) atTop (𝓝 0) := by
    have t1 := hl.norm.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hWi0 hWi1)
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (2 * K)
    have t3 := (tendsto_self_mul_const_pow_of_lt_one hθ0 hθ1).const_mul (2 * A)
    have t4 := (tendsto_pow_atTop_nhds_zero_of_lt_one hWi0 hWi1).const_mul (I.card : ℝ)
    simpa using ((t1.add t2).add t3).add t4
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hP, eventually_ge_atTop N₀] with N hPN hN
  obtain ⟨s, hs, hsx⟩ := hsum N hN _ hPN x hx W hmax
  obtain ⟨t, ht, hty⟩ := hsum N hN _ hPN y hy W₀ hyW
  have hs' := norm_sum_sub_le (f := f) (p := p) hq0 hq1 (hgeo x hx) I hW₁1 hxI hC hs
  have ht' := norm_sum_sub_le (f := f) (p := p) hq0 hq1 (hgeo y hy) ∅ hW₁1 hyI hC ht
  rw [Finset.sum_empty, sub_zero] at ht'
  have hWN : 0 < W ^ N := pow_pos hWpos N
  have e1 : ∑ i ∈ I, (f^[i] x / p / W) ^ N = (∑ i ∈ I, (f^[i] x / p) ^ N) / (W : ℂ) ^ N := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
  have e2 : ∑ i ∈ I, (f^[i] x / p) ^ N = ((P N).eval x - (P N).eval y)
      - ((P N).eval x - (P N).eval p - s) + ((P N).eval y - (P N).eval p - t) + t
      - (s - ∑ i ∈ I, ((f^[i] x / p) ^ N - 1)) + I.card := by
    rw [Finset.sum_sub_distrib]; simp; ring
  have hW₀N : W₀ ^ N ≤ W ^ N := pow_le_pow_left₀ (zero_le_one.trans hW₀1) hW₀.le N
  have e3 : ‖∑ i ∈ I, (f^[i] x / p) ^ N‖ ≤ ‖(P N).eval x - (P N).eval y‖
      + K * (r / R) ^ N * W ^ N + K * (r / R) ^ N * W ^ N + N * W₁ ^ N * A + N * W₁ ^ N * A
      + I.card := by
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (by simp))
    refine (norm_sub_le _ _).trans (add_le_add ?_ hs')
    refine (norm_add_le _ _).trans (add_le_add ?_ ht')
    refine (norm_add_le _ _).trans (add_le_add ?_ (hty.trans (by gcongr)))
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hsx)
  rw [e1, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hWpos.le, div_le_iff₀ hWN]
  refine e3.trans (le_of_eq ?_)
  rw [div_pow W₁, inv_pow]; field_simp; ring

/-- `f` is not constant. -/
theorem iter_isOpen (hf : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) R, f z = c) {U : Set ℂ} (hU : IsOpen U)
    (hUr : U ⊆ closedBall 0 r) (k : ℕ) : IsOpen (f^[k] '' U) := by
  have hana : AnalyticOnNhd ℂ f (ball 0 R) := h.ana.mono ball_subset_closedBall
  rcases hana.is_constant_or_isOpen (convex_ball 0 R).isPreconnected with hc | ho
  · exact absurd hc hf
  · induction k with
    | zero => simpa using hU
    | succ k ih =>
      rw [Function.iterate_succ', image_comp]
      refine ho _ ?_ ih
      rintro _ ⟨x, hx, rfl⟩
      exact closedBall_subset_ball h.hrR (h.iter_mem (hUr hx) k)

/-- **Growth.** If an orbit that starts in the open set `U` leaves the disc `|x| ≤ |p|`, then the
solutions do not converge pointwise on `U`. -/
theorem not_tendsto_of_escape (hf : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) R, f z = c)
    {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive f 0 N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hUr : U ⊆ closedBall 0 r) {x : ℂ} (hx : x ∈ U) {j : ℕ} (hj : ‖p‖ < ‖f^[j] x‖) :
    ¬ ∀ y ∈ U, ∃ l, Tendsto (fun N => (P N).eval y) atTop (𝓝 l) := by
  intro hall
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  have hj' : 1 < ‖f^[j] x / p‖ := by rwa [norm_div, one_lt_div hp]
  obtain ⟨i, hi1, hi⟩ := exists_max (h.tendsto_iter_div (hUr hx)) hj'
  -- a point of `U` with a larger maximum
  have ho := h.iter_isOpen hf hU hUr i
  have hcont : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * f^[i] x) (𝓝[>] 0) (𝓝 (f^[i] x)) := by
    have : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * f^[i] x := by fun_prop
    have := this.tendsto 0
    simp only [add_zero, ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨x', hx', hxt⟩, ht⟩ := ((hcont.eventually
    (ho.mem_nhds (mem_image_of_mem _ hx))).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  have hgt : ‖f^[i] x / p‖ < ‖f^[i] x' / p‖ := by
    rw [hxt, mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨i', _, hi'⟩ := exists_max (h.tendsto_iter_div (hUr hx')) (hi1.trans hgt)
  obtain ⟨l, hl⟩ := hall x hx
  obtain ⟨l', hl'⟩ := hall x' hx'
  exact h.not_tendsto_of_max hP (hUr hx') (hUr hx) hi' hi (hgt.trans_le (hi' i)) _ (hl'.sub hl)

end DiscMap

end IntuitiveDivergence
