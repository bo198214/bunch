import InfiniteMatrices.Divergence.Growth

/-!
# The Koenigs function at the fixed point

For `λ = f'(p) ≠ 0` the functions `κ_i(x) = λ^{-i} (1 - f^i x / p)` converge uniformly to an
analytic function `κ`. If all orbits that start in an open set `U` stay in the disc `|x| ≤ |p|`,
then `λ` is a positive real number and `Re κ > 0` on `U`.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-- The approximations of the Koenigs function. -/
noncomputable def koenigsSeq (f : ℂ → ℂ) (p : ℂ) (i : ℕ) (x : ℂ) : ℂ :=
  (1 - f^[i] x / p) / deriv f p ^ i

/-- The Koenigs function, normalised by `κ(x) ∼ 1 - x / p` at `p`. -/
noncomputable def koenigs (f : ℂ → ℂ) (p x : ℂ) : ℂ :=
  limUnder atTop fun i => koenigsSeq f p i x

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

theorem hasDerivAt : HasDerivAt f (deriv f p) p :=
  (h.ana p (h.sub h.p_mem)).differentiableAt.hasDerivAt

theorem hasDerivAt_iter (k : ℕ) : HasDerivAt f^[k] (deriv f p ^ k) p :=
  HasDerivAt.iterate p h.hasDerivAt h.fix k

theorem norm_deriv_lt_one : ‖deriv f p‖ < 1 := by
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  have hrp : 0 < r - ‖p‖ := sub_pos.2 h.hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C * q ^ k / (r - ‖p‖) < 1 := by
    have : Tendsto (fun k : ℕ => C * q ^ k / (r - ‖p‖)) atTop (𝓝 (C * 0 / (r - ‖p‖))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C).div_const _
    rw [mul_zero, zero_div] at this
    exact (this.eventually_lt_const one_pos).exists
  have h1 : ‖deriv f p ^ k‖ ≤ C * q ^ k / (r - ‖p‖) := by
    refine (h.hasDerivAt_iter k).le_of_lip' (by positivity) ?_
    filter_upwards [h.p_mem_nhds] with x hx
    exact norm_sub_le_of_bound h.hp (h.iter_ana k).differentiableOn
      (fun y hy => by rw [h.iter_fix]; exact hgeo y hy k) x hx
  by_contra hcon
  have := one_le_pow₀ (not_lt.1 hcon) (n := k)
  rw [norm_pow] at h1
  linarith

omit h in
theorem iter_div_eq (hl : deriv f p ≠ 0) (i : ℕ) (x : ℂ) :
    f^[i] x / p = 1 - deriv f p ^ i * koenigsSeq f p i x := by
  rw [koenigsSeq, mul_div_cancel₀ _ (pow_ne_zero _ hl)]; ring

theorem exists_koenigsSeq_step (hl : deriv f p ≠ 0) : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ i, ‖koenigsSeq f p (i + 1) x - koenigsSeq f p i x‖
      ≤ ‖koenigsSeq f p i x‖ * (C * q ^ i) := by
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  have hrp : 0 < r - ‖p‖ := sub_pos.2 h.hp
  have hln : 0 < ‖deriv f p‖ := norm_pos_iff.2 hl
  set g := dslope f p with hg
  have hgd : DifferentiableOn ℂ g (closedBall 0 r) :=
    (differentiableOn_dslope h.p_mem_nhds).2 (h.ana.differentiableOn.mono h.sub)
  have hgp : g p = deriv f p := dslope_same f p
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hgd.continuousOn.sub continuousOn_const : ContinuousOn (fun x => g x - g p) _)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p h.p_mem)
  refine ⟨(B + 1) / (r - ‖p‖) * C / ‖deriv f p‖, q, by positivity, hq0, hq1, fun x hx i => ?_⟩
  set w := f^[i] x with hw
  have h1 : f w - p = (w - p) * g w := by
    have := sub_smul_dslope f p w
    rw [h.fix, smul_eq_mul] at this; exact this.symm
  have h2 : koenigsSeq f p (i + 1) x - koenigsSeq f p i x
      = koenigsSeq f p i x * ((g w - g p) / deriv f p) := by
    have h3 : 1 - f w / p = (1 - w / p) * g w := by
      have e1 : 1 - f w / p = -(f w - p) / p := by field_simp [h.hp0]; ring
      rw [e1, h1]; field_simp [h.hp0]; ring
    simp only [koenigsSeq, Function.iterate_succ_apply', ← hw]
    rw [h3, hgp]; field_simp; ring
  have h4 : ‖g w - g p‖ ≤ (B + 1) / (r - ‖p‖) * (C * q ^ i) := by
    refine (norm_sub_le_of_bound h.hp hgd hB w (h.iter_mem hx i)).trans ?_
    have := hgeo x hx i
    gcongr
    linarith
  rw [h2, norm_mul, norm_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [div_le_iff₀ hln]
  refine h4.trans (le_of_eq ?_)
  field_simp

theorem exists_koenigsSeq_bound (hl : deriv f p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ closedBall (0 : ℂ) r, ∀ i, ‖koenigsSeq f p i x‖ ≤ A := by
  obtain ⟨C, q, hC, hq0, hq1, hstep⟩ := h.exists_koenigsSeq_step hl
  obtain ⟨C', q', hC', hq0', hq1', hgeo'⟩ := h.exists_geometric_div
  refine ⟨C' * Real.exp (C * (1 - q)⁻¹), by positivity, fun x hx i => ?_⟩
  have h1 : ∀ i, ‖koenigsSeq f p i x‖
      ≤ C' * Real.exp (∑ j ∈ Finset.range i, C * q ^ j) := by
    intro i
    induction i with
    | zero =>
      have := hgeo' x hx 0
      simp only [koenigsSeq, pow_zero, div_one, Finset.range_zero, Finset.sum_empty,
        Real.exp_zero, mul_one] at this ⊢
      rwa [norm_sub_rev]
    | succ i ih =>
      have h2 : ‖koenigsSeq f p (i + 1) x‖ ≤ ‖koenigsSeq f p i x‖ * (1 + C * q ^ i) := by
        have h3 := norm_sub_norm_le (koenigsSeq f p (i + 1) x) (koenigsSeq f p i x)
        have h4 := hstep x hx i
        linarith
      refine h2.trans ?_
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      refine mul_le_mul ih ?_ (by positivity) (by positivity)
      linarith [Real.add_one_le_exp (C * q ^ i)]
  refine (h1 i).trans ?_
  have h5 := ((hasSum_geometric_of_lt_one hq0.le hq1).mul_left C)
  have h6 := h5.summable.sum_le_tsum (Finset.range i) fun j _ => by positivity
  rw [h5.tsum_eq] at h6
  gcongr

/-- The Koenigs function is the uniform limit, with a geometric rate. -/
theorem exists_koenigs_rate (hl : deriv f p ≠ 0) : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ i, ‖koenigsSeq f p i x - koenigs f p x‖ ≤ C * q ^ i := by
  obtain ⟨C, q, hC, hq0, hq1, hstep⟩ := h.exists_koenigsSeq_step hl
  obtain ⟨A, hA, hbd⟩ := h.exists_koenigsSeq_bound hl
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  refine ⟨A * C / (1 - q), q, by positivity, hq0, hq1, fun x hx i => ?_⟩
  have h1 : ∀ i, dist (koenigsSeq f p i x) (koenigsSeq f p (i + 1) x) ≤ A * C * q ^ i := by
    intro i
    rw [dist_comm, dist_eq_norm]
    refine (hstep x hx i).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd x hx i) (by positivity)
  have h2 := (cauchySeq_of_le_geometric q (A * C) hq1 h1).tendsto_limUnder
  have h3 := dist_le_of_le_geometric_of_tendsto q (A * C) hq1 h1 h2 i
  rw [dist_eq_norm] at h3
  exact h3.trans (le_of_eq (by ring))

theorem tendsto_koenigs (hl : deriv f p ≠ 0) {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) :
    Tendsto (fun i => koenigsSeq f p i x) atTop (𝓝 (koenigs f p x)) := by
  obtain ⟨C, q, hC, hq0, hq1, hrate⟩ := h.exists_koenigs_rate hl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
  rw [mul_zero] at this
  exact squeeze_zero (fun _ => norm_nonneg _) (hrate x hx) this

theorem koenigsSeq_diff (i : ℕ) :
    DifferentiableOn ℂ (koenigsSeq f p i) (ball 0 r) := by
  have := (h.iter_ana i).differentiableOn.mono (ball_subset_closedBall (x := (0 : ℂ)))
  exact ((differentiableOn_const 1).sub (this.div_const p)).div_const _

theorem tendstoLocallyUniformly (hl : deriv f p ≠ 0) :
    TendstoLocallyUniformlyOn (koenigsSeq f p) (koenigs f p) atTop (ball 0 r) := by
  obtain ⟨C, q, hC, hq0, hq1, hrate⟩ := h.exists_koenigs_rate hl
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
  rw [mul_zero] at this
  filter_upwards [this.eventually_lt_const hε] with i hi x hx
  rw [dist_comm, dist_eq_norm]
  exact (hrate x (ball_subset_closedBall hx) i).trans_lt hi

theorem koenigs_diff (hl : deriv f p ≠ 0) : DifferentiableOn ℂ (koenigs f p) (ball 0 r) :=
  (h.tendstoLocallyUniformly hl).differentiableOn (Eventually.of_forall h.koenigsSeq_diff)
    isOpen_ball

theorem deriv_koenigs (hl : deriv f p ≠ 0) : deriv (koenigs f p) p = -1 / p := by
  have hpb : p ∈ ball (0 : ℂ) r := by simpa using h.hp
  have h1 := ((h.tendstoLocallyUniformly hl).deriv (Eventually.of_forall h.koenigsSeq_diff)
    isOpen_ball).tendsto_at hpb
  have h2 : ∀ i, (deriv ∘ koenigsSeq f p) i p = -1 / p := by
    intro i
    have h3 : HasDerivAt (koenigsSeq f p i) ((0 - deriv f p ^ i / p) / deriv f p ^ i) p :=
      (((hasDerivAt_const p (1 : ℂ)).sub ((h.hasDerivAt_iter i).div_const p)).div_const _)
    rw [Function.comp, h3.deriv]
    have := pow_ne_zero i hl
    field_simp [h.hp0]; ring
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem koenigs_isOpen (hl : deriv f p ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hUr : U ⊆ ball 0 r) :
    IsOpen (koenigs f p '' U) := by
  have hana : AnalyticOnNhd ℂ (koenigs f p) (ball 0 r) :=
    (h.koenigs_diff hl).analyticOnNhd isOpen_ball
  rcases hana.is_constant_or_isOpen (convex_ball 0 r).isPreconnected with ⟨c, hc⟩ | ho
  · exfalso
    have hpb : ball (0 : ℂ) r ∈ 𝓝 p := isOpen_ball.mem_nhds (by simpa using h.hp)
    have h1 : koenigs f p =ᶠ[𝓝 p] fun _ => c := by
      filter_upwards [hpb] with z hz using hc z hz
    have h2 := h.deriv_koenigs hl
    rw [h1.deriv_eq, deriv_const] at h2
    have := h.hp0
    field_simp at h2
    norm_num at h2
  · exact ho U hUr hU

/-- If all orbits from `U` stay in `|x| ≤ |p|`, then the multiplier is positive and `Re κ > 0`. -/
theorem multiplier_pos (hl : deriv f p ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hUr : U ⊆ ball 0 r)
    (hstay : ∀ x ∈ U, ∀ i, ‖f^[i] x‖ ≤ ‖p‖) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    deriv f p = (‖deriv f p‖ : ℂ) ∧ 0 < (koenigs f p x₀).re := by
  obtain ⟨C, q, hC, hq0, hq1, hrate⟩ := h.exists_koenigs_rate hl
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  have hln : 0 < ‖deriv f p‖ := norm_pos_iff.2 hl
  set l := deriv f p with hldef
  set v := koenigs f p x₀ with hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (h.koenigs_isOpen hl hU hUr) v
    (mem_image_of_mem _ hx₀)
  set μ : ℂ := l / ‖l‖ with hμ
  have hμ1 : ‖μ‖ = 1 := by
    rw [hμ, norm_div, Complex.norm_real, Real.norm_of_nonneg hln.le, div_self hln.ne']
  -- all rotated values have a real part bounded below
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ∀ i ≥ n₀, ε / 4 ≤ (μ ^ i * v).re := by
    have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
    rw [mul_zero] at this
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      (this.eventually_le_const (show (0 : ℝ) < ε / 4 by linarith))
    refine ⟨n₀, fun i hi => ?_⟩
    have hμi : ‖μ ^ i‖ = 1 := by rw [norm_pow, hμ1, one_pow]
    have hinv : μ ^ i * (starRingEnd ℂ) (μ ^ i) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμi]; simp
    have hmem : v - (ε / 2 : ℝ) * (starRingEnd ℂ) (μ ^ i) ∈ ball v ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, RCLike.norm_conj, hμi,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨x, hx, hxv⟩ := hball hmem
    have hxr := ball_subset_closedBall (hUr hx)
    have h1 : 0 ≤ (l ^ i * koenigsSeq f p i x).re := by
      have h2 := iter_div_eq (f := f) (p := p) hl i x
      have h3 : ‖f^[i] x / p‖ ≤ 1 := by
        rw [norm_div, div_le_one hp]; exact hstay x hx i
      have h4 : (f^[i] x / p).re ≤ 1 := (Complex.re_le_norm _).trans h3
      rw [h2, Complex.sub_re, Complex.one_re] at h4
      linarith
    have h5 : l ^ i = ((‖l‖ ^ i : ℝ) : ℂ) * μ ^ i := by
      rw [hμ, div_pow]; push_cast
      have : (‖l‖ : ℂ) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast hln.ne')
      field_simp
    have h6 : 0 ≤ (μ ^ i * koenigsSeq f p i x).re := by
      rw [h5, mul_assoc, Complex.re_ofReal_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 (by positivity)
    have h7 : |(μ ^ i * (koenigsSeq f p i x - koenigs f p x)).re| ≤ ε / 4 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hμi, one_mul]
      exact (hrate x hxr i).trans (hn₀ i hi)
    have h8 : μ ^ i * v = μ ^ i * koenigsSeq f p i x
        - μ ^ i * (koenigsSeq f p i x - koenigs f p x) + (ε / 2 : ℝ) := by
      rw [hxv]
      linear_combination ((ε / 2 : ℝ) : ℂ) * hinv
    rw [h8, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith [(abs_le.1 h7).2]
  have hμeq : μ = 1 := by
    by_contra hne
    have hne' : μ - 1 ≠ 0 := sub_ne_zero.2 hne
    have hpos : 0 < ‖μ - 1‖ := norm_pos_iff.2 hne'
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ‖μ - 1‖ * ‖v‖ / (ε / 4))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h1 : (n : ℝ) * (ε / 4) ≤ (∑ i ∈ Finset.range n, μ ^ (n₀ + i) * v).re := by
      rw [Complex.re_sum]
      have := Finset.card_nsmul_le_sum (Finset.range n)
        (fun i => (μ ^ (n₀ + i) * v).re) (ε / 4) fun i _ => hn₀ _ (Nat.le_add_right _ _)
      simpa using this
    have h2 : ∑ i ∈ Finset.range n, μ ^ (n₀ + i) * v = μ ^ n₀ * ((μ ^ n - 1) / (μ - 1)) * v := by
      rw [← geom_sum_eq hne, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]
    have h3 : ‖μ ^ n₀ * ((μ ^ n - 1) / (μ - 1)) * v‖ ≤ 2 / ‖μ - 1‖ * ‖v‖ := by
      rw [norm_mul, norm_mul, norm_pow, hμ1, one_pow, one_mul, norm_div]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hμ1]; norm_num
    rw [h2] at h1
    linarith [Complex.re_le_norm (μ ^ n₀ * ((μ ^ n - 1) / (μ - 1)) * v)]
  constructor
  · have hc : (‖l‖ : ℂ) ≠ 0 := by exact_mod_cast hln.ne'
    rwa [hμ, div_eq_one_iff_eq hc] at hμeq
  · have := hn₀ n₀ le_rfl
    rw [hμeq, one_pow, one_mul] at this
    linarith

end DiscMap

end IntuitiveDivergence
