import InfiniteMatrices.Divergence.Koenigs
import InfiniteMatrices.Divergence.GammaIntegral

/-!
# Oscillation for a positive multiplier

Along `N ≈ c L^{-m}` the sums `∑ i, ((f^i x / p)^N - (f^i y / p)^N)` converge to
`∑ j : ℤ, (exp(-c L^j κ(x)) - exp(-c L^j κ(y)))`. If the solutions converge at `x` and `y`, then
this limit does not depend on `c`, which gives a relation between `κ(x)` and `κ(y)`.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

theorem tendsto_one_add_pow {z : ℕ → ℂ} {N : ℕ → ℕ} {t : ℂ} (hz : Tendsto z atTop (𝓝 0))
    (hNz : Tendsto (fun m => (N m : ℂ) * z m) atTop (𝓝 t)) :
    Tendsto (fun m => (1 + z m) ^ N m) atTop (𝓝 (cexp t)) := by
  have h1 : Tendsto (fun m => (N m : ℂ) * (Complex.log (1 + z m) - z m)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m => ‖(N m : ℂ) * z m‖ * ‖z m‖) atTop (𝓝 0) := by
      simpa using hNz.norm.mul hz.norm
    refine squeeze_zero_norm' ?_ h2
    have h3 : ∀ᶠ m in atTop, ‖z m‖ < 1 / 2 := by
      have := hz.norm; rw [norm_zero] at this
      exact this.eventually_lt_const (by norm_num)
    filter_upwards [h3] with m hm
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_log_one_add_sub_self_le (hm.trans (by norm_num))).trans ?_
    have h4 : (1 - ‖z m‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h5 := norm_nonneg (z m)
    have h6 : ‖z m‖ ^ 2 * (1 - ‖z m‖)⁻¹ ≤ ‖z m‖ ^ 2 * 2 := by gcongr
    nlinarith
  have h7 : Tendsto (fun m => (N m : ℂ) * Complex.log (1 + z m)) atTop (𝓝 t) := by
    have := h1.add hNz
    rw [zero_add] at this
    exact this.congr fun m => by ring
  refine ((Complex.continuous_exp.tendsto t).comp h7).congr' ?_
  have h8 : ∀ᶠ m in atTop, 1 + z m ≠ 0 := by
    have := (tendsto_const_nhds (x := (1 : ℂ))).add hz
    rw [add_zero] at this
    exact this.eventually_ne one_ne_zero
  filter_upwards [h8] with m hm
  rw [Function.comp, Complex.exp_natCast_mul, Complex.exp_log hm]

theorem norm_pow_sub_pow_le_mul {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (N : ℕ) :
    ‖u ^ N - v ^ N‖ ≤ N * ‖u - v‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : u ^ (N + 1) - v ^ (N + 1) = u * (u ^ N - v ^ N) + (u - v) * v ^ N := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖v‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
    have h3 := norm_nonneg (u ^ N - v ^ N)
    have h4 := norm_nonneg (u - v)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hu h3, mul_le_mul_of_nonneg_left h2 h4]

/-- The limit along `N ≈ c L^{-m}`. -/
theorem hasSum_expDiff_of_tendsto {L A δ : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (hδ : 0 < δ)
    {a b : ℕ → ℂ} {a' b' l : ℂ} (ha : Tendsto a atTop (𝓝 a')) (hb : Tendsto b atTop (𝓝 b'))
    (hab : ∀ i, ‖a i - b i‖ ≤ A) (hda : ∀ i, ‖1 - (L : ℂ) ^ i * a i‖ ≤ Real.exp (-(δ * L ^ i)))
    (hdb : ∀ i, ‖1 - (L : ℂ) ^ i * b i‖ ≤ Real.exp (-(δ * L ^ i))) {S : ℕ → ℂ}
    (hS : ∀ᶠ N in atTop, HasSum (fun i => (1 - (L : ℂ) ^ i * a i) ^ N
      - (1 - (L : ℂ) ^ i * b i) ^ N) (S N)) (hl : Tendsto S atTop (𝓝 l)) {c : ℝ} (hc : 0 < c) :
    HasSum (fun j : ℤ => expDiff a' b' (c * L ^ j)) l := by
  set N : ℕ → ℕ := fun m => ⌈c * (L ^ m)⁻¹⌉₊ with hN
  have hLm : ∀ m : ℕ, 0 < L ^ m := fun m => pow_pos hL0 m
  have hlow : ∀ m, c ≤ N m * L ^ m := by
    intro m
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (c * (L ^ m)⁻¹)) (hLm m).le
    rwa [mul_assoc, inv_mul_cancel₀ (hLm m).ne', mul_one] at this
  have hupp : ∀ m, N m * L ^ m ≤ c + L ^ m := by
    intro m
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ c * (L ^ m)⁻¹ by have := hLm m; positivity)).le
    have := mul_le_mul_of_nonneg_right h1 (hLm m).le
    rwa [add_mul, mul_assoc, inv_mul_cancel₀ (hLm m).ne', mul_one, one_mul] at this
  have hLt : Tendsto (fun m : ℕ => L ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hL0.le hL1
  have hNc : Tendsto (fun m => (N m : ℝ) * L ^ m) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hlow hupp
    simpa using hLt.const_add c
  have hNt : Tendsto N atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp (Tendsto.const_mul_atTop hc ?_)
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hLt, Eventually.of_forall hLm⟩)
  set T : ℕ → ℕ → ℂ := fun n i =>
    (1 - (L : ℂ) ^ i * a i) ^ n - (1 - (L : ℂ) ^ i * b i) ^ n with hT
  set F : ℕ → ℤ → ℂ := fun m j => if -(m : ℤ) ≤ j then T (N m) (j + m).toNat else 0 with hF
  have hFsum : ∀ᶠ m in atTop, HasSum (F m) (S (N m)) := by
    filter_upwards [hNt.eventually hS] with m hm
    have hinj : Function.Injective fun i : ℕ => (i : ℤ) - m := fun i j hij => by
      simpa using hij
    refine (hinj.hasSum_iff fun j hj => ?_).1 ?_
    · refine ite_eq_right fun h => hj ⟨(j + m).toNat, ?_⟩
      change (((j + m).toNat : ℕ) : ℤ) - m = j
      omega
    · convert hm using 1
      funext i
      have h1 : -(m : ℤ) ≤ (i : ℤ) - m := by omega
      simp only [hF, Function.comp, h1, ite_true, sub_add_cancel, Int.toNat_natCast, hT]
  have hpw : ∀ {m : ℕ} {j : ℤ}, -(m : ℤ) ≤ j → L ^ (j + m).toNat = L ^ m * L ^ j := by
    intro m j hj
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ hL0.ne', zpow_natCast, mul_comm]
  have hle1 : ∀ i : ℕ, Real.exp (-(δ * L ^ i)) ≤ 1 := fun i =>
    Real.exp_le_one_iff.2 (by have := hLm i; nlinarith)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hab 0)
  have hbd : ∀ m j, ‖F m j‖ ≤ termBound ((c + 1) * A) (δ * c) L j := by
    intro m j
    have hLj : 0 < L ^ j := zpow_pos hL0 j
    by_cases hmj : -(m : ℤ) ≤ j
    · simp only [hF, hmj, ite_true, hT, termBound]
      set i := (j + m).toNat with hi
      split_ifs with hj
      · refine (norm_pow_sub_pow_le_mul ((hda i).trans (hle1 i)) ((hdb i).trans (hle1 i)) _).trans ?_
        have h1 : 1 - (L : ℂ) ^ i * a i - (1 - (L : ℂ) ^ i * b i)
            = -((L : ℂ) ^ i * (a i - b i)) := by ring
        rw [h1, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL0.le,
          hpw hmj]
        have h2 : (N m : ℝ) * L ^ m ≤ c + 1 :=
          (hupp m).trans (by linarith [pow_le_one₀ hL0.le hL1.le (n := m)])
        calc (N m : ℝ) * (L ^ m * L ^ j * ‖a i - b i‖)
            = (N m * L ^ m) * (L ^ j * ‖a i - b i‖) := by ring
          _ ≤ (c + 1) * (L ^ j * A) := by
              gcongr; exact hab i
          _ = _ := by ring
      · refine (norm_sub_le _ _).trans ?_
        have h3 : ∀ u : ℂ, ‖u‖ ≤ Real.exp (-(δ * L ^ i)) →
            ‖u ^ N m‖ ≤ Real.exp (-(δ * c * L ^ j)) := by
          intro u hu
          rw [norm_pow]
          refine (pow_le_pow_left₀ (norm_nonneg _) hu _).trans ?_
          rw [← Real.exp_natCast_mul]
          refine Real.exp_le_exp.2 ?_
          rw [hpw hmj]
          have h4 := mul_le_mul_of_nonneg_right (hlow m) hLj.le
          nlinarith
        rw [two_mul]
        exact add_le_add (h3 _ (hda i)) (h3 _ (hdb i))
    · simp only [hF, hmj, ite_false, norm_zero, termBound]
      split_ifs <;> positivity
  have hlim : ∀ j, Tendsto (fun m => F m j) atTop (𝓝 (expDiff a' b' (c * L ^ j))) := by
    intro j
    have hidx : Tendsto (fun m : ℕ => (j + m).toNat) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop (n + j.natAbs)] with m hm
      omega
    have hone : ∀ {g : ℕ → ℂ} {g' : ℂ}, Tendsto g atTop (𝓝 g') →
        Tendsto (fun m : ℕ => (1 - (L : ℂ) ^ (j + m).toNat * g (j + m).toNat) ^ N m) atTop
          (𝓝 (cexp (-(g' * ((c * L ^ j : ℝ) : ℂ))))) := by
      intro g g' hg
      have hg2 := hg.comp hidx
      have hLc : Tendsto (fun i : ℕ => (L : ℂ) ^ i) atTop (𝓝 0) := by
        have := (Complex.continuous_ofReal.tendsto 0).comp hLt
        simpa [Function.comp_def] using this
      have e1 : Tendsto (fun m : ℕ => -((L : ℂ) ^ (j + m).toNat * g (j + m).toNat)) atTop (𝓝 0) := by
        have := ((hLc.comp hidx).mul hg2).neg
        simpa [Function.comp_def] using this
      have e2 : Tendsto (fun m : ℕ => (N m : ℂ) * -((L : ℂ) ^ (j + m).toNat * g (j + m).toNat)) atTop
          (𝓝 (-(g' * ((c * L ^ j : ℝ) : ℂ)))) := by
        have h5 := (Complex.continuous_ofReal.tendsto c).comp hNc
        have h6 := ((h5.mul_const ((L : ℂ) ^ j)).mul hg2).neg
        have h7 : -((c : ℂ) * (L : ℂ) ^ j * g') = -(g' * ((c * L ^ j : ℝ) : ℂ)) := by
          push_cast; ring
        rw [h7] at h6
        refine h6.congr' ?_
        filter_upwards [eventually_ge_atTop j.natAbs] with m hm
        have h8 : (L : ℂ) ^ (j + m).toNat = (L : ℂ) ^ m * (L : ℂ) ^ j := by
          have := hpw (m := m) (j := j) (by omega)
          exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
        simp only [Function.comp]
        rw [h8]; push_cast; ring
      refine (tendsto_one_add_pow e1 e2).congr fun m => ?_
      rw [← sub_eq_add_neg]
    have h9 := (hone ha).sub (hone hb)
    refine h9.congr' ?_
    filter_upwards [eventually_ge_atTop j.natAbs] with m hm
    have h1 : -(m : ℤ) ≤ j := by omega
    simp only [hF, h1, ite_true, hT]
  have hsb : Summable (termBound ((c + 1) * A) (δ * c) L) :=
    summable_termBound (mul_pos hδ hc) hL0 hL1
  have ht := tendsto_tsum_of_dominated_convergence hsb hlim (Eventually.of_forall hbd)
  have ht2 : Tendsto (fun m => S (N m)) atTop (𝓝 (∑' j : ℤ, expDiff a' b' (c * L ^ j))) :=
    ht.congr' (hFsum.mono fun m hm => hm.tsum_eq)
  rw [tendsto_nhds_unique (hl.comp hNt) ht2]
  refine Summable.hasSum (Summable.of_norm_bounded hsb fun j => ?_)
  exact le_of_tendsto' (hlim j).norm fun m => hbd m j

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

/-- Points whose orbit stays inside `|x| < |p|` approach `p` from inside, at the rate `L^i`. -/
theorem exists_decay (hl : deriv f p ≠ 0) {L : ℝ} (hL : deriv f p = L) (hL0 : 0 < L)
    {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) (hstay : ∀ i, ‖f^[i] x‖ < ‖p‖)
    (hre : 0 < (koenigs f p x).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ‖f^[i] x / p‖ ≤ Real.exp (-(δ * L ^ i)) := by
  have hL1 : L < 1 := by
    have := h.norm_deriv_lt_one
    rwa [hL, Complex.norm_real, Real.norm_of_nonneg hL0.le] at this
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  obtain ⟨A, hA, hbd⟩ := h.exists_koenigsSeq_bound hl
  set ρ := (koenigs f p x).re / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have h1 : ∀ᶠ i in atTop, ρ < (koenigsSeq f p i x).re :=
    ((Complex.continuous_re.tendsto _).comp (h.tendsto_koenigs hl hx)).eventually_const_lt
      (by change (koenigs f p x).re / 2 < (koenigs f p x).re; linarith)
  have h2 : ∀ᶠ i : ℕ in atTop, L ^ i * A ^ 2 ≤ ρ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hL0.le hL1).mul_const (A ^ 2)
    rw [zero_mul] at this
    exact this.eventually_le_const hρ0
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h1.and h2)
  obtain ⟨W, hW1, hW, hWn⟩ := exists_lt_bound (Finset.range n) (fun i => ‖f^[i] x / p‖)
    (W := 1) (W' := 1 / 2) (by norm_num) fun i _ => by
      rw [norm_div, div_lt_one hp]; exact hstay i
  have hW0 : 0 < W := by linarith
  have hlW : 0 < -Real.log W := by linarith [Real.log_neg hW0 hW1]
  refine ⟨min (ρ / 2) (-Real.log W), lt_min (by positivity) hlW, fun i => ?_⟩
  have hLi : 0 < L ^ i := pow_pos hL0 i
  have hLi1 : L ^ i ≤ 1 := pow_le_one₀ hL0.le hL1.le
  by_cases hi : i < n
  · refine (hWn i (Finset.mem_range.2 hi)).trans ?_
    rw [← Real.exp_log hW0]
    refine Real.exp_le_exp.2 ?_
    rw [Real.exp_log hW0]
    have := min_le_right (ρ / 2) (-Real.log W)
    nlinarith
  · obtain ⟨h3, h4⟩ := hn i (not_lt.1 hi)
    set k := koenigsSeq f p i x with hk
    have h5 : f^[i] x / p = 1 - ((L ^ i : ℝ) : ℂ) * k := by
      rw [iter_div_eq hl, hL]; push_cast; rfl
    have h6 : ‖f^[i] x / p‖ ^ 2 = 1 - 2 * L ^ i * k.re + (L ^ i) ^ 2 * ‖k‖ ^ 2 := by
      rw [h5]
      generalize L ^ i = t
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; ring
    have h7 : ‖k‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbd x hx i) 2
    have h8 : ‖f^[i] x / p‖ ^ 2 ≤ 1 - L ^ i * ρ := by
      rw [h6]
      have e1 : (L ^ i) ^ 2 * ‖k‖ ^ 2 ≤ L ^ i * ρ := by
        calc (L ^ i) ^ 2 * ‖k‖ ^ 2 ≤ (L ^ i) ^ 2 * A ^ 2 := by gcongr
          _ = L ^ i * (L ^ i * A ^ 2) := by ring
          _ ≤ _ := by gcongr
      nlinarith
    have h9 : ‖f^[i] x / p‖ ≤ Real.exp (-(ρ / 2 * L ^ i)) := by
      refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
      rw [← Real.exp_natCast_mul]
      refine h8.trans ?_
      have := Real.add_one_le_exp (-(L ^ i * ρ))
      convert (by linarith : 1 - L ^ i * ρ ≤ Real.exp (-(L ^ i * ρ))) using 2
      push_cast; ring
    refine h9.trans (Real.exp_le_exp.2 ?_)
    have := min_le_left (ρ / 2) (-Real.log W)
    nlinarith

/-- **Oscillation.** If the solutions converge at `x` and `y`, then `κ(x)` and `κ(y)` have the same
power with the exponent `-2πi / log L`. -/
theorem cpow_koenigs_eq (hl : deriv f p ≠ 0) {L : ℝ} (hL : deriv f p = L) (hL0 : 0 < L)
    {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive f 0 N (P N)) {x y : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) r) (hy : y ∈ closedBall (0 : ℂ) r)
    (hxs : ∀ i, ‖f^[i] x‖ < ‖p‖) (hys : ∀ i, ‖f^[i] y‖ < ‖p‖)
    (hxr : 0 < (koenigs f p x).re) (hyr : 0 < (koenigs f p y).re) {l : ℂ}
    (hlim : Tendsto (fun N => (P N).eval x - (P N).eval y) atTop (𝓝 l)) :
    koenigs f p x ^ (-(2 * Real.pi * I / Real.log L)) =
      koenigs f p y ^ (-(2 * Real.pi * I / Real.log L)) := by
  have hL1 : L < 1 := by
    have := h.norm_deriv_lt_one
    rwa [hL, Complex.norm_real, Real.norm_of_nonneg hL0.le] at this
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  have hr := h.r_pos
  have hR := h.R_pos
  obtain ⟨δ₁, hδ₁, hdx⟩ := h.exists_decay hl hL hL0 hx hxs hxr
  obtain ⟨δ₂, hδ₂, hdy⟩ := h.exists_decay hl hL hL0 hy hys hyr
  obtain ⟨A, hA, hbd⟩ := h.exists_koenigsSeq_bound hl
  obtain ⟨K, N₀, hK, hsum⟩ := h.exists_sum
  have hform : ∀ (z : ℂ) i, f^[i] z / p = 1 - (L : ℂ) ^ i * koenigsSeq f p i z := by
    intro z i; rw [iter_div_eq hl, hL]
  have hle : ∀ z : ℂ, (∀ i, ‖f^[i] z‖ < ‖p‖) → ∀ i, ‖f^[i] z / p‖ ≤ 1 := by
    intro z hz i; rw [norm_div, div_le_one hp]; exact (hz i).le
  -- the sums converge to the same limit
  set S : ℕ → ℂ := fun N => ∑' i, ((f^[i] x / p) ^ N - (f^[i] y / p) ^ N) with hS
  have hS1 : ∀ᶠ N in atTop, HasSum (fun i => (f^[i] x / p) ^ N - (f^[i] y / p) ^ N) (S N) ∧
      ‖((P N).eval x - (P N).eval y) - S N‖ ≤ 2 * K * (r / R) ^ N := by
    filter_upwards [hP, eventually_ge_atTop N₀] with N hPN hN
    obtain ⟨s, hs, hsx⟩ := hsum N hN _ hPN x hx 1 (hle x hxs)
    obtain ⟨t, ht, hty⟩ := hsum N hN _ hPN y hy 1 (hle y hys)
    have h1 : HasSum (fun i => (f^[i] x / p) ^ N - (f^[i] y / p) ^ N) (s - t) :=
      (hs.sub ht).congr_fun fun i => by ring
    have h2 : S N = s - t := h1.tsum_eq
    refine ⟨h2 ▸ h1, ?_⟩
    rw [h2]
    have h3 : (P N).eval x - (P N).eval y - (s - t)
        = ((P N).eval x - (P N).eval p - s) - ((P N).eval y - (P N).eval p - t) := by ring
    rw [h3]
    rw [one_pow, mul_one] at hsx hty
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hSl : Tendsto S atTop (𝓝 l) := by
    have h4 : Tendsto (fun N => ((P N).eval x - (P N).eval y) - S N) atTop (𝓝 0) := by
      have h5 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r / R by positivity)
        ((div_lt_one hR).2 h.hrR)).const_mul (2 * K)
      rw [mul_zero] at h5
      exact squeeze_zero_norm' (hS1.mono fun N hN => hN.2) h5
    have := hlim.sub h4
    rw [sub_zero] at this
    exact this.congr fun N => by ring
  have hLi : ∀ i, 0 < L ^ i := fun i => pow_pos hL0 i
  refine cpow_eq_of_hasSum_const hxr hyr hL0 hL1 (l := l) fun c hc => ?_
  refine hasSum_expDiff_of_tendsto (A := 2 * A) hL0 hL1 (lt_min hδ₁ hδ₂)
    (h.tendsto_koenigs hl hx) (h.tendsto_koenigs hl hy) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (S := S) ?_ hSl hc
  · refine (norm_sub_le _ _).trans ?_
    linarith [hbd x hx i, hbd y hy i]
  · rw [← hform]
    refine (hdx i).trans (Real.exp_le_exp.2 ?_)
    have := min_le_left δ₁ δ₂
    nlinarith [hLi i]
  · rw [← hform]
    refine (hdy i).trans (Real.exp_le_exp.2 ?_)
    have := min_le_right δ₁ δ₂
    nlinarith [hLi i]
  · filter_upwards [hS1] with N hN
    simpa only [hform] using hN.1

/-- If no orbit from the open set `U` leaves the disc `|x| ≤ |p|`, then the solutions do not
converge pointwise on `U`. -/
theorem not_tendsto_of_stay (hl : deriv f p ≠ 0)
    (hf : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) R, f z = c)
    {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive f 0 N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hUr : U ⊆ ball 0 r) (hne : U.Nonempty) (hstay : ∀ x ∈ U, ∀ i, ‖f^[i] x‖ ≤ ‖p‖) :
    ¬ ∀ y ∈ U, ∃ l, Tendsto (fun N => (P N).eval y) atTop (𝓝 l) := by
  intro hall
  obtain ⟨x, hx⟩ := hne
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  obtain ⟨hL, hxr⟩ := h.multiplier_pos hl hU hUr hstay hx
  set L := ‖deriv f p‖ with hLdef
  have hL0 : 0 < L := norm_pos_iff.2 hl
  have hL1 : L < 1 := h.norm_deriv_lt_one
  have hUc : U ⊆ closedBall 0 r := hUr.trans ball_subset_closedBall
  -- orbits stay in the open disc
  have hstay' : ∀ x ∈ U, ∀ i, ‖f^[i] x‖ < ‖p‖ := by
    intro x hx i
    have h1 : f^[i] '' U ⊆ interior (closedBall 0 ‖p‖) :=
      interior_maximal (by rintro _ ⟨z, hz, rfl⟩; simpa using hstay z hz i)
        (h.iter_isOpen hf hU hUc i)
    rw [interior_closedBall _ hp.ne'] at h1
    simpa using h1 (mem_image_of_mem _ hx)
  have hlog : Real.log L < 0 := Real.log_neg hL0 hL1
  set v := koenigs f p x with hv
  -- a point `y` with `κ(y) = e^θ κ(x)`
  have hcont : Tendsto (fun θ : ℝ => ((Real.exp θ : ℝ) : ℂ) * v) (𝓝[>] 0) (𝓝 v) := by
    have : Continuous fun θ : ℝ => ((Real.exp θ : ℝ) : ℂ) * v := by fun_prop
    have := this.tendsto 0
    simp only [Real.exp_zero, ofReal_one, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < -Real.log L :=
    (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, ⟨⟨y, hy, hyv⟩, hθ1⟩, hθ0⟩ := (((hcont.eventually
    ((h.koenigs_isOpen hl hU hUr).mem_nhds (mem_image_of_mem _ hx))).and hsmall).and
      self_mem_nhdsWithin).exists
  have hθ0 : 0 < θ := hθ0
  obtain ⟨_, hyr⟩ := h.multiplier_pos hl hU hUr hstay hy
  obtain ⟨l₁, hl₁⟩ := hall x hx
  obtain ⟨l₂, hl₂⟩ := hall y hy
  have key := h.cpow_koenigs_eq hl hL hL0 hP (hUc hx) (hUc hy) (hstay' x hx) (hstay' y hy)
    hxr hyr (hl₁.sub hl₂)
  rw [hyv] at key
  have hv0 : v ≠ 0 := by intro h0; rw [h0] at hxr; simp at hxr
  set s : ℂ := -(2 * Real.pi * I / Real.log L) with hs
  rw [Complex.ofReal_mul_cpow (Real.exp_pos θ).le] at key
  have hvs : v ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hv0]
  have h1 : ((Real.exp θ : ℝ) : ℂ) ^ s = 1 := by
    have : (((Real.exp θ : ℝ) : ℂ) ^ s - 1) * v ^ s = 0 := by rw [sub_mul, ← key]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hvs)
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos θ).ne'),
    ← Complex.ofReal_log (Real.exp_pos θ).le, Real.log_exp, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hlc : (Real.log L : ℂ) ≠ 0 := by exact_mod_cast hlog.ne
  have h2 : (θ : ℂ) = -(n * Real.log L : ℝ) := by
    have h3 : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    rw [hs] at hn
    have h4 : (2 * Real.pi * I : ℂ) * (θ + n * Real.log L) = 0 := by
      field_simp at hn
      linear_combination (-(2 * Real.pi * I : ℂ)) * hn
    have h5 := (mul_eq_zero.1 h4).resolve_left h3
    push_cast; linear_combination h5
  have h6 : θ = -(n * Real.log L) := by exact_mod_cast h2
  have h7 : (0 : ℝ) < n := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have h8 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h7 : (0 : ℤ) < n)
  nlinarith

end DiscMap

end IntuitiveDivergence
