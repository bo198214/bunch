import InfiniteMatrices.Divergence.Solvable

/-!
# The functions `b x` and `b ^ x`

* `linear_diverges`: `f(x) = b x` for complex `b` with `0 < |b| < 1`, at every `s ≠ 0`.
* `linear_diverges_repelling`: `f(x) = b x` for complex `b` with `|b| > 1`, at every `s ≠ 0`.
* `exp_diverges`: `f(x) = b ^ x` for real `1 < b < e^(1/e)`, at every real `x₀` to the left of the
  lower fixed point; in particular at `0` (`exp_diverges_zero`).
* `exp_pointwise`: for the expansion at `0` and a real `x` with `|x| < p`, convergence at the
  single point `x` is only possible if the regular Abel function takes values at `x` and `0`
  that differ by an integer.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-! ### Linear functions -/

theorem linear_selfMap {b s : ℂ} (hb0 : b ≠ 0) (hb1 : ‖b‖ < 1) (hs : s ≠ 0) :
    ∃ R, ‖s‖ < R ∧ SelfMapOfDisc (fun x => b * x) s R 0 := by
  have hs' : 0 < ‖s‖ := norm_pos_iff.2 hs
  have h1 : 0 < 1 - ‖b‖ := by linarith
  set R := 2 * ‖s‖ / (1 - ‖b‖) + ‖s‖ with hR
  have hR0 : ‖s‖ < R := by have : 0 < 2 * ‖s‖ / (1 - ‖b‖) := by positivity
                           linarith
  refine ⟨R, hR0, ⟨fun x _ => by fun_prop, ?_, by simpa using hR0.le, by simp, hs.symm, ?_⟩⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    have e1 : b * x - s = b * (x - s) - (1 - b) * s := by ring
    have h2 : ‖1 - b‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h3 : (1 - ‖b‖) * R = 2 * ‖s‖ + (1 - ‖b‖) * ‖s‖ := by rw [hR]; field_simp
    calc ‖b * x - s‖ ≤ ‖b‖ * ‖x - s‖ + ‖1 - b‖ * ‖s‖ := by
          rw [e1, ← norm_mul, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ ‖b‖ * R + 2 * ‖s‖ := by gcongr
      _ < R := by nlinarith
  · rintro ⟨c, hc⟩
    have hsm : s ∈ ball s R := mem_ball_self (hs'.trans hR0)
    have h0m : (0 : ℂ) ∈ ball s R := by simpa using hR0
    have h2 := (hc s hsm).trans (hc 0 h0m).symm
    simp [hb0, hs] at h2

/-- The intuitive method diverges for `f(x) = b x`, `0 < |b| < 1`, near every `s ≠ 0`. -/
theorem linear_diverges {b s : ℂ} (hb0 : b ≠ 0) (hb1 : ‖b‖ < 1) (hs : s ≠ 0) {P : ℕ → ℂ[X]}
    (hP : ∀ᶠ N in atTop, IsIntuitive (fun x => b * x) s N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hsU : s ∈ U) : ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) := by
  obtain ⟨R, _, h⟩ := linear_selfMap hb0 hb1 hs
  intro hall
  exact intuitive_diverges h hP (hU.inter isOpen_ball) inter_subset_right
    ⟨s, hsU, mem_ball_self h.R_pos⟩ fun x hx => hall x hx.1

/-- The intuitive method diverges for `f(x) = b x`, `|b| > 1`, near every `s ≠ 0`. -/
theorem linear_diverges_repelling {b s : ℂ} (hb1 : 1 < ‖b‖) (hs : s ≠ 0) {P : ℕ → ℂ[X]}
    (hP : ∀ᶠ N in atTop, IsIntuitive (fun x => b * x) s N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hsU : s ∈ U) : ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1; linarith
  have hbi : ‖b⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hb1
  obtain ⟨R, hR, h⟩ := linear_selfMap (s := b * s) (inv_ne_zero hb0) hbi (mul_ne_zero hb0 hs)
  have hsR : s ∈ ball (b * s) R := by
    have := h.maps (mem_closedBall_self h.R_pos.le)
    simpa [hb0] using this
  intro hall
  exact intuitive_diverges_repelling h (by simp [hb0])
    (Eventually.of_forall fun y => by simp [hb0]) hP (hU.inter isOpen_ball) inter_subset_right
    ⟨s, hsU, hsR⟩ fun x hx => hall x hx.1

/-! ### Exponential functions -/

/-- `b ^ x` as a complex function, with `c = log b`. -/
noncomputable def expBase (b : ℝ) (x : ℂ) : ℂ := cexp (Real.log b * x)

theorem expBase_ofReal (b x : ℝ) : expBase b x = (Real.exp (Real.log b * x) : ℝ) := by
  simp [expBase]

/-- The disc for `b ^ x` and a real expansion point to the left of the lower fixed point. The
condition says `x₀ < b ^ x₀` and `x₀ < 1 / log b`. -/
theorem exp_selfMap {b : ℝ} (hb1 : 1 < b) (hb2 : b < Real.exp (Real.exp (-1))) {x₀ : ℝ}
    (hx1 : x₀ < Real.exp (Real.log b * x₀)) (hx2 : x₀ < 1 / Real.log b) :
    ∃ p : ℝ, x₀ < p ∧ p < 1 / Real.log b ∧ Real.exp (Real.log b * p) = p ∧
      SelfMapOfDisc (expBase b) x₀ (1 / Real.log b - x₀) p := by
  set c := Real.log b with hc
  have hc0 : 0 < c := Real.log_pos hb1
  have hc1 : c < Real.exp (-1) := by
    rw [hc, Real.log_lt_iff_lt_exp (by linarith)]; exact hb2
  set t := 1 / c with ht
  have hct : c * t = 1 := by rw [ht]; field_simp
  have het : Real.exp (c * t) < t := by
    rw [hct, ht, lt_div_iff₀ hc0]
    have h1 := mul_lt_mul_of_pos_left hc1 (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  -- the fixed point
  obtain ⟨p, hp, hpf⟩ : ∃ p ∈ Ioo x₀ t, Real.exp (c * p) - p = 0 := by
    have hcont : ContinuousOn (fun x : ℝ => Real.exp (c * x) - x) (Icc x₀ t) := by fun_prop
    exact intermediate_value_Ioo' hx2.le hcont ⟨by linarith, by linarith⟩
  have hpf' : Real.exp (c * p) = p := by linarith
  refine ⟨p, hp.1, hp.2, hpf', ?_⟩
  have hR : 0 < t - x₀ := by linarith
  refine ⟨fun x _ => by unfold expBase; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    set E := Real.exp (c * x₀) with hE
    have hE0 : 0 < E := Real.exp_pos _
    have e1 : expBase b x - x₀ = (E : ℂ) * (cexp (c * (x - x₀)) - 1) + ((E - x₀ : ℝ) : ℂ) := by
      have : cexp (c * x) = (E : ℂ) * cexp (c * (x - x₀)) := by
        rw [hE, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [expBase, ← hc, this]; push_cast; ring
    have h2 : ‖cexp (c * (x - x₀)) - 1‖ ≤ Real.exp (c * (t - x₀)) - 1 := by
      have h3 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (c * (x - x₀)) 1
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h3
      refine h3.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      gcongr
    have h4 : E * Real.exp (c * (t - x₀)) = Real.exp (c * t) := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    calc ‖expBase b x - x₀‖ ≤ E * ‖cexp (c * (x - x₀)) - 1‖ + (E - x₀) := by
          rw [e1]
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hE0.le,
            Real.norm_of_nonneg (by linarith)]
      _ ≤ E * (Real.exp (c * (t - x₀)) - 1) + (E - x₀) := by gcongr
      _ = Real.exp (c * t) - x₀ := by rw [← h4]; ring
      _ < t - x₀ := by linarith
  · rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hp.1])]
    linarith [hp.2]
  · rw [expBase_ofReal, ← hc, hpf']
  · exact_mod_cast hp.1.ne'
  · rintro ⟨a, ha⟩
    have h1 : (x₀ : ℂ) ∈ ball (x₀ : ℂ) (t - x₀) := mem_ball_self hR
    have h2 : (p : ℂ) ∈ ball (x₀ : ℂ) (t - x₀) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hp.1])]
      linarith [hp.2]
    have h3 := (ha _ h1).trans (ha _ h2).symm
    rw [expBase_ofReal, expBase_ofReal, Complex.ofReal_inj, Real.exp_eq_exp] at h3
    have := mul_left_cancel₀ hc0.ne' h3
    linarith [hp.1]

/-- The intuitive method diverges for `b ^ x`, `1 < b < e^(1/e)`, near every real expansion point
to the left of the lower fixed point. -/
theorem exp_diverges {b : ℝ} (hb1 : 1 < b) (hb2 : b < Real.exp (Real.exp (-1))) {x₀ : ℝ}
    (hx1 : x₀ < Real.exp (Real.log b * x₀)) (hx2 : x₀ < 1 / Real.log b) {P : ℕ → ℂ[X]}
    (hP : ∀ᶠ N in atTop, IsIntuitive (expBase b) x₀ N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hxU : (x₀ : ℂ) ∈ U) : ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) := by
  obtain ⟨p, _, _, _, h⟩ := exp_selfMap hb1 hb2 hx1 hx2
  intro hall
  exact intuitive_diverges h hP (hU.inter isOpen_ball) inter_subset_right
    ⟨x₀, hxU, mem_ball_self h.R_pos⟩ fun x hx => hall x hx.1

/-- The classical case: expansion at `0`. -/
theorem exp_diverges_zero {b : ℝ} (hb1 : 1 < b) (hb2 : b < Real.exp (Real.exp (-1)))
    {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive (expBase b) 0 N (P N)) {U : Set ℂ}
    (hU : IsOpen U) (hxU : (0 : ℂ) ∈ U) :
    ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) :=
  exp_diverges (x₀ := 0) hb1 hb2 (by simp) (by have := Real.log_pos hb1; positivity)
    (by simpa using hP) hU (by simpa using hxU)

/-- The systems for `b ^ x` at `0` are uniquely solvable for large `N`. -/
theorem exp_exists_unique {b : ℝ} (hb1 : 1 < b) (hb2 : b < Real.exp (Real.exp (-1))) :
    ∀ᶠ N in atTop, ∃! P : ℂ[X], IsIntuitive (expBase b) 0 N P := by
  obtain ⟨p, _, _, _, h⟩ := exp_selfMap (x₀ := 0) hb1 hb2 (by simp)
    (by have := Real.log_pos hb1; positivity)
  simpa using h.exists_unique

/-- **Divergence at single points.** Let `p` be the lower fixed point of `b ^ x`, let `λ = p log b`
be its multiplier and `κ(x) = lim λ^{-i} (1 - f^i x / p)`, so that `log κ(x) / log λ` is the regular
Abel function. If the solutions for the expansion at `0` converge at a real point `x`, `|x| < p`,
then the regular Abel function takes values at `x` and `0` that differ by an integer. -/
theorem exp_pointwise {b : ℝ} (hb1 : 1 < b) (hb2 : b < Real.exp (Real.exp (-1))) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1 / Real.log b) (hpf : Real.exp (Real.log b * p) = p)
    {P : ℕ → ℂ[X]} (hP : ∀ᶠ N in atTop, IsIntuitive (expBase b) 0 N (P N)) {x : ℝ} (hx : |x| < p)
    {kx k0 : ℝ}
    (hkx : Tendsto (fun i : ℕ => (1 - (fun t => Real.exp (Real.log b * t))^[i] x / p) /
      (Real.log b * p) ^ i) atTop (𝓝 kx))
    (hk0 : Tendsto (fun i : ℕ => (1 - (fun t => Real.exp (Real.log b * t))^[i] 0 / p) /
      (Real.log b * p) ^ i) atTop (𝓝 k0))
    (hconv : ∃ l, Tendsto (fun N => (P N).eval (x : ℂ)) atTop (𝓝 l)) :
    0 < kx ∧ 0 < k0 ∧ ∃ n : ℤ, Real.log kx / Real.log (Real.log b * p)
      - Real.log k0 / Real.log (Real.log b * p) = n := by
  set c := Real.log b with hc
  have hc0 : 0 < c := Real.log_pos hb1
  obtain ⟨q, hq0, hq1, hqf, h⟩ := exp_selfMap (x₀ := 0) hb1 hb2 (by simp) (by positivity)
  -- the fixed point in `exp_selfMap` is `p`
  have hqp : q = p := by
    have hmono : StrictAntiOn (fun t : ℝ => Real.exp (c * t) - t) (Icc 0 (1 / c)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht => ?_
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t) - t) (Real.exp (c * t) * c - 1) t := by
        simpa using (((hasDerivAt_id t).const_mul c).exp).fun_sub (hasDerivAt_id t)
      rw [h1.deriv]
      have hc1 : c < Real.exp (-1) := by
        rw [hc, Real.log_lt_iff_lt_exp (by linarith)]; exact hb2
      have h2 : Real.exp (c * t) < Real.exp 1 := by
        refine Real.exp_lt_exp.2 ?_
        have := mul_lt_mul_of_pos_left ht.2 hc0
        rwa [mul_one_div_cancel hc0.ne'] at this
      have h3 : Real.exp (c * t) * c < Real.exp 1 * Real.exp (-1) := by gcongr
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      linarith
    refine hmono.injOn ⟨hq0.le, hq1.le⟩ ⟨hp0.le, hp1.le⟩ ?_
    rw [hqf, hpf]; ring
  subst hqp
  obtain ⟨r, _, hD⟩ := h.discMap (r₀ := 0) h.R_pos
  have hsh : shift (expBase b) ((0 : ℝ) : ℂ) = expBase b := by funext z; simp [shift]
  rw [hsh, Complex.ofReal_zero, sub_zero, sub_zero] at hD
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]
  -- orbits stay in the disc
  have hstep : ∀ z : ℂ, ‖z‖ < q → ‖expBase b z‖ < q := by
    intro z hz
    rw [expBase, Complex.norm_exp, ← hc]
    refine lt_of_lt_of_eq (Real.exp_lt_exp.2 ?_) hqf
    rw [Complex.re_ofReal_mul]
    exact mul_lt_mul_of_pos_left ((Complex.re_le_norm z).trans_lt hz) hc0
  have hstay : ∀ z ∈ ball (0 : ℂ) q, ∀ i, ‖(expBase b)^[i] z‖ < ‖(q : ℂ)‖ := by
    intro z hz i
    rw [hqn]
    induction i with
    | zero => simpa using hz
    | succ i ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  have hUr : ball (0 : ℂ) q ⊆ ball 0 r := ball_subset_ball (hqn ▸ hD.hp).le
  have hder : deriv (expBase b) q = ((c * q : ℝ) : ℂ) := by
    have h1 : HasDerivAt (expBase b) (cexp (c * q) * (c * 1)) (q : ℂ) :=
      ((hasDerivAt_id (q : ℂ)).const_mul (c : ℂ)).cexp
    rw [h1.deriv]
    have h2 : cexp (c * q) = q := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hqf
    rw [h2]; push_cast; ring
  have hL0 : 0 < c * q := by positivity
  have hl : deriv (expBase b) q ≠ 0 := by rw [hder]; exact_mod_cast hL0.ne'
  have hL1 : c * q < 1 := by
    have := mul_lt_mul_of_pos_left hq1 hc0
    rwa [mul_one_div_cancel hc0.ne'] at this
  -- the real limits are the values of the Koenigs function
  have hiter : ∀ (y : ℝ) (i : ℕ),
      (expBase b)^[i] y = (((fun t => Real.exp (c * t))^[i] y : ℝ) : ℂ) := by
    intro y i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        expBase_ofReal]
  have hkoe : ∀ {y k : ℝ}, (y : ℂ) ∈ ball (0 : ℂ) q →
      Tendsto (fun i : ℕ => (1 - (fun t => Real.exp (c * t))^[i] y / q) / (c * q) ^ i) atTop
        (𝓝 k) → koenigs (expBase b) q y = k := by
    intro y k hy hk
    have h1 := hD.tendsto_koenigs hl (ball_subset_closedBall (hUr hy))
    have h2 := (Complex.continuous_ofReal.tendsto k).comp hk
    refine tendsto_nhds_unique h1 (h2.congr fun i => ?_)
    simp only [Function.comp, koenigsSeq, hiter, hder]
    push_cast; ring
  have hxU : (x : ℂ) ∈ ball (0 : ℂ) q := by simpa using hx
  have h0U : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) q := by simpa using hq0
  have hκx := hkoe hxU hkx
  have hκ0 := hkoe h0U hk0
  have hpos : ∀ z ∈ ball (0 : ℂ) q, 0 < (koenigs (expBase b) q z).re := fun z hz =>
    (hD.multiplier_pos hl isOpen_ball hUr (fun z hz i => (hstay z hz i).le) hz).2
  have hkxp : 0 < kx := by have := hpos _ hxU; rwa [hκx, Complex.ofReal_re] at this
  have hk0p : 0 < k0 := by have := hpos _ h0U; rwa [hκ0, Complex.ofReal_re] at this
  refine ⟨hkxp, hk0p, ?_⟩
  obtain ⟨l, hlim⟩ := hconv
  have hlim' : Tendsto (fun N => (P N).eval (x : ℂ) - (P N).eval ((0 : ℝ) : ℂ)) atTop (𝓝 l) := by
    refine hlim.congr' (hP.mono fun N hN => ?_)
    have := hN.zero
    simp [this]
  have key := hD.cpow_koenigs_eq hl hder hL0 hP (ball_subset_closedBall (hUr hxU))
    (ball_subset_closedBall (hUr h0U)) (hstay _ hxU) (hstay _ h0U) (hpos _ hxU) (hpos _ h0U) hlim'
  have hlog : Real.log (c * q) < 0 := Real.log_neg hL0 hL1
  have hlc : (Real.log (c * q) : ℂ) ≠ 0 := by exact_mod_cast hlog.ne
  rw [hκx, hκ0, Complex.cpow_def_of_ne_zero (by exact_mod_cast hkxp.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hk0p.ne'), ← Complex.ofReal_log hkxp.le,
    ← Complex.ofReal_log hk0p.le, Complex.exp_eq_exp_iff_exists_int] at key
  obtain ⟨n, hn⟩ := key
  refine ⟨-n, ?_⟩
  have h5 : (2 * Real.pi * I : ℂ) * ((Real.log kx - Real.log k0) + n * Real.log (c * q)) = 0 := by
    field_simp at hn
    linear_combination (-(2 * Real.pi * I : ℂ)) * hn
  have h6 := (mul_eq_zero.1 h5).resolve_left Complex.two_pi_I_ne_zero
  have h7 : Real.log kx - Real.log k0 + n * Real.log (c * q) = 0 := by exact_mod_cast h6
  rw [← sub_div, div_eq_iff hlog.ne]
  push_cast; linarith

end IntuitiveDivergence
