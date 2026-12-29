import InfiniteMatrices.Divergence.Contraction

/-!
# The error of the truncated Abel equation

If `P` is a polynomial of degree at most `N` with `P(f(x)) - P(x) = e + O(x^N)`, then the error
`E = e + P - P ∘ f` equals `e (x/p)^N`, up to a relative error that is exponentially small in `N`.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-- A zero of order `N` at `0` can be divided out. -/
theorem exists_factor {R : ℝ} (hR : 0 < R) (N : ℕ) : ∀ {E : ℂ → ℂ},
    DifferentiableOn ℂ E (closedBall 0 R) → (E =O[𝓝[≠] 0] fun x => x ^ N) →
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (closedBall 0 R) ∧ ∀ x, E x = x ^ N * H x := by
  have hn : closedBall (0 : ℂ) R ∈ 𝓝 0 := closedBall_mem_nhds _ hR
  induction N with
  | zero => intro E hE _; exact ⟨E, hE, by simp⟩
  | succ N ih =>
    intro E hE hO
    have hc : ContinuousAt E 0 := (hE.differentiableAt hn).continuousAt
    have h0 : E 0 = 0 := by
      have h1 : Tendsto (fun x : ℂ => x ^ (N + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℂ => x ^ (N + 1)) (𝓝 0) (𝓝 (0 ^ (N + 1))) :=
          (continuous_pow (N + 1)).tendsto 0
        rw [zero_pow (Nat.succ_ne_zero N)] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (hO.trans_tendsto h1)
    have hO' : dslope E 0 =O[𝓝[≠] 0] fun x => x ^ N := by
      obtain ⟨c, hc⟩ := hO.bound
      refine IsBigO.of_bound c ?_
      filter_upwards [hc, self_mem_nhdsWithin] with x hx hne
      have hne : x ≠ 0 := hne
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hne
      rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero, sub_zero, norm_div,
        div_le_iff₀ hx0]
      refine hx.trans (le_of_eq ?_)
      rw [norm_pow, norm_pow, pow_succ, mul_assoc]
    obtain ⟨H, hH, hEH⟩ := ih ((differentiableOn_dslope hn).2 hE) hO'
    refine ⟨H, hH, fun x => ?_⟩
    have := sub_smul_dslope E 0 x
    rw [h0, sub_zero, sub_zero, hEH x, smul_eq_mul] at this
    rw [← this, pow_succ]; ring

/-- `∮ z^{-(N+n+2)} T(z) dz = 0` for a polynomial `T` of degree at most `N`. -/
theorem integral_poly_eq_zero {R : ℝ} (hR : 0 < R) {N : ℕ} {T : ℂ[X]} (hT : T.natDegree ≤ N)
    (c : ℂ) (n : ℕ) : (∮ z in C(0, R), c * (z ^ (N + n + 2))⁻¹ * T.eval z) = 0 := by
  have hzne : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := by
    rintro z hz rfl; simp at hz; exact hR.ne hz
  have e1 : ∀ z ∈ sphere (0 : ℂ) R, c * (z ^ (N + n + 2))⁻¹ * T.eval z
      = ∑ i ∈ Finset.range (N + 1), (c * T.coeff i) *
          (z - 0) ^ ((i : ℤ) - (N + n + 2 : ℕ)) := by
    intro z hz
    have hz0 := hzne z hz
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hT), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_zero, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, div_eq_mul_inv]; ring
  rw [circleIntegral.integral_congr hR.le e1, circleIntegral.integral_fun_sum]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne, mul_zero]
    have := Finset.mem_range.1 hi
    push_cast; omega
  · intro i _
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul (ContinuousOn.zpow₀ (by fun_prop) _ ?_)
    intro z hz; left; rw [sub_zero]; exact hzne z hz

theorem norm_term_le {r R B : ℝ} (hr : 0 < r) (hrR : r < R) {N : ℕ} {T : ℂ[X]}
    (hT : T.natDegree ≤ N) {Q H : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (closedBall 0 R))
    (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖Q z‖ ≤ B)
    (hTQ : ∀ z, T.eval z - Q z = z ^ N * H z) {x : ℂ} (hx' : ‖x‖ ≤ r) (n : ℕ) :
    ‖cauchyPowerSeries H 0 R (n + 1) fun _ => x‖ ≤ B / R ^ N * (r / R) ^ (n + 1) := by
  have hR : 0 < R := hr.trans hrR
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [hR.le]))
  have hsplit : (cauchyPowerSeries H 0 R (n + 1) fun _ => x)
      = (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, R),
          -(x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * Q z) := by
    rw [cauchyPowerSeries_apply]
    refine congrArg (fun w : ℂ => (2 * Real.pi * I : ℂ)⁻¹ • w) ?_
    have hT0 := integral_poly_eq_zero hR hT (x ^ (n + 1)) n
    have hzne : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := by
      rintro z hz rfl; simp at hz; exact hR.ne hz
    have hinv : ContinuousOn (fun z : ℂ => x ^ (n + 1) * (z ^ (N + n + 2))⁻¹) (sphere 0 R) :=
      continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
        fun z hz => pow_ne_zero _ (hzne z hz))
    have i1 : CircleIntegrable (fun z => x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * T.eval z) 0 R :=
      (hinv.mul T.continuous.continuousOn).circleIntegrable hR.le
    have i2 : CircleIntegrable (fun z => x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * Q z) 0 R :=
      (hinv.mul (hQ.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hR.le
    have e2 : (∮ z in C(0, R), -(x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * Q z))
        = ∮ z in C(0, R), (x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * T.eval z
            - x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * Q z) := by
      rw [circleIntegral.integral_sub i1 i2, hT0, zero_sub]
      simp only [circleIntegral, smul_neg, intervalIntegral.integral_neg]
    rw [e2]
    refine circleIntegral.integral_congr hR.le fun z hz => ?_
    have hz0 := hzne z hz
    have h3 : (z ^ (N + n + 2))⁻¹ * z ^ N = (z ^ (n + 1))⁻¹ * z⁻¹ := by
      have e3 : z ^ (N + n + 2) = z ^ N * (z ^ (n + 1) * z) := by ring
      rw [e3, mul_inv, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0),
        one_mul]
    simp only [smul_eq_mul, sub_zero]
    rw [← mul_sub, hTQ z, div_pow, div_eq_mul_inv]
    linear_combination (-(x ^ (n + 1) * H z)) * h3
  rw [hsplit]
  have hbd : ∀ z ∈ sphere (0 : ℂ) R, ‖-(x ^ (n + 1) * (z ^ (N + n + 2))⁻¹ * Q z)‖
      ≤ r ^ (n + 1) * (R ^ (N + n + 2))⁻¹ * B := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_inv, norm_pow, hz']
    gcongr
    exact hB z (sphere_subset_closedBall hz)
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbd).trans
    (le_of_eq ?_)
  rw [div_pow]; field_simp; ring

/-- Subtracting a polynomial of degree at most `N` does not change the Taylor coefficients of order
greater than `N`; so `H` is almost constant if `T - Q = x^N H` with a bounded function `Q`. -/
theorem norm_sub_zero_le {r R B : ℝ} (hr : 0 < r) (hrR : r < R) {N : ℕ} {T : ℂ[X]}
    (hT : T.natDegree ≤ N) {Q H : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q (closedBall 0 R))
    (hH : DifferentiableOn ℂ H (closedBall 0 R)) (hB : ∀ z ∈ closedBall (0 : ℂ) R, ‖Q z‖ ≤ B)
    (hTQ : ∀ z, T.eval z - Q z = z ^ N * H z) :
    ∀ x ∈ closedBall (0 : ℂ) r, ‖H x - H 0‖ ≤ B / R ^ N * (r / (R - r)) := by
  have hR : 0 < R := hr.trans hrR
  intro x hx
  have hx' : ‖x‖ ≤ r := by simpa using hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [hR.le]))
  have hHd : DiffContOnCl ℂ H (ball 0 R) := by
    refine ⟨hH.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball _ hR.ne']; exact hH.continuousOn
  have hxR : ‖x‖ < R := hx'.trans_lt hrR
  have hci : CircleIntegrable H 0 R :=
    (hH.continuousOn.mono sphere_subset_closedBall).circleIntegrable hR.le
  have hsum : HasSum (fun n => cauchyPowerSeries H 0 R n fun _ => x) (H x) := by
    have := hasSum_cauchyPowerSeries_integral hci hxR
    rwa [zero_add, hHd.circleIntegral_sub_inv_smul (by simpa using hxR), smul_smul,
      inv_mul_cancel₀ two_pi_I_ne_zero, one_smul] at this
  have h0 : (cauchyPowerSeries H 0 R 0 fun _ => x) = H 0 := by
    rw [cauchyPowerSeries_apply]
    simp only [pow_zero, one_smul]
    rw [hHd.circleIntegral_sub_inv_smul (by simpa using hR), smul_smul,
      inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hterm := norm_term_le hr hrR hT hQ hB hTQ hx'
  have hq0 : 0 ≤ r / R := by positivity
  have hq1 : r / R < 1 := (div_lt_one hR).2 hrR
  have hs1 : HasSum (fun n => cauchyPowerSeries H 0 R (n + 1) fun _ => x) (H x - H 0) := by
    have := (hasSum_nat_add_iff' (f := fun n => cauchyPowerSeries H 0 R n fun _ => x) 1).2 hsum
    rwa [Finset.sum_range_one, h0] at this
  have hs2 : HasSum (fun n : ℕ => B / R ^ N * (r / R) ^ (n + 1)) (B / R ^ N * (r / (R - r))) := by
    have h5 := ((hasSum_geometric_of_lt_one hq0 hq1).mul_right (r / R)).mul_left (B / R ^ N)
    have h6 : (1 - r / R)⁻¹ * (r / R) = r / (R - r) := by
      have : R - r ≠ 0 := by linarith
      field_simp
    rw [h6] at h5
    simpa only [pow_succ] using h5
  exact hs1.norm_le_of_bounded hs2 hterm

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

/-- The oscillation of `P` is controlled by the error, because iterates converge to `p`. -/
theorem exists_osc_bound : ∃ K : ℝ, 0 < K ∧ ∀ (P : ℂ[X]) (e : ℂ) (A : ℝ),
    (∀ x ∈ closedBall (0 : ℂ) r, ‖e + P.eval x - P.eval (f x)‖ ≤ A) →
    ∀ x ∈ closedBall (0 : ℂ) r, ‖P.eval x - P.eval p‖ ≤ K * A := by
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  have hrp : 0 < r - ‖p‖ := sub_pos.2 h.hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C * q ^ k ≤ (r - ‖p‖) / 2 := by
    have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
    rw [mul_zero] at this
    exact (this.eventually_le_const (half_pos hrp)).exists
  refine ⟨4 * k + 1, by positivity, fun P e A hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA p h.p_mem)
  have hdP : DifferentiableOn ℂ (fun x => P.eval x) (closedBall 0 r) :=
    P.differentiable.differentiableOn
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨p, h.p_mem⟩
    (hdP.continuousOn.sub continuousOn_const).norm (f := fun x => ‖P.eval x - P.eval p‖)
  set B := ‖P.eval x₀ - P.eval p‖ with hBdef
  have hB : ∀ x ∈ closedBall (0 : ℂ) r, ‖P.eval x - P.eval p‖ ≤ B := fun x hx => hmax hx
  have he : ‖e‖ ≤ A := by simpa [h.fix] using hA p h.p_mem
  -- telescoping sum
  have htel : ∀ j : ℕ, ‖P.eval (f^[j] x₀) - P.eval x₀‖ ≤ j * (2 * A) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hA _ (h.iter_mem hx₀ j)
      rw [Function.iterate_succ_apply']
      have h2 : P.eval (f (f^[j] x₀)) - P.eval x₀ = (P.eval (f^[j] x₀) - P.eval x₀)
          + (e - (e + P.eval (f^[j] x₀) - P.eval (f (f^[j] x₀)))) := by ring
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_sub_le e (e + P.eval (f^[j] x₀) - P.eval (f (f^[j] x₀)))
      push_cast; linarith
  have h4 : ‖P.eval (f^[k] x₀) - P.eval p‖ ≤ B / 2 := by
    refine (norm_sub_le_of_bound h.hp hdP hB _ (h.iter_mem hx₀ k)).trans ?_
    have hB0 : 0 ≤ B := norm_nonneg _
    calc B / (r - ‖p‖) * ‖f^[k] x₀ - p‖ ≤ B / (r - ‖p‖) * ((r - ‖p‖) / 2) := by
          gcongr; exact (hgeo x₀ hx₀ k).trans hk
      _ = B / 2 := by field_simp
  have h5 : B ≤ B / 2 + k * (2 * A) := by
    have : P.eval x₀ - P.eval p = (P.eval (f^[k] x₀) - P.eval p)
        - (P.eval (f^[k] x₀) - P.eval x₀) := by ring
    calc B = _ := by rw [hBdef, this]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h4 (htel k))
  intro x hx
  refine (hB x hx).trans ?_
  linarith

/-- **Error formula.** The error of the truncated equation is `e (x/p)^N`, up to a relative error
that is exponentially small in `N`. -/
theorem exists_error : ∃ (K : ℝ) (N₀ : ℕ), 0 < K ∧ ∀ N ≥ N₀, ∀ (P : ℂ[X]) (e : ℂ),
    P.natDegree ≤ N →
    ((fun x => P.eval (f x) - P.eval x - e) =O[𝓝 0] fun x => x ^ N) →
    ∀ x ∈ closedBall (0 : ℂ) r, ‖(e + P.eval x - P.eval (f x)) - e * (x / p) ^ N‖
      ≤ K * (r / R) ^ N * ‖e‖ * ‖x - p‖ * ‖x / p‖ ^ N := by
  obtain ⟨K₁, hK₁, hosc⟩ := h.exists_osc_bound
  have hr := h.r_pos
  have hR := h.R_pos
  have hrp : 0 < r - ‖p‖ := sub_pos.2 h.hp
  have hrR : 0 < R - r := sub_pos.2 h.hrR
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  set K₂ : ℝ := K₁ * (r / (R - r)) with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  have hq0 : 0 ≤ r / R := by positivity
  have hq1 : r / R < 1 := (div_lt_one hR).2 h.hrR
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 * K₂ * (r / R) ^ N ≤ 1 / 2 := by
    have : Tendsto (fun N : ℕ => 2 * K₂ * (r / R) ^ N) atTop (𝓝 (2 * K₂ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
    rw [mul_zero] at this
    exact eventually_atTop.1 (this.eventually_le_const (by norm_num))
  refine ⟨4 * K₂ / (r - ‖p‖), N₀, by positivity, fun N hN P e hdeg hO => ?_⟩
  set E : ℂ → ℂ := fun x => e + P.eval x - P.eval (f x) with hE
  have hPf : DifferentiableOn ℂ (fun x => P.eval (f x)) (closedBall 0 R) :=
    P.differentiable.comp_differentiableOn h.ana.differentiableOn
  have hEd : DifferentiableOn ℂ E (closedBall 0 R) :=
    ((differentiable_const e).add P.differentiable).differentiableOn.sub hPf
  have hEO : E =O[𝓝[≠] 0] fun x => x ^ N := by
    refine (IsBigO.neg_left hO).mono nhdsWithin_le_nhds |>.congr_left fun x => ?_
    simp only [hE]; ring
  obtain ⟨H, hHd, hEH⟩ := exists_factor hR N hEd hEO
  have hHr : DifferentiableOn ℂ H (closedBall 0 r) := hHd.mono h.sub
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨p, h.p_mem⟩
    hHr.continuousOn.norm
  set M := ‖H x₀‖ with hM
  have hMb : ∀ x ∈ closedBall (0 : ℂ) r, ‖H x‖ ≤ M := fun x hx => hmax hx
  have hM0 : 0 ≤ M := norm_nonneg _
  have hEb : ∀ x ∈ closedBall (0 : ℂ) r, ‖E x‖ ≤ r ^ N * M := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa using hx
    rw [hEH, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx' N) (hMb x hx) (norm_nonneg _)
      (by positivity)
  have hPb := hosc P e _ hEb
  -- `H` is almost constant
  have hH0 : ∀ x ∈ closedBall (0 : ℂ) r, ‖H x - H 0‖ ≤ K₂ * (r / R) ^ N * M := by
    intro x hx
    have := norm_sub_zero_le hr h.hrR (N := N) (T := C (e - P.eval p) + P)
      (Q := fun x => P.eval (f x) - P.eval p) (H := H) (B := K₁ * (r ^ N * M))
      ((natDegree_C_add).le.trans hdeg) (hPf.sub_const _) hHd
      (fun z hz => hPb _ (h.maps hz))
      (fun z => by rw [← hEH z]; simp only [hE, eval_add, eval_C]; ring) x hx
    refine this.trans (le_of_eq ?_)
    rw [hK₂, div_pow]; ring
  have hHp : H p * p ^ N = e := by
    have := hEH p
    simp only [hE, h.fix] at this
    rw [mul_comm, ← this]; ring
  have hpN : p ^ N ≠ 0 := pow_ne_zero _ h.hp0
  have hHp' : H p = e / p ^ N := by rw [← hHp]; field_simp
  have hHpx : ∀ x ∈ closedBall (0 : ℂ) r, ‖H x - H p‖ ≤ 2 * K₂ * (r / R) ^ N * M := by
    intro x hx
    have : H x - H p = (H x - H 0) - (H p - H 0) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith [hH0 x hx, hH0 p h.p_mem]
  have hM2 : M ≤ 2 * ‖H p‖ := by
    have h1 := hHpx x₀ hx₀
    have h2 := norm_sub_norm_le (H x₀) (H p)
    have h3 := mul_le_mul_of_nonneg_right (hN₀ N hN) hM0
    linarith
  have hfin : ∀ x ∈ closedBall (0 : ℂ) r,
      ‖H x - H p‖ ≤ 4 * K₂ / (r - ‖p‖) * (r / R) ^ N * ‖H p‖ * ‖x - p‖ := by
    intro x hx
    refine (norm_sub_le_of_bound h.hp hHr (B := 4 * K₂ * (r / R) ^ N * ‖H p‖)
      (fun y hy => (hHpx y hy).trans ?_) x hx).trans (le_of_eq (by ring))
    calc 2 * K₂ * (r / R) ^ N * M ≤ 2 * K₂ * (r / R) ^ N * (2 * ‖H p‖) := by gcongr
      _ = _ := by ring
  intro x hx
  have h1 : e + P.eval x - P.eval (f x) - e * (x / p) ^ N = x ^ N * (H x - H p) := by
    have := hEH x
    simp only [hE] at this
    rw [this, hHp', div_pow]; ring
  rw [h1, norm_mul, norm_pow, norm_div, div_pow]
  refine (mul_le_mul_of_nonneg_left (hfin x hx) (by positivity)).trans (le_of_eq ?_)
  rw [hHp', norm_div, norm_pow]; ring

end DiscMap

end IntuitiveDivergence
