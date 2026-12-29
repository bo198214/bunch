import InfiniteMatrices.MinimalNorm.Conv

/-!
# The linear system of Julia's equation

Julia's equation is `j(f(z)) = f'(z) j(z)`. `LamJ f w₀ c n` is the coefficient of `(z - w₀)^n` in `q(f(z)) - f'(z) q(z)`,
`q = ev c` (`Λ_n(q)` in the article). The results of this file hold for every `f` that is holomorphic at `w₀`.

* `Pt.sysJ`: the functionals `LamJ` satisfy the assumptions of the method with minimal norm.
* `right_inverseJ` (Lemma 4 of the article): small polynomial solutions of the first `K` equations.
-/

open Complex Set Metric Filter Topology Polynomial
open scoped Real

namespace InfMat

/-- `Λ_n(q)`: the coefficient of `(z - w₀)^n` in `q(f(z)) - f'(z) q(z)` -/
noncomputable def LamJ (f : ℂ → ℂ) (w₀ : ℂ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  tc (fun z => ev c (f z) - deriv f z * ev c z) w₀ n

variable {f : ℂ → ℂ} {ρ : ℝ} {w₀ : ℂ} (P : Pt f ρ w₀)
include P

lemma Pt.anJ {β : ℝ} {c : ℕ → ℂ} (hc : MemH ρ β c) :
    AnalyticAt ℂ (fun z => ev c (f z) - deriv f z * ev c z) w₀ :=
  (P.an_comp hc).sub (P.an.deriv.mul (ev_an P.pos hc P.mem))

/-- The functionals `Λ_n` of Julia's equation -/
lemma Pt.sysJ : Sys ρ (LamJ f w₀) where
  pos := P.pos
  add := by
    intro β c d hc hd n
    rw [LamJ, LamJ, LamJ, ← tc_add (P.anJ hc) (P.anJ hd)]
    refine tc_congr ?_ n
    obtain ⟨r', hr', r, -, hr, h⟩ := P.radii
    filter_upwards [closedBall_mem_nhds w₀ hr'] with z hz
    obtain ⟨h1, h2, -⟩ := h z hz
    rw [ev_add P.pos hc hd (h1.trans_lt hr), ev_add P.pos hc hd (h2.trans_lt hr)]; ring
  smul := by
    intro a c n
    rw [LamJ, LamJ, ← tc_const_mul]
    congr 1; ext z; rw [ev_smul, ev_smul]; ring
  le := by
    obtain ⟨r', hr', r, hr0, hr, h⟩ := P.radii
    have hcont : ContinuousOn (deriv f) (closedBall w₀ r') := fun z hz =>
      (h z hz).2.2.deriv.continuousAt.continuousWithinAt
    obtain ⟨D, hD⟩ := (isCompact_closedBall w₀ r').exists_bound_of_continuousOn hcont
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD w₀ (mem_closedBall_self hr'.le))
    refine ⟨1 + D, by positivity, r', hr', r, hr0, hr, fun β c hc G hG n => ?_⟩
    refine norm_tc_le hr' (fun z hz => ?_) (fun z hz => ?_) n
    · obtain ⟨h1, h2, h3⟩ := h z hz
      exact (((ev_an P.pos hc (h2.trans_lt hr)).comp h3).sub
        (h3.deriv.mul (ev_an P.pos hc (h1.trans_lt hr)))).differentiableAt.differentiableWithinAt
    · obtain ⟨h1, h2, -⟩ := h z hz
      have h3 : ‖deriv f z * ev c z‖ ≤ D * G := by
        rw [norm_mul]; exact mul_le_mul (hD z hz) (hG _ h1) (norm_nonneg _) hD0
      linarith [norm_sub_le (ev c (f z)) (deriv f z * ev c z), hG _ h2]

/-- **Lemma 4 of the article.** We need a polynomial that vanishes at `0`, so we look for it in the form `z Q(z)`. -/
theorem right_inverseJ (hne : f w₀ ≠ w₀) (hd : deriv f w₀ ≠ 0) (h0 : f w₀ ≠ 0) (β : ℝ) :
    RInv (LamJ f w₀) ρ β := by
  obtain ⟨R, hR, C₁, hC₁, h⟩ := inverse_poly P hne hd
  obtain ⟨C, hC0, hC⟩ := nrm_le_of_geom β P.pos hR
  have hR0 : 0 < R := P.pos.trans hR
  -- a disc in which `1 / f` is bounded
  have hev : ∀ᶠ z in 𝓝 w₀, AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    P.an.eventually_analyticAt.and (P.an.continuousAt.eventually_ne h0)
  obtain ⟨s', hs', hsb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s, hs0, hs⟩ : ∃ s > 0, s < min s' 1 := exists_between (lt_min hs' one_pos)
  have hs1 : s ≤ 1 := (hs.trans_le (min_le_right _ _)).le
  have hsc : ∀ z ∈ closedBall w₀ s, AnalyticAt ℂ f z ∧ f z ≠ 0 := fun z hz =>
    hsb ((mem_closedBall.1 hz).trans_lt (hs.trans_le (min_le_left _ _)))
  obtain ⟨D, hD⟩ := (isCompact_closedBall w₀ s).exists_bound_of_continuousOn
    (f := fun z => (f z)⁻¹) fun z hz =>
      ((hsc z hz).1.inv (hsc z hz).2).continuousAt.continuousWithinAt
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD w₀ (mem_closedBall_self hs0.le))
  set E := 2 * max 1 D / s with hE
  have hE1 : 1 ≤ E := by
    rw [hE, one_le_div hs0]; linarith [le_max_left 1 D]
  refine ⟨max 1 (C * R) * (C₁ * E), one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    (one_le_mul_of_one_le_of_one_le hC₁ hE1), fun K g G hG hg => ?_⟩
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, ⟨rfl, by simpa using summable_zero⟩, fun _ _ => rfl, fun n hn => absurd hn (by omega), ?_⟩
    have : nrm ρ β 0 = 0 := by simp [nrm]
    rw [this]; positivity
  -- the right-hand side divided by `f`
  set Gp : ℂ → ℂ := fun z => ∑ n ∈ Finset.range K, g n * (z - w₀) ^ n with hGp
  obtain ⟨hGan, hGtc⟩ := tc_finsum g w₀ K
  have hGpd : Differentiable ℂ Gp := by rw [hGp]; fun_prop
  set F : ℂ → ℂ := fun z => Gp z * (f z)⁻¹ with hF
  have hFan : ∀ z ∈ closedBall w₀ s, AnalyticAt ℂ F z := fun z hz =>
    (hGpd.analyticAt z).mul ((hsc z hz).1.inv (hsc z hz).2)
  have hFb : ∀ z ∈ closedBall w₀ s, ‖F z‖ ≤ K * G * D := by
    intro z hz
    have h1 : ‖Gp z‖ ≤ K * G := by
      rw [hGp]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range K, G := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h2 : ‖z - w₀‖ ≤ 1 := by
              rw [← dist_eq_norm]; exact (mem_closedBall.1 hz).trans hs1
            rw [norm_mul, norm_pow]
            exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h2)).trans
              (hg n (Finset.mem_range.1 hn))
        _ = _ := by simp
    rw [hF, norm_mul]
    exact mul_le_mul h1 (hD z hz) (norm_nonneg _) (by positivity)
  have hg' : ∀ n < K, ‖tc F w₀ n‖ ≤ E ^ K * G := by
    intro n hn
    refine (norm_tc_le hs0 (fun z hz => (hFan z hz).differentiableAt.differentiableWithinAt) hFb n).trans ?_
    have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
    have h2 : D ≤ (max 1 D) ^ K := (le_max_right 1 D).trans (le_self_pow₀ (le_max_left _ _) (by omega))
    have h3 : s ^ K ≤ s ^ n := pow_le_pow_of_le_one hs0.le hs1 hn.le
    calc K * G * D / s ^ n ≤ 2 ^ K * G * (max 1 D) ^ K / s ^ K := by gcongr
      _ = _ := by rw [hE, div_pow, mul_pow]; ring
  obtain ⟨Q, hQd, ⟨k, hk, hk'⟩, ⟨T, hT, hT'⟩, hQb⟩ := h K (fun n => tc F w₀ n) _ (by positivity) hg'
  obtain ⟨hF1, hF2⟩ := tc_finsum (fun n => tc F w₀ n) w₀ K
  obtain ⟨k', hk1, hk2⟩ := exists_factor (hFan w₀ (mem_closedBall_self hs0.le)) hF1
    fun n hn => (hF2 n hn).symm
  have hc0 : (X * Q).coeff 0 = 0 := by simp
  have hpc : polyC (X * Q) = fun m => (X * Q).coeff m := by
    ext m; by_cases h : m = 0
    · subst h; simp [polyC]
    · simp [polyC, h]
  obtain ⟨hmem, hnrm⟩ := hC (polyC (X * Q)) (R * (C₁ ^ K * (E ^ K * G))) (by simp [polyC])
    (by positivity) fun m => by
      rw [hpc]
      cases m with
      | zero => simp only [hc0, norm_zero]; positivity
      | succ m =>
        simp only [Polynomial.coeff_X_mul]
        refine (hQb m).trans (le_of_eq ?_)
        rw [pow_succ]; field_simp
  refine ⟨polyC (X * Q), hmem, fun m hm => ?_, fun n hn => ?_, hnrm.trans ?_⟩
  · rw [hpc]
    cases m with
    | zero => omega
    | succ m => simp only [Polynomial.coeff_X_mul]; exact hQd m (by omega)
  · have hev : ∀ z, ev (polyC (X * Q)) z = z * Q.eval z := fun z => by
      rw [ev_polyC, hc0]; simp
    have e1 : LamJ f w₀ (polyC (X * Q)) n =
        tc (fun z => f z * Q.eval (f z) - deriv f z * (z * Q.eval z)) w₀ n := by
      rw [LamJ]; congr 1; ext z; rw [hev, hev]
    have hQan : AnalyticAt ℂ (fun z => f z * Q.eval (f z) - deriv f z * (z * Q.eval z)) w₀ :=
      (P.an.mul ((Q.differentiable.analyticAt (f w₀)).comp P.an)).sub
        (P.an.deriv.mul (analyticAt_id.mul (Q.differentiable.analyticAt w₀)))
    have hkk : AnalyticAt ℂ (fun z => f z * (k z - k' z) - deriv f z * (z * T z)) w₀ :=
      (P.an.mul (hk.sub hk1)).sub (P.an.deriv.mul (analyticAt_id.mul hT))
    rw [e1, tc_eq_of_factor hQan hGan hkk ?_ hn, hGtc n hn]
    filter_upwards [hk', hk2, P.an.continuousAt.eventually_ne h0] with z h1 h2 h3
    have h4 : f z * F z = Gp z := by rw [hF]; field_simp
    rw [hT' z]
    change _ - Gp z = _
    rw [← h4]
    linear_combination f z * h1 - f z * h2
  · have h3 : C * R ≤ (max 1 (C * R)) ^ K :=
      (le_max_right 1 (C * R)).trans (le_self_pow₀ (le_max_left _ _) (by omega))
    calc C * (R * (C₁ ^ K * (E ^ K * G))) = (C * R) * (C₁ ^ K * E ^ K) * G := by ring
      _ ≤ (max 1 (C * R)) ^ K * (C₁ ^ K * E ^ K) * G := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]

end InfMat
