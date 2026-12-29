import InfiniteMatrices.MinimalNorm.Space

/-!
# Solutions of the first `K` equations by polynomials

Lemma 5 of the article: the first `K` equations `Λ_n(P) = g_n` have a solution `P` of degree at most `2K - 1`
whose norm is at most `C^K max |g_n|`.
-/

open Complex Set Metric Filter Topology Polynomial
open scoped Real

namespace InfMat

/-- Coefficients `O(R^{-m})`, `R > ρ`, give a finite norm. -/
lemma nrm_le_of_geom {ρ R : ℝ} (β : ℝ) (hρ : 0 < ρ) (hR : ρ < R) : ∃ C, 0 < C ∧ ∀ (c : ℕ → ℂ) (S : ℝ),
    c 0 = 0 → 0 ≤ S → (∀ m, ‖c m‖ ≤ S / R ^ m) → MemH ρ β c ∧ nrm ρ β c ≤ C * S := by
  have hR0 : 0 < R := hρ.trans hR
  set t := (ρ / R) ^ 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hR0).2 hR) two_ne_zero
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * β)
  have hs : Summable fun m : ℕ => (m : ℝ) ^ N * t ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one N (by rwa [Real.norm_of_nonneg ht0])
  have hterm : ∀ (c : ℕ → ℂ) (S : ℝ), c 0 = 0 → 0 ≤ S → (∀ m, ‖c m‖ ≤ S / R ^ m) → ∀ m : ℕ,
      ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β) ≤ S ^ 2 * ((m : ℝ) ^ N * t ^ m) := by
    intro c S h0 hS h m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0]; simp; positivity
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : (m : ℝ) ^ (2 * β) ≤ (m : ℝ) ^ N := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 hN.le
    calc _ ≤ (S / R ^ m) ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ N := by gcongr; exact h m
      _ = _ := by rw [ht, ← pow_mul, div_pow, div_pow, ← pow_mul, mul_comm m 2]; ring
  refine ⟨√(∑' m : ℕ, (m : ℝ) ^ N * t ^ m) + 1, by positivity, fun c S h0 hS h => ?_⟩
  have h1 := hterm c S h0 hS h
  have h2 := Summable.of_nonneg_of_le (fun m => by positivity) h1 (hs.mul_left (S ^ 2))
  refine ⟨⟨h0, h2⟩, ?_⟩
  calc nrm ρ β c ≤ √(∑' m : ℕ, S ^ 2 * ((m : ℝ) ^ N * t ^ m)) :=
        Real.sqrt_le_sqrt (h2.tsum_le_tsum h1 (hs.mul_left _))
    _ = S * √(∑' m : ℕ, (m : ℝ) ^ N * t ^ m) := by
        rw [tsum_mul_left, Real.sqrt_mul (by positivity), Real.sqrt_sq hS]
    _ ≤ _ := by nlinarith

/-- a polynomial without its constant term, as a sequence of coefficients -/
noncomputable def polyC (P : ℂ[X]) : ℕ → ℂ := fun m => if m = 0 then 0 else P.coeff m

lemma ev_polyC (P : ℂ[X]) (z : ℂ) : ev (polyC P) z = P.eval z - P.coeff 0 := by
  have h1 : HasSum (fun m => P.coeff m * z ^ m) (P.eval z) := by
    rw [Polynomial.eval_eq_sum_range]
    refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hm), zero_mul]
  have h2 : HasSum (fun m => if m = 0 then P.coeff 0 else 0) (P.coeff 0) := hasSum_ite_eq 0 _
  rw [← (h1.sub h2).tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases h : m = 0 <;> simp [polyC, h]

lemma coeff_eq_tc (P : ℂ[X]) (m : ℕ) : tc (fun z => P.eval z) 0 m = P.coeff m := by
  refine (tc_of_hasSum (Eventually.of_forall fun z => ?_)).2 m
  rw [Polynomial.eval_eq_sum_range]
  simp_rw [sub_zero, mul_comm (z ^ _)]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hm), zero_mul]

/-- the Taylor coefficients of a Taylor polynomial -/
lemma tc_finsum (g : ℕ → ℂ) (z₀ : ℂ) (K : ℕ) :
    AnalyticAt ℂ (fun z => ∑ n ∈ Finset.range K, g n * (z - z₀) ^ n) z₀ ∧
    ∀ n < K, tc (fun z => ∑ n ∈ Finset.range K, g n * (z - z₀) ^ n) z₀ n = g n := by
  have h := tc_of_hasSum (f := fun z => ∑ n ∈ Finset.range K, g n * (z - z₀) ^ n) (z₀ := z₀)
    (a := fun n => if n < K then g n else 0) (Eventually.of_forall fun z => by
      have : ∑ n ∈ Finset.range K, g n * (z - z₀) ^ n =
          ∑ n ∈ Finset.range K, (z - z₀) ^ n * (if n < K then g n else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [ite_eq_left (Finset.mem_range.1 hn), mul_comm]
      rw [this]
      refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
      rw [ite_eq_right (by simpa using hm), mul_zero])
  exact ⟨h.1, fun n hn => by rw [h.2, ite_eq_left hn]⟩

/-- If the Taylor coefficients below `K` agree, the difference is divisible by `(z - z₀)^K`. -/
lemma exists_factor {f g : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) {K : ℕ}
    (h : ∀ n < K, tc f z₀ n = tc g z₀ n) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k z₀ ∧ ∀ᶠ z in 𝓝 z₀, f z - g z = (z - z₀) ^ K * k z := by
  have h1 : (K : ℕ∞) ≤ analyticOrderAt (fun z => f z - g z) z₀ := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (f := fun z => f z - g z)
      (hf.sub hg)).2 ?_
    intro i hi
    have h2 := tc_sub hf hg i
    rw [h i hi, sub_self, tc, div_eq_zero_iff] at h2
    exact h2.resolve_right (by exact_mod_cast i.factorial_ne_zero)
  exact (natCast_le_analyticOrderAt (hf.sub hg)).1 h1

lemma tc_eq_of_factor {f g k : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (hk : AnalyticAt ℂ k z₀) {K : ℕ} (h : ∀ᶠ z in 𝓝 z₀, f z - g z = (z - z₀) ^ K * k z) {n : ℕ}
    (hn : n < K) : tc f z₀ n = tc g z₀ n := by
  have h1 := (natCast_le_analyticOrderAt (hf.sub hg)).2 ⟨k, hk, h⟩
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hg)] at h1
  have h2 := tc_sub hf hg n
  have h3 : tc (fun z => f z - g z) z₀ n = 0 := by
    have := h1 n hn
    rw [tc]
    change iteratedDeriv n (fun z => f z - g z) z₀ = 0 at this
    rw [this, zero_div]
  rw [h3] at h2
  exact sub_eq_zero.1 h2.symm

/-- **Lemma 5 of the article.** -/
theorem right_inverse {f : ℂ → ℂ} {ρ : ℝ} {w₀ : ℂ} (P : Pt f ρ w₀) (hne : f w₀ ≠ w₀)
    (hd : deriv f w₀ ≠ 0) (β : ℝ) : ∃ C₁, 1 ≤ C₁ ∧ ∀ (K : ℕ) (g : ℕ → ℂ) (G : ℝ), 0 ≤ G →
      (∀ n < K, ‖g n‖ ≤ G) → ∃ c : ℕ → ℂ, MemH ρ β c ∧ (∀ m, 2 * K ≤ m → c m = 0) ∧
        (∀ n < K, Lam f w₀ c n = g n) ∧ nrm ρ β c ≤ C₁ ^ K * G := by
  -- the local inverse of `f`
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = f w₀ := ⟨_, rfl⟩
  have hs := P.an.hasStrictDerivAt
  set l := hs.localInverse f (deriv f w₀) w₀ hd with hl
  have hl1 : HasStrictDerivAt l (deriv f w₀)⁻¹ (f w₀) := hs.to_localInverse hd
  have hl0 : ∀ᶠ z in 𝓝 w₀, l (f z) = z := hs.eventually_left_inverse hd
  have hlw : l w₁ = w₀ := by rw [hw₁]; exact hl0.self_of_nhds
  have hlan : AnalyticAt ℂ l w₁ := by rw [hw₁]; exact P.an.analyticAt_localInverse hd
  set δ := ‖w₁ - w₀‖ / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < ‖w₁ - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (by rw [hw₁]; exact hne))
    positivity
  have hev : ∀ᶠ y in 𝓝 w₁, AnalyticAt ℂ l y ∧ ‖l y - w₀‖ < 1 ∧ ‖y - w₁‖ < δ := by
    refine hlan.eventually_analyticAt.and (Filter.Eventually.and ?_ ?_)
    · have : ContinuousAt (fun y => ‖l y - w₀‖) w₁ := (hlan.continuousAt.sub continuousAt_const).norm
      exact this.eventually (gt_mem_nhds (by simp only [hlw]; simp))
    · filter_upwards [ball_mem_nhds w₁ hδ0] with y hy using by simpa [dist_eq_norm] using hy
  obtain ⟨s', hs', hsb⟩ := Metric.eventually_nhds_iff.1 hev
  set s := s' / 2 with hsdef
  have hs0 : 0 < s := by positivity
  have hsc : ∀ y ∈ closedBall w₁ s, AnalyticAt ℂ l y ∧ ‖l y - w₀‖ ≤ 1 ∧ δ ≤ ‖y - w₀‖ := by
    intro y hy
    obtain ⟨a1, a2, a3⟩ := hsb (lt_of_le_of_lt (mem_closedBall.1 hy) (by rw [hsdef]; linarith))
    refine ⟨a1, a2.le, ?_⟩
    have h1 : ‖w₁ - w₀‖ ≤ ‖w₁ - y‖ + ‖y - w₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev w₁ y] at h1
    rw [hδ] at a3 ⊢; linarith
  -- constants
  set R := ρ + 1 with hR
  have hR0 : 0 < R := by have := P.pos; positivity
  obtain ⟨C, hC0, hC⟩ := nrm_le_of_geom β P.pos (by rw [hR]; linarith : ρ < R)
  set A := (R + ‖w₀‖) / δ with hA
  set E := max 1 ((R + ‖w₁‖) / s) with hE
  have hA0 : 0 < A := by positivity
  have hE1 : 1 ≤ E := le_max_left _ _
  refine ⟨max 1 (2 * C + 1) * (4 * max 1 A * E), ?_, fun K g G hG hg => ?_⟩
  · have h1 : (1 : ℝ) ≤ max 1 (2 * C + 1) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ max 1 A := le_max_left _ _
    have h3 : (1 : ℝ) ≤ 4 * max 1 A * E := by nlinarith
    nlinarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨0, ⟨rfl, by simpa using summable_zero⟩, fun _ _ => rfl, fun n hn => absurd hn (by omega), ?_⟩
    have : nrm ρ β 0 = 0 := by simp [nrm]
    rw [this]; positivity
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- the Taylor polynomial at `w₁`
  set Gp : ℂ → ℂ := fun z => ∑ n ∈ Finset.range K, g n * (z - w₀) ^ n with hGp
  obtain ⟨hGan, hGtc⟩ := tc_finsum g w₀ K
  set F : ℂ → ℂ := fun y => Gp (l y) * ((y - w₀) ^ K)⁻¹ with hF
  have hGpd : Differentiable ℂ Gp := by rw [hGp]; fun_prop
  have hFan : ∀ y ∈ closedBall w₁ s, AnalyticAt ℂ F y := by
    intro y hy
    obtain ⟨a1, -, a3⟩ := hsc y hy
    refine ((hGpd.analyticAt _).comp a1).mul (AnalyticAt.inv ?_ ?_)
    · exact (analyticAt_id.sub analyticAt_const).pow K
    · exact pow_ne_zero _ (norm_pos_iff.1 (hδ0.trans_le a3))
  have hFb : ∀ y ∈ closedBall w₁ s, ‖F y‖ ≤ K * G / δ ^ K := by
    intro y hy
    obtain ⟨-, a2, a3⟩ := hsc y hy
    have h1 : ‖Gp (l y)‖ ≤ K * G := by
      rw [hGp]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range K, G := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, norm_pow]
            exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a2)).trans
              (hg n (Finset.mem_range.1 hn))
        _ = _ := by simp
    rw [hF, norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
    gcongr
  have hT : ∀ j, ‖tc F w₁ j‖ ≤ K * G / δ ^ K / s ^ j := norm_tc_le hs0
    (fun y hy => (hFan y hy).differentiableAt.differentiableWithinAt) hFb
  set Q : ℂ[X] := (X - Polynomial.C w₀) ^ K * ∑ j ∈ Finset.range K, Polynomial.C (tc F w₁ j) * (X - Polynomial.C w₁) ^ j
    with hQ
  set T : ℂ → ℂ := fun y => ∑ j ∈ Finset.range K, tc F w₁ j * (y - w₁) ^ j with hTd
  have hQe : ∀ z, Q.eval z = (z - w₀) ^ K * T z := fun z => by
    rw [hQ, Polynomial.eval_mul, hTd]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    congr 1
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  obtain ⟨hTan, hTtc⟩ := tc_finsum (fun j => tc F w₁ j) w₁ K
  have hTdiff : Differentiable ℂ T := by rw [hTd]; fun_prop
  have hdeg : Q.natDegree < 2 * K := by
    have h1 : (∑ j ∈ Finset.range K, Polynomial.C (tc F w₁ j) * (X - Polynomial.C w₁) ^ j).natDegree
        ≤ K - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
      have := Finset.mem_range.1 hj
      omega
    have h2 : ((X - Polynomial.C w₀) ^ K).natDegree = K := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have h3 := Polynomial.natDegree_mul_le (p := (X - Polynomial.C w₀) ^ K)
      (q := ∑ j ∈ Finset.range K, Polynomial.C (tc F w₁ j) * (X - Polynomial.C w₁) ^ j)
    rw [h2, ← hQ] at h3
    omega
  -- the size of the polynomial
  set S := A ^ K * (K * G * (K * E ^ K)) with hS
  have hS0 : 0 ≤ S := by positivity
  have hQb : ∀ z ∈ closedBall (0 : ℂ) R, ‖Q.eval z‖ ≤ S := by
    intro z hz
    have hz : ‖z‖ ≤ R := by simpa using hz
    have h1 : ‖z - w₀‖ ≤ R + ‖w₀‖ := (norm_sub_le _ _).trans (by gcongr)
    have h2 : ‖z - w₁‖ ≤ R + ‖w₁‖ := (norm_sub_le _ _).trans (by gcongr)
    have h3 : ‖T z‖ ≤ K * G / δ ^ K * (K * E ^ K) := by
      rw [hTd]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ j ∈ Finset.range K, K * G / δ ^ K * E ^ K := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul, norm_pow]
            calc _ ≤ K * G / δ ^ K / s ^ j * (R + ‖w₁‖) ^ j := by gcongr; exact hT j
              _ = K * G / δ ^ K * ((R + ‖w₁‖) / s) ^ j := by rw [div_pow (R + ‖w₁‖) s]; ring
              _ ≤ K * G / δ ^ K * E ^ j := by gcongr; exact le_max_right _ _
              _ ≤ _ := by gcongr; exact (Finset.mem_range.1 hj).le
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact mul_left_comm _ _ _
    rw [hQe, norm_mul, norm_pow]
    calc _ ≤ (R + ‖w₀‖) ^ K * (K * G / δ ^ K * (K * E ^ K)) := by gcongr
      _ = _ := by rw [hS, hA, div_pow (R + ‖w₀‖) δ]; ring
  have hcoeff : ∀ m, ‖polyC Q m‖ ≤ S / R ^ m := by
    intro m
    by_cases h : m = 0
    · simp only [polyC, h, ite_true, norm_zero]; positivity
    · simp only [polyC, h, ite_false]
      rw [← coeff_eq_tc]
      exact norm_tc_le hR0 Q.differentiable.differentiableOn hQb m
  obtain ⟨hmem, hnrm⟩ := hC (polyC Q) S (by simp [polyC]) hS0 hcoeff
  refine ⟨polyC Q, hmem, fun m hm => ?_, fun n hn => ?_, hnrm.trans ?_⟩
  · have h1 : m ≠ 0 := by omega
    simp only [polyC, h1, ite_false]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · -- the equations
    have e1 : Lam f w₀ (polyC Q) n = tc (fun z => Q.eval (f z) - Q.eval z) w₀ n := by
      rw [Lam]; congr 1; ext z; rw [ev_polyC, ev_polyC]; ring
    have hw₁s : w₁ ∈ closedBall w₁ s := mem_closedBall_self hs0.le
    obtain ⟨h, hh, hTF⟩ := exists_factor hTan (hFan w₁ hw₁s) hTtc
    obtain ⟨m, hm, hfm⟩ := exists_factor (K := 1) P.an (analyticAt_const (v := w₁)) (fun n hn => by
      obtain rfl : n = 0 := by omega
      simp [tc, hw₁])
    have hft : Tendsto f (𝓝 w₀) (𝓝 w₁) := by rw [hw₁]; exact P.an.continuousAt
    have hfan1 : ∀ {u : ℂ → ℂ}, AnalyticAt ℂ u w₁ → AnalyticAt ℂ (fun z => u (f z)) w₀ := fun hu =>
      AnalyticAt.comp (by rw [← hw₁]; exact hu) P.an
    have hQan : AnalyticAt ℂ (fun z => Q.eval (f z) - Q.eval z) w₀ :=
      (hfan1 (Q.differentiable.analyticAt w₁)).sub (Q.differentiable.analyticAt w₀)
    have hk : AnalyticAt ℂ (fun z => (f z - w₀) ^ K * m z ^ K * h (f z) - T z) w₀ :=
      ((((P.an.sub analyticAt_const).pow K).mul (hm.pow K)).mul (hfan1 hh)).sub (hTdiff.analyticAt w₀)
    rw [e1, tc_eq_of_factor hQan hGan hk ?_ hn, hGtc n hn]
    have h2 : ∀ᶠ z in 𝓝 w₀, f z ≠ w₀ := P.an.continuousAt.eventually_ne hne
    filter_upwards [hft.eventually hTF, hfm, hl0, h2] with z b1 b2 b3 b4
    have b5 : (f z - w₀) ^ K ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 b4)
    have b6 : (f z - w₀) ^ K * F (f z) = Gp z := by
      rw [hF]; simp only [b3]; field_simp
    have b7 : T (f z) = F (f z) + (f z - w₁) ^ K * h (f z) := by linear_combination b1
    rw [hQe, hQe, b7, mul_add, b6, b2, pow_one, mul_pow]
    change _ - Gp z = _
    ring
  · -- the constant
    have h1 : (K : ℝ) * K ≤ 4 ^ K := by
      have h2 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self (n := K)).le
      calc (K : ℝ) * K ≤ 2 ^ K * 2 ^ K := by gcongr
        _ = 4 ^ K := by rw [← mul_pow]; norm_num
    have h3 : C ≤ (max 1 (2 * C + 1)) ^ K := by
      calc C ≤ max 1 (2 * C + 1) := by linarith [le_max_right 1 (2 * C + 1)]
        _ ≤ _ := le_self_pow₀ (le_max_left _ _) (by omega)
    have h4 : A ^ K ≤ (max 1 A) ^ K := by gcongr; exact le_max_right _ _
    calc C * S = C * ((K * K) * A ^ K * E ^ K) * G := by rw [hS]; ring
      _ ≤ (max 1 (2 * C + 1)) ^ K * (4 ^ K * (max 1 A) ^ K * E ^ K) * G := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, mul_pow]

end InfMat
