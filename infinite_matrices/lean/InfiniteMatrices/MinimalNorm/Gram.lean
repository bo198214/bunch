import InfiniteMatrices.MinimalNorm.Conv

/-!
# The Gram system

`isMin_of_gram`: the solution with minimal norm is found from `K` linear equations with `K` unknowns `μ_n`
(formula (9) of the article). For real `w₀` and `f` real on the real axis the numbers `Λ_n(z^m)` are real.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace InfMat

/-- `Λ_n(z^m)` -/
noncomputable def LL (f : ℂ → ℂ) (w₀ : ℂ) (n m : ℕ) : ℂ := tc (fun z => f z ^ m - z ^ m) w₀ n

/-- the weights `ω_m = ρ^{-2m} m^{-2β}` -/
noncomputable def om (ρ β : ℝ) (m : ℕ) : ℝ := (ρ ^ (2 * m) * (m : ℝ) ^ (2 * β))⁻¹

lemma tc_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {z₀ : ℂ} (h : ∀ i ∈ s, AnalyticAt ℂ (g i) z₀)
    (n : ℕ) : tc (fun z => ∑ i ∈ s, g i z) z₀ n = ∑ i ∈ s, tc (g i) z₀ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tc, iteratedDeriv_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [tc_add (h a (Finset.mem_insert_self _ _))
      (Finset.analyticAt_fun_sum _ fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma ev_fin {c : ℕ → ℂ} (h0 : c 0 = 0) {M : ℕ} (h : ∀ m, M < m → c m = 0) (z : ℂ) :
    ev c z = ∑ m ∈ Finset.Icc 1 M, c m * z ^ m :=
  tsum_eq_sum fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · simp [h0]
    · rw [h m (by simp at hm; omega), zero_mul]

/-- For polynomials the functionals are given by the matrix `Λ_n(z^m)`. -/
theorem Lam_fin {f : ℂ → ℂ} {w₀ : ℂ} (hf : AnalyticAt ℂ f w₀) {c : ℕ → ℂ} (h0 : c 0 = 0) {M : ℕ}
    (h : ∀ m, M < m → c m = 0) (n : ℕ) :
    Lam f w₀ c n = ∑ m ∈ Finset.Icc 1 M, LL f w₀ n m * c m := by
  have e : (fun z => ev c (f z) - ev c z) =
      fun z => ∑ m ∈ Finset.Icc 1 M, c m * (f z ^ m - z ^ m) := by
    ext z; rw [ev_fin h0 h, ev_fin h0 h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have ha : ∀ m ∈ Finset.Icc 1 M, AnalyticAt ℂ (fun z => c m * (f z ^ m - z ^ m)) w₀ := fun m _ =>
    analyticAt_const.mul ((hf.pow m).sub (analyticAt_id.pow m))
  rw [Lam, e, tc_sum _ ha]
  exact Finset.sum_congr rfl fun m _ => by rw [tc_const_mul, LL, mul_comm]

lemma nrm_sq_fin {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (h0 : c 0 = 0) {M : ℕ}
    (h : ∀ m, M < m → c m = 0) :
    nrm ρ β c ^ 2 = ∑ m ∈ Finset.Icc 1 M, ‖c m‖ ^ 2 * (om ρ β m)⁻¹ := by
  rw [nrm_sq hρ, tsum_eq_sum (s := Finset.Icc 1 M) fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h1
    · simp [h0]
    · rw [h m (by simp at hm; omega)]; simp]
  exact Finset.sum_congr rfl fun m _ => by rw [om, inv_inv, mul_assoc]

/-- **The Gram system.** If `μ` solves the `K` equations with the matrix `∑_m ω_m Λ_n(z^m) conj Λ_n'(z^m)`, then
`q_m = ω_m ∑_{n<K} conj Λ_n(z^m) μ_n` is the solution with minimal norm. -/
theorem isMin_of_gram {f : ℂ → ℂ} {w₀ : ℂ} (hf : AnalyticAt ℂ f w₀) {ρ β : ℝ} (hρ : 0 < ρ) {R μ : ℕ → ℂ}
    {K M : ℕ}
    (hμ : ∀ n < K, ∑ n' ∈ Finset.range K,
      (∑ m ∈ Finset.Icc 1 M, om ρ β m * LL f w₀ n m * conj (LL f w₀ n' m)) * μ n' = R n) :
    IsMin (Lam f w₀) ρ β R K M fun m =>
      if m ∈ Finset.Icc 1 M then om ρ β m * ∑ n ∈ Finset.range K, conj (LL f w₀ n m) * μ n else 0 := by
  set q : ℕ → ℂ := fun m =>
    if m ∈ Finset.Icc 1 M then om ρ β m * ∑ n ∈ Finset.range K, conj (LL f w₀ n m) * μ n else 0 with hq
  have hq0 : q 0 = 0 := by simp [hq]
  have hqd : ∀ m, M < m → q m = 0 := fun m hm => by
    simp only [hq]; rw [if_neg]; simp; omega
  have hsol : IsSol (Lam f w₀) R K M q := by
    refine ⟨hq0, hqd, fun n hn => ?_⟩
    rw [Lam_fin hf hq0 hqd, ← hμ n hn]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hq, hm, if_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n' _ => by ring
  refine ⟨hsol, fun q' hq' => ?_⟩
  -- the difference is orthogonal to `q`
  set d : ℕ → ℂ := fun m => q' m - q m with hd
  have hd0 : d 0 = 0 := by simp [hd, hq0, hq'.zero]
  have hdd : ∀ m, M < m → d m = 0 := fun m hm => by simp [hd, hqd m hm, hq'.deg m hm]
  have hLd : ∀ n < K, ∑ m ∈ Finset.Icc 1 M, LL f w₀ n m * d m = 0 := fun n hn => by
    have h1 := hq'.eqs n hn
    have h2 := hsol.eqs n hn
    rw [Lam_fin hf hq'.zero hq'.deg] at h1
    rw [Lam_fin hf hq0 hqd] at h2
    simp only [hd, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hom : ∀ m ∈ Finset.Icc 1 M, 0 < om ρ β m := fun m hm => by
    have : 0 < m := (Finset.mem_Icc.1 hm).1
    rw [om]; positivity
  have horth : ∑ m ∈ Finset.Icc 1 M, conj (q m) * d m * ((om ρ β m)⁻¹ : ℝ) = 0 := by
    have e : ∀ m ∈ Finset.Icc 1 M, conj (q m) * d m * ((om ρ β m)⁻¹ : ℝ) =
        ∑ n ∈ Finset.range K, conj (μ n) * (LL f w₀ n m * d m) := fun m hm => by
      have h1 : (om ρ β m : ℂ) ≠ 0 := by exact_mod_cast (hom m hm).ne'
      simp only [hq, hm, if_true, map_mul, map_sum, conj_conj, conj_ofReal, ofReal_inv]
      rw [show ∀ s : ℂ, (om ρ β m : ℂ) * s * d m * (om ρ β m : ℂ)⁻¹ = s * d m from
        fun s => by field_simp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [← Finset.mul_sum, hLd n (Finset.mem_range.1 hn), mul_zero]
  have hre : ∑ m ∈ Finset.Icc 1 M, (conj (q m) * d m).re * (om ρ β m)⁻¹ = 0 := by
    have := congrArg re horth
    simpa only [re_sum, re_mul_ofReal, zero_re] using this
  refine abs_le_of_sq_le_sq' ?_ (nrm_nonneg _ _ _) |>.2
  rw [nrm_sq_fin hρ hq0 hqd, nrm_sq_fin hρ hq'.zero hq'.deg]
  have e : ∀ m, ‖q' m‖ ^ 2 = ‖q m‖ ^ 2 + 2 * (conj (q m) * d m).re + ‖d m‖ ^ 2 := fun m => by
    have : q' m = q m + d m := by simp [hd]
    rw [this, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_add]
    have : (q m * conj (d m)).re = (conj (q m) * d m).re := by simp
    rw [this]; ring
  have : ∑ m ∈ Finset.Icc 1 M, ‖q' m‖ ^ 2 * (om ρ β m)⁻¹ =
      ∑ m ∈ Finset.Icc 1 M, ‖q m‖ ^ 2 * (om ρ β m)⁻¹ + ∑ m ∈ Finset.Icc 1 M, ‖d m‖ ^ 2 * (om ρ β m)⁻¹ := by
    have h2 : ∑ m ∈ Finset.Icc 1 M, 2 * ((conj (q m) * d m).re * (om ρ β m)⁻¹) = 0 := by
      rw [← Finset.mul_sum, hre, mul_zero]
    rw [← add_zero (∑ m ∈ Finset.Icc 1 M, ‖q m‖ ^ 2 * (om ρ β m)⁻¹), ← h2, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [e]; ring
  rw [this]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun m hm => by have := hom m hm; positivity)

end InfMat
