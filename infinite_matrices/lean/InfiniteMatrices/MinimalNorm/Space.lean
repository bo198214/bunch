import InfiniteMatrices.MinimalNorm.Coeff

/-!
# The Hilbert space of power series and the linear system

A power series is given by its coefficients `c : ℕ → ℂ`.

* `ev c z = ∑ c m z^m`,
* `MemH ρ β c`: `c 0 = 0` and `∑ |c m|² ρ^{2m} m^{2β} < ∞` (the space `H_β` of the article),
* `nrm ρ β c`: the norm of this space,
* `Lam f w₀ c n`: the coefficient of `(z - w₀)^n` in `q(f(z)) - q(z)`, `q = ev c` (`Λ_n(q)` in the article).

`HS = ℓ²(ℕ, ℂ)` is isometric to `H_β` by `toC` and `ofC`. `Sys ρ L` collects what the method needs to know about the
functionals `L · n` of a linear system. `Pt.sys` says that the `Λ_n` satisfy it.
-/

open Complex Set Metric Filter Topology
open scoped Real Nat

namespace InfMat

/-! ### Taylor coefficients -/

/-- The coefficients of a convergent power series are the Taylor coefficients. -/
lemma tc_of_hasSum {f : ℂ → ℂ} {z₀ : ℂ} {a : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, HasSum (fun n => (z - z₀) ^ n * a n) (f z)) :
    AnalyticAt ℂ f z₀ ∧ ∀ n, tc f z₀ n = a n := by
  have h1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z₀ := by
    rw [hasFPowerSeriesAt_iff']
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h
  refine ⟨h1.analyticAt, fun n => ?_⟩
  have h2 := h1.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h1
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ (𝕜 := ℂ) h2) n

lemma tc_add {f g : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (n : ℕ) :
    tc (fun z => f z + g z) z₀ n = tc f z₀ n + tc g z₀ n := by
  rw [tc, tc, tc, ← add_div]
  congr 1
  exact iteratedDeriv_add hf.contDiffAt hg.contDiffAt

lemma tc_sub {f g : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (n : ℕ) :
    tc (fun z => f z - g z) z₀ n = tc f z₀ n - tc g z₀ n := by
  rw [tc, tc, tc, ← sub_div]
  congr 1
  exact iteratedDeriv_sub hf.contDiffAt hg.contDiffAt

lemma tc_const_mul {f : ℂ → ℂ} {z₀ : ℂ} (c : ℂ) (n : ℕ) :
    tc (fun z => c * f z) z₀ n = c * tc f z₀ n := by
  rw [tc, tc, ← mul_div_assoc]
  congr 1
  exact iteratedDeriv_const_mul_field c f

lemma tc_congr {f g : ℂ → ℂ} {z₀ : ℂ} (h : f =ᶠ[𝓝 z₀] g) (n : ℕ) : tc f z₀ n = tc g z₀ n := by
  rw [tc, tc, h.iteratedDeriv_eq]

/-- Cauchy's estimate -/
lemma norm_tc_le {f : ℂ → ℂ} {z₀ : ℂ} {r G : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall z₀ r))
    (hG : ∀ z ∈ closedBall z₀ r, ‖f z‖ ≤ G) (n : ℕ) : ‖tc f z₀ n‖ ≤ G / r ^ n := by
  have h1 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (by refine DifferentiableOn.diffContOnCl ?_; rwa [closure_ball _ hr.ne'])
    (fun z hz => hG z (sphere_subset_closedBall hz))
  have h2 : (0 : ℝ) < n ! := by positivity
  rw [tc, norm_div, RCLike.norm_natCast, div_le_iff₀ h2]
  exact h1.trans (le_of_eq (by ring))

/-- An analytic function with vanishing Taylor coefficients vanishes near the point. -/
lemma eventually_zero_of_tc {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (h : ∀ n, tc f z₀ n = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  have h1 := hasFPowerSeriesAt_iff'.1 hf.hasFPowerSeriesAt
  filter_upwards [h1] with z hz
  refine hz.unique ?_
  have : ∀ n, iteratedDeriv n f z₀ / n ! = 0 := h
  simp only [FormalMultilinearSeries.coeff_ofScalars, this, smul_zero]
  exact hasSum_zero

/-! ### Power series with finite norm -/

/-- the sum of the power series -/
noncomputable def ev (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑' m, c m * z ^ m

/-- `c` belongs to the space `H_β` for the radius `ρ`. -/
def MemH (ρ β : ℝ) (c : ℕ → ℂ) : Prop :=
  c 0 = 0 ∧ Summable fun m : ℕ => ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β)

/-- the norm of `H_β` -/
noncomputable def nrm (ρ β : ℝ) (c : ℕ → ℂ) : ℝ :=
  √(∑' m : ℕ, ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β))

/-- the square root of the weight -/
noncomputable def wt (ρ β : ℝ) (m : ℕ) : ℝ := ρ ^ m * (m : ℝ) ^ β

lemma term_eq (ρ β : ℝ) (c : ℕ → ℂ) (m : ℕ) :
    ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β) = (‖c m‖ * wt ρ β m) ^ 2 := by
  have : (m : ℝ) ^ (2 * β) = ((m : ℝ) ^ β) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg m)]; norm_cast
  rw [wt, this, mul_comm 2 m, pow_mul]; ring

lemma wt_pos {ρ β : ℝ} (hρ : 0 < ρ) {m : ℕ} (hm : 0 < m) : 0 < wt ρ β m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold wt; positivity

lemma wt_nonneg {ρ β : ℝ} (hρ : 0 < ρ) (m : ℕ) : 0 ≤ wt ρ β m := by unfold wt; positivity

lemma nrm_nonneg (ρ β : ℝ) (c : ℕ → ℂ) : 0 ≤ nrm ρ β c := Real.sqrt_nonneg _

lemma nrm_sq {ρ β : ℝ} (hρ : 0 < ρ) (c : ℕ → ℂ) :
    nrm ρ β c ^ 2 = ∑' m : ℕ, ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β) :=
  Real.sq_sqrt (tsum_nonneg fun m => by positivity)

/-- `y^τ ≤ τ^τ e^y` -/
lemma rpow_le_exp {τ y : ℝ} (hτ : 0 < τ) (hy : 0 ≤ y) : y ^ τ ≤ τ ^ τ * Real.exp y := by
  have h1 : y / τ ≤ Real.exp (y / τ) := by linarith [Real.add_one_le_exp (y / τ)]
  have h2 := Real.rpow_le_rpow (by positivity) h1 hτ.le
  rw [← Real.exp_mul, div_mul_cancel₀ _ hτ.ne', Real.div_rpow hy hτ.le,
    div_le_iff₀ (by positivity)] at h2
  linarith

lemma pow_le_growth {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (ht1 : t < 1) {m : ℕ} (hm : 0 < m) :
    t ^ m ≤ τ ^ τ * (1 - t) ^ (-τ) * (m : ℝ) ^ (-τ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1t : 0 < 1 - t := by linarith
  have h1 : t ^ m ≤ Real.exp (-(m * (1 - t))) := by
    calc t ^ m ≤ (Real.exp (-(1 - t))) ^ m := by
          gcongr; linarith [Real.add_one_le_exp (-(1 - t))]
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 := rpow_le_exp hτ (y := m * (1 - t)) (by positivity)
  have h3 : (1 - t) ^ (-τ) * (m : ℝ) ^ (-τ) = ((m * (1 - t)) ^ τ)⁻¹ := by
    rw [mul_comm, ← Real.mul_rpow hm0.le h1t.le, Real.rpow_neg (by positivity)]
  rw [mul_assoc, h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc t ^ m * (m * (1 - t)) ^ τ ≤ Real.exp (-(m * (1 - t))) * (τ ^ τ * Real.exp (m * (1 - t))) := by
        gcongr
    _ = τ ^ τ := by rw [mul_left_comm, ← Real.exp_add]; simp

/-- **The growth estimate.** If `τ > 1/2 - β` and `τ > 0`, then `|q(z)| ≤ C ‖q‖_β (1 - |z|/ρ)^{-τ}`. -/
theorem ev_bound {ρ β τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) (hβ : 1 / 2 - β < τ) :
    ∃ C, 0 ≤ C ∧ ∀ c, MemH ρ β c → ∀ r, 0 ≤ r → r < ρ → Summable (fun m => ‖c m‖ * r ^ m) ∧
      ∑' m, ‖c m‖ * r ^ m ≤ C * nrm ρ β c * (1 - r / ρ) ^ (-τ) := by
  have hs : Summable fun m : ℕ => ((m : ℝ) ^ (-β - τ)) ^ (2 : ℝ) := by
    have : ∀ m : ℕ, ((m : ℝ) ^ (-β - τ)) ^ (2 : ℝ) = (m : ℝ) ^ (-(2 * (β + τ))) := fun m => by
      rw [← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; ring
    simp_rw [this]
    exact Real.summable_nat_rpow.2 (by linarith)
  refine ⟨τ ^ τ * (∑' m : ℕ, ((m : ℝ) ^ (-β - τ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)), by positivity,
    fun c hc r hr hr1 => ?_⟩
  have ht0 : 0 ≤ r / ρ := by positivity
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hr1
  have h1t : 0 < 1 - r / ρ := by linarith
  have hs2 : Summable fun m : ℕ => (‖c m‖ * wt ρ β m) ^ (2 : ℝ) := by
    have := hc.2
    simp_rw [term_eq] at this
    exact_mod_cast this
  have hterm : ∀ m : ℕ, ‖c m‖ * r ^ m ≤
      τ ^ τ * (1 - r / ρ) ^ (-τ) * ((‖c m‖ * wt ρ β m) * (m : ℝ) ^ (-β - τ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hc.1]; simp
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := pow_le_growth hτ ht0 ht1 hm
    have e1 : r ^ m = ρ ^ m * (r / ρ) ^ m := by rw [← mul_pow, mul_div_cancel₀ _ hρ.ne']
    have e2 : (m : ℝ) ^ (-β - τ) * (m : ℝ) ^ β = (m : ℝ) ^ (-τ) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    calc ‖c m‖ * r ^ m = ‖c m‖ * ρ ^ m * (r / ρ) ^ m := by rw [e1]; ring
      _ ≤ ‖c m‖ * ρ ^ m * (τ ^ τ * (1 - r / ρ) ^ (-τ) * (m : ℝ) ^ (-τ)) := by gcongr
      _ = _ := by rw [← e2, wt]; ring
  have hH := Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two
    (fun m => mul_nonneg (norm_nonneg (c m)) (wt_nonneg hρ m)) (fun m : ℕ => by positivity) hs2 hs
  have hH2 := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (fun m => mul_nonneg (norm_nonneg (c m)) (wt_nonneg hρ m)) (fun m : ℕ => by positivity) hs2 hs
  have hsum := Summable.of_nonneg_of_le (fun m => by positivity) hterm (hH.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hterm (hH.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  have e3 : (∑' m : ℕ, (‖c m‖ * wt ρ β m) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = nrm ρ β c := by
    rw [nrm, Real.sqrt_eq_rpow]
    congr 1
    refine tsum_congr fun m => ?_
    rw [term_eq]; norm_cast
  rw [e3] at hH2
  calc _ ≤ τ ^ τ * (1 - r / ρ) ^ (-τ) *
        (nrm ρ β c * (∑' m : ℕ, ((m : ℝ) ^ (-β - τ)) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by gcongr
    _ = _ := by ring

lemma MemH.summable {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r < ρ) : Summable fun m => ‖c m‖ * r ^ m := by
  obtain ⟨C, -, h⟩ := ev_bound (β := β) (τ := |1 / 2 - β| + 1) hρ (by positivity)
    (by linarith [le_abs_self (1 / 2 - β)])
  exact (h c hc r hr hr1).1

lemma norm_ev_le {c : ℕ → ℂ} {z : ℂ} (h : Summable fun m => ‖c m‖ * ‖z‖ ^ m) :
    ‖ev c z‖ ≤ ∑' m, ‖c m‖ * ‖z‖ ^ m := by
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simpa [norm_mul, norm_pow] using h
  · simp [norm_pow]

/-- In a compact part of the disc the value is bounded by the norm. -/
theorem ev_le_nrm {ρ : ℝ} (β : ℝ) (hρ : 0 < ρ) {r : ℝ} (hr1 : r < ρ) : ∃ C, 0 ≤ C ∧
    ∀ c, MemH ρ β c → ∀ z, ‖z‖ ≤ r → ‖ev c z‖ ≤ C * nrm ρ β c := by
  set τ := |1 / 2 - β| + 1
  have hτ : 0 < τ := by positivity
  obtain ⟨C, hC, h⟩ := ev_bound (β := β) (τ := τ) hρ hτ (by
    have := le_abs_self (1 / 2 - β); simp only [τ]; linarith)
  have h1 : 0 < 1 - r / ρ := by rw [sub_pos, div_lt_one hρ]; exact hr1
  refine ⟨C * (1 - r / ρ) ^ (-τ), by positivity, fun c hc z hz => ?_⟩
  obtain ⟨h2, h3⟩ := h c hc ‖z‖ (norm_nonneg z) (hz.trans_lt hr1)
  refine (norm_ev_le h2).trans (h3.trans ?_)
  have h4 : (1 - ‖z‖ / ρ) ^ (-τ) ≤ (1 - r / ρ) ^ (-τ) := by
    refine Real.rpow_le_rpow_of_nonpos h1 ?_ (by linarith)
    gcongr
  have := nrm_nonneg ρ β c
  calc C * nrm ρ β c * (1 - ‖z‖ / ρ) ^ (-τ) ≤ C * nrm ρ β c * (1 - r / ρ) ^ (-τ) := by gcongr
    _ = _ := by ring

lemma hasSum_ev {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) {z : ℂ} (hz : ‖z‖ < ρ) :
    HasSum (fun m => c m * z ^ m) (ev c z) := by
  have := hc.summable hρ (norm_nonneg z) hz
  refine (Summable.of_norm ?_).hasSum
  simpa [norm_mul, norm_pow] using this

lemma ev_add {ρ β : ℝ} (hρ : 0 < ρ) {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β d) {z : ℂ}
    (hz : ‖z‖ < ρ) : ev (c + d) z = ev c z + ev d z :=
  HasSum.tsum_eq (by simpa [add_mul] using (hasSum_ev hρ hc hz).add (hasSum_ev hρ hd hz))

lemma tc_ev {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) (n : ℕ) : tc (ev c) 0 n = c n := by
  refine (tc_of_hasSum ?_).2 n
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
  simpa [mul_comm] using hasSum_ev hρ hc (by simpa using hz)

lemma ev_diffOn {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) :
    DifferentiableOn ℂ (ev c) (ball 0 ρ) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨r, hr, hr1⟩ := exists_between hz
  have hr0 := (norm_nonneg z).trans_lt hr
  have h1 : DifferentiableOn ℂ (ev c) (ball 0 r) :=
    differentiableOn_tsum_of_summable_norm (hc.summable hρ hr0.le hr1)
      (fun m => by fun_prop) isOpen_ball fun m w hw => by
        rw [mem_ball_zero_iff] at hw
        rw [norm_mul, norm_pow]; gcongr
  exact (h1.differentiableAt (isOpen_ball.mem_nhds (by simpa using hr))).differentiableWithinAt

lemma ev_an {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) {z : ℂ} (hz : ‖z‖ < ρ) :
    AnalyticAt ℂ (ev c) z :=
  (ev_diffOn hρ hc).analyticAt (isOpen_ball.mem_nhds (by simpa using hz))

/-- Coefficients `O(ρ^{-m} m^κ)` with `κ + β < -1/2` give a finite norm. -/
lemma memH_of_bound {ρ β κ C : ℝ} (hρ : 0 < ρ) (hκ : κ + β < -(1 / 2)) {c : ℕ → ℂ} (h0 : c 0 = 0)
    (hC : ∀ m : ℕ, 1 ≤ m → ‖c m‖ ≤ C * (ρ ^ m)⁻¹ * (m : ℝ) ^ κ) : MemH ρ β c := by
  refine ⟨h0, ?_⟩
  simp_rw [term_eq]
  have hs : Summable fun m : ℕ => C ^ 2 * (m : ℝ) ^ (2 * (κ + β)) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [h0]; simp; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ‖c m‖ * wt ρ β m ≤ C * (m : ℝ) ^ (κ + β) := by
    calc ‖c m‖ * wt ρ β m ≤ C * (ρ ^ m)⁻¹ * (m : ℝ) ^ κ * wt ρ β m := by
          gcongr
          · exact wt_nonneg hρ m
          · exact hC m hm
      _ = _ := by rw [wt, Real.rpow_add hm0]; field_simp
  calc (‖c m‖ * wt ρ β m) ^ 2 ≤ (C * (m : ℝ) ^ (κ + β)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (wt_nonneg hρ m)) h1 2
    _ = _ := by rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (κ + β)), ← Real.rpow_mul hm0.le]
                congr 2; push_cast; ring

/-- The spaces become smaller for bigger `β`. -/
lemma MemH.mono {ρ β β' : ℝ} (hρ : 0 < ρ) (h : β' ≤ β) {c : ℕ → ℂ} (hc : MemH ρ β c) :
    MemH ρ β' c ∧ nrm ρ β' c ≤ nrm ρ β c := by
  have ht : ∀ m : ℕ, ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β') ≤
      ‖c m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [hc.1]; simp
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    gcongr
  have hs := Summable.of_nonneg_of_le (fun m => by positivity) ht hc.2
  exact ⟨⟨hc.1, hs⟩, Real.sqrt_le_sqrt (hs.tsum_le_tsum ht hc.2)⟩

/-! ### The Hilbert space -/

/-- `ℓ²` -/
abbrev HS := lp (fun _ : ℕ => ℂ) 2

/-- the coefficients of the power series that belongs to an element of `ℓ²` -/
noncomputable def toC (ρ β : ℝ) (x : HS) : ℕ → ℂ
  | 0 => 0
  | m + 1 => x m / wt ρ β (m + 1)

lemma toC_succ (ρ β : ℝ) (x : HS) (m : ℕ) : toC ρ β x (m + 1) = x m / wt ρ β (m + 1) := rfl

lemma toC_add (ρ β : ℝ) (x y : HS) : toC ρ β (x + y) = toC ρ β x + toC ρ β y := by
  ext m; cases m with
  | zero => simp [toC]
  | succ m => simp [toC_succ, add_div]

lemma toC_sub (ρ β : ℝ) (x y : HS) : toC ρ β (x - y) = toC ρ β x - toC ρ β y := by
  ext m; cases m with
  | zero => simp [toC]
  | succ m => simp [toC_succ, sub_div]

lemma toC_smul (ρ β : ℝ) (a : ℂ) (x : HS) : toC ρ β (a • x) = a • toC ρ β x := by
  ext m; cases m with
  | zero => simp [toC]
  | succ m => simp [toC_succ, mul_div_assoc]

lemma hs_norm_sq (x : HS) : HasSum (fun m => ‖x m‖ ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa using this

lemma toC_term {ρ β : ℝ} (hρ : 0 < ρ) (x : HS) (m : ℕ) :
    ‖toC ρ β x (m + 1)‖ * wt ρ β (m + 1) = ‖x m‖ := by
  have h := wt_pos (β := β) hρ (Nat.succ_pos m)
  rw [toC_succ, norm_div, norm_real, Real.norm_of_nonneg h.le, div_mul_cancel₀ _ h.ne']

lemma toC_hasSum {ρ β : ℝ} (hρ : 0 < ρ) (x : HS) :
    HasSum (fun m : ℕ => ‖toC ρ β x m‖ ^ 2 * ρ ^ (2 * m) * (m : ℝ) ^ (2 * β)) (‖x‖ ^ 2) := by
  simp_rw [term_eq]
  refine (hasSum_nat_add_iff' 1).1 ?_
  simp_rw [toC_term hρ]
  simpa [toC] using hs_norm_sq x

lemma toC_mem {ρ β : ℝ} (hρ : 0 < ρ) (x : HS) : MemH ρ β (toC ρ β x) := ⟨rfl, (toC_hasSum hρ x).summable⟩

lemma nrm_toC {ρ β : ℝ} (hρ : 0 < ρ) (x : HS) : nrm ρ β (toC ρ β x) = ‖x‖ := by
  rw [nrm, (toC_hasSum hρ x).tsum_eq, Real.sqrt_sq (norm_nonneg x)]

/-- the element of `ℓ²` that belongs to a power series -/
noncomputable def ofC {ρ β : ℝ} {c : ℕ → ℂ} (hc : MemH ρ β c) : HS :=
  ⟨fun m => c (m + 1) * wt ρ β (m + 1), by
    refine memℓp_gen ?_
    have h := hc.2
    simp_rw [term_eq] at h
    have h2 := (summable_nat_add_iff 1).2 h
    refine h2.congr fun m => ?_
    simp [mul_pow]⟩

lemma toC_ofC {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) : toC ρ β (ofC hc) = c := by
  ext m; cases m with
  | zero => exact hc.1.symm
  | succ m =>
    have h : (wt ρ β (m + 1) : ℂ) ≠ 0 := by exact_mod_cast (wt_pos (β := β) hρ (Nat.succ_pos m)).ne'
    exact mul_div_cancel_right₀ _ h

lemma toC_inj {ρ β : ℝ} (hρ : 0 < ρ) {x y : HS} (h : toC ρ β x = toC ρ β y) : x = y := by
  have h1 : toC ρ β (x - y) = 0 := by rw [toC_sub, h, sub_self]
  have h2 := nrm_toC (β := β) hρ (x - y)
  rw [h1] at h2
  have h3 : nrm ρ β 0 = 0 := by simp [nrm]
  rw [h3] at h2
  exact sub_eq_zero.1 (norm_eq_zero.1 h2.symm)

/-! ### The linear system -/

/-- `Λ_n(q)`: the coefficient of `(z - w₀)^n` in `q(f(z)) - q(z)` -/
noncomputable def Lam (f : ℂ → ℂ) (w₀ : ℂ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  tc (fun z => ev c (f z) - ev c z) w₀ n

/-- The functionals `L · n` of a linear system on the spaces `H_β`: they are linear, and `L c n` is bounded by
`A r'^{-n}` times the maximum of `|q|` in a smaller disc, `q = ev c`. -/
structure Sys (ρ : ℝ) (L : (ℕ → ℂ) → ℕ → ℂ) : Prop where
  pos : 0 < ρ
  add : ∀ (β : ℝ) (c d : ℕ → ℂ), MemH ρ β c → MemH ρ β d → ∀ n, L (c + d) n = L c n + L d n
  smul : ∀ (a : ℂ) (c : ℕ → ℂ) (n : ℕ), L (a • c) n = a * L c n
  le : ∃ A, 0 ≤ A ∧ ∃ r' > 0, ∃ r, 0 ≤ r ∧ r < ρ ∧ ∀ (β : ℝ) (c : ℕ → ℂ), MemH ρ β c → ∀ G,
    (∀ z, ‖z‖ ≤ r → ‖ev c z‖ ≤ G) → ∀ n, ‖L c n‖ ≤ A * G / r' ^ n

/-- The functional `L · n` as a bounded functional on `ℓ²` -/
lemma Sys.exists_LamH {ρ : ℝ} {L : (ℕ → ℂ) → ℕ → ℂ} (P : Sys ρ L) (β : ℝ) (n : ℕ) :
    ∃ F : HS →L[ℂ] ℂ, ∀ x, F x = L (toC ρ β x) n := by
  obtain ⟨A, hA, r', hr', r, hr0, hr, h⟩ := P.le
  obtain ⟨C, hC, h2⟩ := ev_le_nrm β P.pos hr
  let F : HS →ₗ[ℂ] ℂ :=
    { toFun := fun x => L (toC ρ β x) n
      map_add' := fun x y => by rw [toC_add, P.add β _ _ (toC_mem P.pos x) (toC_mem P.pos y)]
      map_smul' := fun a x => by rw [toC_smul, P.smul]; rfl }
  refine ⟨F.mkContinuous (A * C / r' ^ n) fun x => ?_, fun x => rfl⟩
  have h3 := h β _ (toC_mem P.pos x) (C * ‖x‖) (fun z hz => by
    have := h2 _ (toC_mem P.pos x) z hz
    rwa [nrm_toC P.pos] at this) n
  exact h3.trans (le_of_eq (by ring))

/-- The point `w₀` and the function are suitable for the method in the disc of radius `ρ`. -/
structure Pt (f : ℂ → ℂ) (ρ : ℝ) (w₀ : ℂ) : Prop where
  pos : 0 < ρ
  an : AnalyticAt ℂ f w₀
  mem : ‖w₀‖ < ρ
  mem' : ‖f w₀‖ < ρ

section
variable {f : ℂ → ℂ} {ρ : ℝ} {w₀ : ℂ} (P : Pt f ρ w₀) {β : ℝ}
include P

lemma Pt.radii : ∃ r' > 0, ∃ r, 0 ≤ r ∧ r < ρ ∧ ∀ z ∈ closedBall w₀ r', ‖z‖ ≤ r ∧ ‖f z‖ ≤ r ∧
    AnalyticAt ℂ f z := by
  obtain ⟨r, h1, h2⟩ := exists_between (max_lt P.mem P.mem')
  have e1 : ∀ᶠ z in 𝓝 w₀, ‖z‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt h1))
  have e2 : ∀ᶠ z in 𝓝 w₀, ‖f z‖ < r :=
    P.an.continuousAt.norm.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt h1))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and P.an.eventually_analyticAt)
  refine ⟨ε / 2, by positivity, r, ((norm_nonneg _).trans (le_max_left _ _)).trans h1.le, h2,
    fun z hz => ?_⟩
  obtain ⟨⟨a, c⟩, d⟩ := h (lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith))
  exact ⟨a.le, c.le, d⟩

lemma Pt.an_comp {c : ℕ → ℂ} (hc : MemH ρ β c) : AnalyticAt ℂ (fun z => ev c (f z)) w₀ :=
  (ev_an P.pos hc P.mem').comp P.an

lemma Lam_add {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β d) (n : ℕ) :
    Lam f w₀ (c + d) n = Lam f w₀ c n + Lam f w₀ d n := by
  have hadd : ∀ z, ‖z‖ < ρ → ev (c + d) z = ev c z + ev d z := fun z hz => ev_add P.pos hc hd hz
  have h0 := tc_add (f := fun z => ev c (f z) - ev c z) (g := fun z => ev d (f z) - ev d z)
    ((P.an_comp hc).sub (ev_an P.pos hc P.mem)) ((P.an_comp hd).sub (ev_an P.pos hd P.mem)) n
  rw [Lam, Lam, Lam, ← h0]
  refine tc_congr ?_ n
  obtain ⟨r', hr', r, -, hr, h⟩ := P.radii
  filter_upwards [closedBall_mem_nhds w₀ hr'] with z hz
  obtain ⟨h1, h2, -⟩ := h z hz
  rw [hadd _ (h1.trans_lt hr), hadd _ (h2.trans_lt hr)]; ring

omit P in
lemma ev_smul (a : ℂ) (c : ℕ → ℂ) (z : ℂ) : ev (a • c) z = a * ev c z := by
  rw [ev, ev, ← tsum_mul_left]
  exact tsum_congr fun m => by simp [mul_assoc]

omit P in
lemma Lam_smul (a : ℂ) (c : ℕ → ℂ) (n : ℕ) : Lam f w₀ (a • c) n = a * Lam f w₀ c n := by
  rw [Lam, Lam, ← tc_const_mul]
  congr 1; ext z; rw [ev_smul, ev_smul]; ring

/-- `Λ_n(q)` is bounded by the values of `q` near `w₀` and `f(w₀)`. -/
lemma Pt.Lam_le : ∃ r' > 0, ∃ r, 0 ≤ r ∧ r < ρ ∧ ∀ (β : ℝ) (c : ℕ → ℂ), MemH ρ β c → ∀ G,
    (∀ z, ‖z‖ ≤ r → ‖ev c z‖ ≤ G) → ∀ n, ‖Lam f w₀ c n‖ ≤ 2 * G / r' ^ n := by
  obtain ⟨r', hr', r, hr0, hr, h⟩ := P.radii
  refine ⟨r', hr', r, hr0, hr, fun β c hc G hG n => ?_⟩
  refine norm_tc_le hr' (fun z hz => ?_) (fun z hz => ?_) n
  · obtain ⟨h1, h2, h3⟩ := h z hz
    exact (((ev_an P.pos hc (h2.trans_lt hr)).comp h3).sub
      (ev_an P.pos hc (h1.trans_lt hr))).differentiableAt.differentiableWithinAt
  · obtain ⟨h1, h2, -⟩ := h z hz
    linarith [norm_sub_le (ev c (f z)) (ev c z), hG _ h1, hG _ h2]

/-- The functionals `Λ_n` of Abel's equation -/
lemma Pt.sys : Sys ρ (Lam f w₀) where
  pos := P.pos
  add := fun _ _ _ hc hd n => Lam_add P hc hd n
  smul := Lam_smul
  le := ⟨2, zero_le_two, P.Lam_le⟩

end
end InfMat
