import Mathlib

/-!
# Taylor coefficients of functions with algebraic singularities

If `q` is holomorphic in the disc `|z| < ρ` and its derivative of order `k` is at most
`A (|z - P₁|^{σ-k} + |z - P₂|^{σ-k})`, `|P₁| = |P₂| = ρ`, `k > σ + 1`, then the Taylor coefficients at `0` are
`O(ρ^{-m} m^{-σ-1})`. This replaces the citation of Theorem VI.3 in Flajolet and Sedgewick,
*Analytic Combinatorics*, in the article: instead of a contour outside the disc we use Cauchy's formula for the
derivative on the circle with radius `ρ (1 - 1/m)`.
-/

open Complex Set Metric Filter Topology MeasureTheory
open scoped Real Nat

namespace InfMat

/-- Taylor coefficient -/
noncomputable def tc (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ) : ℂ := iteratedDeriv n f z₀ / n !

/-! ### An integral -/

lemma norm_circle_sub_sq (r ρ t : ℝ) :
    ‖(r : ℂ) * cexp (t * I) - ρ‖ ^ 2 = (ρ - r) ^ 2 + 2 * r * ρ * (1 - Real.cos t) := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    ofReal_re, ofReal_im]
  have := Real.sin_sq_add_cos_sq t
  linear_combination r ^ 2 * this

lemma circle_lower {ρ r t : ℝ} (hρ : 0 < ρ) (hr : ρ / 2 ≤ r) (_hr' : r < ρ) (ht : |t| ≤ π) :
    min 1 (ρ / π) / 2 * ((ρ - r) + |t|) ≤ ‖(r : ℂ) * cexp (t * I) - ρ‖ := by
  have hπ := Real.pi_pos
  set c := min 1 (ρ / π) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c * π ≤ ρ := (le_div_iff₀ hπ).1 (min_le_right _ _)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_circle_sub_sq]
  have h1 := Real.cos_le_one_sub_mul_cos_sq ht
  have h2 : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by linarith
  have h3 : ρ ^ 2 * (2 / π ^ 2 * t ^ 2) ≤ 2 * r * ρ * (1 - Real.cos t) := by
    have : 0 ≤ 2 / π ^ 2 * t ^ 2 := by positivity
    have h4 : ρ ^ 2 ≤ 2 * r * ρ := by nlinarith
    exact mul_le_mul h4 h2 this (by nlinarith)
  have h5 : c ^ 2 * t ^ 2 ≤ ρ ^ 2 * (2 / π ^ 2 * t ^ 2) := by
    have h6 : c ^ 2 * π ^ 2 ≤ ρ ^ 2 := by rw [← mul_pow]; gcongr
    have h7 : ρ ^ 2 * (2 / π ^ 2 * t ^ 2) = 2 * (ρ ^ 2 / π ^ 2) * t ^ 2 := by ring
    rw [h7]
    have h8 : c ^ 2 ≤ ρ ^ 2 / π ^ 2 := (le_div_iff₀ (by positivity)).2 h6
    nlinarith [sq_nonneg t, sq_nonneg c]
  have h9 : (c / 2 * ((ρ - r) + |t|)) ^ 2 ≤ c ^ 2 * (ρ - r) ^ 2 + c ^ 2 * t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg ((ρ - r) - |t|)),
      mul_nonneg (sq_nonneg c) (sq_nonneg ((ρ - r) + |t|))]
  have h10 : c ^ 2 * (ρ - r) ^ 2 ≤ (ρ - r) ^ 2 := by
    have : c ^ 2 ≤ 1 := pow_le_one₀ hc0.le hc1
    nlinarith [sq_nonneg (ρ - r)]
  linarith

lemma integral_half {δ μ : ℝ} (hδ : 0 < δ) (hμ : 1 < μ) :
    ∫ t in (0 : ℝ)..π, (δ + t) ^ (-μ) ≤ δ ^ (1 - μ) / (μ - 1) := by
  have h1 : ∫ t in (0 : ℝ)..π, (δ + t) ^ (-μ) = ∫ t in (δ + 0)..(δ + π), t ^ (-μ) :=
    intervalIntegral.integral_comp_add_left (fun t => t ^ (-μ)) δ
  have hπ := Real.pi_pos
  rw [h1, add_zero, integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
  · have h2 : 0 ≤ (δ + π) ^ (1 - μ) := by positivity
    have e : ((δ + π) ^ (-μ + 1) - δ ^ (-μ + 1)) / (-μ + 1) =
        (δ ^ (1 - μ) - (δ + π) ^ (1 - μ)) / (μ - 1) := by
      rw [show -μ + 1 = 1 - μ by ring, ← neg_sub μ 1, div_neg, ← neg_div, neg_sub]
    rw [e]
    have : 0 < μ - 1 := by linarith
    gcongr; linarith
  · rw [uIcc_of_le (by linarith)]
    exact fun h => absurd h.1 (not_le.2 hδ)

lemma integral_abs {δ μ : ℝ} (hδ : 0 < δ) (hμ : 1 < μ) :
    ∫ t in (-π)..π, (δ + |t|) ^ (-μ) ≤ 2 * (δ ^ (1 - μ) / (μ - 1)) := by
  have hc : Continuous fun t : ℝ => (δ + |t|) ^ (-μ) :=
    (continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by
      change _ + |t| ≠ 0; exact (add_pos_of_pos_of_nonneg hδ (abs_nonneg t)).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _)]
  have h1 : ∫ t in (0 : ℝ)..π, (δ + |t|) ^ (-μ) = ∫ t in (0 : ℝ)..π, (δ + t) ^ (-μ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le Real.pi_pos.le] at ht
    simp only [abs_of_nonneg ht.1]
  have h2 : ∫ t in (-π)..0, (δ + |t|) ^ (-μ) = ∫ t in (0 : ℝ)..π, (δ + |t|) ^ (-μ) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) fun t : ℝ => (δ + |t|) ^ (-μ)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [h2, h1]
  linarith [integral_half hδ hμ]

/-- The integral of `|z - P|^{-μ}` over the circle `|z| = r`, `r < ρ = |P|`, `μ > 1`. -/
lemma integral_circle {P : ℂ} (hP : P ≠ 0) {μ : ℝ} (hμ : 1 < μ) : ∃ C, 0 ≤ C ∧ ∀ r, ‖P‖ / 2 ≤ r →
    r < ‖P‖ → ∫ θ in (0 : ℝ)..2 * π, ‖circleMap 0 r θ - P‖ ^ (-μ) ≤ C * (‖P‖ - r) ^ (1 - μ) := by
  set ρ := ‖P‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP
  have hπ := Real.pi_pos
  set c := min 1 (ρ / π) / 2 with hc
  have hc0 : 0 < c := by have : 0 < min 1 (ρ / π) := lt_min one_pos (by positivity)
                         positivity
  have hμ1 : 0 < μ - 1 := by linarith
  refine ⟨c ^ (-μ) * (2 / (μ - 1)), by positivity, fun r h1 h2 => ?_⟩
  have hδ : 0 < ρ - r := by linarith
  set f : ℝ → ℝ := fun t => ‖(r : ℂ) * cexp (t * I) - ρ‖ ^ (-μ) with hf
  have hne : ∀ t : ℝ, ‖(r : ℂ) * cexp (t * I) - ρ‖ ≠ 0 := by
    intro t h
    have h3 := norm_circle_sub_sq r ρ t
    rw [h] at h3
    have h4 := Real.cos_le_one t
    have : 0 ≤ 2 * r * ρ * (1 - Real.cos t) := mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  have hcf : Continuous f :=
    (by fun_prop : Continuous fun t : ℝ => ‖(r : ℂ) * cexp (t * I) - ρ‖).rpow_const fun t => Or.inl (hne t)
  have hper : Function.Periodic f (2 * π) := by
    intro t
    simp only [hf]
    congr 3
    push_cast
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
  have e1 : ∀ θ : ℝ, ‖circleMap 0 r θ - P‖ ^ (-μ) = f (θ - P.arg) := by
    intro θ
    have e : circleMap 0 r θ - P = cexp (P.arg * I) * ((r : ℂ) * cexp (((θ - P.arg : ℝ) : ℂ) * I) - ρ) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I P]
      rw [circleMap_zero, mul_sub, mul_left_comm, ← exp_add]
      rw [show (P.arg : ℂ) * I + ((θ - P.arg : ℝ) : ℂ) * I = θ * I by push_cast; ring, ← hρ]
      ring
    rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  simp_rw [e1]
  have e2 : ∫ θ in (0 : ℝ)..2 * π, f (θ - P.arg) = ∫ t in (-π)..π, f t := by
    rw [intervalIntegral.integral_comp_sub_right f]
    have := hper.intervalIntegral_add_eq (0 - P.arg) (-π)
    rw [show 0 - P.arg + 2 * π = 2 * π - P.arg by ring, show -π + 2 * π = π by ring] at this
    exact this
  rw [e2]
  have hc2 : Continuous fun t : ℝ => c ^ (-μ) * ((ρ - r) + |t|) ^ (-μ) :=
    continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun t =>
      Or.inl (by
      change _ + |t| ≠ 0; exact (add_pos_of_pos_of_nonneg hδ (abs_nonneg t)).ne'))
  calc ∫ t in (-π)..π, f t ≤ ∫ t in (-π)..π, c ^ (-μ) * ((ρ - r) + |t|) ^ (-μ) := by
        refine intervalIntegral.integral_mono_on (by linarith) (hcf.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) fun t ht => ?_
        have h3 := circle_lower hρ0 h1 h2 (abs_le.2 ht)
        rw [← Real.mul_rpow hc0.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = c ^ (-μ) * ∫ t in (-π)..π, ((ρ - r) + |t|) ^ (-μ) := intervalIntegral.integral_const_mul _ _
    _ ≤ c ^ (-μ) * (2 * ((ρ - r) ^ (1 - μ) / (μ - 1))) := by
        gcongr; exact integral_abs hδ hμ
    _ = _ := by ring

/-! ### Derivatives near a singular point -/

/-- a neighborhood of the disc `|w| < |P|` near its boundary point `P`, without a segment on the ray from `P`
to infinity -/
def NN (P : ℂ) (r₀ : ℝ) : Set ℂ := {w | ‖w - P‖ < r₀ ∧ 1 - w / P ∈ slitPlane}

lemma re_pos_of_norm_lt {P z : ℂ} (h : ‖z‖ < ‖P‖) : 0 < (1 - z / P).re := by
  have hP : 0 < ‖P‖ := (norm_nonneg _).trans_lt h
  have h1 : ‖z / P‖ < 1 := by rw [norm_div, div_lt_one hP]; exact h
  have := (abs_le.1 (abs_re_le_norm (z / P))).2
  rw [sub_re, one_re]; linarith

lemma isOpen_NN (P : ℂ) (r₀ : ℝ) : IsOpen (NN P r₀) :=
  (isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖w - P‖) continuous_const).inter
    (isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 - w / P))

lemma slit_add {ζ η : ℂ} (h : 0 < ζ.re) (h1 : ‖η‖ ≤ ‖ζ‖ / 2) : ζ + η ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h2, h3⟩ := hc
  rw [add_re] at h2
  rw [add_im] at h3
  have h4 : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h5 : ‖η‖ ^ 2 = η.re ^ 2 + η.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h6 : η.im = -ζ.im := by linarith
  rw [h6] at h5
  have h7 : ‖η‖ ^ 2 ≤ (‖ζ‖ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

/-- For `z` in the disc the ball around `z` with radius `|z - P| / 2` is in `NN`. -/
lemma ball_sub_NN {P z : ℂ} {r₀ : ℝ} (hz : ‖z‖ < ‖P‖) (hz0 : ‖z - P‖ < r₀ / 2) :
    closedBall z (‖z - P‖ / 2) ⊆ NN P r₀ := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hP : P ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hz)
  constructor
  · have := norm_sub_le_norm_sub_add_norm_sub w z P
    have := norm_nonneg (z - P)
    linarith
  · have e : 1 - w / P = (1 - z / P) + -((w - z) / P) := by field_simp; ring
    rw [e]
    refine slit_add (re_pos_of_norm_lt hz) ?_
    have e2 : 1 - z / P = -((z - P) / P) := by field_simp; ring
    rw [e2, norm_neg, norm_neg, norm_div, norm_div, div_right_comm]
    gcongr

/-- If `q = h + g` near `P`, `h` holomorphic at `P` and `g = O(|w-P|^σ)`, then the derivative of order
`k ≥ σ` is `O(|z - P|^{σ-k})`. -/
theorem deriv_bound {q h g : ℂ → ℂ} {P : ℂ} {σ r₀ C : ℝ} (hσ : 0 < σ) (hr₀ : 0 < r₀)
    (hh : AnalyticAt ℂ h P) (hg : DifferentiableOn ℂ g (NN P r₀))
    (hgC : ∀ w ∈ NN P r₀, ‖g w‖ ≤ C * ‖w - P‖ ^ σ)
    (hq : ∀ w, ‖w‖ < ‖P‖ → ‖w - P‖ < r₀ → q w = h w + g w) {k : ℕ} (hk : σ ≤ k) :
    ∃ A, 0 ≤ A ∧ ∃ ε > 0, ∀ z, ‖z‖ < ‖P‖ → ‖z - P‖ < ε →
      ‖iteratedDeriv k q z‖ ≤ A * ‖z - P‖ ^ (σ - k) := by
  have hdh : ContinuousAt (iteratedDeriv k h) P := by
    have : AnalyticAt ℂ (iteratedDeriv k h) P := by
      rw [iteratedDeriv_eq_iterate]; exact hh.iterated_deriv k
    exact this.continuousAt
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1
    ((hdh.norm.eventually (gt_mem_nhds (lt_add_one _))).and hh.eventually_analyticAt)
  set C' := max C 0 with hC'
  set H := ‖iteratedDeriv k h P‖ + 1 with hH
  have hH0 : 0 < H := by positivity
  refine ⟨H + k ! * (C' * (3 / 2) ^ σ) * 2 ^ k, by positivity, min 1 (min ε₁ (r₀ / 2)),
    by positivity, fun z hz hzε => ?_⟩
  have a1 := hzε.trans_le (min_le_left _ _)
  have a2 := hzε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a3 := hzε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hzP : z ≠ P := fun h => by rw [h] at hz; exact lt_irrefl _ hz
  set d := ‖z - P‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hzP)
  have hsub := ball_sub_NN hz a3
  have hzN : z ∈ NN P r₀ := hsub (mem_closedBall_self (by positivity))
  obtain ⟨b1, b2⟩ := h1 (show dist z P < ε₁ by rw [dist_eq_norm]; exact a2)
  have hga : AnalyticAt ℂ g z := hg.analyticAt ((isOpen_NN P r₀).mem_nhds hzN)
  have e1 : iteratedDeriv k q z = iteratedDeriv k h z + iteratedDeriv k g z := by
    have h2 : q =ᶠ[𝓝 z] h + g := by
      have h3 : ∀ᶠ w in 𝓝 z, ‖w‖ < ‖P‖ :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hz
      filter_upwards [h3, (isOpen_NN P r₀).mem_nhds hzN] with w c1 c2 using hq w c1 c2.1
    rw [h2.iteratedDeriv_eq, iteratedDeriv_add b2.contDiffAt hga.contDiffAt]
  have e2 : ‖iteratedDeriv k g z‖ ≤ k ! * (C' * (3 / 2 * d) ^ σ) / (d / 2) ^ k := by
    refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by positivity) ?_ fun w hw => ?_
    · refine (hg.mono ?_).diffContOnCl
      rw [closure_ball _ (by positivity)]; exact hsub
    · have hw1 := hsub (sphere_subset_closedBall hw)
      have hw2 : ‖w - P‖ ≤ 3 / 2 * d := by
        rw [mem_sphere, dist_eq_norm] at hw
        have := norm_sub_le_norm_sub_add_norm_sub w z P
        linarith
      calc ‖g w‖ ≤ C * ‖w - P‖ ^ σ := hgC w hw1
        _ ≤ C' * ‖w - P‖ ^ σ := by gcongr; exact le_max_left _ _
        _ ≤ C' * (3 / 2 * d) ^ σ := by gcongr
  have e3 : (k ! * (C' * (3 / 2 * d) ^ σ) / (d / 2) ^ k : ℝ) =
      k ! * (C' * (3 / 2) ^ σ) * 2 ^ k * d ^ (σ - k) := by
    rw [Real.mul_rpow (by norm_num) hd0.le, Real.rpow_sub hd0, Real.rpow_natCast, div_pow]
    field_simp
  have e4 : 1 ≤ d ^ (σ - k) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 a1.le (by linarith)
  rw [e1, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (b1.le.trans ?_) (e2.trans e3.le))
  exact le_mul_of_one_le_right hH0.le e4

/-! ### The coefficients -/

lemma one_sub_pow_inv_le {m j : ℕ} (hm : 2 ≤ m) (hj : j < m) :
    ((1 - 1 / (m : ℝ)) ^ j)⁻¹ ≤ Real.exp 1 := by
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hj1 : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have h1 : (0 : ℝ) < m - 1 := by linarith
  have e : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / (m - 1) := by field_simp; ring
  rw [← inv_pow, e]
  calc (1 + 1 / ((m : ℝ) - 1)) ^ j ≤ (Real.exp (1 / (m - 1))) ^ j := by
        gcongr; linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
    _ = Real.exp (j * (1 / (m - 1))) := (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp 1 := by
        rw [Real.exp_le_exp, mul_one_div, div_le_one h1]; linarith

/-- **Lemma 2 (3) of the article, general form.** -/
theorem coeff_bound {q : ℂ → ℂ} {P₁ P₂ : ℂ} (hP : P₁ ≠ 0) (hPP : ‖P₂‖ = ‖P₁‖) {σ A : ℝ} {k : ℕ}
    (hk : σ + 1 < k) (hq : DifferentiableOn ℂ q (ball 0 ‖P₁‖))
    (hA : ∀ z, ‖z‖ < ‖P₁‖ →
      ‖iteratedDeriv k q z‖ ≤ A * (‖z - P₁‖ ^ (σ - k) + ‖z - P₂‖ ^ (σ - k))) (hσ : 0 ≤ σ) :
    ∃ C, ∀ m : ℕ, 1 ≤ m → ‖tc q 0 m‖ ≤ C * (‖P₁‖ ^ m)⁻¹ * (m : ℝ) ^ (-σ - 1) := by
  set ρ := ‖P₁‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hP
  have hP2 : P₂ ≠ 0 := norm_pos_iff.1 (by rw [hPP]; exact hρ0)
  have hπ := Real.pi_pos
  have hμ : 1 < (k : ℝ) - σ := by linarith
  obtain ⟨C₁, hC₁, h1⟩ := integral_circle hP hμ
  obtain ⟨C₂, hC₂, h2⟩ := integral_circle hP2 hμ
  rw [hPP] at h2
  rw [← hρ] at h1
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    exact_mod_cast this
  have hA0 : 0 ≤ A := by
    have h3 := (norm_nonneg _).trans (hA 0 (by simpa using hρ0))
    rw [zero_sub, zero_sub, norm_neg, norm_neg, hPP, ← hρ] at h3
    exact nonneg_of_mul_nonneg_left h3 (by positivity)
  set D := 2 ^ k * (Real.exp 1 * (A * ((C₁ + C₂) * ρ ^ (1 - ((k : ℝ) - σ))))) * ρ ^ k with hD
  -- the estimate for big `m`
  have big : ∀ m : ℕ, 2 * k ≤ m → ‖tc q 0 m‖ ≤ D * (ρ ^ m)⁻¹ * (m : ℝ) ^ (-σ - 1) := by
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + k := ⟨m - k, by omega⟩
    set m := j + k with hmdef
    have hm2 : 2 ≤ m := by omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    set r := ρ * (1 - 1 / m) with hr
    have hmi : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2'
    have hr1 : ρ / 2 ≤ r := by rw [hr]; nlinarith
    have hr2 : ρ - r = ρ / m := by rw [hr]; ring
    have hr3 : r < ρ := by have : 0 < ρ / m := by positivity
                           linarith
    have hr0 : 0 < r := by linarith
    set Q := iteratedDeriv k q with hQ
    have hQd : DifferentiableOn ℂ Q (ball 0 ρ) := by
      intro z hz
      have : AnalyticAt ℂ Q z := by
        rw [hQ, iteratedDeriv_eq_iterate]
        exact (hq.analyticAt (isOpen_ball.mem_nhds hz)).iterated_deriv k
      exact this.differentiableAt.differentiableWithinAt
    have hQc : DiffContOnCl ℂ Q (ball 0 r) := by
      refine (hQd.mono ?_).diffContOnCl
      rw [closure_ball _ hr0.ne']; exact closedBall_subset_ball hr3
    have e1 : iteratedDeriv m q 0 = iteratedDeriv j Q 0 := by
      rw [hQ, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, hmdef,
        Function.iterate_add_apply]
    -- Cauchy's formula
    have e2 := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hr0 j hQc
    have hmem : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr0]
    have hci : Continuous fun θ : ℝ => ‖circleMap 0 r θ - P₁‖ ^ (σ - k) :=
      (by fun_prop : Continuous fun θ : ℝ => ‖circleMap 0 r θ - P₁‖).rpow_const fun θ => Or.inl (by
        intro h
        have := hmem θ
        rw [sub_eq_zero.1 (norm_eq_zero.1 h)] at this; linarith)
    have hci2 : Continuous fun θ : ℝ => ‖circleMap 0 r θ - P₂‖ ^ (σ - k) :=
      (by fun_prop : Continuous fun θ : ℝ => ‖circleMap 0 r θ - P₂‖).rpow_const fun θ => Or.inl (by
        intro h
        have := hmem θ
        rw [sub_eq_zero.1 (norm_eq_zero.1 h), hPP] at this; linarith)
    have e3 : ‖∮ z in C(0, r), (1 / (z - 0) ^ (j + 1)) • Q z‖ ≤
        (r ^ j)⁻¹ * (A * ((C₁ + C₂) * (ρ / m) ^ (1 - ((k : ℝ) - σ)))) := by
      rw [circleIntegral]
      calc _ ≤ ∫ θ in (0 : ℝ)..2 * π, (r ^ j)⁻¹ * (A * (‖circleMap 0 r θ - P₁‖ ^ (σ - k) +
              ‖circleMap 0 r θ - P₂‖ ^ (σ - k))) := by
            refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) ?_
              ((continuous_const.mul (continuous_const.mul (hci.add hci2))).intervalIntegrable _ _)
            refine Eventually.of_forall fun θ _ => ?_
            have h3 := hA (circleMap 0 r θ) (by rw [hmem]; exact hr3)
            rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, norm_I, mul_one, hmem, sub_zero,
              norm_div, norm_one, norm_pow, hmem]
            have e4 : r * (1 / r ^ (j + 1) * ‖Q (circleMap 0 r θ)‖) =
                (r ^ j)⁻¹ * ‖Q (circleMap 0 r θ)‖ := by rw [pow_succ]; field_simp
            rw [e4]
            gcongr
        _ = (r ^ j)⁻¹ * (A * ((∫ θ in (0 : ℝ)..2 * π, ‖circleMap 0 r θ - P₁‖ ^ (σ - k)) +
              ∫ θ in (0 : ℝ)..2 * π, ‖circleMap 0 r θ - P₂‖ ^ (σ - k))) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hci.intervalIntegrable _ _) (hci2.intervalIntegrable _ _)]
        _ ≤ _ := by
            have h3 := h1 r hr1 hr3
            have h4 := h2 r hr1 hr3
            rw [neg_sub, hr2] at h3 h4
            gcongr
            rw [add_mul]; exact add_le_add h3 h4
    -- the factorials
    have e5 : ‖iteratedDeriv j Q 0‖ ≤ j ! *
        ((r ^ j)⁻¹ * (A * ((C₁ + C₂) * (ρ / m) ^ (1 - ((k : ℝ) - σ))))) := by
      have h3 := congrArg norm e2
      rw [norm_smul, norm_div, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, norm_real,
        Real.norm_of_nonneg hπ.le, mul_one, RCLike.norm_natCast] at h3
      rw [h3] at e3
      have hj0 : (0 : ℝ) < j ! := by positivity
      have h4 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
      have h5 : ‖iteratedDeriv j Q 0‖ / j ! ≤ 2 * π / j ! * ‖iteratedDeriv j Q 0‖ := by
        rw [div_mul_eq_mul_div]
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) h4
      have h6 := h5.trans e3
      rwa [div_le_iff₀ hj0, mul_comm] at h6
    have e6 : (j ! : ℝ) / m ! ≤ 2 ^ k * ((m : ℝ) ^ k)⁻¹ := by
      have h3 : m ! = j ! * m.descFactorial k := by
        have := Nat.factorial_mul_descFactorial (show k ≤ m by omega)
        rw [show m - k = j by omega] at this; exact this.symm
      have h4 : ((m : ℝ) / 2) ^ k ≤ m.descFactorial k := by
        have h5 : ((m + 1 - k : ℕ) : ℝ) ^ k ≤ m.descFactorial k := by
          exact_mod_cast Nat.pow_sub_le_descFactorial m k
        refine le_trans ?_ h5
        gcongr
        have : m ≤ 2 * (m + 1 - k) := by omega
        have : (m : ℝ) ≤ 2 * ((m + 1 - k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hj0 : (0 : ℝ) < j ! := by positivity
      rw [h3, Nat.cast_mul, div_mul_eq_div_div, div_self hj0.ne', one_div]
      calc ((m.descFactorial k : ℝ))⁻¹ ≤ (((m : ℝ) / 2) ^ k)⁻¹ := by gcongr
        _ = _ := by rw [div_pow]; field_simp
    have e7 : (r ^ j)⁻¹ ≤ Real.exp 1 * (ρ ^ j)⁻¹ := by
      rw [hr, mul_pow, mul_inv, mul_comm]
      gcongr
      exact one_sub_pow_inv_le hm2 (by omega)
    have e8 : (ρ / m) ^ (1 - ((k : ℝ) - σ)) = ρ ^ (1 - ((k : ℝ) - σ)) * ((m : ℝ) ^ k * m ^ (-σ - 1)) := by
      rw [Real.div_rpow hρ0.le hm0.le, div_eq_mul_inv, ← Real.rpow_neg hm0.le, ← Real.rpow_natCast,
        ← Real.rpow_add hm0]
      congr 2; ring
    calc ‖tc q 0 m‖ = ‖iteratedDeriv j Q 0‖ / m ! := by
          rw [tc, norm_div, e1, RCLike.norm_natCast]
      _ ≤ (j ! * ((r ^ j)⁻¹ * (A * ((C₁ + C₂) * (ρ / m) ^ (1 - ((k : ℝ) - σ)))))) / m ! := by gcongr
      _ = (j ! / m !) * ((r ^ j)⁻¹ * (A * ((C₁ + C₂) * (ρ / m) ^ (1 - ((k : ℝ) - σ))))) := by ring
      _ ≤ (2 ^ k * ((m : ℝ) ^ k)⁻¹) * ((Real.exp 1 * (ρ ^ j)⁻¹) *
            (A * ((C₁ + C₂) * (ρ / m) ^ (1 - ((k : ℝ) - σ))))) := by gcongr
      _ = D * (ρ ^ m)⁻¹ * (m : ℝ) ^ (-σ - 1) := by
          rw [e8, hD, hmdef, pow_add ρ]
          have : ((j + k : ℕ) : ℝ) ^ k ≠ 0 := by positivity
          field_simp
  have hO : (fun m : ℕ => tc q 0 m) =O[atTop] fun m : ℕ => (ρ ^ m)⁻¹ * (m : ℝ) ^ (-σ - 1) := by
    refine Asymptotics.IsBigO.of_bound D ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with m hm
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact big m hm
  obtain ⟨C, -, hC⟩ := Asymptotics.bound_of_isBigO_nat_atTop hO
  refine ⟨C, fun m hm => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have := hC (x := m) (by positivity)
  rwa [Real.norm_of_nonneg (by positivity), ← mul_assoc] at this

end InfMat
