/-
Two tools from complex analysis:
* a two-constants theorem for a disk and a real segment, deduced from Hadamard's three-lines
  theorem by the map `w ↦ T (2 + cosh w)`;
* a real analytic function extends to a holomorphic function near each point.
-/
import Mathlib

open Complex Set Filter Topology Metric

namespace NonAnalytic

lemma norm_cosh_le (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div]
  have h := norm_add_le (cexp w) (cexp (-w))
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]; linarith

/-- If `g` is holomorphic and bounded by `M` on a disk of radius `9T`, and bounded by `m` on the
real segment `[T, 3T]`, then `|g 0|² ≤ m M`. -/
theorem two_constants {g : ℂ → ℂ} {T R m M : ℝ} (hT : 0 < T) (hR : 9 * T < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hM : ∀ z : ℂ, ‖z‖ ≤ 9 * T → ‖g z‖ ≤ M)
    (hm : ∀ t : ℝ, T ≤ t → t ≤ 3 * T → ‖g t‖ ≤ m) : ‖g 0‖ ^ 2 ≤ m * M := by
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm T le_rfl (by linarith))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; linarith))
  set a := Real.arsinh (√3) with ha
  have hs : √3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have ha0 : 0 < a := Real.arsinh_pos_iff.2 (by positivity)
  have hca : Real.cosh a = 2 := by
    rw [ha, Real.cosh_arsinh, hs, show (1:ℝ) + 3 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc2 : Real.cosh (2 * a) = 7 := by
    rw [Real.cosh_two_mul, hca, ha, Real.sinh_arsinh, hs]; norm_num
  set φ : ℂ → ℂ := fun w => T * (2 + Complex.cosh w) with hφ
  have hφd : Differentiable ℂ φ :=
    ((differentiable_const _).add Complex.differentiable_cosh).const_mul _
  have hφn : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 * a → ‖φ w‖ ≤ 9 * T := by
    intro w h0 h1
    have h2 : Real.cosh w.re ≤ 7 := by
      rw [← hc2, Real.cosh_le_cosh, abs_of_nonneg h0, abs_of_nonneg (by linarith)]; exact h1
    calc ‖φ w‖ = T * ‖2 + Complex.cosh w‖ := by
          rw [hφ]; simp [abs_of_pos hT]
      _ ≤ T * (2 + 7) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add (by simp) ((norm_cosh_le w).trans h2))
      _ = 9 * T := by ring
  have hmaps : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 * a → φ w ∈ ball (0:ℂ) R := fun w h0 h1 =>
    mem_ball_zero_iff.2 ((hφn w h0 h1).trans_lt hR)
  have hgd : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 * a → DifferentiableAt ℂ (g ∘ φ) w := fun w h0 h1 =>
    ((hg _ (hmaps w h0 h1)).differentiableAt (isOpen_ball.mem_nhds (hmaps w h0 h1))).comp w (hφd w)
  have hu : (0:ℝ) < 2 * a := by linarith
  set w0 : ℂ := a + Real.pi * I with hw0
  have hre : w0.re = a := by simp [hw0]
  have hφ0 : φ w0 = 0 := by
    have : Complex.cosh w0 = -2 := by
      rw [hw0, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cosh, hca]; simp
    simp [hφ, this]
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := g ∘ φ) (z := w0)
    (a := m) (b := M) hu (by
      simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, hre, mem_Icc]
      constructor <;> linarith)
    (by
      refine DifferentiableOn.diffContOnCl fun w hw => ?_
      have h1 : w.re ∈ Icc 0 (2 * a) := by
        have h2 : closure (HadamardThreeLines.verticalStrip 0 (2 * a)) ⊆ re ⁻¹' Icc 0 (2 * a) :=
          closure_minimal (preimage_mono Ioo_subset_Icc_self)
            (isClosed_Icc.preimage Complex.continuous_re)
        exact h2 hw
      exact (hgd w h1.1 h1.2).differentiableWithinAt)
    (by
      refine ⟨M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hM _ (hφn w hw.1 hw.2))
    (by
      intro w hw
      have h0 : w.re = 0 := hw
      have h1 : φ w = ((T * (2 + Real.cos w.im) : ℝ) : ℂ) := by
        have : w = w.im * I := by apply Complex.ext <;> simp [h0]
        rw [hφ]; simp only
        rw [this, Complex.cosh_mul_I]; simp
      have h2 := Real.neg_one_le_cos w.im
      have h3 := Real.cos_le_one w.im
      simp only [Function.comp, h1]
      exact hm _ (by nlinarith) (by nlinarith))
    (by
      intro w hw
      have h0 : w.re = 2 * a := hw
      exact hM _ (hφn w (by linarith) h0.le))
  have he : (w0.re - 0) / (2 * a - 0) = 1 / 2 := by rw [hre]; field_simp; ring
  rw [he] at key
  simp only [Function.comp, hφ0] at key
  rw [show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at key
  calc ‖g 0‖ ^ 2 ≤ (√m * √M) ^ 2 := by gcongr
    _ = m * M := by rw [mul_pow, Real.sq_sqrt hm0, Real.sq_sqrt hM0]

/-- A real analytic function is near each point the restriction of a holomorphic function. -/
theorem exists_complexification {h : ℝ → ℝ} {x : ℝ} (hh : AnalyticAt ℝ h x) :
    ∃ (R : ℝ) (H : ℂ → ℂ), 0 < R ∧ DifferentiableOn ℂ H (ball (x:ℂ) R) ∧
      ∀ t : ℝ, |t - x| < R → H t = h t := by
  obtain ⟨p, r, hp⟩ := hh
  obtain ⟨R, hR0, hRr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hR0' : 0 < R := by exact_mod_cast hR0
  obtain ⟨C, hC0, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hRr.trans_le hp.r_le)
  set c : ℕ → ℂ := fun n => ((p.coeff n : ℝ) : ℂ) with hc
  set Q := FormalMultilinearSeries.ofScalars ℂ c with hQ
  have hrad : (R : ENNReal) ≤ Q.radius := by
    refine Q.le_radius_of_bound C fun n => ?_
    rw [hQ, FormalMultilinearSeries.ofScalars_norm]
    have : ‖c n‖ = ‖p n‖ := by simp [hc, p.norm_apply_eq_norm_coef]
    rw [this]; exact hC n
  have hQpos : 0 < Q.radius := hR0.trans_le hrad
  have hQs := Q.hasFPowerSeriesOnBall hQpos
  refine ⟨R, fun z => Q.sum (z - x), by exact_mod_cast hR0', ?_, ?_⟩
  · intro z hz
    have h1 : z - x ∈ Metric.eball (0:ℂ) Q.radius := by
      refine Metric.eball_subset_eball hrad ?_
      rw [Metric.eball_coe]; simpa [dist_eq_norm] using hz
    have h2 : DifferentiableAt ℂ Q.sum (z - x) := (hQs.analyticAt_of_mem h1).differentiableAt
    exact (h2.comp z (differentiableAt_id.sub_const _)).differentiableWithinAt
  · intro t ht
    have h1 : t - x ∈ Metric.eball (0:ℝ) r := by
      refine Metric.eball_subset_eball hRr.le ?_
      rw [Metric.eball_coe]; simpa [Real.dist_eq] using ht
    have h2 := hp.hasSum h1
    rw [add_sub_cancel] at h2
    have h3 : HasSum (fun n => c n * ((t:ℂ) - x) ^ n) (h t) := by
      have := Complex.hasSum_ofReal.2 h2
      refine this.congr_fun fun n => ?_
      simp [hc, mul_comm]
    have h4 : Q.sum ((t:ℂ) - x) = ∑' n, c n * ((t:ℂ) - x) ^ n := by
      rw [hQ]
      have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) c ((t:ℂ) - x)
      simpa [FormalMultilinearSeries.ofScalarsSum] using this
    simp only [h4, h3.tsum_eq]

end NonAnalytic
