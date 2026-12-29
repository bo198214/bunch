import InfiniteMatrices.MinimalNorm.Orbit
import InfiniteMatrices.MinimalNorm.Coeff

/-!
# Fox's singular part, and Kneser's function near the fixed points

* `SS b p`: the function `s` of the article, with the logarithmic singularities at `p` and `p̄`.
* `qs b p Φ = Φ - s` on the disc (`q*` in the article).
* `near_form`: the representation of `Φ` near `p`.
* `near_p`: near `p` the function `q*` is the sum of a function that is holomorphic at `p` and a function
  `O(|z - p|^σ)`, also a little outside of the disc.
* `coeff_qs`: the coefficients of `q*` are `O(ρ^{-m} m^{-σ-1})`.
* `coeff_PS`: the coefficients of `Φ` are `O(ρ^{-m} m^{-1})`.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

variable {b : ℝ} {p : ℂ}

/-- `σ = Re (2πi / log λ)`, see `sig_eq` -/
noncomputable def sig (b : ℝ) (p : ℂ) : ℝ := 2 * π * (ll b p).im / normSq (ll b p)

lemma sig_eq (b : ℝ) (p : ℂ) : sig b p = (2 * π * I / ll b p).re := by
  rw [sig, div_re]; simp

/-- the branch of `log (P - z)` on the disc `|z| < |P|` that is `log P` at `0` -/
noncomputable def logD (P z : ℂ) : ℂ := log P + log (1 - z / P)

/-- `s(z) = log (p - z) / log λ + log (p̄ - z) / conj (log λ)` -/
noncomputable def SS (b : ℝ) (p z : ℂ) : ℂ := logD p z / ll b p + logD (conj p) z / conj (ll b p)

/-- `q* = Φ - s` -/
noncomputable def qs (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (z : ℂ) : ℂ := PS b p Φ z - SS b p z

/-- the size of `e^{2πi w / l}` -/
lemma norm_exp_div (l w : ℂ) : ‖cexp (2 * π * I * (w / l))‖ =
    Real.exp (2 * π * l.im / normSq l * w.re - 2 * π * l.re / normSq l * w.im) := by
  rw [norm_exp]
  congr 1
  have : (2 * π * I * (w / l)).re = -(2 * π * (w / l).im) := by simp
  rw [this, div_im]; ring

lemma norm_exp_div_le (l w : ℂ) : ‖cexp (2 * π * I * (w / l))‖ ≤
    Real.exp (2 * π * l.im / normSq l * w.re) * Real.exp (|2 * π * l.re / normSq l| * |w.im|) := by
  rw [norm_exp_div, ← Real.exp_add, Real.exp_le_exp, ← abs_mul]
  linarith [neg_abs_le (2 * π * l.re / normSq l * w.im)]

lemma le_norm_exp_div (l w : ℂ) :
    Real.exp (2 * π * l.im / normSq l * w.re) * Real.exp (-(|2 * π * l.re / normSq l| * |w.im|)) ≤
      ‖cexp (2 * π * I * (w / l))‖ := by
  rw [norm_exp_div, ← Real.exp_add, Real.exp_le_exp, ← abs_mul]
  linarith [le_abs_self (2 * π * l.re / normSq l * w.im)]

lemma re_pos_of_DD {P z : ℂ} (hP : P ≠ 0) (h : ‖z‖ ≤ ‖P‖) (hz : z ≠ P) : 0 < (1 - z / P).re := by
  have hP' := norm_pos_iff.2 hP
  have h1 : ‖z / P‖ ≤ 1 := by rw [norm_div]; exact (div_le_one hP').2 h
  have h2 := (abs_le.1 (abs_re_le_norm (z / P))).2
  rw [sub_re, one_re]
  refine lt_of_le_of_ne (by linarith) fun h3 => hz ?_
  have h4 : (z / P).re = 1 := by linarith
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq_eq, h4] at h5
  have h6 : (z / P).im = 0 := by nlinarith [sq_nonneg (z / P).im]
  have h7 : z / P = 1 := Complex.ext h4 h6
  rwa [div_eq_one_iff_eq hP] at h7

lemma logD_an {P z : ℂ} (h : 1 - z / P ∈ slitPlane) : AnalyticAt ℂ (logD P) z := by
  have h1 : AnalyticAt ℂ (fun z => 1 - z / P) z :=
    analyticAt_const.sub (analyticAt_id.div_const)
  exact analyticAt_const.add (h1.clog h)

lemma exp_logD {P z : ℂ} (hP : P ≠ 0) (h : 1 - z / P ≠ 0) : cexp (logD P z) = P - z := by
  rw [logD, exp_add, exp_log hP, exp_log h]; field_simp

/-- two logarithms of the same number whose imaginary parts differ by less than `2π` -/
lemma eq_of_exp_eq {x y : ℂ} (h : cexp x = cexp y) (h1 : |x.im - y.im| < 2 * π) : x = y := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  have h2 : x.im - y.im = n * (2 * π) := by rw [hn]; simp
  have hπ := Real.pi_pos
  rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
  have h3 : |(n : ℝ)| < 1 := by nlinarith
  have h4 : n = 0 := by
    rw [← Int.cast_abs] at h3
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hn, h4]; simp

lemma logD_im {P z : ℂ} (h : 0 < (1 - z / P).re) : |(logD P z).im - P.arg| < π / 2 := by
  rw [logD, add_im, log_im, log_im, add_sub_cancel_left]
  exact abs_arg_lt_pi_div_two_iff.2 (Or.inl h)

section
variable (B : Base b p)
include B

lemma arg_bounds : 0 < p.arg ∧ p.arg < π := arg_HH B.p_mem

lemma sig_pos : 0 < sig b p := by
  have h1 : 0 < (ll b p).im := by rw [B.ll_im]; exact B.y_pos
  have h2 : 0 < normSq (ll b p) := normSq_pos.2 B.ll_ne
  have := Real.pi_pos
  unfold sig; positivity

/-- On the disc below `p`, in particular on the real axis, `logD` is the principal logarithm. -/
lemma logD_eq {z : ℂ} (hz : ‖z‖ ≤ ‖p‖) (hi : z.im < p.im) : logD p z = log (p - z) := by
  have hne : z ≠ p := fun h => by rw [h] at hi; exact lt_irrefl _ hi
  have h1 := re_pos_of_DD B.p_ne hz hne
  have h2 : 1 - z / p ≠ 0 := fun h => by rw [h] at h1; simp at h1
  refine eq_of_exp_eq ?_ ?_
  · rw [exp_logD B.p_ne h2, exp_log (sub_ne_zero.2 hne.symm)]
  · have h3 := abs_lt.1 (logD_im h1)
    have h4 := arg_bounds B
    have h5 := arg_HH (z := p - z) (by rw [mem_HH, sub_im]; linarith)
    rw [log_im, abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

/-- the same with `z - p` instead of `p - z`, as in the regular Abel function -/
lemma log_sub_eq {z : ℂ} (hz : ‖z‖ ≤ ‖p‖) (hi : z.im < p.im) :
    log (z - p) = logD p z - π * I := by
  have hne : z ≠ p := fun h => by rw [h] at hi; exact lt_irrefl _ hi
  have h1 := re_pos_of_DD B.p_ne hz hne
  have h2 : 1 - z / p ≠ 0 := fun h => by rw [h] at h1; simp at h1
  refine eq_of_exp_eq ?_ ?_
  · rw [exp_sub, exp_logD B.p_ne h2, exp_log (sub_ne_zero.2 hne), exp_pi_mul_I]; ring
  · have h3 := abs_lt.1 (logD_im h1)
    have h4 := arg_bounds B
    have h5 := arg_HH (z := -(z - p)) (by rw [mem_HH, neg_im, sub_im]; linarith)
    have h6 : -π < (z - p).arg ∧ (z - p).arg < 0 :=
      ⟨neg_pi_lt_arg _, arg_neg_iff.2 (by rw [sub_im]; linarith)⟩
    have h7 : (logD p z - π * I).im = (logD p z).im - π := by simp
    rw [h7, log_im, abs_lt]
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h6.1, h6.2]

omit B in
lemma conj_div_conj (z : ℂ) : 1 - conj z / conj p = conj (1 - z / p) := by simp

lemma logD_conj {z : ℂ} (h : 1 - z / p ∈ slitPlane) : logD (conj p) (conj z) = conj (logD p z) := by
  rw [logD, logD, conj_div_conj, log_conj _ (slitPlane_arg_ne_pi h),
    log_conj _ (arg_bounds B).2.ne, map_add]

lemma conj_p_ne : conj p ≠ 0 := by simpa using B.p_ne

lemma SS_an {z : ℂ} (hz : z ∈ DD p) : AnalyticAt ℂ (SS b p) z := by
  have h1 := re_pos_of_DD B.p_ne hz.1 hz.2.1
  have h2 := re_pos_of_DD (conj_p_ne B) (by simpa using hz.1) hz.2.2
  exact ((logD_an (Or.inl h1)).div_const).add ((logD_an (Or.inl h2)).div_const)

lemma SS_conj {z : ℂ} (hz : z ∈ DD p) : SS b p (conj z) = conj (SS b p z) := by
  have h1 := re_pos_of_DD B.p_ne hz.1 hz.2.1
  have h2 := re_pos_of_DD B.p_ne (conj_mem_DD hz).1 (conj_mem_DD hz).2.1
  have e2 := logD_conj B (z := conj z) (Or.inl h2)
  rw [conj_conj] at e2
  rw [SS, SS, logD_conj B (Or.inl h1), e2]
  simp [add_comm]

lemma qs_an {Φ : ℂ → ℂ} (K : Kneser b p Φ) : AnalyticOnNhd ℂ (qs b p Φ) (DD p) := fun z hz =>
  (PS_an B K z hz).sub (SS_an B hz)

lemma qs_conj {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) :
    qs b p Φ (conj z) = conj (qs b p Φ z) := by
  rw [qs, qs, PS_conj B K hz, SS_conj B hz, map_sub]

omit B in
lemma mem_DD_of_lt {z : ℂ} (hz : ‖z‖ < ‖p‖) : z ∈ DD p :=
  ⟨hz.le, fun h => by rw [h] at hz; exact lt_irrefl _ hz,
    fun h => by rw [h, RCLike.norm_conj] at hz; exact lt_irrefl _ hz⟩

/-- the numerator of the regular Abel function `α_p = N / log λ` at `p`, continued a little outside of the disc -/
noncomputable def NF (b : ℝ) (p z : ℂ) : ℂ := logD p z - π * I + GG b p z

/-- `y = e^{2πi α_p}` -/
noncomputable def YF (b : ℝ) (p z : ℂ) : ℂ := cexp (2 * π * I * (NF b p z / ll b p))

/-- **Lemma 2 (2) of the article**: near `p` we have `Φ = α_p + u(e^{2πi α_p})`, and the right side is defined also a
little outside of the disc, where `e^{2πi α_p} = O(|z-p|^σ)`. -/
theorem near_form {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ ∃ C₀ > 0, ∀ η > 0,
    ∃ r₀ > 0, (∀ w ∈ NN p r₀, w ∈ HH ∧ DifferentiableAt ℂ (NF b p) w ∧ DifferentiableAt ℂ (YF b p) w ∧
      DifferentiableAt ℂ u (YF b p w) ∧
      ‖YF b p w‖ ≤ C₀ * ‖w - p‖ ^ sig b p ∧ ‖YF b p w‖ < η) ∧
    ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → PS b p Φ w = NF b p w / ll b p + u (YF b p w) := by
  obtain ⟨u, hu, hue⟩ := K.theta
  have hπ := Real.pi_pos
  have hd := B.im_pos
  have hσ := sig_pos B
  have h0W : WW b p ∈ 𝓝 (0 : ℂ) := K.isOpen_W.mem_nhds (mem_insert _ _)
  have hu0 := hu.differentiableAt h0W
  have hG : ContinuousAt (GG b p) p :=
    (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
  obtain ⟨ε, hε, hGε⟩ := Metric.eventually_nhds_iff.1
    ((hG.norm.eventually (gt_mem_nhds (show ‖GG b p p‖ < 1 by simp [B.GG_p]))).and
      (isOpen_HH.mem_nhds B.p_mem))
  -- the continued regular Abel function
  set N : ℂ → ℂ := NF b p with hN
  set Y : ℂ → ℂ := YF b p with hY
  set C₀ := Real.exp (sig b p) * Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * (3 * π + 1))
    with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨u, hu.analyticAt h0W, C₀, hC₀0, fun η' hη' => ?_⟩
  obtain ⟨η'', hη'', hηu'⟩ := Metric.eventually_nhds_iff.1 h0W
  obtain ⟨η, hη, hηη⟩ : ∃ η > 0, η ≤ η' ∧ η ≤ η'' := ⟨min η' η'', lt_min hη' hη'', min_le_left _ _, min_le_right _ _⟩
  have hηu : ∀ ⦃y : ℂ⦄, dist y 0 < η → y ∈ WW b p := fun y hy => hηu' (hy.trans_le hηη.2)
  obtain ⟨ε', hε', hε'η⟩ : ∃ ε' > 0, C₀ * ε' ^ sig b p < η := by
    have h1 : Tendsto (fun x : ℝ => C₀ * x ^ sig b p) (𝓝[>] 0) (𝓝 (C₀ * 0 ^ sig b p)) :=
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hσ.le)).tendsto.const_mul C₀).mono_left
        nhdsWithin_le_nhds
    rw [Real.zero_rpow hσ.ne', mul_zero] at h1
    obtain ⟨x, hx, hx'⟩ := ((h1.eventually (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  set r₀ := min ε ε' with hr₀
  have hr₀0 : 0 < r₀ := lt_min hε hε'
  have hGr : ∀ w, ‖w - p‖ < r₀ → ‖GG b p w‖ < 1 ∧ w ∈ HH := fun w hw =>
    hGε (by rw [dist_eq_norm]; exact hw.trans_le (min_le_left _ _))
  have hYn : ∀ w ∈ NN p r₀, ‖Y w‖ ≤ C₀ * ‖w - p‖ ^ sig b p := by
    intro w ⟨h1, h2⟩
    have hG1 := (hGr w h1).1
    have hne : w - p ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h, div_self B.p_ne, sub_self] at h2
      exact slitPlane_ne_zero h2 rfl
    have hw0 : 0 < ‖w - p‖ := norm_pos_iff.2 hne
    have e1 : (logD p w).re = Real.log ‖w - p‖ := by
      have := exp_logD B.p_ne (slitPlane_ne_zero h2)
      have h3 := congrArg (fun z => Real.log ‖z‖) this
      simp only [norm_exp, Real.log_exp] at h3
      rw [h3, norm_sub_rev]
    have e2 : (N w).re ≤ Real.log ‖w - p‖ + 1 := by
      have : (N w).re = Real.log ‖w - p‖ + (GG b p w).re := by simp [hN, NF, e1]
      rw [this]; linarith [(abs_le.1 (abs_re_le_norm (GG b p w))).2]
    have e3 : |(N w).im| ≤ 3 * π + 1 := by
      have : (N w).im = p.arg + (1 - w / p).arg - π + (GG b p w).im := by
        simp [hN, NF, logD, log_im]
      rw [this, abs_le]
      have a1 := arg_bounds B
      have a2 := abs_le.1 (abs_arg_le_pi (1 - w / p))
      have a3 := abs_le.1 (abs_im_le_norm (GG b p w))
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    refine (norm_exp_div_le _ _).trans ?_
    have e4 : ‖w - p‖ ^ sig b p = Real.exp (sig b p * Real.log ‖w - p‖) := by
      rw [Real.rpow_def_of_pos hw0, mul_comm]
    have e5 : sig b p * (N w).re ≤ sig b p + sig b p * Real.log ‖w - p‖ := by nlinarith
    calc Real.exp (sig b p * (N w).re) *
          Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * |(N w).im|)
        ≤ Real.exp (sig b p + sig b p * Real.log ‖w - p‖) *
          Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * (3 * π + 1)) := by gcongr
      _ = _ := by rw [hC₀, e4, Real.exp_add]; ring
  have hYη : ∀ w ∈ NN p r₀, ‖Y w‖ < η := fun w hw => (hYn w hw).trans_lt (by
    refine lt_of_le_of_lt ?_ hε'η
    gcongr
    exact hw.1.le.trans (min_le_right _ _))
  have hNd : ∀ w ∈ NN p r₀, DifferentiableAt ℂ N w := fun w hw =>
    show DifferentiableAt ℂ (fun z => logD p z - π * I + GG b p z) w from ((logD_an hw.2).differentiableAt.sub_const _).add
      (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds (hGr w hw.1).2))
  have hYd : ∀ w ∈ NN p r₀, DifferentiableAt ℂ Y w := fun w hw =>
    (((hNd w hw).div_const _).const_mul _).cexp
  have huY : ∀ w ∈ NN p r₀, DifferentiableAt ℂ (fun w => u (Y w)) w := fun w hw =>
    (hu.differentiableAt (K.isOpen_W.mem_nhds
      (hηu (by rw [dist_zero_right]; exact hYη w hw)))).comp w (hYd w hw)
  -- the formula for `Φ`
  have hform : ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → PS b p Φ w = N w / ll b p + u (Y w) := by
    set S : Set ℂ := ball 0 ‖p‖ ∩ ball p r₀ with hS
    have hSN : S ⊆ NN p r₀ := fun w hw =>
      ⟨by simpa [dist_eq_norm] using hw.2, Or.inl (re_pos_of_norm_lt (by simpa using hw.1))⟩
    have hSo : IsOpen S := isOpen_ball.inter isOpen_ball
    have ha1 : AnalyticOnNhd ℂ (PS b p Φ) S := fun w hw =>
      PS_an B K w (mem_DD_of_lt (by simpa using hw.1))
    have ha2 : AnalyticOnNhd ℂ (fun w => N w / ll b p + u (Y w)) S :=
      DifferentiableOn.analyticOnNhd (fun w hw =>
        (((hNd w (hSN hw)).div_const _).add (huY w (hSN hw))).differentiableWithinAt) hSo
    -- a point below `p`
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < min p.im r₀ := exists_between (lt_min hd hr₀0)
    have ht1 := ht.trans_le (min_le_left _ _)
    have ht2 := ht.trans_le (min_le_right _ _)
    set z₁ : ℂ := p - t * I with hz₁
    have him : z₁.im = p.im - t := by simp [hz₁]
    have hre : z₁.re = p.re := by simp [hz₁]
    have hz₁S : z₁ ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
        rw [norm_sq_eq, norm_sq_eq, him, hre]; nlinarith
      · rw [mem_ball, dist_eq_norm, hz₁, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_of_nonneg ht0.le]
        exact ht2
    have hz₁St : z₁ ∈ Str p := ⟨by rw [him]; linarith, by rw [him]; linarith⟩
    have hev : PS b p Φ =ᶠ[𝓝 z₁] fun w => N w / ll b p + u (Y w) := by
      filter_upwards [hSo.mem_nhds hz₁S, (isOpen_Str p).mem_nhds hz₁St] with w h1 h2
      have h3 : ‖w‖ < ‖p‖ := by simpa using h1.1
      have e1 : regularAbel b p w = N w / ll b p := by
        rw [regularAbel, log_sub_eq B h3.le h2.2]; rfl
      rw [PS_strip B K h3 (by rw [abs_of_pos h2.1]; exact h2.2), hue w h2, e1]; rfl
    have hconv : Convex ℝ S := (convex_ball _ _).inter (convex_ball _ _)
    intro w h1 h2
    exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconv.isPreconnected hz₁S hev
      ⟨by simpa using h1, by simpa [dist_eq_norm] using h2⟩
  exact ⟨r₀, hr₀0, fun w hw => ⟨(hGr w hw.1).2, hNd w hw, hYd w hw, hu.differentiableAt (K.isOpen_W.mem_nhds
    (hηu (by rw [dist_zero_right]; exact hYη w hw))), hYn w hw, (hYη w hw).trans_le hηη.1⟩, hform⟩

/-- Near `p` the function `q*` is a holomorphic function plus `u(e^{2πi α_p}) - u(0) = O(|z-p|^σ)`, and the latter is
defined also a little outside of the disc. -/
theorem near_p {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ h g : ℂ → ℂ, ∃ r₀ > 0, ∃ C, AnalyticAt ℂ h p ∧
    DifferentiableOn ℂ g (NN p r₀) ∧ (∀ w ∈ NN p r₀, ‖g w‖ ≤ C * ‖w - p‖ ^ sig b p) ∧
    ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → qs b p Φ w = h w + g w := by
  obtain ⟨u, hu, C₀, hC₀, hf⟩ := near_form B K
  obtain ⟨c, hc⟩ := hu.differentiableAt.isBigO_sub.bound
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff.1 hc
  obtain ⟨r₀, hr₀, hN, hform⟩ := hf η hη
  have hd := B.im_pos
  refine ⟨fun z => (GG b p z - π * I) / ll b p + u 0 - logD (conj p) z / conj (ll b p),
    fun z => u (YF b p z) - u 0, r₀, hr₀, c * C₀, ?_, ?_, ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (GG b p) p := B.GG_diffOn.analyticAt (isOpen_HH.mem_nhds B.p_mem)
    have h2 : 0 < (1 - p / conj p).re := re_pos_of_DD (conj_p_ne B) (by simp) fun h => by
      have := congrArg im h; simp at this; linarith
    exact (((h1.sub analyticAt_const).div_const).add analyticAt_const).sub
      ((logD_an (Or.inl h2)).div_const)
  · intro w hw
    obtain ⟨-, -, h1, h2, -⟩ := hN w hw
    exact ((h2.comp w h1).sub_const _).differentiableWithinAt
  · intro w hw
    obtain ⟨-, -, -, -, h3, h4⟩ := hN w hw
    have h1 := hηu (by rw [dist_zero_right]; exact h4)
    rw [sub_zero] at h1
    have hc0 : 0 ≤ c := by
      have h2 : 0 < ‖YF b p w‖ := norm_pos_iff.2 (exp_ne_zero _)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) h2
    calc _ ≤ c * ‖YF b p w‖ := h1
      _ ≤ c * (C₀ * ‖w - p‖ ^ sig b p) := by gcongr
      _ = _ := by ring
  · intro w h1 h2
    rw [qs, hform w h1 h2, SS, NF]
    ring

omit B in
lemma iteratedDeriv_conj_conj (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w => conj (f (conj w))) z = conj (iteratedDeriv k f (conj z)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have : iteratedDeriv k (fun w => conj (f (conj w))) = conj ∘ iteratedDeriv k f ∘ conj := funext ih
    rw [this, deriv_conj_conj]; simp

/-- A function on the closed disc with the symmetry `q(z̄) = conj q(z)` that is near `p` the sum of a function
holomorphic at `p` and of `O(|z - p|^σ)` has Taylor coefficients `O(ρ^{-m} m^{-σ-1})`. -/
theorem coeff_of_near {q : ℂ → ℂ} {σ : ℝ} (hσ : 0 < σ) (hqa : AnalyticOnNhd ℂ q (DD p))
    (hqc : ∀ {z : ℂ}, z ∈ DD p → q (conj z) = conj (q z))
    (hn : ∃ h g : ℂ → ℂ, ∃ r₀ > 0, ∃ C, AnalyticAt ℂ h p ∧
      DifferentiableOn ℂ g (NN p r₀) ∧ (∀ w ∈ NN p r₀, ‖g w‖ ≤ C * ‖w - p‖ ^ σ) ∧
      ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → q w = h w + g w) : ∃ C, ∀ m : ℕ, 1 ≤ m →
    ‖tc q 0 m‖ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-σ - 1) := by
  have hρ := rho_pos B
  obtain ⟨k, hk⟩ := exists_nat_gt (σ + 1)
  obtain ⟨h, g, r₀, hr₀, C, hh, hg, hgC, hq⟩ := hn
  obtain ⟨A, hA0, ε, hε, hA⟩ := deriv_bound hσ hr₀ hh hg hgC hq (k := k) (by linarith)
  set T : Set ℂ := closedBall 0 ‖p‖ \ (ball p ε ∪ ball (conj p) ε) with hT
  have hTc : IsCompact T := (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)
  have hTD : T ⊆ DD p := fun z hz => ⟨by simpa using hz.1,
    fun h => hz.2 (Or.inl (by rw [h]; exact mem_ball_self hε)),
    fun h => hz.2 (Or.inr (by rw [h]; exact mem_ball_self hε))⟩
  have hcont : ContinuousOn (iteratedDeriv k (q)) T := fun z hz => by
    have : AnalyticAt ℂ (iteratedDeriv k (q)) z := by
      rw [iteratedDeriv_eq_iterate]; exact (hqa z (hTD hz)).iterated_deriv k
    exact this.continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn hcont
  have hM' : ∀ z ∈ T, ‖iteratedDeriv k (q) z‖ ≤ |M| := fun z hz =>
    (hM z hz).trans (le_abs_self M)
  refine coeff_bound (P₂ := conj p) (A := A + |M| * (2 * ‖p‖) ^ (k - σ)) B.p_ne (by simp) hk
    (fun z hz => (hqa z (mem_DD_of_lt (by simpa using hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => ?_) hσ.le
  have hzD := mem_DD_of_lt hz
  have d1 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzD.2.1)
  have d2 : 0 < ‖z - conj p‖ := norm_pos_iff.2 (sub_ne_zero.2 hzD.2.2)
  have f1 : 0 ≤ ‖z - p‖ ^ (σ - k) := by positivity
  have f2 : 0 ≤ ‖z - conj p‖ ^ (σ - k) := by positivity
  have hM0 := abs_nonneg M
  have f3 : 0 ≤ |M| * (2 * ‖p‖) ^ (k - σ) := by positivity
  by_cases h1 : ‖z - p‖ < ε
  · have := hA z hz h1
    nlinarith [mul_nonneg f3 f1, mul_nonneg f3 f2, mul_nonneg hA0 f2]
  by_cases h2 : ‖z - conj p‖ < ε
  · have e1 : iteratedDeriv k (q) z = conj (iteratedDeriv k (q) (conj z)) := by
      rw [← iteratedDeriv_conj_conj]
      refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      rw [hqc (mem_DD_of_lt hw), conj_conj]
    have e2 : ‖conj z - p‖ = ‖z - conj p‖ := by
      rw [← RCLike.norm_conj, map_sub, conj_conj]
    have := hA (conj z) (by simpa using hz) (by rw [e2]; exact h2)
    rw [e2] at this
    rw [e1, RCLike.norm_conj]
    nlinarith [mul_nonneg f3 f1, mul_nonneg f3 f2, mul_nonneg hA0 f1]
  · have hzT : z ∈ T := ⟨by simpa using hz.le, by
      rintro (h | h)
      · exact h1 (by simpa [dist_eq_norm] using h)
      · exact h2 (by simpa [dist_eq_norm] using h)⟩
    have h3 := hM' z hzT
    have h4 : ‖z - p‖ ≤ 2 * ‖p‖ := by linarith [norm_sub_le z p]
    have h5 : (2 * ‖p‖) ^ (σ - k) ≤ ‖z - p‖ ^ (σ - k) :=
      Real.rpow_le_rpow_of_nonpos d1 h4 (by linarith)
    have h6 : (2 * ‖p‖) ^ ((k : ℝ) - σ) * (2 * ‖p‖) ^ (σ - k) = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    have h7 : |M| ≤ |M| * (2 * ‖p‖) ^ (k - σ) * ‖z - p‖ ^ (σ - k) := by
      calc |M| = |M| * ((2 * ‖p‖) ^ ((k : ℝ) - σ) * (2 * ‖p‖) ^ (σ - k)) := by rw [h6, mul_one]
        _ ≤ |M| * ((2 * ‖p‖) ^ ((k : ℝ) - σ) * ‖z - p‖ ^ (σ - k)) := by gcongr
        _ = _ := by ring
    nlinarith [mul_nonneg f3 f2, mul_nonneg hA0 f1, mul_nonneg hA0 f2]

/-- **Lemma 2 (3) of the article.** -/
theorem coeff_qs {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ C, ∀ m : ℕ, 1 ≤ m →
    ‖tc (qs b p Φ) 0 m‖ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-sig b p - 1) :=
  coeff_of_near B (sig_pos B) (qs_an B K) (qs_conj B K) (near_p B K)

omit B in
lemma deriv_logD {P z : ℂ} (hP : P ≠ 0) (h : 1 - z / P ∈ slitPlane) :
    HasDerivAt (logD P) (z - P)⁻¹ z := by
  have h1 : HasDerivAt (fun z => 1 - z / P) (-(1 / P)) z := by
    simpa using ((hasDerivAt_id z).div_const P).const_sub 1
  refine ((h1.clog h).const_add (log P)).congr_deriv ?_
  have h2 := slitPlane_ne_zero h
  have h3 : z - P ≠ 0 := fun h3 => h2 (by rw [sub_eq_zero.1 h3, div_self hP, sub_self])
  have h4 : 1 - z / P = -((z - P) / P) := by field_simp; ring
  rw [h4]; field_simp

/-- The coefficients of `s` are `O(ρ^{-m} m^{-1})`. -/
theorem coeff_SS : ∃ C, ∀ m : ℕ, 1 ≤ m →
    ‖tc (SS b p) 0 m‖ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-1 : ℝ) := by
  have hρ := rho_pos B
  have hd : ∀ z, ‖z‖ < ‖p‖ → iteratedDeriv 2 (SS b p) z =
      -((z - p) ^ 2)⁻¹ / ll b p + -((z - conj p) ^ 2)⁻¹ / conj (ll b p) := by
    intro z hz
    have hzD := mem_DD_of_lt hz
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have e1 : deriv (SS b p) =ᶠ[𝓝 z] fun w => (w - p)⁻¹ / ll b p + (w - conj p)⁻¹ / conj (ll b p) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      have hw : ‖w‖ < ‖p‖ := hw
      exact (((deriv_logD B.p_ne (Or.inl (re_pos_of_norm_lt hw))).div_const _).add
        ((deriv_logD (conj_p_ne B) (Or.inl (re_pos_of_norm_lt (by simpa using hw)))).div_const _)).deriv
    rw [e1.deriv_eq]
    have e2 : ∀ P : ℂ, z ≠ P → HasDerivAt (fun w => (w - P)⁻¹) (-((z - P) ^ 2)⁻¹) z := by
      intro P hP
      have := ((hasDerivAt_id z).sub_const P).inv (sub_ne_zero.2 hP)
      exact HasDerivAt.congr_deriv this (by simp [neg_div])
    exact (((e2 _ hzD.2.1).div_const _).add ((e2 _ hzD.2.2).div_const _)).deriv
  obtain ⟨C, hC⟩ := coeff_bound (q := SS b p) (P₂ := conj p) (σ := 0) (A := ‖ll b p‖⁻¹) (k := 2)
    B.p_ne (by simp) (by norm_num)
    (fun z hz => (SS_an B (mem_DD_of_lt (by simpa using hz))).differentiableAt.differentiableWithinAt)
    (fun z hz => by
      have e : ∀ w : ℂ, ‖w‖ ^ ((0 : ℝ) - (2 : ℕ)) = (‖w‖ ^ 2)⁻¹ := fun w => by
        rw [zero_sub, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      rw [hd z hz, e, e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [norm_div, norm_neg, norm_inv, norm_pow, RCLike.norm_conj]
      ring) le_rfl
  exact ⟨C, fun m hm => by simpa using hC m hm⟩

/-- The coefficients of Kneser's function are `O(ρ^{-m} m^{-1})`. -/
theorem coeff_PS {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ C, ∀ m : ℕ, 1 ≤ m →
    ‖tc (PS b p Φ) 0 m‖ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨C₁, h1⟩ := coeff_qs B K
  obtain ⟨C₂, h2⟩ := coeff_SS B
  have hρ := rho_pos B
  have h0 : (0 : ℂ) ∈ DD p := mem_DD_of_lt (by simpa using hρ)
  refine ⟨|C₁| + C₂, fun m hm => ?_⟩
  have e : tc (PS b p Φ) 0 m = tc (qs b p Φ) 0 m + tc (SS b p) 0 m := by
    have : PS b p Φ = qs b p Φ + SS b p := by ext z; simp [qs]
    rw [tc, tc, tc, ← add_div, this,
      iteratedDeriv_add (qs_an B K 0 h0).contDiffAt (SS_an B h0).contDiffAt]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : (m : ℝ) ^ (-sig b p - 1) ≤ (m : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [sig_pos B])
  rw [e, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h1 m hm).trans ?_) (h2 m hm))
  have := le_abs_self C₁
  gcongr

end
end InfMat
