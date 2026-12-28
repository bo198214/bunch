import KneserLean.Defs
import KneserLean.Dynamics
import KneserLean.RiemannMapping

/-!
# Kneser's domain `W = e^{2πi α_p(Σ)} ∪ {0}`

`W` is open and connected, it is not `ℂ`, and it has no holes, in the sense that every zero-free
holomorphic function on it has a holomorphic logarithm.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

lemma WW_eq (b : ℝ) (p : ℂ) : WW b p = insert 0 (qq b p '' Str p) := rfl

lemma qq_mem_WW {b : ℝ} {p z : ℂ} (hz : z ∈ Str p) : qq b p z ∈ WW b p :=
  mem_insert_of_mem _ ⟨z, hz, rfl⟩

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
lemma differentiableAt_of_exp {L f : ℂ → ℂ} {w : ℂ} (hL : ContinuousAt L w)
    (hf : DifferentiableAt ℂ f w) (h : ∀ᶠ v in 𝓝 w, cexp (L v) = f v) : DifferentiableAt ℂ L w := by
  have hw : cexp (L w) = f w := h.self_of_nhds
  have hne : f w ≠ 0 := hw ▸ Complex.exp_ne_zero _
  have h1 : ∀ᶠ v in 𝓝 w, L v = L w + Complex.log (f v / f w) := by
    have h2 : ∀ᶠ v in 𝓝 w, ‖L v - L w‖ < π := by
      have := (hL.sub_const (L w)).norm
      exact this.eventually_lt_const (by simpa using Real.pi_pos)
    filter_upwards [h, h2] with v hv hv2
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hv2)
    rw [← hv, ← hw, ← Complex.exp_sub, Complex.log_exp h3.1 h3.2.le]; ring
  have h2 : DifferentiableAt ℂ (fun v => L w + Complex.log (f v / f w)) w := by
    refine ((hf.div_const _).clog ?_).const_add _
    rw [div_self hne]; exact one_mem_slitPlane
  exact h2.congr_of_eventuallyEq h1

/-- Continuous logarithms on convex open sets. -/
lemma exists_log_convex {S : Set ℂ} (hS : Convex ℝ S) (hSo : IsOpen S) (hne : S.Nonempty)
    {g : ℂ → ℂ} (hg : ContinuousOn g S) (h0 : ∀ z ∈ S, g z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L S ∧ ∀ z ∈ S, cexp (L z) = g z := by
  have hsc : IsSimplyConnected S := by
    haveI := hS.contractibleSpace hne
    exact (SimplyConnectedSpace.ofContractible S : SimplyConnectedSpace S)
  obtain ⟨L, h1, h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hSo hg
    (by rintro ⟨z, hz, h⟩; exact h0 z hz h)
  exact ⟨L, h1, fun z hz => h2 hz⟩

/-- A continuous function with values in `2πi ℤ` on a preconnected set is constant. -/
lemma const_of_exp_eq_one {S : Set ℂ} (hS : IsPreconnected S) {D : ℂ → ℂ} (hD : ContinuousOn D S)
    (h : ∀ z ∈ S, cexp (D z) = 1) {a z : ℂ} (ha : a ∈ S) (hz : z ∈ S) : D z = D a := by
  have hi : ∀ z ∈ S, ∃ n : ℤ, (D z).im / (2 * π) = n ∧ D z = n * (2 * π * I) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h z hz)
    refine ⟨n, ?_, hn⟩
    rw [hn, div_eq_iff (by positivity)]; simp
  have h1 := int_const hS ((Complex.continuous_im.comp_continuousOn hD).div_const (2 * π))
    (fun z hz => (hi z hz).imp fun n hn => hn.1) ha hz
  obtain ⟨n, hn1, hn2⟩ := hi z hz
  obtain ⟨m, hm1, hm2⟩ := hi a ha
  simp only [Function.comp_apply] at h1
  rw [hn1, hm1] at h1
  have : n = m := by exact_mod_cast h1
  rw [hn2, hm2, this]

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

/-! ### Near the fixed point -/

/-- Near `p`, the function `log χ` takes all values in a left half-strip. -/
lemma exists_AA_eq {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, ∀ A : ℂ, A.re < R →
    |A.im + π / 2| ≤ p.im * Real.log b / 2 → ∃ z ∈ Str p, ‖z - p‖ < ε ∧ AA b p z = A := by
  have hG : ContinuousAt (GG b p) p :=
    (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
  have hy := B.y_pos
  have hyπ := B.im_lt
  set χ : ℂ → ℂ := fun z => (z - p) * cexp (GG b p z) with hχ
  have hst : HasStrictDerivAt χ 1 p := by
    have hGa : AnalyticAt ℂ (GG b p) p := B.GG_diffOn.analyticAt (isOpen_HH.mem_nhds B.p_mem)
    have ha : AnalyticAt ℂ χ p := by simp only [hχ]; fun_prop
    have h1 := ha.hasStrictDerivAt
    have h3 : HasDerivAt χ
        (1 * cexp (GG b p p) + (p - p) * (cexp (GG b p p) * deriv (GG b p) p)) p :=
      ((hasDerivAt_id p).sub_const p).mul hGa.differentiableAt.hasDerivAt.cexp
    rw [h3.deriv, B.GG_p] at h1
    simpa using h1
  set S : Set ℂ := {z | ‖z - p‖ < ε ∧ ‖GG b p z‖ < (π - p.im * Real.log b) / 2 ∧ 0 < z.im} with hS
  have hSn : S ∈ 𝓝 p := by
    have e1 : ∀ᶠ z in 𝓝 p, ‖z - p‖ < ε :=
      (continuousAt_id.sub_const p).norm.eventually_lt_const (by simpa using hε)
    have e2 : ∀ᶠ z in 𝓝 p, ‖GG b p z‖ < (π - p.im * Real.log b) / 2 :=
      hG.norm.eventually_lt_const (by
      change ‖GG b p p‖ < _
      rw [B.GG_p, norm_zero]; linarith)
    have e3 : ∀ᶠ z : ℂ in 𝓝 p, 0 < z.im :=
      Complex.continuous_im.continuousAt.eventually_const_lt B.im_pos
    exact e1.and (e2.and e3)
  have himg : χ '' S ∈ 𝓝 (0 : ℂ) := by
    have h0 : χ p = 0 := by simp [hχ]
    rw [← h0, ← hst.map_nhds_eq one_ne_zero]
    exact image_mem_map hSn
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨Real.log η, fun A hA him => ?_⟩
  have hmem : cexp A ∈ ball (0 : ℂ) η := by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt hη).1 hA
  obtain ⟨z, ⟨hz1, hz2, hz3⟩, hz⟩ := hball hmem
  have hzp : z - p = cexp (A - GG b p z) := by
    rw [Complex.exp_sub, ← hz]; exact (mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)).symm
  have h1 := abs_lt.1 ((Complex.abs_im_le_norm (GG b p z)).trans_lt hz2)
  have h2 := abs_le.1 him
  have h3 : -π < (A - GG b p z).im ∧ (A - GG b p z).im < 0 := by
    rw [Complex.sub_im]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨z, ⟨hz3, ?_⟩, hz1, ?_⟩
  · have h4 := congrArg Complex.im hzp
    rw [Complex.exp_im, Complex.sub_im] at h4
    have h5 := mul_neg_of_pos_of_neg (Real.exp_pos (A - GG b p z).re)
      (Real.sin_neg_of_neg_of_neg_pi_lt h3.2 h3.1)
    linarith
  · rw [AA, hzp, Complex.log_exp h3.1 (by linarith [h3.2, Real.pi_pos])]; ring

/-- Near `p`, the function `q` takes all small nonzero values. -/
lemma exists_qq_eq {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ v : ℂ, v ≠ 0 → ‖v‖ < η →
    ∃ z ∈ Str p, ‖z - p‖ < ε ∧ qq b p z = v := by
  obtain ⟨R, hR⟩ := B.exists_AA_eq hε
  have hy := B.y_pos
  have hl := B.ll_ne
  have hlim := B.ll_im
  set l := ll b p with hldef
  set y := p.im * Real.log b with hydef
  set H := (2 * π * |l.re| / y + |R| + 1) / y with hH
  refine ⟨Real.exp (-(2 * π * H)), Real.exp_pos _, fun v hv hvη => ?_⟩
  have hlog : Real.log ‖v‖ < -(2 * π * H) :=
    (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hv)).2 hvη
  set a₀ : ℂ := Complex.log v / (2 * π * I) with ha₀
  have ha₀e : 2 * π * I * a₀ = Complex.log v := mul_div_cancel₀ _ Complex.two_pi_I_ne_zero
  have ha₀im : H < a₀.im := by
    have h1 := congrArg Complex.re ha₀e
    rw [Complex.log_re] at h1
    have h2 : (2 * π * I * a₀).re = -(2 * π * a₀.im) := by simp
    rw [h2] at h1
    have h3 : 2 * π * H < 2 * π * a₀.im := by linarith
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hy (a₀ * l).im (-(π / 2) - y / 2)
  set a : ℂ := a₀ + n with hadef
  have haim : a.im = a₀.im := by simp [hadef]
  have hAim : (a * l).im = (a₀ * l).im + n • y := by
    rw [hadef, add_mul, Complex.add_im]
    congr 1
    rw [← hlim]; simp
  have hA1 : |(a * l).im + π / 2| ≤ y / 2 := by
    rw [hAim, abs_le]
    constructor <;> linarith [hn.1, hn.2]
  have hAre : (a * l).re < R := by
    have e1 : (a * l).im = a.re * y + a.im * l.re := by rw [Complex.mul_im, hlim]
    have e2 : (a * l).re = a.re * l.re - a.im * y := by rw [Complex.mul_re, hlim]
    have e3 : (a * l).re * y = (a * l).im * l.re - a.im * (l.re ^ 2 + y ^ 2) := by
      rw [e1, e2]; ring
    have h1 : |(a * l).im| ≤ 2 * π := by
      have := abs_le.1 hA1
      have hyπ := B.im_lt
      rw [abs_le]
      constructor <;> linarith [this.1, this.2, Real.pi_pos]
    have h2 : (a * l).im * l.re ≤ 2 * π * |l.re| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    have hH0 : 0 < H := by positivity
    have h3 : H * y ^ 2 ≤ a.im * (l.re ^ 2 + y ^ 2) := by
      rw [haim]
      have : 0 ≤ l.re ^ 2 := sq_nonneg _
      nlinarith [mul_pos hy hy]
    have h4 : H * y ^ 2 = 2 * π * |l.re| + (|R| + 1) * y := by rw [hH]; field_simp; ring
    have h5 : (a * l).re * y < R * y := by
      have : -(|R| + 1) * y < R * y := by
        have := neg_abs_le R
        nlinarith
      linarith
    exact lt_of_mul_lt_mul_right h5 hy.le
  obtain ⟨z, hz, hz1, hz2⟩ := hR _ hAre hA1
  refine ⟨z, hz, hz1, ?_⟩
  rw [B.qq_eq, hz2, ← hldef, mul_div_cancel_right₀ _ hl, hadef, mul_add, Complex.exp_add, ha₀e,
    Complex.exp_log hv]
  have : cexp (2 * π * I * (n : ℂ)) = 1 := by
    rw [mul_comm]; exact Complex.exp_int_mul_two_pi_mul_I n
  rw [this, mul_one]

lemma norm_qq (z : ℂ) : ‖qq b p z‖ = Real.exp (-(2 * π * (AA b p z / ll b p).im)) := by
  rw [B.qq_eq, Complex.norm_exp]; congr 1; simp

/-- `q(z) → 0` for `z → p` in `Σ`. -/
lemma qq_small {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ z ∈ Str p, ‖z - p‖ < ε → ‖qq b p z‖ < η := by
  have hG : ContinuousAt (GG b p) p :=
    (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
  have hy := B.y_pos
  have hlim := B.ll_im
  set l := ll b p with hldef
  set y := p.im * Real.log b with hydef
  have hN : 0 < Complex.normSq l := Complex.normSq_pos.2 B.ll_ne
  set H := |Real.log η| + 1 with hH
  -- it suffices that `log |z-p|` is small enough
  set T := -(((π + 1) * |l.re| + H * Complex.normSq l) / y + 1) with hT
  have e1 : ∀ᶠ z in 𝓝 p, ‖GG b p z‖ < 1 := hG.norm.eventually_lt_const (by simp [B.GG_p])
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 e1
  refine ⟨min ε₁ (Real.exp T), lt_min hε₁ (Real.exp_pos _), fun z hz hzp => ?_⟩
  have hzp1 := hzp.trans_le (min_le_left _ _)
  have hzp2 := hzp.trans_le (min_le_right _ _)
  have h2 := h1 z (by rwa [mem_ball, dist_eq_norm])
  have h3 := abs_le.1 ((Complex.abs_im_le_norm (GG b p z)).trans h2.le)
  have h4 := abs_le.1 ((Complex.abs_re_le_norm (GG b p z)).trans h2.le)
  have h5 := B.log_im_Str hz
  have h6 : (Complex.log (z - p)).re < T := by
    rw [Complex.log_re]
    exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 (B.ne_p_of_Str hz)))).2 hzp2
  have hre : (AA b p z).re < T + 1 := by rw [AA, Complex.add_re]; linarith [h4.2]
  have him : |(AA b p z).im| ≤ π + 1 := by
    rw [AA, Complex.add_im, abs_le]
    constructor <;> linarith [h3.1, h3.2, h5.1, h5.2, Real.pi_pos]
  have h7 : H < (AA b p z / l).im := by
    have e : (AA b p z / l).im = ((AA b p z).im * l.re - (AA b p z).re * y) / Complex.normSq l := by
      rw [Complex.div_im, hlim]; ring
    rw [e, lt_div_iff₀ hN]
    have h8 : -((π + 1) * |l.re|) ≤ (AA b p z).im * l.re := by
      have : |(AA b p z).im * l.re| ≤ (π + 1) * |l.re| := by rw [abs_mul]; gcongr
      linarith [neg_abs_le ((AA b p z).im * l.re)]
    have h9 : (T + 1) * y = -((π + 1) * |l.re| + H * Complex.normSq l) := by
      rw [hT]; field_simp; ring
    have h10 : (AA b p z).re * y < (T + 1) * y := mul_lt_mul_of_pos_right hre hy
    linarith
  rw [B.norm_qq, ← Real.lt_log_iff_exp_lt hη, ← hldef]
  have h8 : H ≤ 2 * π * H := by
    have : 0 < H := by positivity
    nlinarith [Real.pi_gt_three]
  have h9 : 2 * π * H < 2 * π * (AA b p z / l).im := by gcongr
  linarith [neg_abs_le (Real.log η)]

/-! ### `W` is open and connected -/

/-- `q` is an open map on `Σ`. -/
lemma nhds_le_map_qq {z : ℂ} (hz : z ∈ Str p) : 𝓝 (qq b p z) ≤ map (qq b p) (𝓝 z) := by
  have ha : AnalyticOnNhd ℂ (qq b p) (Str p) := B.qq_diffOn.analyticOnNhd (isOpen_Str p)
  refine ((ha z hz).eventually_constant_or_nhds_le_map_nhds).resolve_left fun h => ?_
  have hc : EqOn (qq b p) (fun _ => qq b p z) (Str p) :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_Str p).isPreconnected hz h
  obtain ⟨η, hη, h1⟩ := B.exists_qq_eq one_pos
  have hq := norm_pos_iff.2 (B.qq_ne_zero z)
  set r := min (η / 2) (‖qq b p z‖ / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨w, hw, -, hw2⟩ := h1 (r : ℂ) (by exact_mod_cast hr0.ne')
    (by rw [hrn]; exact (min_le_left _ _).trans_lt (by linarith))
  have h3 := hc hw
  simp only at h3
  rw [hw2] at h3
  have h4 := congrArg norm h3
  rw [hrn] at h4
  have := min_le_right (η / 2) (‖qq b p z‖ / 2)
  linarith

lemma Str_nonempty : (Str p).Nonempty := by
  refine ⟨(p.im / 2 : ℝ) * I, ?_⟩
  have := B.im_pos
  constructor <;> simp <;> linarith

theorem isOpen_WW : IsOpen (WW b p) := by
  rw [isOpen_iff_mem_nhds]
  intro v hv
  rcases hv with rfl | ⟨z, hz, rfl⟩
  · obtain ⟨η, hη, h⟩ := B.exists_qq_eq one_pos
    refine Filter.mem_of_superset (ball_mem_nhds _ hη) fun v hv => ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · exact mem_insert _ _
    · obtain ⟨z, hz, -, rfl⟩ := h v hv0 (by simpa using hv)
      exact qq_mem_WW hz
  · have h1 : qq b p '' Str p ∈ 𝓝 (qq b p z) :=
      B.nhds_le_map_qq hz (image_mem_map ((isOpen_Str p).mem_nhds hz))
    exact Filter.mem_of_superset h1 (subset_insert _ _)

theorem isPreconnected_WW : IsPreconnected (WW b p) := by
  have h1 : IsPreconnected (qq b p '' Str p) :=
    (convex_Str p).isPreconnected.image _ B.qq_diffOn.continuousOn
  refine h1.subset_closure (subset_insert _ _) ?_
  rw [WW_eq, insert_subset_iff]
  refine ⟨?_, subset_closure⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, h⟩ := B.exists_qq_eq one_pos
  set r := min (η / 2) (ε / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  obtain ⟨w, hw, -, hw2⟩ := h (r : ℂ) (by exact_mod_cast hr0.ne')
    (by rw [hrn]; exact (min_le_left _ _).trans_lt (by linarith))
  refine ⟨_, ⟨w, hw, hw2⟩, ?_⟩
  rw [dist_eq_norm, zero_sub, norm_neg, hrn]
  exact (min_le_right _ _).trans_lt (by linarith)

/-! ### `W` has no holes -/

/-- The part of `Σ` that `b^z` maps into `Σ` is connected. -/
lemma isPreconnected_step : IsPreconnected (Str p ∩ ex b ⁻¹' Str p) := by
  have hL := B.L_pos
  have hd := B.im_pos
  set S := Str p ∩ ex b ⁻¹' Str p with hS
  -- going to the left stays inside
  have hleft : ∀ z ∈ S, ∀ x : ℝ, x ≤ z.re → (x : ℂ) + z.im * I ∈ S := by
    intro z hz x hx
    have h1 : (x : ℂ) + z.im * I ∈ Str p := by
      have := hz.1
      constructor <;> simp [this.1, this.2]
    refine ⟨h1, (B.ex_Str h1).1, ?_⟩
    have h2 : (ex b z).im < p.im := hz.2.2
    have h3 : 0 < (ex b z).im := hz.2.1
    rw [B.ex_im] at h2 h3 ⊢
    have h4 : 0 < Real.sin (z.im * Real.log b) := (pos_iff_pos_of_mul_pos h3).1 (Real.exp_pos _)
    refine lt_of_le_of_lt ?_ h2
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add]
    gcongr
  -- far to the left the whole strip belongs to `S`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, Real.exp (x₀ * Real.log b) < p.im :=
    ⟨(Real.log p.im - 1) / Real.log b, by
      rw [div_mul_cancel₀ _ hL.ne']
      calc _ < Real.exp (Real.log p.im) := Real.exp_lt_exp.2 (by linarith)
        _ = _ := Real.exp_log hd⟩
  set S₀ := {z : ℂ | z.re ≤ x₀} ∩ Str p with hS₀
  have hS₀c : IsPreconnected S₀ :=
    ((convex_halfSpace_re_le x₀).inter (convex_Str p)).isPreconnected
  have hS₀S : S₀ ⊆ S := by
    intro z hz
    refine ⟨hz.2, (B.ex_Str hz.2).1, ?_⟩
    have h1 : z.re ≤ x₀ := hz.1
    refine lt_of_le_of_lt ((le_abs_self _).trans (Complex.abs_im_le_norm _)) ?_
    rw [B.norm_ex]
    refine lt_of_le_of_lt ?_ hx₀
    gcongr
  -- the base point
  set z₀ : ℂ := (x₀ : ℂ) + (p.im / 2 : ℝ) * I with hz₀
  have hz₀m : z₀ ∈ S₀ := by
    refine ⟨by simp [hz₀], ?_, ?_⟩ <;> simp [hz₀] <;> linarith
  refine isPreconnected_of_forall z₀ fun z hz => ?_
  set s : Set ℂ := (fun x : ℝ => (x : ℂ) + z.im * I) '' Iic z.re with hs
  have hsc : IsPreconnected s := isPreconnected_Iic.image _ (by fun_prop)
  have hsS : s ⊆ S := by rintro _ ⟨x, hx, rfl⟩; exact hleft z hz x hx
  have hzs : z ∈ s := ⟨z.re, mem_Iic.2 le_rfl, by simp [Complex.re_add_im]⟩
  set m : ℂ := ((min z.re x₀ : ℝ) : ℂ) + z.im * I with hm
  have hms : m ∈ s := ⟨min z.re x₀, mem_Iic.2 (min_le_left _ _), rfl⟩
  have hmS₀ : m ∈ S₀ := ⟨by simp [hm], (hsS hms).1⟩
  exact ⟨S₀ ∪ s, union_subset hS₀S hsS, Or.inl hz₀m, Or.inr hzs,
    IsPreconnected.union m hmS₀ hms hS₀c hsc⟩

/-- **`W` has no holes.** -/
theorem log_WW (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (WW b p)) (hf0 : ∀ v ∈ WW b p, f v ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (WW b p) ∧ ∀ v ∈ WW b p, cexp (g v) = f v := by
  classical
  have hWo := B.isOpen_WW
  -- a logarithm of `f ∘ q` on `Σ`
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_log_convex (convex_Str p) (isOpen_Str p) B.Str_nonempty
    (g := fun z => f (qq b p z))
    (hf.continuousOn.comp B.qq_diffOn.continuousOn fun z hz => qq_mem_WW hz)
    fun z hz => hf0 _ (qq_mem_WW hz)
  -- a logarithm of `f` near `0`
  obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hWo 0 (mem_insert _ _)
  obtain ⟨l₀, hl₀c, hl₀⟩ := exists_log_convex (convex_ball (0 : ℂ) η₀) isOpen_ball
    ⟨0, mem_ball_self hη₀⟩ (hf.continuousOn.mono hball) fun z hz => hf0 _ (hball hz)
  obtain ⟨ε, hε, hsmall⟩ := B.qq_small hη₀
  set S : Set ℂ := Str p ∩ ball p ε with hS
  have hSc : IsPreconnected S := ((convex_Str p).inter (convex_ball p ε)).isPreconnected
  have hSq : ∀ z ∈ S, qq b p z ∈ ball (0 : ℂ) η₀ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hsmall z hz.1 (by simpa [dist_eq_norm] using hz.2)
  have hconst : ∀ z ∈ S, ∀ a ∈ S, Λ z - l₀ (qq b p z) = Λ a - l₀ (qq b p a) := by
    intro z hz a ha
    refine const_of_exp_eq_one (D := fun z => Λ z - l₀ (qq b p z)) hSc ?_ ?_ ha hz
    · exact (hΛc.mono inter_subset_left).sub
        (hl₀c.comp (B.qq_diffOn.continuousOn.mono inter_subset_left) hSq)
    · intro z hz
      rw [Complex.exp_sub, hΛ z hz.1, hl₀ _ (hSq z hz)]
      exact div_self (hf0 _ (qq_mem_WW hz.1))
  -- a pair `z₁`, `b^z₁` near `p`
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z ∈ S, ex b z ∈ S := by
    obtain ⟨R, hR⟩ := B.exists_AA_eq hε
    have hy := B.y_pos
    set l := ll b p with hl
    have hlim : l.im = p.im * Real.log b := B.ll_im
    set A : ℂ := ((R - |l.re| - 1 : ℝ) : ℂ) + (-(π / 2) - p.im * Real.log b / 2 : ℝ) * I with hA
    have hAre : A.re = R - |l.re| - 1 := by simp [hA]
    have hAim : A.im = -(π / 2) - p.im * Real.log b / 2 := by simp [hA]
    obtain ⟨z, hz, hz1, hz2⟩ := hR A (by rw [hAre]; linarith [abs_nonneg l.re])
      (by rw [hAim, abs_le]; constructor <;> linarith)
    obtain ⟨w, hw, hw1, hw2⟩ := hR (A + l)
      (by rw [Complex.add_re, hAre]; linarith [le_abs_self l.re])
      (by rw [Complex.add_im, hAim, hlim, abs_le]; constructor <;> linarith)
    have h1 := (B.orbit_of_AA hw hz (n := 1) (by rw [hw2, hz2, hl]; simp)).1
    have h2 : lg b w = z := h1
    have h3 : ex b z = w := by rw [← h2, B.ex_lg (ne_zero_of_HH (Str_sub hw))]
    refine ⟨z, ⟨hz, by simpa [dist_eq_norm] using hz1⟩, ?_⟩
    rw [h3]
    exact ⟨hw, by simpa [dist_eq_norm] using hw1⟩
  -- `Λ` is invariant
  have hinv : ∀ z ∈ Str p, ex b z ∈ Str p → Λ (ex b z) = Λ z := by
    intro z hz hz'
    have h1 := const_of_exp_eq_one (D := fun z => Λ (ex b z) - Λ z) B.isPreconnected_step
      ((hΛc.comp (continuous_ex b).continuousOn fun z (hz : z ∈ Str p ∩ ex b ⁻¹' Str p) => hz.2).sub (hΛc.mono inter_subset_left))
      (by
        intro z hz
        rw [Complex.exp_sub, hΛ _ hz.2, hΛ _ hz.1, B.qq_ex hz.1]
        exact div_self (hf0 _ (qq_mem_WW hz.1)))
      (a := z₁) (z := z) ⟨hz₁.1, hz₁'.1⟩ ⟨hz, hz'⟩
    have h2 := hconst _ hz₁' _ hz₁
    rw [B.qq_ex hz₁.1] at h2
    have h3 : Λ (ex b z₁) = Λ z₁ := sub_left_injective h2
    simp only [h3, sub_self] at h1
    exact sub_eq_zero.1 h1
  have horb : ∀ n z w, Orb b p n z w → Λ w = Λ z := by
    intro n z w h
    have : ∀ j ≤ n, Λ ((ex b)^[j] z) = Λ z := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have h1 := h.2 (j + 1) hj
        rw [Function.iterate_succ_apply'] at h1 ⊢
        rw [hinv _ (h.2 j (by omega)) h1, ih (by omega)]
    rw [← h.1]; exact this n le_rfl
  have hfib : ∀ z ∈ Str p, ∀ w ∈ Str p, qq b p z = qq b p w → Λ z = Λ w := by
    intro z hz w hw h
    obtain ⟨n, h | h⟩ := B.orb_of_qq hz hw h
    · exact (horb n _ _ h).symm
    · exact horb n _ _ h
  -- the logarithm on `W`
  set C := Λ z₁ - l₀ (qq b p z₁) with hC
  let g : ℂ → ℂ := fun v => if h : ∃ z ∈ Str p, qq b p z = v then Λ h.choose else l₀ v + C
  have hgq : ∀ z ∈ Str p, g (qq b p z) = Λ z := by
    intro z hz
    have h : ∃ w ∈ Str p, qq b p w = qq b p z := ⟨z, hz, rfl⟩
    simp only [g]
    rw [dite_eq_left h]
    exact hfib _ h.choose_spec.1 _ hz h.choose_spec.2
  obtain ⟨η₁, hη₁, hsurj⟩ := B.exists_qq_eq hε
  have hg0 : ∀ v ∈ ball (0 : ℂ) η₁, g v = l₀ v + C := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp only [g]
      rw [dite_eq_right]
      rintro ⟨z, -, hz⟩
      exact B.qq_ne_zero z hz
    · obtain ⟨z, hz, hz1, rfl⟩ := hsurj v hv0 (by simpa using hv)
      rw [hgq z hz]
      have := hconst z ⟨hz, by simpa [dist_eq_norm] using hz1⟩ z₁ hz₁
      rw [← hC] at this
      linear_combination this
  have hexpC : cexp C = 1 := by
    rw [hC, Complex.exp_sub, hΛ z₁ hz₁.1, hl₀ _ (hSq z₁ hz₁)]
    exact div_self (hf0 _ (qq_mem_WW hz₁.1))
  have hexp : ∀ v ∈ WW b p, cexp (g v) = f v := by
    intro v hv
    rcases hv with rfl | ⟨z, hz, rfl⟩
    · rw [hg0 0 (mem_ball_self hη₁), Complex.exp_add, hexpC, mul_one, hl₀ 0 (mem_ball_self hη₀)]
    · exact (congrArg cexp (hgq z hz)).trans (hΛ z hz)
  have hcont : ∀ v ∈ WW b p, ContinuousAt g v := by
    intro v hv
    rcases hv with rfl | ⟨z, hz, rfl⟩
    · have h1 : ContinuousAt (fun v => l₀ v + C) 0 :=
        (hl₀c.continuousAt (ball_mem_nhds _ hη₀)).add_const C
      exact h1.congr (eventually_of_mem (ball_mem_nhds _ hη₁) fun v hv => (hg0 v hv).symm)
    · change Tendsto g (𝓝 (qq b p z)) (𝓝 (g (qq b p z)))
      refine Tendsto.mono_left ?_ (B.nhds_le_map_qq hz)
      rw [tendsto_map'_iff]
      exact (hΛc.continuousAt ((isOpen_Str p).mem_nhds hz)).congr
        (eventually_of_mem ((isOpen_Str p).mem_nhds hz) fun w hw => (hgq w hw).symm)
  exact ⟨g, fun v hv => (differentiableAt_of_exp (hcont v hv)
    (hf.differentiableAt (hWo.mem_nhds hv))
    (eventually_of_mem (hWo.mem_nhds hv) hexp)).differentiableWithinAt, hexp⟩

/-! ### Behaviour at the real axis -/

/-- `q(z)` leaves every compact subset of `W` when `z ∈ Σ` tends to a real point. -/
theorem leave_compact {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ WW b p) (x : ℝ) :
    ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ Str p, qq b p z ∉ K := by
  have hloc : ∀ v ∈ K, ∃ t ∈ 𝓝[K] v, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ Str p, qq b p z ∉ t := by
    intro v hv
    rcases hKW hv with rfl | ⟨w, hw, rfl⟩
    · obtain ⟨V, hV, V', hV', h⟩ := B.separate (w₀ := p) (Or.inr rfl) x
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV'
      obtain ⟨η, hη, hs⟩ := B.exists_qq_eq hε
      refine ⟨ball 0 η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη), V, hV, fun z hz hq => ?_⟩
      obtain ⟨w, hw, hw1, hw2⟩ := hs _ (B.qq_ne_zero z) (by simpa using hq)
      exact h z hz w ⟨hεV (by simpa [dist_eq_norm] using hw1), hw⟩ hw2.symm
    · obtain ⟨V, hV, V', hV', h⟩ := B.separate (Or.inl hw) x
      refine ⟨qq b p '' (V' ∩ Str p), mem_nhdsWithin_of_mem_nhds (B.nhds_le_map_qq hw
        (image_mem_map (inter_mem hV' ((isOpen_Str p).mem_nhds hw)))), V, hV, ?_⟩
      rintro z hz ⟨w', hw', hq⟩
      exact h z hz w' hw' hq.symm
  refine hK.induction_on (p := fun s => ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ Str p, qq b p z ∉ s)
    ⟨univ, univ_mem, fun _ _ h => h⟩ ?_ ?_ hloc
  · rintro s t hst ⟨V, hV, h⟩
    exact ⟨V, hV, fun z hz hq => h z hz (hst hq)⟩
  · rintro s t ⟨V, hV, h⟩ ⟨V', hV', h'⟩
    refine ⟨V ∩ V', inter_mem hV hV', fun z hz hq => ?_⟩
    rcases hq with hq | hq
    · exact h z ⟨hz.1.1, hz.2⟩ hq
    · exact h' z ⟨hz.1.2, hz.2⟩ hq

/-- `q` is bounded near the real point `1/b`. -/
lemma qq_bounded : ∃ x : ℝ, ∃ R : ℝ, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ Str p, ‖qq b p z‖ ≤ R := by
  have hL := B.L_pos
  have hb : 0 < b := one_pos.trans B.one_lt
  set x : ℝ := b⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hslit : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx0
  have hlx : lg b (x : ℂ) = -1 := by
    rw [lg, ← Complex.ofReal_log hx0.le, hx, Real.log_inv]
    push_cast
    rw [neg_div, div_self B.L_ne]
  set ξ : ℂ := (π / Real.log b : ℝ) * I with hξ
  have hξim : ξ.im = π / Real.log b := by simp [hξ]
  have hξH : ξ ∈ HH := by rw [mem_HH, hξim]; positivity
  have hξp : ξ - p ≠ 0 := by
    intro h
    have h1 := congrArg Complex.im (sub_eq_zero.1 h)
    rw [hξim, div_eq_iff hL.ne'] at h1
    exact B.im_lt.ne h1.symm
  have ht1 : Tendsto (lg b) (𝓝[Str p] (x : ℂ)) (𝓝[{z | 0 ≤ z.im}] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (B.lg_diff hslit).continuousAt.tendsto
      rw [hlx] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (B.lg_mem (Str_sub hz)).le
  have ht2 : Tendsto (lg b) (𝓝[{z | 0 ≤ z.im}] (-1)) (𝓝 ξ) := by
    have h1 := (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).tendsto.div_const (Real.log b : ℂ)
    rw [Complex.log_neg_one] at h1
    have : (π : ℂ) * I / (Real.log b : ℂ) = ξ := by rw [hξ]; push_cast; ring
    rw [this] at h1
    exact h1
  have ht : Tendsto (fun z => (lg b)^[2] z) (𝓝[Str p] (x : ℂ)) (𝓝 ξ) := ht2.comp ht1
  have hG := (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds hξH)).continuousAt.tendsto.comp ht
  have hlog : Tendsto (fun z => Real.log ‖(lg b)^[2] z - p‖) (𝓝[Str p] (x : ℂ))
      (𝓝 (Real.log ‖ξ - p‖)) :=
    ((ht.sub_const p).norm).log (norm_ne_zero_iff.2 hξp)
  have e1 := hG.norm.eventually_lt_const (lt_add_one _)
  have e2 := (hlog.abs).eventually_lt_const (lt_add_one _)
  set C1 := ‖GG b p ξ‖ + 1
  set C2 := |Real.log ‖ξ - p‖| + 1
  set C := C2 + 3 * π + 2 * ‖ll b p‖ + C1 with hC
  have e3 : ∀ᶠ z in 𝓝[Str p] (x : ℂ), ‖qq b p z‖ ≤ Real.exp (2 * π * (C / ‖ll b p‖)) := by
    filter_upwards [e1, e2, self_mem_nhdsWithin] with z h1 h2 hz
    have hzH := Str_sub hz
    have h3 := B.exp_lift hzH (B.ne_p_of_Str hz) 2
    have h4 : (B.lift z 2).re = Real.log ‖(lg b)^[2] z - p‖ := by
      rw [← h3, Complex.norm_exp, Real.log_exp]
    have h5 := B.lift_im_succ hzH 0
    have h6 := B.lift_im_succ hzH 1
    have h7 := B.log_im_Str hz
    rw [B.lift_zero] at h5
    simp only [zero_add, Nat.reduceAdd] at h5 h6
    have h8 : |(B.lift z 2).im| ≤ 3 * π := by
      rw [abs_le]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, Real.pi_pos]
    have h9 : ‖B.lift z 2‖ ≤ C2 + 3 * π := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [h4]
      exact add_le_add h2.le h8
    have h10 : AA b p z = B.lift z 2 + 2 * ll b p + GG b p ((lg b)^[2] z) := by
      rw [lift]; push_cast; ring
    have h11 : ‖AA b p z‖ ≤ C := by
      rw [h10, hC]
      refine (norm_add₃_le).trans ?_
      have : ‖2 * ll b p‖ = 2 * ‖ll b p‖ := by rw [norm_mul]; simp
      rw [this]
      exact add_le_add (add_le_add h9 le_rfl) h1.le
    have hl : 0 < ‖ll b p‖ := norm_pos_iff.2 B.ll_ne
    rw [B.norm_qq, Real.exp_le_exp]
    have h12 : -(AA b p z / ll b p).im ≤ C / ‖ll b p‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans ?_)
      rw [norm_div]; gcongr
    have := mul_le_mul_of_nonneg_left h12 Real.two_pi_pos.le
    linarith
  obtain ⟨V, hV, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 e3
  exact ⟨x, _, V, hV, fun z hz => h hz⟩

lemma exists_mem_Str {x : ℝ} {V : Set ℂ} (hV : V ∈ 𝓝 (x : ℂ)) : ∃ z, z ∈ V ∩ Str p := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hV
  have hd := B.im_pos
  have h0 : 0 < min (ε / 2) (p.im / 2) := lt_min (by positivity) (by positivity)
  refine ⟨x + (min (ε / 2) (p.im / 2) : ℝ) * I, h ?_, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  · simpa using h0
  · have := min_le_right (ε / 2) (p.im / 2)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add]
    linarith

theorem WW_ne_univ : WW b p ≠ univ := by
  intro h
  obtain ⟨x, R, V, hV, hR⟩ := B.qq_bounded
  obtain ⟨V', hV', h'⟩ := B.leave_compact (isCompact_closedBall (0 : ℂ) R)
    (by rw [h]; exact subset_univ _) x
  obtain ⟨z, hz⟩ := B.exists_mem_Str (inter_mem hV hV')
  exact h' z ⟨hz.1.2, hz.2⟩ (by simpa using hR z ⟨hz.1.1, hz.2⟩)

end Base
end Levenstein
