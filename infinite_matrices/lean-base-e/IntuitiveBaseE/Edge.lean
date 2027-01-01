/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Basic

/-!
# The unit circle without the two fixed points

`Run s` is a sequence of real polynomials `p i` of degree at most `n i → ∞` with `p i (0) = 0` and
`p i (exp z) - p i (z) - η i = O(z ^ n i)`, which is bounded with the weight `|(w-u)(w-ū)|^(1/4)`.
We show that `(p i (exp (X w)) - p i (X w) - η i) / w ^ n i → 0` for `|w| ≤ 1`, `w ≠ u, ū`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

/-- Division by `w ^ n` of a function with a zero of order `n`. -/
theorem exists_div_pow {G : ℂ → ℂ} {n : ℕ} (hG : DiffContOnCl ℂ G (ball 0 1))
    (h0 : ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ ∀ᶠ w in 𝓝 (0 : ℂ), G w = w ^ n * k w) :
    ∃ c : ℂ → ℂ, DiffContOnCl ℂ c (ball 0 1) ∧ ∀ w, G w = w ^ n * c w := by
  obtain ⟨k, hk, he⟩ := h0
  let c : ℂ → ℂ := Function.update (fun w => G w / w ^ n) 0 (k 0)
  have hne {w : ℂ} (hw : w ≠ 0) : c w = G w / w ^ n := Function.update_of_ne hw _ _
  have h00 : c 0 = k 0 := Function.update_self _ _ _
  have hck : c =ᶠ[𝓝 0] k := by
    filter_upwards [he] with w hw
    by_cases h : w = 0
    · rw [h, h00]
    · rw [hne h, hw, mul_div_cancel_left₀ _ (pow_ne_zero _ h)]
  have hev {w : ℂ} (hw : w ≠ 0) : c =ᶠ[𝓝 w] fun w => G w / w ^ n :=
    (eventually_ne_nhds hw).mono fun _ h => hne h
  refine ⟨c, .mk_ball (fun w hw => ?_) (fun w hw => ?_), fun w => ?_⟩
  · by_cases h : w = 0
    · rw [h]
      exact (hk.differentiableAt.congr_of_eventuallyEq hck).differentiableWithinAt
    · have h1 : DifferentiableAt ℂ G w := hG.differentiableAt isOpen_ball hw
      exact ((h1.div (differentiableAt_id.pow n) (pow_ne_zero _ h)).congr_of_eventuallyEq
        (hev h)).differentiableWithinAt
  · by_cases h : w = 0
    · rw [h]
      exact (hk.continuousAt.congr hck.symm).continuousWithinAt
    · have h1 : ContinuousWithinAt G (closedBall 0 1) w := hG.continuousOn_ball w hw
      refine (h1.div (continuousWithinAt_id.pow n) (pow_ne_zero _ h)).congr_of_eventuallyEq
        ((hev h).filter_mono nhdsWithin_le_nhds) (hne h)
  · by_cases h : w = 0
    · rw [h, h00, he.self_of_nhds]
    · rw [hne h, mul_div_cancel₀ _ (pow_ne_zero _ h)]

/-- A polynomial on the exterior chart, divided by the power of its degree, in the variable
`v = 1/w`. -/
theorem exists_exterior {Y : ℂ → ℂ} (hY : ExteriorChart Y) {p : Polynomial ℂ} {n : ℕ}
    (hp : p.natDegree ≤ n) : ∃ H : ℂ → ℂ, DiffContOnCl ℂ H (ball 0 1) ∧
      ∀ w : ℂ, 1 ≤ ‖w‖ → p.eval (Y w) = w ^ n * H w⁻¹ := by
  obtain ⟨g, hg, hY⟩ := hY
  refine ⟨fun v => ∑ j ∈ Finset.range (n + 1), p.coeff j * (g v ^ j * v ^ (n - j)), ?_, ?_⟩
  · refine .mk_ball ?_ ?_
    · have := hg.differentiableOn
      fun_prop
    · have := hg.continuousOn_ball
      fun_prop
  · intro w hw
    have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum, hY w hw]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : w ^ n = w ^ j * w ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have h2 : w ^ (n - j) * w⁻¹ ^ (n - j) = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    rw [h1, mul_pow]
    linear_combination (-(p.coeff j * w ^ j * g w⁻¹ ^ j)) * h2

theorem add_three_pow (a b c : ℝ) : (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
  calc _ = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith

variable (s : WeldSystem)

/-- A bounded sequence of approximate solutions of Abel's equation. -/
structure Run where
  l : Ultrafilter ℕ
  n : ℕ → ℕ
  p : ℕ → Polynomial ℂ
  η : ℕ → ℝ
  η₀ : ℝ
  M : ℝ
  hn : Tendsto n l atTop
  hη : Tendsto η l (𝓝 η₀)
  small : ∀ i, |η i| ≤ 1
  deg : ∀ i, (p i).natDegree ≤ n i
  zero : ∀ i, (p i).eval 0 = 0
  real : ∀ i z, (p i).eval (conj z) = conj ((p i).eval z)
  eq : ∀ i, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), (p i).eval (exp z) - (p i).eval z - η i = z ^ n i * g z
  bd : ∀ i w, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖(p i).eval (s.X w)‖ ^ 4 ≤ M ∧
    ‖wt s w‖ * ‖(p i).eval (exp (s.X w))‖ ^ 4 ≤ M

namespace Run
variable {s} (t : Run s) {w b : ℂ} {i : ℕ}

abbrev f (i : ℕ) (z : ℂ) : ℂ := (t.p i).eval z

theorem f_diff (i : ℕ) : Differentiable ℂ (t.f i) := (t.p i).differentiable

theorem M_nonneg : 0 ≤ t.M := (by positivity : (0 : ℝ) ≤ _).trans (t.bd 0 0 (by simp)).1

theorem exists_res (i : ℕ) : ∃ c : ℂ → ℂ, DiffContOnCl ℂ c (ball 0 1) ∧
    ∀ w, t.f i (exp (s.X w)) - t.f i (s.X w) - t.η i = w ^ t.n i * c w := by
  apply exists_div_pow
  · exact (((t.f_diff i).comp Complex.differentiable_exp).comp_diffContOnCl s.charts.inside).sub
      ((t.f_diff i).comp_diffContOnCl s.charts.inside) |>.sub diffContOnCl_const
  · obtain ⟨g, hg, he⟩ := t.eq i
    have hX : AnalyticAt ℂ s.X 0 := (X_at (by simp)).1
    have h0 : s.X 0 = 0 := s.charts.zero
    have hd : ∀ᶠ w in 𝓝 (0 : ℂ), s.X w = w * dslope s.X 0 w := Eventually.of_forall fun w => by
      have h := sub_smul_dslope s.X 0 w
      rw [h0, sub_zero, sub_zero, smul_eq_mul] at h
      exact h.symm
    have hds : AnalyticAt ℂ (dslope s.X 0) 0 := by
      obtain ⟨P, hP⟩ := hX
      exact ⟨_, hP.has_fpower_series_dslope_fslope⟩
    refine ⟨fun w => dslope s.X 0 w ^ t.n i * g (s.X w), ?_, ?_⟩
    · exact (hds.pow _).mul (AnalyticAt.comp (by rwa [h0]) hX)
    · have hX0 := hX.continuousAt.tendsto
      rw [h0] at hX0
      have h := hX0.eventually he
      filter_upwards [h, hd] with w h1 h2
      rw [h1]
      nth_rw 1 [h2]
      rw [mul_pow, mul_assoc]

/-- `(f (exp (X w)) - f (X w) - η) / w ^ n` -/
def res (i : ℕ) : ℂ → ℂ := (t.exists_res i).choose

theorem res_diff (i : ℕ) : DiffContOnCl ℂ (t.res i) (ball 0 1) := (t.exists_res i).choose_spec.1

theorem res_eq (i : ℕ) (w : ℂ) :
    t.f i (exp (s.X w)) - t.f i (s.X w) - t.η i = w ^ t.n i * t.res i w :=
  (t.exists_res i).choose_spec.2 w

/-- `f (Y w) / w ^ n` -/
def ext (i : ℕ) (w : ℂ) : ℂ := t.f i (s.Y w) / w ^ t.n i

/-- The bound of the residual -/
def Cr : ℝ := 27 * (2 * t.M + 4)

theorem res_bd (i : ℕ) (hw : ‖w‖ ≤ 1) : ‖wt s w‖ * ‖t.res i w‖ ^ 4 ≤ t.Cr := by
  have hd : DiffContOnCl ℂ (fun w => wt s w * t.res i w ^ 4) (ball 0 1) := by
    have h1 : Differentiable ℂ (wt s) := fun w => (analyticAt_edgePoly s.δ w).differentiableAt
    have h2 : Differentiable ℂ (fun z : ℂ => z ^ 4) := by fun_prop
    exact h1.diffContOnCl.smul (h2.comp_diffContOnCl (t.res_diff i))
  have h := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := t.Cr) (fun v hv => ?_)
    (z := w) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hw)
  · rwa [norm_mul, norm_pow] at h
  have hv1 : ‖v‖ = 1 := by
    rw [frontier_ball _ one_ne_zero] at hv
    exact mem_sphere_zero_iff_norm.mp hv
  have he := congrArg norm (t.res_eq i v)
  rw [norm_mul, norm_pow, hv1, one_pow, one_mul] at he
  rw [norm_mul, norm_pow, ← he]
  obtain ⟨h1, h2⟩ := t.bd i v hv1.le
  have hη : ‖(t.η i : ℂ)‖ ≤ 1 := by rw [norm_real]; exact t.small i
  calc _ ≤ ‖wt s v‖ * (‖t.f i (exp (s.X v))‖ + ‖t.f i (s.X v)‖ + 1) ^ 4 := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hη)
    _ ≤ ‖wt s v‖ * (27 * (‖t.f i (exp (s.X v))‖ ^ 4 + ‖t.f i (s.X v)‖ ^ 4 + 1 ^ 4)) := by
        gcongr; exact add_three_pow _ _ _
    _ ≤ t.Cr := by
        have := wt_le (s := s) hv1.le
        rw [Cr]
        linarith

theorem contact (hb : ‖b‖ = 1) (h1 : b ≠ s.u) (h2 : b ≠ conj s.u) :
    ChartContact (core s) s.X s.Y b := s.charts.strict_match_circle s.strip b hb h1 h2

theorem ext_bd (i : ℕ) (hw : 1 ≤ ‖w‖) : ‖wt s w‖ * ‖t.ext i w‖ ^ 4 ≤ t.M * ‖w‖ ^ 2 := by
  obtain ⟨H, hH, he⟩ := exists_exterior s.charts.outside (t.deg i)
  have hrec {v : ℂ} (hv : v ≠ 0) : wt s v⁻¹ = v⁻¹ ^ 2 * ((1 - s.u * v) * (1 - conj s.u * v)) := by
    rw [wt, edgePoly]; field_simp
  have hext {v : ℂ} (hv : 1 ≤ ‖v‖) : t.ext i v = H v⁻¹ := by
    have h0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [ext, f, he v hv, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  have hd : DiffContOnCl ℂ (fun v => ((1 - s.u * v) * (1 - conj s.u * v)) * H v ^ 4) (ball 0 1) := by
    have h1 : Differentiable ℂ (fun v => (1 - s.u * v) * (1 - conj s.u * v)) := by fun_prop
    have h2 : Differentiable ℂ (fun z : ℂ => z ^ 4) := by fun_prop
    exact h1.diffContOnCl.smul (h2.comp_diffContOnCl hH)
  have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have h := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := t.M) (fun v hv => ?_)
    (z := w⁻¹) (by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ hw)
  · have h3 := hrec (inv_ne_zero h0)
    rw [inv_inv] at h3
    rw [h3, hext hw, norm_mul, norm_pow]
    rw [norm_mul, norm_pow] at h
    calc _ = (‖(1 - s.u * w⁻¹) * (1 - conj s.u * w⁻¹)‖ * ‖H w⁻¹‖ ^ 4) * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · have hv1 : ‖v‖ = 1 := by
      rw [frontier_ball _ one_ne_zero] at hv
      exact mem_sphere_zero_iff_norm.mp hv
    have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hvi : ‖v⁻¹‖ = 1 := by rw [norm_inv, hv1, inv_one]
    have hx := hext hvi.ge
    rw [inv_inv] at hx
    have h3 := congrArg norm (hrec hv0)
    rw [norm_mul, norm_pow, hvi, one_pow, one_mul] at h3
    rw [norm_mul, norm_pow, ← h3, ← hx, ext, norm_div, norm_pow, hvi, one_pow, div_one]
    by_cases h1 : v⁻¹ = s.u
    · rw [h1]; simpa [wt, edgePoly] using t.M_nonneg
    by_cases h2 : v⁻¹ = conj s.u
    · rw [h2]; simpa [wt, edgePoly] using t.M_nonneg
    rcases (contact hvi h1 h2).2 with h | h
    · rw [h.1.self_of_nhds hvi.ge]; exact (t.bd i _ hvi.le).1
    · rw [h.1.self_of_nhds hvi.ge]; exact (t.bd i _ hvi.le).2

/-! ### Compactness -/

private theorem image_germ {G : ℂ → ℂ} (hw : ‖w‖ < 1) (hG : AnalyticAt ℂ G w ∧ deriv G w ≠ 0)
    (hb : ∀ i v, ‖v‖ ≤ 1 → ‖wt s v‖ * ‖t.f i (G v)‖ ^ 4 ≤ t.M) : GermBound t.l t.f (G w) := by
  obtain ⟨a, ha, hl⟩ := wt_lower (ne_tip (s := s) hw.ne).1 (ne_tip (s := s) hw.ne).2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_image hG (hl.and (eventually_ball hw)))
  refine ⟨r, hr, 1 + t.M / a, Eventually.of_forall fun i =>
    ⟨(t.f_diff i).differentiableOn, fun z hz => ?_⟩⟩
  obtain ⟨v, ⟨h1, h2⟩, rfl⟩ := h z hz
  exact le_of_wt ha h1 (hb i v h2.le)

theorem core_germ {z : ℂ} (hz : z ∈ core s) : GermBound t.l t.f z := by
  rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [mem_ball_zero_iff] at hw
    exact t.image_germ hw (X_at hw) fun i v hv => (t.bd i v hv).1
  · rw [mem_ball_zero_iff] at hw
    exact t.image_germ hw (exp_X_at hw) fun i v hv => (t.bd i v hv).2

theorem ext_germ (hb : 1 < ‖b‖) : GermBound t.l t.ext b := by
  obtain ⟨a, ha, hl⟩ := wt_lower (ne_tip (s := s) hb.ne').1 (ne_tip (s := s) hb.ne').2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and
    ((continuous_norm.continuousAt.eventually (lt_mem_nhds hb)).and
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖b‖)))))
  refine ⟨r, hr, 1 + t.M * (‖b‖ + 1) ^ 2 / a, Eventually.of_forall fun i =>
    ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨_, h1, _⟩ := h w hw
    have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hY := ((s.charts.regular s.strip).yout w h1).1.differentiableAt
    exact (((t.f_diff i).differentiableAt.comp w hY).div (differentiableAt_id.pow _)
      (pow_ne_zero _ h0)).differentiableWithinAt
  · obtain ⟨h1, h2, h3⟩ := h w hw
    refine le_of_wt ha h1 ((t.ext_bd i h2.le).trans ?_)
    have := t.M_nonneg
    gcongr

/-- Near a regular point of the circle and outside the disk, the residual is the exterior function
up to the sign and a small term. -/
theorem res_ext (hb : ‖b‖ = 1) (h1 : b ≠ s.u) (h2 : b ≠ conj s.u) :
    ∃ σ : ℂ, ‖σ‖ = 1 ∧ ∃ G : ℂ → ℂ, ContinuousAt G b ∧ G b ∈ core s ∧
      ((σ = -1 ∧ s.Y b = s.X b ∧ G = fun w => exp (s.X w)) ∨
        (σ = 1 ∧ s.Y b = exp (s.X b) ∧ G = s.X)) ∧
      ∀ᶠ w in 𝓝 b, 1 ≤ ‖w‖ → ∀ i,
        t.res i w = σ * t.ext i w + (-σ * t.f i (G w) - t.η i) / w ^ t.n i := by
  have key {w : ℂ} (hw : 1 ≤ ‖w‖) (i : ℕ) : t.res i w =
      (t.f i (exp (s.X w)) - t.f i (s.X w) - t.η i) / w ^ t.n i := by
    have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [t.res_eq, mul_div_cancel_left₀ _ (pow_ne_zero _ h0)]
  obtain ⟨hX, ⟨h, hc⟩ | ⟨h, hc⟩⟩ := contact hb h1 h2
  · refine ⟨-1, by simp, fun w => exp (s.X w), hX.cexp.continuousAt, hc, 
      Or.inl ⟨rfl, h.self_of_nhds hb.ge, rfl⟩, ?_⟩
    filter_upwards [h] with w hw hw1 i
    rw [key hw1, ext, hw hw1]
    ring
  · refine ⟨1, by simp, s.X, hX.continuousAt, hc, 
      Or.inr ⟨rfl, h.self_of_nhds hb.ge, rfl⟩, ?_⟩
    filter_upwards [h] with w hw hw1 i
    rw [key hw1, ext, hw hw1]
    ring

/-- The limit on `|w| ≤ 1` -/
def C₀ : ℂ → ℂ := germLim t.l t.res
/-- The limit on `|w| > 1` -/
def H₀ : ℂ → ℂ := germLim t.l t.ext

theorem res_diffAt (i : ℕ) (hX : AnalyticAt ℂ s.X w) (h0 : w ≠ 0) :
    DifferentiableAt ℂ (t.res i) w := by
  have h : t.res i =ᶠ[𝓝 w]
      fun w => (t.f i (exp (s.X w)) - t.f i (s.X w) - t.η i) / w ^ t.n i := by
    filter_upwards [eventually_ne_nhds h0] with v hv
    rw [t.res_eq, mul_div_cancel_left₀ _ (pow_ne_zero _ hv)]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h
  have h1 := hX.differentiableAt
  have h2 := t.f_diff i
  exact (((h2.differentiableAt.comp w h1.cexp).sub (h2.differentiableAt.comp w h1)).sub_const _).div
    (differentiableAt_id.pow _) (pow_ne_zero _ h0)

theorem res_germ (hb : ‖b‖ ≤ 1) (h1 : b ≠ s.u) (h2 : b ≠ conj s.u) : GermBound t.l t.res b := by
  obtain ⟨a, ha, hl⟩ := wt_lower h1 h2
  rcases hb.lt_or_eq with hb | hb
  · obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and (eventually_ball hb))
    exact ⟨r, hr, 1 + t.Cr / a, Eventually.of_forall fun i =>
      ⟨(t.res_diff i).differentiableOn.mono fun w hw => mem_ball_zero_iff.mpr (h w hw).2,
        fun w hw => le_of_wt ha (h w hw).1 (t.res_bd i (h w hw).2.le)⟩⟩
  · obtain ⟨σ, hσ, G, hG, hGb, -, he⟩ := t.res_ext hb h1 h2
    obtain ⟨r', hr', C, hC⟩ := t.core_germ hGb
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and (he.and
      ((hG.eventually (ball_mem_nhds _ hr')).and ((contact hb h1 h2).1.eventually_analyticAt.and
        ((continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖b‖))).and
          (eventually_ne_nhds (norm_pos_iff.mp (by rw [hb]; norm_num : 0 < ‖b‖))))))))
    refine ⟨r, hr, max (1 + t.Cr / a) ((1 + t.M * (‖b‖ + 1) ^ 2 / a) + (C + 1)), hC.mono
      fun i hi => ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
    · obtain ⟨_, _, _, h4, _, h6⟩ := h w hw
      exact (t.res_diffAt i h4 h6).differentiableWithinAt
    · obtain ⟨h3, h4, h5, _, h6, _⟩ := h w hw
      rcases le_total ‖w‖ 1 with hw1 | hw1
      · exact (le_of_wt ha h3 (t.res_bd i hw1)).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        have hη : ‖(t.η i : ℂ)‖ ≤ 1 := by rw [norm_real]; exact t.small i
        rw [h4 hw1 i]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, hσ, one_mul]
          refine le_of_wt ha h3 ((t.ext_bd i hw1).trans ?_)
          have := t.M_nonneg
          gcongr
        · rw [norm_div, norm_pow]
          refine (div_le_self (norm_nonneg _) (one_le_pow₀ hw1)).trans ((norm_sub_le _ _).trans ?_)
          rw [norm_mul, norm_neg, hσ, one_mul]
          exact add_le_add (hi.2 _ h5) hη

/-- The limits agree up to the sign near a regular point of the circle. -/
theorem C₀_eq (hb : ‖b‖ = 1) (h1 : b ≠ s.u) (h2 : b ≠ conj s.u) :
    ∃ σ : ℂ, ((σ = -1 ∧ s.Y b = s.X b) ∨ (σ = 1 ∧ s.Y b = exp (s.X b))) ∧
      ∀ᶠ w in 𝓝 b, 1 < ‖w‖ → t.C₀ w = σ * t.H₀ w := by
  obtain ⟨σ, hσ, G, hG, hGb, hor, he⟩ := t.res_ext hb h1 h2
  refine ⟨σ, hor.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩), ?_⟩
  filter_upwards [he, hG.eventually (core_open.mem_nhds hGb),
    (t.res_germ hb.le h1 h2).eventually] with w h3 h4 h5 hw
  refine tendsto_nhds_unique h5.tendsto_const ?_
  have h6 : Tendsto (fun i => (w ^ t.n i)⁻¹) t.l (𝓝 0) := by
    have h : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).comp t.hn
  have h7 := (((t.core_germ h4).tendsto_const.const_mul (-σ)).sub
    ((continuous_ofReal.tendsto _).comp t.hη)).mul h6
  have h8 := ((t.ext_germ hw).tendsto_const.const_mul σ).add h7
  rw [mul_zero, add_zero] at h8
  refine h8.congr fun i => ?_
  rw [h3 hw.le i, div_eq_mul_inv]
  rfl

end Run
end
end IntuitiveBaseE
