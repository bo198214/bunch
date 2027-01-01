/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import FiniteJulia

/-!
# The open core of the two charts

`s : WeldSystem` is the pair of charts constructed by Enes Unal for the base `e`
(`FiniteJulia.Preprint.geometry`). Its core is `X(𝔻) ∪ exp(X(𝔻))`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

variable (s : WeldSystem)

/-- `X(𝔻) ∪ exp(X(𝔻))` -/
abbrev core : Set ℂ := liveCore s.X

/-- The weight `(w - u)(w - ū)`. -/
abbrev wt : ℂ → ℂ := edgePoly s.δ

variable {s} {w z : ℂ}

theorem ne_tip (hw : ‖w‖ ≠ 1) : w ≠ s.u ∧ w ≠ conj s.u :=
  ⟨fun h => hw (h ▸ s.unit), fun h => hw (h ▸ (norm_conj _).trans s.unit)⟩

theorem X_at (hw : ‖w‖ < 1) : AnalyticAt ℂ s.X w ∧ deriv s.X w ≠ 0 :=
  (s.charts.regular s.strip).xin w hw.le (ne_tip hw.ne).1 (ne_tip hw.ne).2

theorem mem_core (hw : ‖w‖ < 1) : s.X w ∈ core s :=
  Or.inl ⟨w, mem_ball_zero_iff.mpr hw, rfl⟩

theorem exp_mem_core (hw : ‖w‖ < 1) : exp (s.X w) ∈ core s :=
  Or.inr ⟨w, mem_ball_zero_iff.mpr hw, rfl⟩

theorem mem_img (hw : ‖w‖ < 1) : s.X w ∈ s.X '' ball (0 : ℂ) 1 :=
  ⟨w, mem_ball_zero_iff.mpr hw, rfl⟩

theorem exp_X_at (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (fun w => exp (s.X w)) w ∧ deriv (fun w => exp (s.X w)) w ≠ 0 := by
  have h := X_at (s := s) hw
  refine ⟨h.1.cexp, ?_⟩
  rw [h.1.differentiableAt.hasDerivAt.cexp.deriv]
  exact mul_ne_zero (exp_ne_zero _) h.2

/-- A property near `w` holds near `G w`, if `G` is a chart at `w`. -/
theorem eventually_image {G : ℂ → ℂ} (h : AnalyticAt ℂ G w ∧ deriv G w ≠ 0) {p : ℂ → Prop}
    (hp : ∀ᶠ v in 𝓝 w, p v) : ∀ᶠ z in 𝓝 (G w), ∃ v, p v ∧ G v = z :=
  map_nhds_of_analytic_regular h.1 h.2 (Filter.image_mem_map hp)

theorem eventually_ball (hw : ‖w‖ < 1) : ∀ᶠ v : ℂ in 𝓝 w, ‖v‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds hw)

theorem core_open : IsOpen (core s) := by
  rw [isOpen_iff_mem_nhds]
  rintro z (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · rw [mem_ball_zero_iff] at hw
    filter_upwards [eventually_image (X_at hw) (eventually_ball hw)]
    rintro _ ⟨v, hv, rfl⟩
    exact mem_core hv
  · rw [mem_ball_zero_iff] at hw
    filter_upwards [eventually_image (exp_X_at hw) (eventually_ball hw)]
    rintro _ ⟨v, hv, rfl⟩
    exact exp_mem_core hv

theorem core_pre : IsPreconnected (core s) := Preprint.core_connected s

theorem zero_mem : (0 : ℂ) ∈ core s := by
  have h := mem_core (s := s) (w := 0) (by simp)
  rwa [s.charts.zero] at h

theorem X_conj (hw : ‖w‖ ≤ 1) : s.X (conj w) = conj (s.X w) := s.charts.xs w hw

theorem core_conj (hz : z ∈ core s) : conj z ∈ core s := by
  rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  all_goals
    rw [mem_ball_zero_iff] at hw
    have hw' : ‖conj w‖ < 1 := by rwa [norm_conj]
  · rw [← X_conj hw.le]; exact mem_core hw'
  · rw [Function.comp_apply, ← exp_conj, ← X_conj hw.le]; exact exp_mem_core hw'

/-- Solutions which are real on the real axis commute with conjugation. -/
theorem symm_of_real {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (core s))
    (hr : ∀ x : ℝ, (x : ℂ) ∈ core s → (f x).im = 0) (hz : z ∈ core s) :
    f (conj z) = conj (f z) := by
  have hg : AnalyticOnNhd ℂ (fun z => conj (f (conj z))) (core s) := by
    have : DifferentiableOn ℂ (fun z => conj (f (conj z))) (core s) := fun z hz => by
      have h := (hf _ (core_conj hz)).differentiableAt.hasDerivAt.conj_conj
      rw [conj_conj] at h
      exact h.differentiableAt.differentiableWithinAt
    exact this.analyticOnNhd core_open
  have hlim : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_ne_zero.mpr hx
  have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), conj (f (conj z)) = f z := by
    apply hlim.frequently
    apply Eventually.frequently
    have h0 : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (x : ℂ) ∈ core s :=
      (continuous_ofReal.tendsto' 0 0 ofReal_zero).eventually (core_open.mem_nhds zero_mem)
    filter_upwards [h0.filter_mono nhdsWithin_le_nhds] with x hx
    rw [conj_ofReal]
    exact conj_eq_iff_im.mpr (hr x hx)
  have h := hg.eqOn_of_preconnected_of_frequently_eq hf core_pre zero_mem he hz
  rw [← h, conj_conj]

/-- The symmetric functions of a real solution are bounded in the disk if they are bounded in the
upper half near `u` and near all other points of the closed disk. -/
theorem bounded_of_tip {f : ℂ → ℂ} (hs : ∀ w : ℂ, ‖w‖ < 1 → ‖f (conj w)‖ = ‖f w‖)
    (htip : ∃ C, ∀ᶠ w in 𝓝[weldInterior] s.u, ‖f w‖ ≤ C)
    (hloc : ∀ b : ℂ, ‖b‖ ≤ 1 → b ≠ s.u → b ≠ conj s.u → ∃ C, ∀ᶠ w in 𝓝 b, ‖w‖ < 1 → ‖f w‖ ≤ C) :
    ∃ C, ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ ≤ C := by
  have hu : ∃ C, ∀ᶠ w in 𝓝 s.u, ‖w‖ < 1 → ‖f w‖ ≤ C := by
    obtain ⟨C, hC⟩ := htip
    refine ⟨C, ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hC,
      continuous_im.continuousAt.eventually (lt_mem_nhds s.height)] with w h hi hw
    exact h ⟨hi, hw⟩
  have hv : ∃ C, ∀ᶠ w in 𝓝 (conj s.u), ‖w‖ < 1 → ‖f w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hu
    refine ⟨C, ?_⟩
    have ht : Tendsto (starRingEnd ℂ) (𝓝 (conj s.u)) (𝓝 s.u) := by
      simpa using continuous_conj.tendsto (conj s.u)
    filter_upwards [ht.eventually hC] with w h hw
    rw [← hs w hw]
    exact h (by rwa [norm_conj])
  have hall : ∀ b ∈ closedBall (0 : ℂ) 1, ∃ C, ∀ᶠ w in 𝓝 b, ‖w‖ < 1 → ‖f w‖ ≤ C := by
    intro b hb
    by_cases h1 : b = s.u
    · exact h1 ▸ hu
    by_cases h2 : b = conj s.u
    · exact h2 ▸ hv
    exact hloc b (mem_closedBall_zero_iff.mp hb) h1 h2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).induction_on
    (p := fun S => ∃ C, ∀ w ∈ S, ‖w‖ < 1 → ‖f w‖ ≤ C) ⟨0, by simp⟩
    (fun S T hST ⟨C, h⟩ => ⟨C, fun w hw => h w (hST hw)⟩)
    (fun S T ⟨C, h⟩ ⟨D, k⟩ => ⟨max C D, fun w hw hn => hw.elim
      (fun hw => (h w hw hn).trans (le_max_left _ _))
      (fun hw => (k w hw hn).trans (le_max_right _ _))⟩)
    (fun b hb => by
      obtain ⟨C, h⟩ := hall b hb
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, fun w hw => hw⟩)
  exact ⟨C, fun w hw => hC w (mem_closedBall_zero_iff.mpr hw.le) hw⟩

theorem wt_le (hw : ‖w‖ ≤ 1) : ‖wt s w‖ ≤ 4 := by
  rw [wt, edgePoly, norm_mul]
  have h1 : ‖w - s.u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [s.unit]; linarith)
  have h2 : ‖w - conj s.u‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_conj, s.unit]; linarith)
  calc _ ≤ (2 : ℝ) * 2 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 4 := by norm_num

theorem wt_lower (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ v in 𝓝 w, a ≤ ‖wt s v‖ := by
  have h := norm_pos_iff.mpr (edgePoly_ne_zero h1 h2)
  exact ⟨_, half_pos h, (analyticAt_edgePoly s.δ w).continuousAt.norm.eventually
    (le_mem_nhds (half_lt_self h))⟩

theorem wt_conj : ‖wt s (conj w)‖ = ‖wt s w‖ := by
  have h : wt s (conj w) = conj (wt s w) := by
    simp only [wt, edgePoly, map_mul, map_sub, conj_conj]; ring
  rw [h, norm_conj]

/-- The pointwise bound from the weight `|(w-u)(w-ū)| |y|⁴ ≤ C`. -/
theorem le_of_wt {x y a C : ℝ} (ha : 0 < a) (hx : a ≤ x) (h : x * y ^ 4 ≤ C) :
    y ≤ 1 + C / a := by
  have h1 : a * y ^ 4 ≤ C := (mul_le_mul_of_nonneg_right hx (by positivity)).trans h
  have h2 : y ^ 4 ≤ C / a := by rw [le_div_iff₀ ha]; linarith
  by_contra! hc
  have h3 : 0 ≤ C / a := (by positivity : (0 : ℝ) ≤ y ^ 4).trans h2
  have h4 : y ≤ y ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  linarith

end
end IntuitiveBaseE
