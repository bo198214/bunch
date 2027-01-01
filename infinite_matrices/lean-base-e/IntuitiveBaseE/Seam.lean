/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Edge

/-!
# The limit of the residual on the closed disk is zero

The squares of the limits inside and outside the unit circle form one function which is holomorphic
except at `u`, `ū`, where the singularities are removable, and bounded at `∞`. So it is constant.
At `-1` and at `1` the limits themselves are joined with different signs. So the constant is `0`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

private theorem const_of_sq {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ} (hF : ContinuousOn F S)
    {k : ℂ} (h : ∀ w ∈ S, F w ^ 2 = k) {a : ℂ} (ha : a ∈ S) : ∀ w ∈ S, F w = F a := by
  have hfin : ({F a, -F a} : Set ℂ).Finite := by simp
  have := hfin.to_subtype
  refine fun w hw => hS.constant_of_mapsTo (T := {F a, -F a}) hF (fun v hv => ?_) hw ha
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((h v hv).trans (h a ha).symm)

private theorem exterior_conn : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have h : {w : ℂ | 1 < ‖w‖} = exp '' {z : ℂ | 0 < z.re} := by
    ext w
    simp only [mem_setOf_eq, mem_image]
    constructor
    · intro hw
      have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
      exact ⟨log w, by rw [log_re]; exact Real.log_pos hw, exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩
      rw [norm_exp]
      exact Real.one_lt_exp_iff.mpr hz
  rw [h]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn

private theorem mem_closure_exterior {b : ℂ} (hb : ‖b‖ = 1) : ∃ᶠ w in 𝓝 b, 1 < ‖w‖ := by
  have hc : Tendsto (fun x : ℝ => (x : ℂ) * b) (𝓝[>] 1) (𝓝 b) := by
    have h : Continuous fun x : ℝ => (x : ℂ) * b := by fun_prop
    exact (h.tendsto' 1 b (by simp)).mono_left nhdsWithin_le_nhds
  refine hc.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (1 : ℝ) < x := hx
  rwa [norm_mul, hb, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]

variable {s : WeldSystem}

theorem u_ne : s.u ≠ conj s.u := fun h => by
  have h1 := congrArg im h
  rw [conj_im] at h1
  linarith [s.height]

theorem real_ne_tip {b : ℂ} (hb : b.im = 0) : b ≠ s.u ∧ b ≠ conj s.u := by
  have := s.height
  constructor <;> rintro rfl
  · exact this.ne' hb
  · rw [conj_im] at hb; linarith

theorem Y_neg_one : s.Y (-1) = s.X (-1) := by
  have hi : (0 : ℝ) ≤ (-1 : ℂ).im := by simp
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  rw [s.charts.yu _ hi hn.ge, s.charts.xu _ hi hn.le]
  obtain ⟨_, h⟩ := s.charts.lift.seam_pos hi hn (by
    rw [weldingMobius_at_neg_one s.charts.lift.pos s.charts.lift.lt]; simp)
  exact h.2.2

theorem Y_one : s.Y 1 = exp (s.X 1) := by
  have hi : (0 : ℝ) ≤ (1 : ℂ).im := by simp
  have hn : ‖(1 : ℂ)‖ = 1 := by simp
  rw [s.charts.yu _ hi hn.ge, s.charts.xu _ hi hn.le]
  obtain ⟨_, h⟩ := s.charts.lift.seam_neg hi hn (by
    rw [weldingMobius_at_one s.charts.lift.pos s.charts.lift.lt]; simp)
  exact h.2.2

theorem exp_X_ne {b : ℂ} (hb : conj b = b) (hn : ‖b‖ ≤ 1) : exp (s.X b) ≠ s.X b := by
  have h := X_conj (s := s) hn
  rw [hb] at h
  obtain ⟨x, hx⟩ := conj_eq_iff_real.mp h.symm
  rw [hx, ← ofReal_exp]
  intro he
  linarith [Real.add_one_le_exp x, ofReal_injective he]

namespace Run
variable (t : Run s) {w b : ℂ}

/-- The square of the two limits -/
def Sq (w : ℂ) : ℂ := if ‖w‖ ≤ 1 then t.C₀ w ^ 2 else t.H₀ w ^ 2

theorem Sq_analytic (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) : AnalyticAt ℂ t.Sq w := by
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · refine ((t.res_germ h.le h1 h2).analyticAt.pow 2).congr ?_
    filter_upwards [eventually_ball h] with v hv
    rw [Sq, if_pos hv.le]; rfl
  · refine ((t.res_germ h.le h1 h2).analyticAt.pow 2).congr ?_
    obtain ⟨σ, hσ, he⟩ := t.C₀_eq h h1 h2
    filter_upwards [he] with v hv
    by_cases hv1 : ‖v‖ ≤ 1
    · rw [Sq, if_pos hv1]; rfl
    · have h3 : germLim t.l t.res v = σ * t.H₀ v := hv (not_le.mp hv1)
      rw [Sq, if_neg hv1, Pi.pow_apply, h3]
      rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring
  · refine ((t.ext_germ h).analyticAt.pow 2).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with v hv
    rw [Sq, if_neg (not_le.mpr hv)]; rfl

theorem Cr_nonneg : 0 ≤ t.Cr := by have := t.M_nonneg; rw [Cr]; positivity

theorem C₀_bd (hw : ‖w‖ ≤ 1) (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) :
    ‖wt s w‖ * ‖t.C₀ w‖ ^ 4 ≤ t.Cr :=
  le_of_tendsto (((t.res_germ hw h1 h2).tendsto_const.norm.pow 4).const_mul _)
    (Eventually.of_forall fun i => t.res_bd i hw)

theorem Sq_bd (w : ℂ) : ‖wt s w‖ * ‖t.Sq w‖ ^ 2 ≤ (t.Cr + t.M) * (1 + ‖w‖ ^ 2) := by
  have hc := t.Cr_nonneg
  have hm := t.M_nonneg
  by_cases h1 : w = s.u
  · rw [h1]; simp only [wt, edgePoly, sub_self, zero_mul, norm_zero]; positivity
  by_cases h2 : w = conj s.u
  · rw [h2]; simp only [wt, edgePoly, sub_self, mul_zero, norm_zero, zero_mul]; positivity
  by_cases h : ‖w‖ ≤ 1
  · rw [Sq, if_pos h, norm_pow, ← pow_mul]
    refine (t.C₀_bd h h1 h2).trans ?_
    nlinarith [sq_nonneg ‖w‖, mul_nonneg (add_nonneg hc hm) (sq_nonneg ‖w‖)]
  · rw [Sq, if_neg h, norm_pow, ← pow_mul]
    have h3 := le_of_tendsto (((t.ext_germ (not_le.mp h)).tendsto_const.norm.pow 4).const_mul
      ‖wt s w‖) (Eventually.of_forall fun i => t.ext_bd i (not_le.mp h).le)
    refine h3.trans ?_
    nlinarith [sq_nonneg ‖w‖, mul_nonneg hc (sq_nonneg ‖w‖)]

theorem Sq_const : ∃ k : ℂ, ∀ w, w ≠ s.u → w ≠ conj s.u → t.Sq w = k := by
  have hK : 0 ≤ t.Cr + t.M := add_nonneg t.Cr_nonneg t.M_nonneg
  let P : ℂ → ℂ := fun w => wt s w * t.Sq w
  have hwt : Differentiable ℂ (wt s) := fun w => (analyticAt_edgePoly s.δ w).differentiableAt
  have hP1 {w : ℂ} (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) : DifferentiableAt ℂ P w :=
    hwt.differentiableAt.mul (t.Sq_analytic h1 h2).differentiableAt
  have hcont {p : ℂ} (hp : wt s p = 0) : ContinuousAt P p := by
    have h0 : P p = 0 := by simp only [P, hp, zero_mul]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun w => √(‖wt s w‖ * ((t.Cr + t.M) * (1 + ‖w‖ ^ 2)))) (𝓝 p) (𝓝 0) := by
      have h : Continuous fun w => √(‖wt s w‖ * ((t.Cr + t.M) * (1 + ‖w‖ ^ 2))) := by
        have := hwt.continuous
        fun_prop
      exact h.tendsto' _ _ (by rw [hp]; simp)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => Real.le_sqrt_of_sq_le ?_) h1
    calc ‖P w‖ ^ 2 = ‖wt s w‖ * (‖wt s w‖ * ‖t.Sq w‖ ^ 2) := by
          simp only [P, norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (t.Sq_bd w) (norm_nonneg _)
  have hu0 : wt s s.u = 0 := by simp [wt, edgePoly]
  have hv0 : wt s (conj s.u) = 0 := by simp [wt, edgePoly]
  have hP : Differentiable ℂ P := by
    intro w
    by_cases h1 : w = s.u
    · subst h1
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hcont hu0)).differentiableAt
      filter_upwards [self_mem_nhdsWithin, (eventually_ne_nhds u_ne).filter_mono nhdsWithin_le_nhds]
        with v hv hv' using hP1 hv hv'
    by_cases h2 : w = conj s.u
    · subst h2
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (hcont hv0)).differentiableAt
      filter_upwards [self_mem_nhdsWithin,
        (eventually_ne_nhds (u_ne (s := s)).symm).filter_mono nhdsWithin_le_nhds]
        with v hv hv' using hP1 hv' hv
    exact hP1 h1 h2
  have hds {G : ℂ → ℂ} (hG : Differentiable ℂ G) (c : ℂ) : Differentiable ℂ (dslope G c) := by
    rw [← differentiableOn_univ] at hG ⊢
    exact (differentiableOn_dslope univ_mem).mpr hG
  let T := dslope (dslope P s.u) (conj s.u)
  have hT : Differentiable ℂ T := hds (hds hP _) _
  have h0 : dslope P s.u (conj s.u) = 0 := by
    rw [dslope_of_ne _ u_ne.symm, slope_def_field]
    simp only [P, hu0, hv0, zero_mul, sub_self, zero_div]
  have hTS {w : ℂ} (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) : T w = t.Sq w := by
    have h3 := sub_ne_zero.mpr h1
    have h4 := sub_ne_zero.mpr h2
    simp only [T]
    rw [dslope_of_ne _ h2, slope_def_field, h0, dslope_of_ne _ h1, slope_def_field]
    have h5 : P s.u = 0 := by simp only [P, hu0, zero_mul]
    have h6 : P w = (w - s.u) * (w - conj s.u) * t.Sq w := rfl
    rw [h5, h6]
    field_simp
    ring
  have hbd : Bornology.IsBounded (range T) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
      hT.continuous.continuousOn
    refine isBounded_iff_forall_norm_le.mpr ⟨max B (1 + 3 * (t.Cr + t.M)), ?_⟩
    rintro _ ⟨w, rfl⟩
    rcases le_or_gt ‖w‖ 3 with h | h
    · exact (hB w (mem_closedBall_zero_iff.mpr h)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h1 := ne_tip (s := s) (w := w) (by linarith)
      rw [hTS h1.1 h1.2]
      have h2 : (‖w‖ - 1) * (‖w‖ - 1) ≤ ‖wt s w‖ := by
        rw [wt, edgePoly, norm_mul]
        have e1 := norm_sub_norm_le w s.u
        have e2 := norm_sub_norm_le w (conj s.u)
        rw [s.unit] at e1
        rw [norm_conj, s.unit] at e2
        exact mul_le_mul e1 e2 (by linarith) (norm_nonneg _)
      have h3 := t.Sq_bd w
      have h4 : (1 + ‖w‖ ^ 2) ≤ 3 * ‖wt s w‖ := by nlinarith
      have h5 : 0 < ‖wt s w‖ := by nlinarith
      have h6 : ‖t.Sq w‖ ^ 2 ≤ 3 * (t.Cr + t.M) := by
        refine le_of_mul_le_mul_left ?_ h5
        calc _ ≤ _ := h3
          _ ≤ (t.Cr + t.M) * (3 * ‖wt s w‖) := by gcongr
          _ = _ := by ring
      nlinarith [sq_nonneg (‖t.Sq w‖ - 1)]
  exact ⟨T 0, fun w h1 h2 => by rw [← hTS h1 h2]; exact hT.apply_eq_apply_of_bounded hbd w 0⟩

/-- The limit of the residual is zero. -/
theorem C₀_zero (hw : ‖w‖ ≤ 1) (h1 : w ≠ s.u) (h2 : w ≠ conj s.u) : t.C₀ w = 0 := by
  obtain ⟨k, hk⟩ := t.Sq_const
  have hC {v : ℂ} (hv : ‖v‖ ≤ 1) (h1 : v ≠ s.u) (h2 : v ≠ conj s.u) : t.C₀ v ^ 2 = k := by
    rw [← hk v h1 h2, Sq, if_pos hv]
  have hH {v : ℂ} (hv : 1 < ‖v‖) : t.H₀ v ^ 2 = k := by
    rw [← hk v (ne_tip hv.ne').1 (ne_tip hv.ne').2, Sq, if_neg (not_le.mpr hv)]
  have hcC := const_of_sq (F := t.C₀) (k := k) (convex_ball (0 : ℂ) 1).isPreconnected
    (fun v hv => by
      rw [mem_ball_zero_iff] at hv
      exact (t.res_germ hv.le (ne_tip hv.ne).1
        (ne_tip hv.ne).2).analyticAt.continuousAt.continuousWithinAt)
    (fun v hv => by
      rw [mem_ball_zero_iff] at hv
      exact hC hv.le (ne_tip hv.ne).1 (ne_tip hv.ne).2) (mem_ball_self one_pos)
  have hcH := const_of_sq (F := t.H₀) (k := k) exterior_conn
    (fun v hv => (t.ext_germ hv).analyticAt.continuousAt.continuousWithinAt)
    (fun v hv => hH hv) (a := 2) (by simp)
  have corner {b : ℂ} (hb : ‖b‖ = 1) (hi : b.im = 0) :
      ∃ σ : ℂ, ((σ = -1 ∧ s.Y b = s.X b) ∨ (σ = 1 ∧ s.Y b = exp (s.X b))) ∧
        t.C₀ 0 = σ * t.H₀ 2 := by
    obtain ⟨e1, e2⟩ := real_ne_tip (s := s) hi
    obtain ⟨σ, hσ, he⟩ := t.C₀_eq hb e1 e2
    refine ⟨σ, hσ, ?_⟩
    have h3 : t.C₀ =ᶠ[𝓝 b] fun _ => t.C₀ 0 := by
      refine analytic_germs_agree_of_within (D := ball 0 1) isOpen_ball ?_
        (t.res_germ hb.le e1 e2).analyticAt analyticAt_const ?_
      · rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hb.le
      · exact eventually_mem_nhdsWithin.mono hcC
    obtain ⟨v, h4, h5, h6⟩ := ((mem_closure_exterior hb).and_eventually (h3.and he)).exists
    exact h5.symm.trans ((h6 h4).trans (by rw [hcH v h4]))
  obtain ⟨σ, hσ, e1⟩ := corner (b := -1) (by simp) (by simp)
  obtain ⟨σ', hσ', e2⟩ := corner (b := 1) (by simp) (by simp)
  have h3 : σ = -1 := by
    rcases hσ with h | h
    · exact h.1
    · exact absurd (h.2.symm.trans Y_neg_one) (exp_X_ne (by simp) (by simp))
  have h4 : σ' = 1 := by
    rcases hσ' with h | h
    · exact absurd (Y_one.symm.trans h.2) (exp_X_ne (by simp) (by simp))
    · exact h.1
  rw [h3] at e1
  rw [h4] at e2
  have h5 : t.C₀ 0 = 0 := by linear_combination (e1 + e2) / 2
  have h6 := hC (v := 0) (by simp) (real_ne_tip (by simp)).1 (real_ne_tip (by simp)).2
  have h7 := hC hw h1 h2
  rw [← h6, h5] at h7
  simpa using h7

end Run
end
end IntuitiveBaseE
