/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Zoom

/-!
# The boundary layer: `n i * exp (a i)` is bounded

The factors `w ^ n i` are bounded, `P i` and `Q i` have the same entire limit of period `K`, and
this limit is zero by `flat_zero`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

namespace Zoom
variable {s : WeldSystem} (z : Zoom s)

private theorem layer_strip {m : ℝ} (hm : ∀ᶠ i in z.g.filt, z.g.size i ≤ m) {v : ℂ}
    (hv : v.im ∈ Ioo (-2 * Real.pi) Real.pi) : GermBound z.t.l z.P v := by
  have hπ := Real.pi_pos
  refine GermBound.of_majorant (z.P_diff v) (b := fun v => env z.K v *
    (1 + Real.exp (9 / (2 * Real.sin s.δ) * m * Real.exp v.re)))
    ((env_cont z.K).mul (by fun_prop)).continuousAt ?_
  filter_upwards [z.inner v, z.outer v, (z.near_shift' v).eventually (z.inner _), z.near_Ioo hv,
    z.g.power_bound hm v, z.g.near_power v] with p h1 h2 h3 h4 h5 h6
  have he := env_nonneg z.K_nonneg p.2
  have h7 : env z.K p.2 ≤
      env z.K p.2 * (1 + Real.exp (9 / (2 * Real.sin s.δ) * m * Real.exp p.2.re)) :=
    le_mul_of_one_le_right he (by linarith [Real.exp_pos (9 / (2 * Real.sin s.δ) * m *
      Real.exp p.2.re)])
  rcases le_total 0 p.2.im with h | h
  · exact (h1 ⟨h, h4.2.le⟩).1.trans h7
  rcases le_total (-Real.pi) p.2.im with h' | h'
  · have h8 := (h2 ⟨h', h⟩).1
    have h9 : z.P p.1 p.2 = z.H p.1 p.2 * z.g.power p.1 p.2 := by rw [H, div_mul_cancel₀ _ h6.2]
    rw [h9, norm_mul]
    refine mul_le_mul h8 (h5.trans ?_) (norm_nonneg _) he
    exact le_add_of_nonneg_left zero_le_one
  · have h8 := (h3 (by
      simp only [add_im, fullTurn_im]; exact ⟨by linarith [h4.1], by linarith⟩)).2.1
    refine le_trans ?_ h7
    simpa [env] using h8

theorem layer_germ {m : ℝ} (hm : ∀ᶠ i in z.g.filt, z.g.size i ≤ m) (v : ℂ) :
    GermBound z.t.l z.Q v := by
  have hτ := tipPeriod_width
  have hπ := Real.pi_pos
  set τ := tipPeriod.im with hτ'
  have hτ0 : 0 < τ := by linarith
  let c := (v.im + 2 * Real.pi - (3 * Real.pi - τ) / 2) / τ
  have h1 := Int.floor_le c
  have h2 := Int.lt_floor_add_one c
  have h3 : c * τ = v.im + 2 * Real.pi - (3 * Real.pi - τ) / 2 := div_mul_cancel₀ _ hτ0.ne'
  have h4 : (v + (-(⌊c⌋ : ℂ)) * tipPeriod).im = v.im - ⌊c⌋ * τ := by
    rw [add_im, neg_mul, neg_im, mul_im]; simp [hτ']; ring
  have h5 := (z.Q_germ (z.layer_strip hm (v := v + (-(⌊c⌋ : ℂ)) * tipPeriod) (by
    rw [h4]; constructor <;> nlinarith))).1
  have h6 := germ_translate h5
  have h7 : (fun i w => z.Q i (w + (-(⌊c⌋ : ℂ)) * tipPeriod)) = z.Q := by
    funext i w
    have h := (show Function.Periodic (z.Q i) tipPeriod from z.Q_periodic i).int_mul (-⌊c⌋) w
    simpa using h
  rwa [h7] at h6

/-- `Q i` in the variable `exp (λ ζ)` -/
private def phys (i : ℕ) (x : ℂ) : ℂ :=
  z.σ i * z.t.f i (z.g.d.ψ (exp (tipLambda * z.a i) * x * z.g.d.g 0))

private theorem Q_phys (i : ℕ) (v : ℂ) : z.Q i v = z.phys i (exp (tipLambda * v)) := by
  rw [Q, phys, TipForm.flat, TipZoom.q, mul_add, exp_add]
  rfl

private theorem phys_diff (r : ℝ) :
    ∀ᶠ i in (z.t.l : Filter ℕ), DiffContOnCl ℂ (z.phys i) (ball 0 r) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp z.g.d.hol.eventually_analyticAt
  have h1 : Tendsto (fun i => Real.exp (tipLambda.re * z.a i) * (|r| * ‖z.g.d.g 0‖)) z.t.l
      (𝓝 0) := by
    have h2 := (Real.tendsto_exp_atBot.comp (z.ha.const_mul_atBot
      (by linarith [tipLambda_re.1] : 0 < tipLambda.re))).mul_const (|r| * ‖z.g.d.g 0‖)
    rwa [zero_mul] at h2
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with i hi
  have hd : ∀ x ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ (z.phys i) x := by
    intro x hx
    have hx' : ‖x‖ ≤ |r| := (mem_closedBall_zero_iff.mp hx).trans (le_abs_self r)
    have h3 : exp (tipLambda * z.a i) * x * z.g.d.g 0 ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_mul, norm_mul, norm_exp, re_mul_ofReal]
      refine lt_of_le_of_lt ?_ hi
      rw [mul_assoc]
      gcongr
    have h4 : DifferentiableAt ℂ (fun x => exp (tipLambda * z.a i) * x * z.g.d.g 0) x := by
      fun_prop
    exact ((z.t.f_diff i).differentiableAt.comp _
      ((h _ h3).differentiableAt.comp x h4)).const_mul _
  exact .mk_ball (fun x hx => (hd x (ball_subset_closedBall hx)).differentiableWithinAt)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)

/-- The limit is bounded to the left. -/
theorem layer_left {m : ℝ} (hm : ∀ᶠ i in z.g.filt, z.g.size i ≤ m) :
    ∃ B : ℝ, ∀ v : ℂ, v.re ≤ 0 → v.im ∈ Icc (-2 * Real.pi) Real.pi →
      ‖germLim z.t.l z.Q v‖ ≤ B := by
  have hπ := Real.pi_pos
  let ρ : ℝ := |tipLambda.im| * (2 * Real.pi)
  let γ : ℝ → ℂ := fun x => ρ / tipLambda + x * tipPeriod
  have hγ : IsCompact (γ '' Icc (-1) 1) := isCompact_Icc.image (by fun_prop)
  obtain ⟨B, hB⟩ := germBound_compact hγ fun v _ => z.layer_germ hm v
  refine ⟨B, fun v hr hi => ?_⟩
  refine le_of_tendsto (z.layer_germ hm v).tendsto_const.norm ?_
  filter_upwards [hB, z.phys_diff (Real.exp ρ)] with i h1 h2
  rw [Q_phys]
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball h2 (fun x hx => ?_) ?_
  · rw [frontier_ball _ (Real.exp_pos ρ).ne', mem_sphere_zero_iff_norm] at hx
    have h3 : x = exp (tipLambda * γ (x.arg / (2 * Real.pi))) := by
      have h4 : tipLambda * γ (x.arg / (2 * Real.pi)) = ρ + x.arg * I := by
        have h5 : tipLambda * (ρ / tipLambda) = ρ := mul_div_cancel₀ _ tipLambda_ne
        have h6 : ((x.arg / (2 * Real.pi) : ℝ) : ℂ) * fullTurn = x.arg * I := by
          have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hπ.ne'
          rw [fullTurn]; push_cast; field_simp
        simp only [γ]
        rw [mul_add, h5, ← h6, ← tipLambda_period]
        ring
      rw [h4, exp_add, ← ofReal_exp, ← hx, norm_mul_exp_arg_mul_I]
    rw [h3, ← Q_phys]
    refine h1 _ ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [le_div_iff₀ (by positivity)]; linarith [neg_pi_lt_arg x]
    · rw [div_le_iff₀ (by positivity)]; linarith [arg_le_pi x]
  · rw [closure_ball _ (Real.exp_pos ρ).ne', mem_closedBall_zero_iff, norm_exp, mul_re]
    apply Real.exp_le_exp.mpr
    have h3 : tipLambda.re * v.re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [tipLambda_re.1]) hr
    have h4 : -(tipLambda.im * v.im) ≤ |tipLambda.im| * (2 * Real.pi) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      gcongr
      exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    linarith

/-- In the boundary layer `P i → 0`. -/
theorem layer_zero {m : ℝ} (hm : ∀ᶠ i in z.g.filt, z.g.size i ≤ m) (v : ℂ) :
    Tendsto (fun i => z.P i v) z.t.l (𝓝 0) := by
  have hg := z.layer_germ hm
  have hP (v : ℂ) : Tendsto (fun i => z.P i v) z.t.l (𝓝 (germLim z.t.l z.Q v)) := by
    obtain ⟨h1, h2⟩ := z.P_germ (hg v)
    exact h2 ▸ h1.tendsto_const
  have h0 := flat_zero (Q := germLim z.t.l z.Q) (C := z.K)
    (fun v => (hg v).analyticAt.differentiableAt) z.lim_periodic (z.layer_left hm)
    (fun v hv => ⟨le_of_tendsto (hP v).norm ((prod_at_point (z.inner v)).mono fun i hi =>
        (hi hv).1),
      le_of_tendsto (hP _).norm ((prod_at_point (z.inner v)).mono fun i hi => (hi hv).2.1)⟩)
    (fun v hv => by
      have h1 := ((((hP (v - fullTurn)).sub (hP v)).sub z.small_zero).norm).mul (hP (conj v)).norm
      rw [sub_zero, norm_sub_rev] at h1
      exact le_of_tendsto h1 ((prod_at_point (z.jump v)).mono fun i hi => hi hv)) v
  rw [← h0]
  exact hP v

end Zoom
end
end IntuitiveBaseE
