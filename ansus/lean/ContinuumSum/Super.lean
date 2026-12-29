import KneserLean
import ShishikuraLean.Schroeder

/-!
# The inverse Schröder function

The Schröder function `χ(z) = (z - p) e^{GG(z)}` at the fixed point `p` of `b^z` is injective on the upper
half-plane. Its inverse extends to an entire function `E` with `E(λ w) = b^{E(w)}`.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Ansus

variable {b : ℝ} {p : ℂ}

/-- the Schröder function at `p` -/
noncomputable def chi (b : ℝ) (p z : ℂ) : ℂ := (z - p) * cexp (GG b p z)

/-- the multiplier `λ = p ln b` -/
noncomputable def lam (b : ℝ) (p : ℂ) : ℂ := p * Real.log b

lemma one_lt_lam (B : Base b p) : 1 < ‖lam b p‖ := by
  have hy := B.y_pos
  have h1 := B.im_p
  have hp : ‖p‖ = Real.exp (p.re * Real.log b) := by
    conv_lhs => rw [← B.ex_p]
    exact B.norm_ex p
  have h2 : p.im * Real.log b = ‖lam b p‖ * Real.sin (p.im * Real.log b) := by
    rw [lam, norm_mul, Complex.norm_real, Real.norm_of_nonneg B.L_pos.le, hp]
    nth_rw 1 [h1]; ring
  have h3 := Real.sin_lt hy
  have h4 := B.sin_y_pos
  by_contra h
  nlinarith [not_lt.1 h]

lemma lam_ne (B : Base b p) : lam b p ≠ 0 := B.lam_ne

lemma chi_lg (B : Base b p) {z : ℂ} (hz : z ∈ HH) : chi b p z = lam b p * chi b p (lg b z) :=
  B.chi_step hz

lemma chi_iter (B : Base b p) {z : ℂ} (hz : z ∈ HH) (n : ℕ) :
    chi b p ((lg b)^[n] z) = chi b p z / lam b p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := chi_lg B (B.iter_mem hz n)
    rw [ih] at h
    have hl := lam_ne B
    rw [Function.iterate_succ_apply', eq_div_iff (pow_ne_zero _ hl)]
    rw [div_eq_iff (pow_ne_zero _ hl)] at h
    rw [h]; ring

lemma chi_an (B : Base b p) {z : ℂ} (hz : z ∈ HH) : AnalyticAt ℂ (chi b p) z := by
  have : AnalyticAt ℂ (GG b p) z := B.GG_diffOn.analyticAt (isOpen_HH.mem_nhds hz)
  unfold chi; fun_prop

lemma deriv_chi (B : Base b p) : deriv (chi b p) p = 1 := by
  have hGd : DifferentiableAt ℂ (GG b p) p :=
    B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)
  have h3 : HasDerivAt (chi b p)
      (1 * cexp (GG b p p) + (p - p) * (cexp (GG b p p) * deriv (GG b p) p)) p :=
    ((hasDerivAt_id p).sub_const p).mul hGd.hasDerivAt.cexp
  rw [h3.deriv, B.GG_p]; simp

lemma ex_lg_iter (B : Base b p) {z : ℂ} (hz : z ∈ HH) (n : ℕ) : (ex b)^[n] ((lg b)^[n] z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      B.ex_lg (ne_zero_of_HH (B.iter_mem hz n)), ih]

lemma differentiable_ex (b : ℝ) : Differentiable ℂ (ex b) := by unfold ex; fun_prop

lemma differentiable_ex_iter (b : ℝ) (n : ℕ) : Differentiable ℂ ((ex b)^[n]) :=
  (differentiable_ex b).iterate n

/-- **The entire inverse of the Schröder function.** -/
theorem exists_entire (B : Base b p) : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
    (∀ z ∈ HH, E (chi b p z) = z) ∧ (∀ w, E (lam b p * w) = ex b (E w)) ∧ deriv E 0 ≠ 0 := by
  have hl := lam_ne B
  have hl1 := one_lt_lam B
  have hpH := B.p_mem
  -- the local inverse
  have hc0 : chi b p p = 0 := by simp [chi]
  have he : ∀ᶠ z in 𝓝 p, chi b p (ex b z) = lam b p * chi b p z := by
    have h1 : ∀ᶠ z in 𝓝 p, ex b z ∈ HH :=
      (continuous_ex b).continuousAt.eventually_mem (isOpen_HH.mem_nhds (by rwa [B.ex_p]))
    have h2 : ∀ᶠ z : ℂ in 𝓝 p, z.im * Real.log b < π :=
      (Complex.continuous_im.mul continuous_const).continuousAt.eventually_lt_const B.im_lt
    filter_upwards [h1, h2, isOpen_HH.mem_nhds hpH] with z h1 h2 h3
    have h4 : 0 < z.im * Real.log b := mul_pos h3 B.L_pos
    rw [chi_lg B h1, B.lg_ex (by linarith [Real.pi_pos]) h2.le]
  obtain ⟨ρ, hρ, Y, hY0, hY, hYc⟩ := Shishikura.exists_schroeder_inv
    ((differentiable_ex b).analyticAt p) B.ex_p (chi_an B hpH) hc0 (by rw [deriv_chi B]; exact one_ne_zero)
    he (isOpen_HH.mem_nhds hpH)
  -- the approximations are eventually constant
  have hstep : ∀ (w : ℂ) (n : ℕ), ‖w / lam b p ^ n‖ < ρ → ∀ m, n ≤ m →
      (ex b)^[m] (Y (w / lam b p ^ m)) = (ex b)^[n] (Y (w / lam b p ^ n)) ∧ ‖w / lam b p ^ m‖ < ρ := by
    intro w n hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, hn⟩
    | succ m _ ih =>
      have h1 : w / lam b p ^ m = lam b p * (w / lam b p ^ (m + 1)) := by
        rw [pow_succ]; field_simp
      have h2 : ‖w / lam b p ^ (m + 1)‖ < ρ := by
        have h3 := ih.2
        rw [h1, norm_mul] at h3
        nlinarith [norm_nonneg (w / lam b p ^ (m + 1))]
      refine ⟨?_, h2⟩
      rw [Function.iterate_succ_apply, (hY _ (mem_ball_zero_iff.2 h2)).2.1, ← h1, ih.1]
  have hex : ∀ R : ℝ, ∃ n : ℕ, ∀ w : ℂ, ‖w‖ < R → ‖w / lam b p ^ n‖ < ρ := by
    intro R
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ρ) hl1
    refine ⟨n, fun w hw => ?_⟩
    rw [norm_div, norm_pow, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ] at hn; linarith
  choose N hN using hex
  let E : ℂ → ℂ := fun w => (ex b)^[N (‖w‖ + 1)] (Y (w / lam b p ^ N (‖w‖ + 1)))
  have hE : ∀ w n, ‖w / lam b p ^ n‖ < ρ → E w = (ex b)^[n] (Y (w / lam b p ^ n)) := by
    intro w n hn
    have h1 := hstep w n hn (max n (N (‖w‖ + 1))) (le_max_left _ _)
    have h2 := hstep w _ (hN (‖w‖ + 1) w (by linarith)) (max n (N (‖w‖ + 1))) (le_max_right _ _)
    exact h2.1.symm.trans h1.1
  have hEY : ∀ w ∈ ball (0:ℂ) ρ, E w = Y w := fun w hw => by
    have := hE w 0 (by simpa using hw)
    simpa using this
  refine ⟨E, fun w => ?_, fun z hz => ?_, fun w => ?_, ?_⟩
  · set n := N (‖w‖ + 1)
    have h1 : E =ᶠ[𝓝 w] fun w => (ex b)^[n] (Y (w / lam b p ^ n)) := by
      have : ball (0:ℂ) (‖w‖ + 1) ∈ 𝓝 w := isOpen_ball.mem_nhds (by simp)
      filter_upwards [this] with v hv
      exact hE v n (hN _ v (by simpa using hv))
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h2 := (hY _ (mem_ball_zero_iff.2 (hN (‖w‖ + 1) w (by linarith)))).2.2.2.2.differentiableAt
    exact (differentiable_ex_iter b n _).comp w
      (DifferentiableAt.comp (g := Y) w h2 (differentiableAt_id.div_const _))
  · obtain ⟨n, h1, h2⟩ := (((B.tendsto_iter hz).eventually hYc).and
      ((((chi_an B hpH).continuousAt.tendsto.comp (B.tendsto_iter hz)).norm).eventually_lt_const
        (show ‖chi b p p‖ < ρ by rw [hc0]; simpa using hρ))).exists
    have h2 : ‖chi b p ((lg b)^[n] z)‖ < ρ := h2
    rw [chi_iter B hz] at h1 h2
    rw [hE _ n h2, h1, ex_lg_iter B hz]
  · obtain ⟨n, hn⟩ : ∃ n, ‖w / lam b p ^ n‖ < ρ := ⟨_, hN (‖w‖ + 1) w (by linarith)⟩
    have h1 : lam b p * w / lam b p ^ (n + 1) = w / lam b p ^ n := by
      rw [pow_succ]; field_simp
    rw [hE w n hn, hE (lam b p * w) (n + 1) (by rwa [h1]), h1, Function.iterate_succ_apply']
  · have h1 : E =ᶠ[𝓝 0] Y := eventually_of_mem (ball_mem_nhds _ hρ) hEY
    have h0 := hY 0 (mem_ball_self hρ)
    rw [h1.deriv_eq]
    intro h
    have h2 : HasDerivAt (fun w => chi b p (Y w)) (deriv (chi b p) p * deriv Y 0) 0 := by
      have e1 : HasDerivAt (chi b p) (deriv (chi b p) p) (Y 0) := by
        rw [hY0]; exact (chi_an B hpH).differentiableAt.hasDerivAt
      exact e1.comp 0 h0.2.2.2.2.differentiableAt.hasDerivAt
    have h3 : HasDerivAt (fun w => chi b p (Y w)) 1 0 :=
      (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (ball_mem_nhds _ hρ) fun w hw => (hY w hw).1)
    have h4 := h2.unique h3
    rw [h, mul_zero] at h4
    exact zero_ne_one h4

end Ansus
