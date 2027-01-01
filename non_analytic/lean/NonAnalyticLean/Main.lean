/-
The main theorem: a solution `h` of `h(exp(β x)) = f(h(x))`, `f(y) = exp(β y) - κ exp(-q β y)`,
`κ > 0`, `q ≥ 0`, with `0 ≤ h(x) - x ≤ B` for large `x`, is real analytic at no point.
-/
import NonAnalyticLean.Growth

open Complex Set Filter Topology Metric

namespace NonAnalytic

/-- The exponential `exp (β x)`. -/
noncomputable def er (β : ℝ) (x : ℝ) : ℝ := Real.exp (β * x)

lemma er_eq_fr (β : ℝ) : er β = fr β 0 0 := by ext; simp [er, fr]

/-- `h` conjugates `exp (β x)` on `S` to the perturbed exponential `f`. -/
structure Conj (β κ q : ℝ) (S : Set ℝ) (h : ℝ → ℝ) : Prop where
  hβ : 0 < β
  hκ : 0 < κ
  hq : 0 ≤ q
  isOpen : IsOpen S
  up : ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S
  maps : ∀ x ∈ S, er β x ∈ S
  top : ∀ x ∈ S, Tendsto (fun n => (er β)^[n] x) atTop atTop
  eq : ∀ x ∈ S, h (er β x) = fr β κ q (h x)
  ge : ∀ x ∈ S, x ≤ h x
  bdd : ∃ x₁ B, ∀ x ∈ S, x₁ ≤ x → h x ≤ x + B

namespace Conj
variable {β κ q : ℝ} {S : Set ℝ} {h : ℝ → ℝ} (J : Conj β κ q S h)
include J

lemma iter_mem {x : ℝ} (hx : x ∈ S) (n : ℕ) : (er β)^[n] x ∈ S := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact J.maps _ ih

lemma iter_eq {x : ℝ} (hx : x ∈ S) (n : ℕ) : h ((er β)^[n] x) = (fr β κ q)^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', J.eq _ (J.iter_mem hx n), ih]

/-- `h(x) - x` is positive and decays exponentially, but not faster. -/
lemma decay : ∃ x₂ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ x ∈ S, x₂ ≤ x →
    c₀ * Real.exp (-((q + 1) * β * x)) ≤ h x - x ∧ h x - x ≤ C₀ * Real.exp (-(β * x)) := by
  have hb := J.hβ; have hk := J.hκ; have hq := J.hq
  obtain ⟨x₁, B₀, hB₀⟩ := J.bdd
  set B := max B₀ 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ S, x₁ ≤ x → h x ≤ x + B := fun x hx h1 =>
    (hB₀ x hx h1).trans (by linarith [le_max_left B₀ 0])
  refine ⟨max |x₁| (|x₁| / β), κ * Real.exp (-(q * β * B)) / (β * Real.exp (β * B)), (κ + B) / β,
    by positivity, by positivity, fun x hx hx2 => ?_⟩
  have h1 : |x₁| ≤ x := (le_max_left _ _).trans hx2
  have h2 : |x₁| ≤ β * x := by
    have := (le_max_right _ _).trans hx2
    rw [div_le_iff₀ hb] at this; linarith
  have hx0 : 0 ≤ x := (abs_nonneg _).trans h1
  have h3 : x₁ ≤ er β x := by
    have := Real.add_one_le_exp (β * x); have := le_abs_self x₁; unfold er; linarith
  have g1 := J.ge x hx
  have g2 := hB x hx ((le_abs_self _).trans h1)
  have g3 := J.ge _ (J.maps x hx)
  have g4 := hB _ (J.maps x hx) h3
  have he := J.eq x hx
  set δ := h x - x with hδ
  have hhx : h x = x + δ := by rw [hδ]; ring
  have hδ0 : 0 ≤ δ := by linarith
  have hδB : δ ≤ B := by linarith
  have hid : Real.exp (β * x) * (Real.exp (β * δ) - 1)
      = κ * Real.exp (-(q * β) * h x) + (h (er β x) - er β x) := by
    rw [he, fr, er, hhx, mul_add β, Real.exp_add]; ring
  have hpos := Real.exp_pos (β * x)
  have hinv : Real.exp (-(β * x)) * Real.exp (β * x) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · have l1 : Real.exp (β * δ) - 1 ≤ β * δ * Real.exp (β * B) := by
      have t1 := Real.add_one_le_exp (-(β * δ))
      have t2 : Real.exp (-(β * δ)) * Real.exp (β * δ) = 1 := by rw [← Real.exp_add]; simp
      have t3 : Real.exp (β * δ) ≤ Real.exp (β * B) := Real.exp_le_exp.2 (by gcongr)
      have t4 := mul_le_mul_of_nonneg_right t1 (Real.exp_pos (β * δ)).le
      have t5 := mul_le_mul_of_nonneg_left t3 (mul_nonneg hb.le hδ0)
      nlinarith
    have l2 : κ * (Real.exp (-(q * β * B)) * Real.exp (-(q * β * x)))
        ≤ Real.exp (β * x) * (β * δ * Real.exp (β * B)) := by
      calc _ ≤ κ * Real.exp (-(q * β) * h x) := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hk.le
            nlinarith [mul_le_mul_of_nonneg_left g2 (mul_nonneg hq hb.le)]
        _ ≤ Real.exp (β * x) * (Real.exp (β * δ) - 1) := by rw [hid]; linarith
        _ ≤ _ := by gcongr
    have l3 : Real.exp (-((q + 1) * β * x)) = Real.exp (-(q * β * x)) * Real.exp (-(β * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [l3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ = (κ * (Real.exp (-(q * β * B)) * Real.exp (-(q * β * x)))) * Real.exp (-(β * x)) := by
          ring
      _ ≤ (Real.exp (β * x) * (β * δ * Real.exp (β * B))) * Real.exp (-(β * x)) := by gcongr
      _ = (Real.exp (-(β * x)) * Real.exp (β * x)) * (δ * (β * Real.exp (β * B))) := by ring
      _ = _ := by rw [hinv, one_mul]
  · have l1 : β * δ ≤ Real.exp (β * δ) - 1 := by linarith [Real.add_one_le_exp (β * δ)]
    have l2 : Real.exp (β * x) * (β * δ) ≤ κ + B := by
      calc _ ≤ Real.exp (β * x) * (Real.exp (β * δ) - 1) := by gcongr
        _ ≤ κ * 1 + B := by
          rw [hid]
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hk.le) (by linarith)
          rw [Real.exp_le_one_iff]
          nlinarith [mul_nonneg (mul_nonneg hq hb.le) (hx0.trans g1)]
        _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    calc δ * β = Real.exp (-(β * x)) * Real.exp (β * x) * (δ * β) := by rw [hinv, one_mul]
      _ = Real.exp (-(β * x)) * (Real.exp (β * x) * (β * δ)) := by ring
      _ ≤ Real.exp (-(β * x)) * (κ + B) := by gcongr
      _ = _ := by ring

/-- analyticity is inherited along orbits -/
lemma analytic_step {x : ℝ} (hx : x ∈ S) (ha : AnalyticAt ℝ h x) : AnalyticAt ℝ h (er β x) := by
  have hb := J.hβ
  set l : ℝ → ℝ := fun w => Real.log w / β with hl
  have hpos : 0 < er β x := Real.exp_pos _
  have hlx : l (er β x) = x := by rw [hl]; simp only [er, Real.log_exp]; field_simp
  have hla : AnalyticAt ℝ l (er β x) := (analyticAt_log hpos).div_const
  have hf : AnalyticAt ℝ (fr β κ q) (h (l (er β x))) := by
    unfold fr; fun_prop
  have h1 : AnalyticAt ℝ (fun w => h (l w)) (er β x) := by
    refine AnalyticAt.comp ?_ hla
    rw [hlx]; exact ha
  have h2 : AnalyticAt ℝ (fun w => fr β κ q (h (l w))) (er β x) :=
    AnalyticAt.comp (g := fr β κ q) (f := fun w => h (l w)) hf h1
  refine h2.congr ?_
  have h3 : ∀ᶠ w in 𝓝 (er β x), l w ∈ S :=
    hla.continuousAt.eventually_mem (by rw [hlx]; exact J.isOpen.mem_nhds hx)
  filter_upwards [h3, lt_mem_nhds hpos] with w hw hw0
  rw [← J.eq _ hw]
  congr 1
  rw [hl, er]; simp only
  rw [mul_div_cancel₀ _ hb.ne', Real.exp_log hw0]

lemma analytic_iter {x : ℝ} (hx : x ∈ S) (ha : AnalyticAt ℝ h x) (n : ℕ) :
    AnalyticAt ℝ h ((er β)^[n] x) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact J.analytic_step (J.iter_mem hx n) ih

omit J in
/-- convexity: the iterates lie above their tangents -/
lemma iter_ge_tangent (hb : 0 < β) (x₀ v : ℝ) (N : ℕ) :
    (er β)^[N] x₀ + prd (fun n => (er β)^[n] x₀) β N * v ≤ (er β)^[N] (x₀ + v) := by
  induction N with
  | zero => simp [prd]
  | succ N ih =>
    have e : ∀ y, (er β)^[N + 1] y = Real.exp (β * (er β)^[N] y) := fun y => by
      rw [Function.iterate_succ_apply']; rfl
    have h1 := mul_le_mul_of_nonneg_left ih hb.le
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.add_one_le_exp (β * (prd (fun n => (er β)^[n] x₀) β N * v))
    have h4 := Real.exp_pos (β * (er β)^[N] x₀)
    simp only [prd]
    rw [e, e]
    refine le_trans ?_ h2
    rw [mul_add, Real.exp_add]
    nlinarith

omit J in
lemma eventually_two_mul_le (hb : 0 < β) : ∀ᶠ x in atTop, 2 * x ≤ er β x := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 β hb).eventually_ge_atTop 2
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  rw [Real.rpow_one, le_div_iff₀ hx0] at hx
  exact hx

/-- **Main theorem.** `h` is real analytic at no point of `S`. -/
theorem not_analyticAt {x : ℝ} (hx : x ∈ S) : ¬ AnalyticAt ℝ h x := by
  intro ha
  have hb := J.hβ; have hk := J.hκ; have hq := J.hq
  obtain ⟨x₂, c₀, C₀, hc₀, hC₀, hdec⟩ := J.decay
  -- step 0: go to a point far to the right
  have hev : ∀ᶠ y in atTop, 1 ≤ y ∧ 2 ≤ β * y ∧ 2 * y ≤ er β y ∧ x₂ ≤ y := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 / β),
      eventually_two_mul_le hb, eventually_ge_atTop x₂] with y h1 h2 h3 h4
    exact ⟨h1, by rw [div_le_iff₀ hb] at h2; linarith, h3, h4⟩
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((J.top x hx).eventually hev)
  set x₀ := (er β)^[m] x with hx₀
  have hx₀S : x₀ ∈ S := J.iter_mem hx m
  have hax := J.analytic_iter hx ha m
  rw [← hx₀] at hax
  set X : ℕ → ℝ := fun n => (er β)^[n] x₀ with hX
  have hXm : ∀ n, X n = (er β)^[n + m] x := fun n => by rw [Function.iterate_add_apply]
  have hXc : ∀ n, 1 ≤ X n ∧ 2 ≤ β * X n ∧ 2 * X n ≤ er β (X n) ∧ x₂ ≤ X n := fun n => by
    rw [hXm]; exact hm _ (by omega)
  have hXS : ∀ n, X n ∈ S := J.iter_mem hx₀S
  have hXs : ∀ n, X (n + 1) = Real.exp (β * X n) := fun n => by
    simp only [hX]; rw [Function.iterate_succ_apply']; rfl
  have hXt : Tendsto X atTop atTop := J.top x₀ hx₀S
  -- the two orbits
  have O : Orbits β κ q C₀ X (fun n => h (X n)) :=
    { hβ := hb, hκ := hk.le, hq := hq, hC := hC₀.le, X_succ := hXs
      X_one := fun n => (hXc n).1, X_two := fun n => (hXc n).2.1
      X_dbl := fun n => by rw [hXs]; exact (hXc n).2.2.1
      X_top := hXt
      Y_succ := fun n => by
        rw [← J.eq _ (hXS n)]; congr 1; exact hXs n
      Y_ge := fun n => J.ge _ (hXS n)
      Y_le := fun n => by
        have := (hdec _ (hXS n) (hXc n).2.2.2).2
        rw [hXs, div_eq_mul_inv, ← Real.exp_neg]; linarith }
  have O₀ : Orbits β 0 0 0 X X :=
    { hβ := hb, hκ := le_rfl, hq := le_rfl, hC := le_rfl, X_succ := hXs
      X_one := O.X_one, X_two := O.X_two, X_dbl := O.X_dbl, X_top := hXt
      Y_succ := fun n => by rw [hXs]; simp [fr]
      Y_ge := fun n => le_rfl, Y_le := fun n => by simp }
  -- holomorphic continuation of `h`
  obtain ⟨R, H, hR, hHd, hHr⟩ := exists_complexification hax
  have hHx : H x₀ = h x₀ := hHr x₀ (by simpa using hR)
  have hHda : DifferentiableAt ℂ H x₀ := hHd.differentiableAt (ball_mem_nhds _ hR)
  -- the scale
  set T := (2 * q + 3) / β with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨K₁, hK₁⟩ := O.iter_le (ρ := 9 * T) hHda hHx (by positivity)
  obtain ⟨K₂, hK₂⟩ := O₀.iter_le (H := id) (x₀ := x₀) (ρ := 9 * T) differentiableAt_id rfl
    (by positivity)
  have l1 : Tendsto (fun N => 10 * T / prd X β N) atTop (𝓝 0) := O.prd_top.const_div_atTop _
  -- the contradiction
  have hmain : ∀ᶠ N in atTop,
      c₀ ^ 2 ≤ C₀ * (K₁ + K₂) * (X (N + 1) * Real.exp (-β * X (N + 1))) := by
    filter_upwards [hK₁, hK₂, l1.eventually_lt_const hR] with N e1 e2 e3
    have hp := O.prd_pos N
    set P := prd X β N with hP
    set Z := X (N + 1) with hZ
    have hZ1 : 1 ≤ Z := O.X_one _
    set g : ℂ → ℂ := fun u => (fc β κ q)^[N + 1] (H (x₀ + u / P))
      - (fc β 0 0)^[N + 1] (x₀ + u / P) with hg
    have hdiv : ∀ (u : ℂ) (r : ℝ), ‖u‖ ≤ r → ‖u / P‖ ≤ r / P := fun u r hu => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]; gcongr
    -- on the real axis
    have hreal : ∀ t : ℝ, 0 ≤ t → t ≤ 9 * T →
        g t = ((h ((er β)^[N + 1] (x₀ + t / P)) - (er β)^[N + 1] (x₀ + t / P) : ℝ) : ℂ) := by
      intro t h0 h1
      have hs : x₀ + t / P ∈ S := J.up _ hx₀S _ (by have : 0 ≤ t / P := by positivity
                                                    linarith)
      have e : (x₀:ℂ) + t / P = ((x₀ + t / P : ℝ) : ℂ) := by push_cast; ring
      have hr : |x₀ + t / P - x₀| < R := by
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
        refine lt_of_le_of_lt ?_ e3
        gcongr; linarith
      rw [hg]; simp only
      rw [e, hHr _ hr, fc_iter_ofReal, fc_iter_ofReal, J.iter_eq hs, er_eq_fr]
      push_cast; ring
    have hgd : DifferentiableOn ℂ g (ball 0 (10 * T)) := by
      intro u hu
      have hu' : (x₀:ℂ) + u / P ∈ ball (x₀:ℂ) R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hdiv u _ (mem_ball_zero_iff.1 hu).le).trans_lt e3
      have d1 : DifferentiableAt ℂ (fun u : ℂ => (x₀:ℂ) + u / P) u :=
        (differentiableAt_id.div_const _).const_add _
      have d2 : DifferentiableAt ℂ (fun u : ℂ => H (x₀ + u / P)) u :=
        (hHd.differentiableAt (isOpen_ball.mem_nhds hu')).comp u d1
      exact (((fc_iter_differentiable β κ q (N + 1)) _).comp u d2 |>.sub
        (((fc_iter_differentiable β 0 0 (N + 1)) _).comp u d1)).differentiableWithinAt
    have hM : ∀ u : ℂ, ‖u‖ ≤ 9 * T → ‖g u‖ ≤ (K₁ + K₂) * Z := by
      intro u hu
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (e1 _ (hdiv u _ hu)) (e2 _ (hdiv u _ hu))
    have hmm : ∀ t : ℝ, T ≤ t → t ≤ 3 * T →
        ‖g t‖ ≤ C₀ * Real.exp (-((2 * q + 3) * (β * Z))) := by
      intro t h1 h2
      have ht0 : 0 ≤ t := hT0.le.trans h1
      have hv : 0 ≤ t / P := by positivity
      have hs : x₀ + t / P ∈ S := J.up _ hx₀S _ (by linarith)
      set W := (er β)^[N + 1] (x₀ + t / P) with hW
      have hWS : W ∈ S := J.iter_mem hs _
      have hW1 : Z * (2 * q + 3) ≤ W := by
        have t1 := iter_ge_tangent hb x₀ (t / P) N
        rw [show prd (fun n => (er β)^[n] x₀) β N = P from rfl, mul_div_cancel₀ _ hp.ne'] at t1
        have t2 : W = Real.exp (β * (er β)^[N] (x₀ + t / P)) := by
          rw [hW, Function.iterate_succ_apply']; rfl
        rw [t2, hZ, hXs]
        have t3 : β * X N + β * T ≤ β * (er β)^[N] (x₀ + t / P) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((by simp only [hX]; linarith)) hb.le
        refine le_trans ?_ (Real.exp_le_exp.2 t3)
        rw [Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have t4 : β * T = 2 * q + 3 := by rw [hT]; field_simp
        rw [t4]; linarith [Real.add_one_le_exp (2 * q + 3)]
      have hW2 : x₂ ≤ W := by
        have := (hXc (N + 1)).2.2.2
        have h3 : Z ≤ Z * (2 * q + 3) := by nlinarith
        exact (this.trans h3).trans hW1
      have hd := (hdec W hWS hW2).2
      have hd0 := J.ge W hWS
      rw [hreal t ht0 (by linarith), Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le)
      nlinarith [mul_le_mul_of_nonneg_left hW1 hb.le]
    have h0 : c₀ * Real.exp (-((q + 1) * β * Z)) ≤ ‖g 0‖ := by
      have t1 := hreal 0 le_rfl (by positivity)
      rw [Complex.ofReal_zero] at t1
      rw [t1, Complex.norm_real]
      simp only [zero_div, add_zero]
      exact ((hdec Z (hXS _) (hXc _).2.2.2).1).trans (Real.le_norm_self _)
    have h2c := two_constants hT0 (by linarith) hgd hM hmm
    have hsq : (c₀ * Real.exp (-((q + 1) * β * Z))) ^ 2 ≤ ‖g 0‖ ^ 2 := by gcongr
    have hfin := hsq.trans h2c
    have x1 : Real.exp (-((2 * q + 3) * (β * Z)))
        = Real.exp (-((q + 1) * β * Z)) ^ 2 * Real.exp (-β * Z) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [mul_pow, x1] at hfin
    have hpos : 0 < Real.exp (-((q + 1) * β * Z)) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc _ ≤ _ := hfin
      _ = _ := by ring
  have l2 : Tendsto (fun N => C₀ * (K₁ + K₂) * (X (N + 1) * Real.exp (-β * X (N + 1))))
      atTop (𝓝 0) := by
    have t1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β hb
    simp only [Real.rpow_one] at t1
    have t2 := (t1.comp (hXt.comp (tendsto_add_atTop_nat 1))).const_mul (C₀ * (K₁ + K₂))
    simpa [Function.comp] using t2
  have := ge_of_tendsto l2 hmain
  nlinarith [pow_pos hc₀ 2]

end Conj
end NonAnalytic
