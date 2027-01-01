/-
Growth of the iterates of `f(w) = exp(β w) - κ exp(-q β w)` on small disks.

`X` is a real orbit of `exp(β x)`, `Y` a real orbit of `f` close to it, and `prd X β n` is the
derivative of the `n`-th iterate of `exp(β x)` at `X 0`. On a disk whose radius is a constant
divided by `prd X β N`, the iterate number `N + 1` of `f` is at most a constant times `X (N+1)`.
-/
import NonAnalyticLean.TwoConstants

open Complex Set Filter Topology Metric

namespace NonAnalytic

/-- the perturbed exponential, real version -/
noncomputable def fr (β κ q : ℝ) (y : ℝ) : ℝ := Real.exp (β * y) - κ * Real.exp (-(q * β) * y)
/-- the perturbed exponential, complex version -/
noncomputable def fc (β κ q : ℝ) (w : ℂ) : ℂ := cexp (β * w) - κ * cexp (-(q * β) * w)

lemma fc_ofReal (β κ q y : ℝ) : fc β κ q y = fr β κ q y := by simp [fc, fr]

lemma fc_iter_ofReal (β κ q y : ℝ) (n : ℕ) : (fc β κ q)^[n] y = ((fr β κ q)^[n] y : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fc_ofReal]

lemma fc_differentiable (β κ q : ℝ) : Differentiable ℂ (fc β κ q) := by
  unfold fc; fun_prop

lemma fc_iter_differentiable (β κ q : ℝ) (n : ℕ) : Differentiable ℂ (fc β κ q)^[n] :=
  (fc_differentiable β κ q).iterate n

lemma norm_exp_sub_one_le (z : ℂ) : ‖cexp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa using h

/-- one step -/
lemma fc_step {β κ q C X' Y E : ℝ} {w : ℂ} (hβ : 0 < β) (hκ : 0 ≤ κ) (hq : 0 ≤ q)
    (hX : 0 < X') (hY : 0 ≤ Y) (hYX : Real.exp (β * Y) ≤ X' * Real.exp (β * C / X'))
    (hC : 0 ≤ C) (hw : ‖w - Y‖ ≤ E) :
    ‖fc β κ q w - fr β κ q Y‖ ≤
      β * X' * E * Real.exp ((β * C + q * κ) / X' + (1 + q) * β * E) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hw
  have h1 : fc β κ q w - fr β κ q Y = Real.exp (β * Y) * (cexp (β * (w - Y)) - 1)
      - κ * Real.exp (-(q * β) * Y) * (cexp (-(q * β) * (w - Y)) - 1) := by
    have e1 : cexp (β * w) = Real.exp (β * Y) * cexp (β * (w - Y)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (-(q * β) * w) = Real.exp (-(q * β) * Y) * cexp (-(q * β) * (w - Y)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [fc, fr, e1, e2]; push_cast; ring
  set r := Real.exp ((1 + q) * β * E) with hr
  have b1 : ‖cexp (β * (w - Y)) - 1‖ ≤ β * E * r := by
    have hn : ‖(β:ℂ) * (w - Y)‖ ≤ β * E := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le]; gcongr
    refine (norm_exp_sub_one_le _).trans ?_
    refine mul_le_mul hn (Real.exp_le_exp.2 (hn.trans ?_)) (Real.exp_pos _).le (by positivity)
    nlinarith [mul_nonneg hq (mul_nonneg hβ.le hE)]
  have b2 : ‖cexp (-(q * β) * (w - Y)) - 1‖ ≤ q * β * E * r := by
    have hn : ‖-((q:ℂ) * β) * (w - Y)‖ ≤ q * β * E := by
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hq]; gcongr
    refine (norm_exp_sub_one_le _).trans ?_
    refine mul_le_mul hn (Real.exp_le_exp.2 (hn.trans ?_)) (Real.exp_pos _).le (by positivity)
    nlinarith [mul_nonneg hβ.le hE]
  have b3 : Real.exp (-(q * β) * Y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg (mul_nonneg hq hβ.le) hY]
  set s := Real.exp (β * C / X') with hs
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have b4 : 1 + q * κ / X' ≤ Real.exp (q * κ / X') := by
    have := Real.add_one_le_exp (q * κ / X'); linarith
  have hsplit : Real.exp ((β * C + q * κ) / X' + (1 + q) * β * E)
      = s * Real.exp (q * κ / X') * r := by
    rw [hs, hr, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hr0 : 0 < r := Real.exp_pos _
  rw [h1, hsplit]
  calc _ ≤ Real.exp (β * Y) * (β * E * r) + κ * 1 * (q * β * E * r) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr
        · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hκ,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          gcongr
    _ ≤ X' * s * (β * E * r) + κ * s * (q * β * E * r) := by gcongr
    _ = β * X' * E * (s * (1 + q * κ / X') * r) := by field_simp
    _ ≤ _ := by gcongr

/-- derivative of the `n`-th iterate of `exp (β x)` along the orbit `X` -/
noncomputable def prd (X : ℕ → ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => β * X (n + 1) * prd X β n

/-- The orbits that are considered: `X` of `exp(β x)`, growing fast from the beginning, and
`Y` of `f`, close to `X`. -/
structure Orbits (β κ q C : ℝ) (X Y : ℕ → ℝ) : Prop where
  hβ : 0 < β
  hκ : 0 ≤ κ
  hq : 0 ≤ q
  hC : 0 ≤ C
  X_succ : ∀ j, X (j + 1) = Real.exp (β * X j)
  X_one : ∀ j, 1 ≤ X j
  X_two : ∀ j, 2 ≤ β * X j
  X_dbl : ∀ j, 2 * X j ≤ X (j + 1)
  X_top : Tendsto X atTop atTop
  Y_succ : ∀ j, Y (j + 1) = fr β κ q (Y j)
  Y_ge : ∀ j, X j ≤ Y j
  Y_le : ∀ j, Y j ≤ X j + C / X (j + 1)

namespace Orbits
variable {β κ q C : ℝ} {X Y : ℕ → ℝ} (O : Orbits β κ q C X Y)
include O

lemma prd_pos (n : ℕ) : 0 < prd X β n := by
  induction n with
  | zero => simp [prd]
  | succ n ih =>
    have := O.hβ; have := O.X_one (n + 1)
    rw [prd]; positivity

lemma X_pos (n : ℕ) : 0 < X n := by linarith [O.X_one n]

lemma pow_le (n : ℕ) : 2 ^ n ≤ X n := by
  induction n with
  | zero => simpa using O.X_one 0
  | succ n ih => rw [pow_succ]; linarith [O.X_dbl n]

lemma prd_ge (n : ℕ) : 2 ^ n ≤ prd X β n := by
  induction n with
  | zero => simp [prd]
  | succ n ih =>
    rw [prd, pow_succ, mul_comm]
    exact mul_le_mul (O.X_two _) ih (by positivity) (by linarith [O.X_two (n+1)])

lemma prd_top : Tendsto (prd X β) atTop atTop :=
  tendsto_atTop_mono O.prd_ge (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

lemma sum_inv (n : ℕ) : ∑ i ∈ Finset.range n, 1 / X (i + 1) ≤ 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : 1 / X (n + 1) ≤ 1 / 2 ^ (n + 1) :=
      one_div_le_one_div_of_le (by positivity) (O.pow_le _)
    have h2 : (1:ℝ) / 2 ^ n = 2 * (1 / 2 ^ (n + 1)) := by field_simp; ring
    linarith

lemma sum_prd (n : ℕ) : ∑ i ∈ Finset.range n, prd X β i ≤ 2 * prd X β n / (β * X n) := by
  have hb := O.hβ
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]
            have := O.prd_pos 0; have := O.X_pos 0; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h0 := O.X_two n
    have h1 := O.prd_pos n
    have h2 : 2 * prd X β n / (β * X n) ≤ prd X β n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : 2 * prd X β (n + 1) / (β * X (n + 1)) = 2 * prd X β n := by
      have := O.X_pos (n + 1); rw [prd]; field_simp
    rw [h3]; linarith

lemma exp_Y (j : ℕ) : Real.exp (β * Y j) ≤ X (j + 1) * Real.exp (β * C / X (j + 1)) := by
  have hb := O.hβ
  rw [O.X_succ j, ← Real.exp_add, ← O.X_succ j]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (O.Y_le j) hb.le
  calc _ ≤ _ := this
    _ = _ := by ring

/-- linear growth of the distance of two orbits, as long as it is small -/
lemma dist_le {A s : ℝ} (hA : 0 ≤ A) (hs : 0 ≤ s) {N : ℕ} {w : ℂ} (hw : ‖w - Y 0‖ ≤ A * s)
    (hN : (1 + q) * β * (A * Real.exp (β * C + q * κ + 1)) * s *
      ∑ i ∈ Finset.range N, prd X β i ≤ 1) :
    ∀ j ≤ N, ‖(fc β κ q)^[j] w - Y j‖ ≤ A * Real.exp (β * C + q * κ + 1) * s * prd X β j := by
  have hb := O.hβ; have hk := O.hκ; have hq := O.hq; have hC := O.hC
  set C₁ := β * C + q * κ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set G := A * Real.exp (C₁ + 1) with hG
  have hG0 : 0 ≤ G := by positivity
  have hfin : ∀ j ≤ N, C₁ * ∑ i ∈ Finset.range j, 1 / X (i + 1)
      + (1 + q) * β * G * s * ∑ i ∈ Finset.range j, prd X β i ≤ C₁ + 1 := by
    intro j hj
    refine add_le_add ?_ (le_trans ?_ hN)
    · have h1 := O.sum_inv j
      have h2 : (0:ℝ) < 1 / 2 ^ j := by positivity
      exact mul_le_of_le_one_right hC₁0 (by linarith)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
        fun i _ _ => (O.prd_pos i).le
  have key : ∀ j ≤ N, ‖(fc β κ q)^[j] w - Y j‖ ≤ A * s * prd X β j *
      Real.exp (C₁ * ∑ i ∈ Finset.range j, 1 / X (i + 1)
        + (1 + q) * β * G * s * ∑ i ∈ Finset.range j, prd X β i) := by
    intro j
    induction j with
    | zero => intro _; simpa [prd] using hw
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hp := O.prd_pos j
      have hX := O.X_pos (j + 1)
      have h2 : ‖(fc β κ q)^[j] w - Y j‖ ≤ G * s * prd X β j := by
        refine h1.trans ?_
        calc _ ≤ A * s * prd X β j * Real.exp (C₁ + 1) := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hfin j (by omega)))
                (by positivity)
          _ = _ := by rw [hG]; ring
      have h3 := fc_step (q := q) hb hk hq hX ((O.X_pos j).le.trans (O.Y_ge j)) (O.exp_Y j) hC
        (le_refl ‖(fc β κ q)^[j] w - Y j‖)
      rw [← O.Y_succ j] at h3
      rw [Function.iterate_succ_apply']
      refine h3.trans ?_
      calc _ ≤ β * X (j + 1) * (A * s * prd X β j *
            Real.exp (C₁ * ∑ i ∈ Finset.range j, 1 / X (i + 1)
              + (1 + q) * β * G * s * ∑ i ∈ Finset.range j, prd X β i)) *
            Real.exp (C₁ / X (j + 1) + (1 + q) * β * (G * s * prd X β j)) := by
              gcongr
        _ = A * s * prd X β (j + 1) * (Real.exp (C₁ * ∑ i ∈ Finset.range j, 1 / X (i + 1)
              + (1 + q) * β * G * s * ∑ i ∈ Finset.range j, prd X β i) *
            Real.exp (C₁ / X (j + 1) + (1 + q) * β * (G * s * prd X β j))) := by
              rw [prd]; ring
        _ = _ := by
              rw [← Real.exp_add, Finset.sum_range_succ, Finset.sum_range_succ]
              congr 2; ring
  intro j hj
  refine (key j hj).trans ?_
  have hp := O.prd_pos j
  calc _ ≤ A * s * prd X β j * Real.exp (C₁ + 1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hfin j hj)) (by positivity)
    _ = _ := by rw [hG]; ring

/-- The iterate number `N + 1` on a disk of radius `ρ / prd X β N`. -/
theorem iter_le {H : ℂ → ℂ} {x₀ ρ : ℝ} (hH : DifferentiableAt ℂ H x₀) (h0 : H x₀ = Y 0)
    (hρ : 0 ≤ ρ) : ∃ K : ℝ, ∀ᶠ N in atTop, ∀ v : ℂ, ‖v‖ ≤ ρ / prd X β N →
      ‖(fc β κ q)^[N + 1] (H (x₀ + v))‖ ≤ K * X (N + 1) := by
  have hb := O.hβ; have hk := O.hκ; have hq := O.hq; have hC := O.hC
  obtain ⟨A, hA0, hA⟩ := hH.isBigO_sub.exists_nonneg
  obtain ⟨R₁, hR₁, hA'⟩ := Metric.eventually_nhds_iff_ball.1 hA.bound
  set G := A * Real.exp (β * C + q * κ + 1) with hG
  have hG0 : 0 ≤ G := by positivity
  set E := G * ρ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨Real.exp (β * C) * Real.exp (β * E) + κ * Real.exp (q * β * E), ?_⟩
  have l1 : Tendsto (fun N => ρ / prd X β N) atTop (𝓝 0) := O.prd_top.const_div_atTop _
  have l2 : Tendsto (fun N => (2 * (1 + q) * G * ρ) / X N) atTop (𝓝 0) :=
    O.X_top.const_div_atTop _
  filter_upwards [l1.eventually_lt_const hR₁, l2.eventually_le_const one_pos] with N e1 e2 v hv
  have hp := O.prd_pos N
  have hX := O.X_pos N
  have hX1 := O.X_pos (N + 1)
  have hw : ‖H (x₀ + v) - Y 0‖ ≤ A * ‖v‖ := by
    have := hA' (x₀ + v) (by simpa [dist_eq_norm] using hv.trans_lt e1)
    rw [h0] at this; simpa using this
  have hvp : ‖v‖ * prd X β N ≤ ρ := (le_div_iff₀ hp).1 hv
  have hd := O.dist_le hA0 (norm_nonneg v) hw (N := N) (by
    calc (1 + q) * β * G * ‖v‖ * ∑ i ∈ Finset.range N, prd X β i
        ≤ (1 + q) * β * G * ‖v‖ * (2 * prd X β N / (β * X N)) := by
          gcongr; exact O.sum_prd N
      _ = 2 * (1 + q) * G * (‖v‖ * prd X β N) / X N := by field_simp
      _ ≤ 2 * (1 + q) * G * ρ / X N := by gcongr
      _ ≤ 1 := e2) N le_rfl
  rw [← hG] at hd
  have hd' : ‖(fc β κ q)^[N] (H (x₀ + v)) - Y N‖ ≤ E := by
    refine hd.trans ?_
    rw [hE, mul_assoc]; gcongr
  set w := (fc β κ q)^[N] (H (x₀ + v)) with hwdef
  have hre := (Complex.abs_re_le_norm (w - Y N)).trans hd'
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hre
  have hY0 : 0 ≤ Y N := hX.le.trans (O.Y_ge N)
  rw [Function.iterate_succ_apply', ← hwdef, fc]
  have n1 : ‖cexp (β * w)‖ = Real.exp (β * w.re) := by rw [Complex.norm_exp]; simp
  have n2 : ‖cexp (-(q * β) * w)‖ = Real.exp (-(q * β) * w.re) := by
    rw [Complex.norm_exp]; congr 1; simp
  calc _ ≤ Real.exp (β * w.re) + κ * Real.exp (-(q * β) * w.re) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, n1, n2, Complex.norm_real, Real.norm_of_nonneg hk]
    _ ≤ Real.exp (β * Y N) * Real.exp (β * E) + κ * Real.exp (q * β * E) := by
        rw [← Real.exp_add]
        refine add_le_add (Real.exp_le_exp.2 ?_)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hk)
        · nlinarith [mul_le_mul_of_nonneg_left hre.2 hb.le]
        · nlinarith [mul_le_mul_of_nonneg_left (show -E ≤ w.re by linarith)
            (mul_nonneg hq hb.le)]
    _ ≤ (X (N + 1) * Real.exp (β * C)) * Real.exp (β * E)
        + X (N + 1) * (κ * Real.exp (q * β * E)) := by
        refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) (O.X_one _))
        gcongr
        refine (O.exp_Y N).trans ?_
        gcongr
        exact div_le_self (by positivity) (O.X_one _)
    _ = _ := by ring

end Orbits
end NonAnalytic
