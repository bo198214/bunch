/-
Consequences of the main theorem: `h` is continuous, and neither `A ∘ h` for analytic `A` with
`A' ≠ 0` nor an inverse function of it is analytic anywhere.
-/
import NonAnalyticLean.Main

open Set Filter Topology Metric

namespace NonAnalytic

lemma fr_sub_ge {β κ q : ℝ} (hb : 0 < β) (hk : 0 ≤ κ) (hq : 0 ≤ q) {a b : ℝ} (hab : b ≤ a) :
    β * Real.exp (β * b) * (a - b) ≤ fr β κ q a - fr β κ q b := by
  have h1 := Real.add_one_le_exp (β * (a - b))
  have h2 : Real.exp (β * a) = Real.exp (β * b) * Real.exp (β * (a - b)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(q * β) * a) ≤ Real.exp (-(q * β) * b) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hq hb.le)])
  have h4 := mul_le_mul_of_nonneg_left h3 hk
  have h5 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * b)).le
  unfold fr; rw [h2]; nlinarith

lemma abs_fr_sub_ge {β κ q : ℝ} (hb : 0 < β) (hk : 0 ≤ κ) (hq : 0 ≤ q) {a b c : ℝ}
    (ha : c ≤ a) (hbc : c ≤ b) :
    β * Real.exp (β * c) * |a - b| ≤ |fr β κ q a - fr β κ q b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (fr β κ q a)]; exact this hbc ha (le_of_not_ge hab)
  have h := fr_sub_ge hb hk hq hab
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  refine le_trans ?_ (h.trans (le_abs_self _))
  have := sub_nonneg.2 hab
  gcongr

namespace Conj
variable {β κ q : ℝ} {S : Set ℝ} {h : ℝ → ℝ} (J : Conj β κ q S h)
include J

/-- the distance of values of `h` is controlled by the distance at the next orbit points -/
lemma dist_le_next {x y c : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hcx : c ≤ x) (hcy : c ≤ y) :
    β * Real.exp (β * c) * |h x - h y| ≤ |h (er β x) - h (er β y)| := by
  rw [J.eq x hx, J.eq y hy]
  exact abs_fr_sub_ge J.hβ J.hκ.le J.hq (hcx.trans (J.ge x hx)) (hcy.trans (J.ge y hy))

lemma continuousAt_of_next {x : ℝ} (hx : x ∈ S) (hc : ContinuousAt h (er β x)) :
    ContinuousAt h x := by
  have hb := J.hβ
  have hE : ContinuousAt (er β) x := by unfold er; fun_prop
  have h1 : ContinuousAt (fun y => h (er β y)) x := ContinuousAt.comp (f := er β) hc hE
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero] at h1 ⊢
  set k := β * Real.exp (β * (x - 1)) with hk
  have hk0 : 0 < k := by positivity
  have h2 := h1.const_mul (1 / k)
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [J.isOpen.mem_nhds hx, lt_mem_nhds (show x - 1 < x by linarith)] with y hy hy1
  have := J.dist_le_next hy hx hy1.le (by linarith : x - 1 ≤ x)
  rw [Real.dist_eq, Real.dist_eq, one_div, inv_mul_eq_div, le_div_iff₀ hk0, mul_comm]
  exact this

theorem continuousAt {x : ℝ} (hx : x ∈ S) : ContinuousAt h x := by
  have hb := J.hβ
  obtain ⟨x₁, B, hB⟩ := J.bdd
  -- far to the right the distances at least double
  have hev : ∀ᶠ a in atTop, 0 ≤ a ∧ x₁ ≤ a ∧ 2 ≤ β * Real.exp (β * a) ∧
      ∀ y, a ≤ y → 2 * y ≤ er β y := by
    have t : Tendsto (fun a => β * Real.exp (β * a)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).const_mul_atTop hb
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop x₁, t.eventually_ge_atTop 2,
      (eventually_forall_ge_atTop.2 (eventually_two_mul_le hb))] with a h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨a, ha0, ha1, ha2, ha3⟩ := hev.exists
  have big : ∀ z ∈ S, a + 1 ≤ z → ContinuousAt h z := by
    intro z hz haz
    have hstay : ∀ y, a ≤ y → ∀ n, a ≤ (er β)^[n] y := by
      intro y hy n
      induction n with
      | zero => exact hy
      | succ n ih => rw [Function.iterate_succ_apply']; linarith [ha3 _ ih]
    have hit : ∀ y ∈ S, a ≤ y → ∀ n,
        2 ^ n * |h y - h z| ≤ |h ((er β)^[n] y) - h ((er β)^[n] z)| := by
      intro y hy hay n
      induction n with
      | zero => simp
      | succ n ih =>
        have := J.dist_le_next (J.iter_mem hy n) (J.iter_mem hz n) (hstay y hay n)
          (hstay z (by linarith) n)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
        have h2 := mul_le_mul_of_nonneg_right ha2
          (abs_nonneg (h ((er β)^[n] y) - h ((er β)^[n] z)))
        linarith
    have hB' : ∀ y ∈ S, a ≤ y → |h y - y| ≤ |B| := fun y hy hay => by
      rw [abs_of_nonneg (by linarith [J.ge y hy])]
      linarith [hB y hy (ha1.trans hay), le_abs_self B]
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop
      ((2 * |B| + 1) / ε)).exists
    have hEc : ContinuousAt (er β)^[n] z := by
      refine Continuous.continuousAt (Continuous.iterate ?_ n); unfold er; fun_prop
    filter_upwards [J.isOpen.mem_nhds hz, lt_mem_nhds (show a < z by linarith),
      Metric.continuousAt_iff'.1 hEc 1 one_pos] with y hy hay hd
    have h1 := hit y hy hay.le n
    have h2 := hB' _ (J.iter_mem hy n) (hstay y hay.le n)
    have h3 := hB' _ (J.iter_mem hz n) (hstay z (by linarith) n)
    rw [Real.dist_eq] at hd ⊢
    have h4 : |h ((er β)^[n] y) - h ((er β)^[n] z)| < 2 * |B| + 1 := by
      rw [abs_le] at h2 h3; rw [abs_lt] at hd ⊢; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    rw [div_lt_iff₀ hε] at hn
    have h5 : 2 ^ n * |h y - h z| < 2 ^ n * ε := by linarith
    exact lt_of_mul_lt_mul_left h5 (by positivity)
  obtain ⟨m, hm⟩ := ((J.top x hx).eventually_ge_atTop (a + 1)).exists
  have down : ∀ n, ContinuousAt h ((er β)^[n] x) → ContinuousAt h x := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih =>
      intro hc; rw [Function.iterate_succ_apply'] at hc
      exact ih (J.continuousAt_of_next (J.iter_mem hx n) hc)
  exact down m (big _ (J.iter_mem hx m) hm)

/-- No Abel function `A ∘ h` with analytic `A`, `A' ≠ 0`, is analytic anywhere. -/
theorem comp_not_analyticAt {A : ℝ → ℝ} {x : ℝ} (hx : x ∈ S) (hA : AnalyticAt ℝ A (h x))
    (hA' : deriv A (h x) ≠ 0) : ¬ AnalyticAt ℝ (fun y => A (h y)) x := by
  intro ha
  refine J.not_analyticAt hx ?_
  have h1 := hA.analyticAt_localInverse hA'
  have h2 : AnalyticAt ℝ (fun y => hA.hasStrictDerivAt.localInverse A _ _ hA' (A (h y))) x :=
    AnalyticAt.comp (f := fun y => A (h y)) h1 ha
  refine h2.congr ?_
  exact (J.continuousAt hx).eventually
    (hA.hasStrictDerivAt.hasStrictFDerivAt_equiv hA').eventually_left_inverse

end Conj

/-- If `F` is continuous and nowhere analytic on the open set `S`, then an inverse function of it
is analytic at no point of `F(S)`. -/
theorem inverse_not_analyticAt {F σ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hc : ∀ x ∈ S, ContinuousAt F x) (hn : ∀ x ∈ S, ¬ AnalyticAt ℝ F x)
    (hσ : ∀ x ∈ S, σ (F x) = x) {x : ℝ} (hx : x ∈ S) : ¬ AnalyticAt ℝ σ (F x) := by
  intro ha
  have hinj : ∀ y ∈ S, F y = F x → y = x := fun y hy h => by rw [← hσ y hy, h, hσ x hx]
  have hne : ∀ᶠ y in 𝓝[≠] x, F y ∈ ({F x}ᶜ : Set ℝ) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hS.mem_nhds hx)] with y h1 h2 h3
    exact h1 (hinj y h2 h3)
  have ht : Tendsto F (𝓝[≠] x) (𝓝[≠] (F x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hc x hx).tendsto.mono_left nhdsWithin_le_nhds, hne⟩
  rcases ha.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · -- `σ` would be constant
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and ha.eventually_analyticAt)
    have hcst : ∀ t ∈ ball (F x) r, σ t = σ (F x) := fun t ht =>
      (convex_ball (F x) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun s hs => (h1 s hs).2.differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [fderivWithin_of_isOpen isOpen_ball hs]
          ext; simp [(h1 s hs).1]) ht (mem_ball_self hr)
    have h2 : ∀ᶠ y in 𝓝[≠] x, False := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hS.mem_nhds hx),
        nhdsWithin_le_nhds ((hc x hx).eventually_mem (ball_mem_nhds _ hr))] with y h3 h4 h5
      have := hcst _ h5
      rw [hσ y h4, hσ x hx] at this; exact h3 this
    exact h2.exists.elim fun _ h => h
  · have hev : ∀ᶠ y in 𝓝[≠] x, deriv σ (F y) ≠ 0 ∧ AnalyticAt ℝ σ (F y) ∧ y ∈ S := by
      filter_upwards [ht.eventually h0,
        ht.eventually (nhdsWithin_le_nhds ha.eventually_analyticAt),
        nhdsWithin_le_nhds (hS.mem_nhds hx)] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨y, h1, h2, h3⟩ := hev.exists
    refine hn y h3 ?_
    have hl := h2.analyticAt_localInverse h1
    rw [hσ y h3] at hl
    refine hl.congr ?_
    have h4 := (h2.hasStrictDerivAt.hasStrictFDerivAt_equiv h1).eventually_left_inverse
    filter_upwards [(hc y h3).eventually h4, hS.mem_nhds h3] with z h5 h6
    rw [hσ z h6] at h5
    exact h5

end NonAnalytic
