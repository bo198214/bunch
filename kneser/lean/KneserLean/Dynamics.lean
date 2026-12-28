import KneserLean.Orbits

/-!
# Orbits of `b^z` in the strip `Σ`

No orbit stays in the closed strip for ever, except on the real axis and at `p`. As a consequence,
`q = e^{2πi α_p}` leaves every compact subset of `W = q(Σ) ∪ {0}` when `z ∈ Σ` tends to a real point.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

lemma continuous_ex (b : ℝ) : Continuous (ex b) := by unfold ex; fun_prop

lemma continuous_iter_ex (b : ℝ) (n : ℕ) : Continuous ((ex b)^[n]) := (continuous_ex b).iterate n

lemma ex_ofReal (b x : ℝ) : ex b (x : ℂ) = ((Real.exp (x * Real.log b) : ℝ) : ℂ) := by
  rw [ex]; push_cast; rfl

lemma iter_ex_ofReal (b x : ℝ) (n : ℕ) :
    (ex b)^[n] (x : ℂ) = (((fun x => Real.exp (x * Real.log b))^[n] x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ex_ofReal]

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

lemma ex_re (w : ℂ) : (ex b w).re = Real.exp (w.re * Real.log b) * Real.cos (w.im * Real.log b) := by
  rw [ex, Complex.exp_re]; simp

lemma y_pos : 0 < p.im * Real.log b := mul_pos B.im_pos B.L_pos

lemma sin_y_pos : 0 < Real.sin (p.im * Real.log b) :=
  Real.sin_pos_of_pos_of_lt_pi B.y_pos B.im_lt

lemma re_p : p.re = Real.exp (p.re * Real.log b) * Real.cos (p.im * Real.log b) := by
  have := B.ex_re p; rwa [B.ex_p] at this
lemma im_p : p.im = Real.exp (p.re * Real.log b) * Real.sin (p.im * Real.log b) := by
  have := B.ex_im p; rwa [B.ex_p] at this

/-- `b > η`: the real exponential stays above the diagonal. -/
lemma real_growth : ∃ δ > 0, ∀ x : ℝ, x + δ ≤ Real.exp (x * Real.log b) := by
  have hL := B.L_pos
  have hy := B.y_pos
  have hs := B.sin_y_pos
  set L := Real.log b with hLdef
  set y := p.im * L with hydef
  have hcos : y * Real.cos y < Real.sin y := by
    rcases le_or_gt (Real.cos y) 0 with h | h
    · nlinarith
    · have h1 : y < π / 2 := by
        by_contra hc
        exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc)
          (by linarith [B.im_lt])) (not_le.2 h)
      have := Real.lt_tan hy h1
      rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ h] at this
  have hsy : Real.sin y < y := Real.sin_lt hy
  have hlog : -1 < Real.log L := by
    have e1 : y = Real.exp (p.re * L) * Real.sin y * L := by
      conv_lhs => rw [hydef, B.im_p]
    have e2 : Real.log y = p.re * L + Real.log (Real.sin y) + Real.log L := by
      conv_lhs => rw [e1]
      rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (Real.exp_pos _).ne' hs.ne',
        Real.log_exp]
    have e3 : p.re * L * Real.sin y = y * Real.cos y := by
      have h1 := B.re_p
      have h2 := B.im_p
      rw [← hLdef, ← hydef] at h1 h2
      have : p.re * Real.sin y = p.im * Real.cos y := by
        calc p.re * Real.sin y = Real.exp (p.re * L) * Real.cos y * Real.sin y := by rw [← h1]
          _ = Real.exp (p.re * L) * Real.sin y * Real.cos y := by ring
          _ = _ := by rw [← h2]
      rw [hydef]; linear_combination L * this
    have e4 : p.re * L < 1 := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have e5 := Real.log_lt_log hs hsy
    linarith
  refine ⟨(1 + Real.log L) / L, div_pos (by linarith) hL, fun x => ?_⟩
  have h1 := Real.add_one_le_exp (x * L + Real.log L)
  rw [Real.exp_add, Real.exp_log hL] at h1
  have : (x + (1 + Real.log L) / L) * L ≤ Real.exp (x * L) * L := by
    field_simp; linarith
  exact le_of_mul_le_mul_right this hL

lemma iter_real_ge {δ : ℝ} (h : ∀ x : ℝ, x + δ ≤ Real.exp (x * Real.log b)) (x : ℝ) (n : ℕ) :
    x + n * δ ≤ ((ex b)^[n] (x : ℂ)).re := by
  rw [iter_ex_ofReal, Complex.ofReal_re]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ (h _)
    push_cast; linarith

lemma iter_real_large (x M : ℝ) : ∃ n : ℕ, M < ((ex b)^[n] (x : ℂ)).re := by
  obtain ⟨δ, hδ, h⟩ := B.real_growth
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - x) / δ)
  refine ⟨n, lt_of_lt_of_le ?_ (B.iter_real_ge h x n)⟩
  rw [div_lt_iff₀ hδ] at hn; linarith

lemma im_ex_pos {z : ℂ} (h0 : 0 < z.im) (h1 : z.im ≤ p.im) : 0 < (ex b z).im := by
  have hL := B.L_pos
  rw [B.ex_im]
  refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  exact lt_of_le_of_lt (by gcongr) B.im_lt

/-- In the right part of the strip orbits move to the right, and away from the real axis. -/
lemma growth : ∃ M : ℝ, ∀ z : ℂ, 0 < z.im → z.im ≤ p.im → (ex b z).im ≤ p.im → M ≤ z.re →
    z.re + 1 ≤ (ex b z).re ∧ 2 * z.im ≤ (ex b z).im := by
  have hL := B.L_pos
  have hy := B.y_pos
  have hs := B.sin_y_pos
  have hd := B.im_pos
  set L := Real.log b with hLdef
  set y := p.im * L with hydef
  have ht : Tendsto (fun x : ℝ => x * L) atTop atTop := tendsto_id.atTop_mul_const hL
  have e1 := (Real.tendsto_exp_div_pow_atTop 1).comp ht |>.eventually_ge_atTop (2 / L)
  have e2 := (Real.tendsto_exp_atTop.comp ht).eventually_gt_atTop (p.im / Real.sin y)
  have e3 := (Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop (2 * y / (Real.sin y * L))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (eventually_ge_atTop (1 + p.im)))))
  refine ⟨M, fun z h0 h1 h2 h3 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hM z.re h3
  simp only [Function.comp, pow_one] at g1 g2 g3
  set E := Real.exp (z.re * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hzre : 0 < z.re := by linarith
  set t := z.im * L with ht'
  have ht0 : 0 < t := by positivity
  have hty : t ≤ y := by rw [ht', hydef]; gcongr
  have hyp : y < π := B.im_lt
  have him : (ex b z).im = E * Real.sin t := B.ex_im z
  have hre : (ex b z).re = E * Real.cos t := B.ex_re z
  have hE2 : 2 * z.re ≤ E := by
    rw [div_le_div_iff₀ hL (by positivity)] at g1
    nlinarith
  have hcos : 0 ≤ Real.cos t := by
    by_contra hc
    have ht2 : π / 2 < t := by
      by_contra h
      exact hc (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], not_lt.1 h⟩)
    have h5 : Real.sin y ≤ Real.sin t := by
      rw [← Real.sin_pi_sub y, ← Real.sin_pi_sub t]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h6 : p.im < E * Real.sin y := (div_lt_iff₀ hs).1 g2
    have h7 : E * Real.sin y ≤ E * Real.sin t := by gcongr
    linarith
  constructor
  · have h4 : E ≤ (ex b z).re + (ex b z).im := by
      rw [him, hre, ← mul_add]
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
      have : 1 ≤ Real.cos t + Real.sin t := by
        nlinarith [Real.sin_sq_add_cos_sq t, mul_nonneg hcos hsin.le]
      nlinarith
    linarith
  · -- concavity of the sine
    have h5 : t / y * Real.sin y ≤ Real.sin t := by
      have h := strictConcaveOn_sin_Icc.concaveOn.2 (left_mem_Icc.2 Real.pi_pos.le)
        (show y ∈ Icc 0 π from ⟨hy.le, hyp.le⟩) 
        (show (0 : ℝ) ≤ 1 - t / y by rw [sub_nonneg]; exact (div_le_one hy).2 hty)
        (show (0 : ℝ) ≤ t / y by positivity) (by ring)
      simp only [smul_eq_mul, mul_zero, Real.sin_zero, zero_add] at h
      rwa [div_mul_cancel₀ _ hy.ne'] at h
    rw [him]
    rw [div_le_iff₀ (by positivity)] at g3
    calc 2 * z.im = 2 * y * (z.im / y) := by field_simp
      _ ≤ E * (Real.sin y * L) * (z.im / y) := by gcongr
      _ = E * (t / y * Real.sin y) := by rw [ht']; ring
      _ ≤ E * Real.sin t := by gcongr

/-- An orbit in the strip does not return from the right. -/
lemma orb_re_ge {M : ℝ} (hM : ∀ z : ℂ, 0 < z.im → z.im ≤ p.im → (ex b z).im ≤ p.im → M ≤ z.re →
    z.re + 1 ≤ (ex b z).re ∧ 2 * z.im ≤ (ex b z).im) {z : ℂ} {m n : ℕ} (hmn : m ≤ n)
    (hz : ∀ j ≤ n, (ex b)^[j] z ∈ Str p) (hre : M ≤ ((ex b)^[m] z).re) :
    ((ex b)^[m] z).re ≤ ((ex b)^[n] z).re := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have h1 := ih fun j hj => hz j (by omega)
    have h2 := hz n (by omega)
    have h3 := hz (n + 1) le_rfl
    rw [Function.iterate_succ_apply'] at h3 ⊢
    have := (hM _ h2.1 h2.2.le h3.2.le (hre.trans h1)).1
    linarith

lemma iter_im_pos {w : ℂ} (hw : w ∈ HH) {n : ℕ} (h : ∀ j < n, ((ex b)^[j] w).im ≤ p.im) :
    0 < ((ex b)^[n] w).im := by
  induction n with
  | zero => exact hw
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact B.im_ex_pos (ih fun j hj => h j (by omega)) (h n (by omega))

/-- A bounded orbit in the closed strip has a real limit point. -/
lemma exists_real_limit {w : ℂ} (hw : w ∈ HH) (hwp : w ≠ p)
    (hpos : ∀ n, 0 < ((ex b)^[n] w).im) (hle : ∀ n, ((ex b)^[n] w).im ≤ p.im)
    {K : Set ℂ} (hKc : IsCompact K) (hK0 : ∀ z ∈ K, 0 ≤ z.im) (hmem : ∀ n, (ex b)^[n + 1] w ∈ K) :
    ∃ x : ℝ, ∀ V ∈ 𝓝 (x : ℂ), ∃ n, (ex b)^[n] w ∈ V := by
  have hcc : ContinuousOn (fun z => ‖cay p z‖) K := by
    have h0 : ContinuousOn (cay p) K := by
      unfold cay
      have e1 : Continuous fun z : ℂ => z - p := continuous_id.sub continuous_const
      have e2 : Continuous fun z : ℂ => z - conj p := continuous_id.sub continuous_const
      refine e1.continuousOn.div e2.continuousOn fun z hz h => ?_
      have h1 := congrArg Complex.im h
      have h2 : 0 ≤ z.im := hK0 z hz
      simp at h1
      linarith [B.im_pos]
    exact h0.norm
  by_cases hall : ∃ ρ < 1, ∀ n, ‖cay p ((ex b)^[n + 1] w)‖ ≤ ρ
  · exfalso
    obtain ⟨ρ, hρ, h⟩ := hall
    obtain ⟨q, hq0, hq1, hq⟩ := B.iter_contract hρ
    have hback : ∀ n, (lg b)^[n] ((ex b)^[n] w) = w := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', B.lg_ex, ih]
        · have := mul_pos (hpos n) B.L_pos; linarith [Real.pi_pos]
        · have h1 := B.im_lt; have h2 := hle n; have h3 := B.L_pos
          exact (mul_le_mul_of_nonneg_right h2 h3.le).trans h1.le
    have h2 : ∀ n, ‖cay p w‖ ≤ q ^ (n + 1) := by
      intro n
      have h3 := hq _ (hpos (n + 1)) (h n) (n + 1)
      rw [hback] at h3
      exact h3.trans (mul_le_of_le_one_right (by positivity) ((h n).trans hρ.le))
    have h3 : ‖cay p w‖ ≤ 0 := ge_of_tendsto'
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)) h2
    have h4 : cay p w = 0 := norm_le_zero_iff.1 h3
    rw [cay, div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · exact hwp (sub_eq_zero.1 h4)
    · exact cay_den B.p_mem hw h4
  · push Not at hall
    have hex : ∀ k : ℕ, ∃ n, 1 - 1 / ((k : ℝ) + 1) < ‖cay p ((ex b)^[n + 1] w)‖ := fun k =>
      hall _ (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                 linarith)
    choose n hn using hex
    obtain ⟨a, haK, φ, hφ, hlim⟩ := hKc.tendsto_subseq fun k => hmem (n k)
    have h1 : Tendsto (fun k => ‖cay p ((ex b)^[n (φ k) + 1] w)‖) atTop (𝓝 ‖cay p a‖) :=
      (hcc a haK).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun k => hmem (n (φ k))⟩)
    have h2 : Tendsto (fun k => 1 - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub 1
    have h3 : 1 - 0 ≤ ‖cay p a‖ := le_of_tendsto_of_tendsto' h2 h1 fun k => (hn (φ k)).le
    have h4 : a.im = 0 := by
      by_contra hne
      have : 0 < a.im := lt_of_le_of_ne (hK0 a haK) (Ne.symm hne)
      have := norm_cay_lt B.p_mem this
      linarith
    refine ⟨a.re, fun V hV => ?_⟩
    have h5 : ((a.re : ℝ) : ℂ) = a := Complex.ext rfl (by simp [h4])
    rw [h5] at hV
    obtain ⟨k, hk⟩ := (hlim.eventually hV).exists
    exact ⟨_, hk⟩

/-- **No orbit stays in the closed strip.** -/
theorem exists_exit {w : ℂ} (hw : w ∈ HH) (hwp : w ≠ p) : ∃ n, p.im < ((ex b)^[n] w).im := by
  by_contra hcon
  have hle : ∀ n, ((ex b)^[n] w).im ≤ p.im := fun n => not_lt.1 fun h => hcon ⟨n, h⟩
  have hpos : ∀ n, 0 < ((ex b)^[n] w).im := fun n => B.iter_im_pos hw fun j _ => hle j
  obtain ⟨M, hM⟩ := B.growth
  -- the orbit does not enter `Re ≥ M`
  have hbd : ∀ n, ((ex b)^[n] w).re < M := by
    intro n
    by_contra hc
    have h1 : ∀ k : ℕ, M ≤ ((ex b)^[n + k] w).re ∧
        2 ^ k * ((ex b)^[n] w).im ≤ ((ex b)^[n + k] w).im := by
      intro k
      induction k with
      | zero => exact ⟨not_lt.1 hc, by simp⟩
      | succ k ih =>
        have h2 := hle (n + k + 1)
        rw [Function.iterate_succ_apply'] at h2
        have h3 := hM _ (hpos (n + k)) (hle (n + k)) h2 ih.1
        rw [← add_assoc, Function.iterate_succ_apply']
        exact ⟨by linarith [ih.1], by rw [pow_succ]; linarith [ih.2]⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (p.im / ((ex b)^[n] w).im) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ (hpos n)] at hk
    linarith [(h1 k).2, hle (n + k)]
  -- so it stays in a compact set
  set R := Real.exp (M * Real.log b) with hR
  set K : Set ℂ := closedBall 0 R ∩ {z | 0 ≤ z.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hmem : ∀ n, (ex b)^[n + 1] w ∈ K := by
    intro n
    refine ⟨?_, (hpos _).le⟩
    rw [Function.iterate_succ_apply', mem_closedBall_zero_iff, B.norm_ex, hR]
    have := (hbd n).le
    have := B.L_pos
    gcongr
  obtain ⟨x, hx⟩ := B.exists_real_limit hw hwp hpos hle hKc (fun z hz => hz.2) hmem
  obtain ⟨m, hm⟩ := B.iter_real_large x M
  have hV : {z : ℂ | M < ((ex b)^[m] z).re} ∈ 𝓝 (x : ℂ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_iter_ex b m))).mem_nhds hm
  obtain ⟨n, hn⟩ := hx _ hV
  have h1 : M < ((ex b)^[m] ((ex b)^[n] w)).re := hn
  rw [← Function.iterate_add_apply] at h1
  exact absurd (hbd _) (not_lt.2 h1.le)

lemma AA_iter {w : ℂ} {n : ℕ} (h : ∀ j < n, (ex b)^[j] w ∈ Str p) :
    AA b p ((ex b)^[n] w) = AA b p w + n * ll b p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', B.AA_ex (h n (by omega)), ih fun j hj => h j (by omega)]
    push_cast; ring

/-- Orbits that start near a point of `Σ ∪ {p}` leave `Σ` after a bounded number of steps. -/
lemma exit_near {w₀ : ℂ} (hw₀ : w₀ ∈ Str p ∨ w₀ = p) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 w₀, ¬ ∀ j ≤ N, (ex b)^[j] w ∈ Str p := by
  rcases hw₀ with h | rfl
  · obtain ⟨N, hN⟩ := B.exists_exit (Str_sub h) (B.ne_p_of_Str h)
    refine ⟨N, ?_⟩
    have : ∀ᶠ w in 𝓝 w₀, p.im < ((ex b)^[N] w).im :=
      (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_iter_ex b N))).mem_nhds hN
    filter_upwards [this] with w hw h2
    exact absurd (h2 N le_rfl).2 (not_lt.2 hw.le)
  · -- near `p` the orbits rotate
    obtain ⟨N, hN⟩ := exists_nat_gt ((π + 2) / (w₀.im * Real.log b))
    rw [div_lt_iff₀ B.y_pos] at hN
    refine ⟨N, ?_⟩
    have hG : ContinuousAt (GG b w₀) w₀ :=
      (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
    have hfix : (ex b)^[N] w₀ = w₀ := Function.iterate_fixed B.ex_p N
    have hG2 : ContinuousAt (fun w => GG b w₀ ((ex b)^[N] w)) w₀ :=
      ContinuousAt.comp (f := (ex b)^[N]) (g := GG b w₀) (by rw [hfix]; exact hG)
        (continuous_iter_ex b N).continuousAt
    have e1 : ∀ᶠ w in 𝓝 w₀, ‖GG b w₀ w‖ < 1 :=
      hG.norm.eventually_lt_const (by simp [B.GG_p])
    have e2 : ∀ᶠ w in 𝓝 w₀, ‖GG b w₀ ((ex b)^[N] w)‖ < 1 :=
      hG2.norm.eventually_lt_const (by simp [hfix, B.GG_p])
    filter_upwards [e1, e2] with w h1 h2 h3
    have h4 := congrArg Complex.im (B.AA_iter (w := w) (n := N) fun j hj => h3 j hj.le)
    have h5 := B.log_im_Str (h3 0 (Nat.zero_le _))
    have h6 := B.log_im_Str (h3 N le_rfl)
    have h7 := (abs_le.1 (Complex.abs_im_le_norm (GG b w₀ w)))
    have h8 := (abs_le.1 (Complex.abs_im_le_norm (GG b w₀ ((ex b)^[N] w))))
    have h9 : ((N : ℂ) * ll b w₀).im = N * (w₀.im * Real.log b) := by
      rw [← B.ll_im]; simp
    simp only [AA, Complex.add_im, h9] at h4
    simp only [Function.iterate_zero, id] at h5
    linarith [h5.1, h6.2, h7.1, h7.2, h8.1, h8.2]

/-- Points of `Σ` near a real point `x` are not equivalent to points near `w₀ ∈ Σ ∪ {p}`. -/
theorem separate {w₀ : ℂ} (hw₀ : w₀ ∈ Str p ∨ w₀ = p) (x : ℝ) :
    ∃ V ∈ 𝓝 (x : ℂ), ∃ V' ∈ 𝓝 w₀, ∀ z ∈ V ∩ Str p, ∀ w ∈ V' ∩ Str p, qq b p z ≠ qq b p w := by
  have hw₀H : w₀ ∈ HH := by
    rcases hw₀ with h | rfl
    · exact Str_sub h
    · exact B.p_mem
  obtain ⟨M, hM⟩ := B.growth
  obtain ⟨m, hm⟩ := B.iter_real_large x (max M (w₀.re + 1))
  obtain ⟨N, hN⟩ := B.exit_near hw₀
  have a1 : ∀ᶠ z in 𝓝 (x : ℂ), max M (w₀.re + 1) < ((ex b)^[m] z).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_iter_ex b m))).mem_nhds hm
  have a2 : ∀ᶠ w in 𝓝 w₀, w.re < w₀.re + 1 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp)
  have hne : ∀ n, (ex b)^[n] (x : ℂ) ≠ w₀ := by
    intro n h
    have h1 : 0 < w₀.im := hw₀H
    rw [← h, iter_ex_ofReal, Complex.ofReal_im] at h1
    exact lt_irrefl _ h1
  have a3 : ∀ᶠ zw in 𝓝 (x : ℂ) ×ˢ 𝓝 w₀, ∀ n ∈ Iio m, (ex b)^[n] zw.1 ≠ zw.2 := by
    rw [eventually_all_finite (finite_Iio m)]
    intro n _
    have h1 : Tendsto (fun zw : ℂ × ℂ => ((ex b)^[n] zw.1, zw.2)) (𝓝 (x : ℂ) ×ˢ 𝓝 w₀)
        (𝓝 ((ex b)^[n] (x : ℂ)) ×ˢ 𝓝 w₀) :=
      (((continuous_iter_ex b n).tendsto _).comp tendsto_fst).prodMk tendsto_snd
    exact h1.eventually (by
      rw [← nhds_prod_eq]
      exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hne n))
  have a4 : ∀ᶠ zw in 𝓝 (x : ℂ) ×ˢ 𝓝 w₀, ∀ n ∈ Iic N, ¬ Orb b p n zw.2 zw.1 := by
    rw [eventually_all_finite (finite_Iic N)]
    intro n _
    by_cases hc : ∀ j ≤ n, ((ex b)^[j] w₀).im ≤ p.im
    · have h2 : (ex b)^[n] w₀ ≠ x := by
        intro h
        have h1 := B.iter_im_pos hw₀H (n := n) fun j hj => hc j hj.le
        rw [h, Complex.ofReal_im] at h1
        exact lt_irrefl _ h1
      have h1 : Tendsto (fun zw : ℂ × ℂ => ((ex b)^[n] zw.2, zw.1)) (𝓝 (x : ℂ) ×ˢ 𝓝 w₀)
          (𝓝 ((ex b)^[n] w₀) ×ˢ 𝓝 (x : ℂ)) :=
        (((continuous_iter_ex b n).tendsto _).comp tendsto_snd).prodMk tendsto_fst
      have h3 := h1.eventually (p := fun q => q.1 ≠ q.2) (by
        rw [← nhds_prod_eq]
        exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h2)
      filter_upwards [h3] with zw h4 h5 using h4 h5.1
    · push Not at hc
      obtain ⟨j, hj, h1⟩ := hc
      have h2 : ∀ᶠ w in 𝓝 w₀, p.im < ((ex b)^[j] w).im :=
        (isOpen_lt continuous_const
          (Complex.continuous_im.comp (continuous_iter_ex b j))).mem_nhds h1
      filter_upwards [tendsto_snd.eventually h2] with zw h3 h4
      exact absurd (h4.2 j hj).2 (not_lt.2 h3.le)
  have all := (a1.prod_inl (𝓝 w₀)).and ((a2.prod_inr (𝓝 (x : ℂ))).and
    ((hN.prod_inr (𝓝 (x : ℂ))).and (a3.and a4)))
  obtain ⟨P, hP, P', hP', hall⟩ := eventually_prod_iff.1 all
  refine ⟨{z | P z}, hP, {w | P' w}, hP', fun z hz w hw hq => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := hall hz.1 hw.1
  simp only at g1 g2 g3 g4 g5
  obtain ⟨n, h | h⟩ := B.orb_of_qq hz.2 hw.2 hq
  · rcases lt_or_ge n m with hnm | hnm
    · exact g4 n hnm h.1
    · have h1 := B.orb_re_ge hM hnm h.2 ((le_max_left _ _).trans g1.le)
      rw [h.1] at h1
      linarith [le_max_right M (w₀.re + 1)]
  · rcases le_or_gt n N with hnN | hnN
    · exact g5 n hnN h
    · exact g3 fun j hj => h.2 j (hj.trans hnN.le)

end Base
end Levenstein
