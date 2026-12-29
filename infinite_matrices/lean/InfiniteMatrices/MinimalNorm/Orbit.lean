import ShishikuraLean.ExpSickle

/-!
# Continuation of Kneser's function to the disc

`D` is the disc around `0` with the fixed points `p` and `p̄` of `f(z) = b^z` on its boundary, `HE p` the part of
its closure to the right of the line through `p` and `p̄`, without `p` and `p̄`.

* `exists_exit`: every orbit that starts in the closed disc, except at `p` and `p̄`, reaches `HE p`,
  and stays in the closed disc until then.
* `PS b p Φ`: the continuation of Kneser's function `Φ` to the disc.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

variable {b : ℝ} {p : ℂ}

/-- the closed disc without the two fixed points -/
def DD (p : ℂ) : Set ℂ := {z | ‖z‖ ≤ ‖p‖ ∧ z ≠ p ∧ z ≠ conj p}

section
variable (B : Base b p)
include B

lemma rho_pos : 0 < ‖p‖ := norm_pos_iff.2 B.p_ne

lemma norm_ex_lt {z : ℂ} : ‖ex b z‖ < ‖p‖ ↔ z.re < p.re := by
  rw [B.norm_ex, norm_p B, Real.exp_lt_exp, mul_lt_mul_iff_left₀ B.L_pos]

lemma norm_ex_le {z : ℂ} : ‖ex b z‖ ≤ ‖p‖ ↔ z.re ≤ p.re := by
  rw [B.norm_ex, norm_p B, Real.exp_le_exp, mul_le_mul_iff_left₀ B.L_pos]

lemma im_lt_pi {z : ℂ} (h1 : ‖z‖ ≤ ‖p‖) (h2 : z.re ≤ p.re) : |z.im| * Real.log b < π := by
  have hL := B.L_pos
  have hd := B.im_pos
  rcases le_or_gt p.re 0 with ha | ha
  · have h3 : |z.im| ≤ |p.im| := by
      rw [← sq_le_sq]
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [norm_sq_eq, norm_sq_eq] at this
      nlinarith
    rw [abs_of_pos hd] at h3
    exact (mul_le_mul_of_nonneg_right h3 hL.le).trans_lt B.im_lt
  · have hy := B.y_pos
    set y := p.im * Real.log b with hydef
    have hcos : 0 < Real.cos y := by
      have := B.re_p
      rw [this] at ha
      exact (pos_iff_pos_of_mul_pos ha).1 (Real.exp_pos _)
    have hy2 : y < π / 2 := by
      by_contra hc
      exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc)
        (by linarith [B.im_lt])) (not_le.2 hcos)
    have h3 := Real.mul_lt_sin hy hy2
    have h4 : p.im = ‖p‖ * Real.sin y := by rw [norm_p B]; exact B.im_p
    have h5 : ‖p‖ * Real.log b < π := by
      by_contra hc
      have h6 : y = ‖p‖ * Real.log b * Real.sin y := by
        conv_lhs => rw [hydef, h4]
        ring
      have h7 : π * Real.sin y ≤ y := by
        conv_rhs => rw [h6]
        exact mul_le_mul_of_nonneg_right (not_lt.1 hc) B.sin_y_pos.le
      have h8 : π * (2 / π * y) < π * Real.sin y := mul_lt_mul_of_pos_left h3 Real.pi_pos
      have h9 : π * (2 / π * y) = 2 * y := by field_simp
      linarith
    exact (mul_le_mul_of_nonneg_right ((abs_im_le_norm z).trans h1) hL.le).trans_lt h5

/-- An orbit in a compact part of the closed upper half plane has a real limit point. -/
lemma exists_real_limit {w : ℂ} (hwp : w ≠ p)
    (hpos : ∀ n, 0 < ((ex b)^[n] w).im) (hle : ∀ n, ((ex b)^[n] w).im * Real.log b ≤ π)
    {K : Set ℂ} (hKc : IsCompact K) (hK0 : ∀ z ∈ K, 0 ≤ z.im) (hmem : ∀ n, (ex b)^[n] w ∈ K) :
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
  by_cases hall : ∃ ρ < 1, ∀ n, ‖cay p ((ex b)^[n] w)‖ ≤ ρ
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
        · exact hle n
    have h2 : ∀ n, ‖cay p w‖ ≤ q ^ n := by
      intro n
      have h3 := hq _ (hpos n) (h n) n
      rw [hback] at h3
      exact h3.trans (mul_le_of_le_one_right (by positivity) ((h n).trans hρ.le))
    have h3 : ‖cay p w‖ ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1) h2
    have h4 : cay p w = 0 := norm_le_zero_iff.1 h3
    rw [cay, div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · exact hwp (sub_eq_zero.1 h4)
    · exact cay_den B.p_mem (hpos 0) h4
  · push Not at hall
    have hex : ∀ k : ℕ, ∃ n, 1 - 1 / ((k : ℝ) + 1) < ‖cay p ((ex b)^[n] w)‖ := fun k =>
      hall _ (by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                 linarith)
    choose n hn using hex
    obtain ⟨a, haK, φ, hφ, hlim⟩ := hKc.tendsto_subseq fun k => hmem (n k)
    have h1 : Tendsto (fun k => ‖cay p ((ex b)^[n (φ k)] w)‖) atTop (𝓝 ‖cay p a‖) :=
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

omit B in
lemma iter_conj (z : ℂ) (n : ℕ) : (ex b)^[n] (conj z) = conj ((ex b)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ex_conj]

/-- **Lemma 1 of the article.** -/
theorem exists_exit {z : ℂ} (hz : z ∈ DD p) : ∃ k, p.re ≤ ((ex b)^[k] z).re := by
  by_contra hcon
  push Not at hcon
  have hL := B.L_pos
  have hball : ∀ w : ℂ, ‖w‖ ≤ ‖p‖ → (∀ k, ((ex b)^[k] w).re < p.re) → ∀ n, ‖(ex b)^[n] w‖ ≤ ‖p‖ := by
    intro w hw h n
    cases n with
    | zero => exact hw
    | succ n => rw [Function.iterate_succ_apply']; exact (norm_ex_le B).2 (h n).le
  -- the limit point
  have key : ∀ x : ℝ, (∀ V ∈ 𝓝 (x : ℂ), ∃ n, (ex b)^[n] z ∈ V) → False := by
    intro x hx
    obtain ⟨m, hm⟩ := B.iter_real_large x p.re
    obtain ⟨n, hn⟩ := hx {w | p.re < ((ex b)^[m] w).re}
      ((isOpen_lt continuous_const
        (continuous_re.comp (continuous_iter_ex b m))).mem_nhds hm)
    have h1 : p.re < ((ex b)^[m] ((ex b)^[n] z)).re := hn
    rw [← Function.iterate_add_apply] at h1
    exact absurd (hcon (m + n)) (not_lt.2 h1.le)
  have up : ∀ w : ℂ, 0 < w.im → w ≠ p → ‖w‖ ≤ ‖p‖ → (∀ k, ((ex b)^[k] w).re < p.re) →
      ∃ x : ℝ, ∀ V ∈ 𝓝 (x : ℂ), ∃ n, (ex b)^[n] w ∈ V := by
    intro w hw hwp hwn h
    have hb := hball w hwn h
    have hpi : ∀ n, ((ex b)^[n] w).im * Real.log b < π := fun n =>
      (mul_le_mul_of_nonneg_right (le_abs_self _) hL.le).trans_lt (im_lt_pi B (hb n) (h n).le)
    have hpos : ∀ n, 0 < ((ex b)^[n] w).im := by
      intro n
      induction n with
      | zero => exact hw
      | succ n ih =>
        rw [Function.iterate_succ_apply', B.ex_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (mul_pos ih hL) (hpi n))
    exact exists_real_limit B hwp hpos (fun n => (hpi n).le)
      ((isCompact_closedBall (0 : ℂ) ‖p‖).inter_right (isClosed_le continuous_const continuous_im))
      (fun z hz => hz.2) fun n => ⟨by simpa using hb n, (hpos n).le⟩
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨x, hx⟩ := up (conj z) (by simpa using h) (fun h => hz.2.2 (by rw [← h, conj_conj]))
      (by simpa using hz.1) (fun k => by rw [iter_conj]; simpa using hcon k)
    refine key x fun V hV => ?_
    obtain ⟨n, hn⟩ := hx (conj ⁻¹' V) (by
      refine continuous_conj.continuousAt.preimage_mem_nhds ?_
      rwa [conj_ofReal])
    refine ⟨n, ?_⟩
    rw [iter_conj, mem_preimage, conj_conj] at hn
    exact hn
  · refine key z.re fun V hV => ⟨0, ?_⟩
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [h])
    rw [e] at hV
    exact mem_of_mem_nhds hV
  · obtain ⟨x, hx⟩ := up z h hz.2.1 hz.1 hcon
    exact key x hx

end

/-- the number of steps until the orbit reaches the right side of the line -/
noncomputable def TT (b : ℝ) (p z : ℂ) : ℕ := sInf {k | p.re ≤ ((ex b)^[k] z).re}

/-- **The continuation of `Φ`**: `Φ(f^k(z)) - k`, where `k` is the time when the orbit reaches `HE p`. -/
noncomputable def PS (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  PH b p Φ ((ex b)^[TT b p z] z) - TT b p z

lemma TT_eq {z : ℂ} {k : ℕ} (h1 : ∀ j < k, ((ex b)^[j] z).re < p.re)
    (h2 : p.re ≤ ((ex b)^[k] z).re) : TT b p z = k := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨k, h2⟩ fun j hj => ?_)
  by_contra hc
  exact absurd (h1 j (not_le.1 hc)) (not_lt.2 hj)

lemma PS_eq {Φ : ℂ → ℂ} {z : ℂ} {k : ℕ} (h1 : ∀ j < k, ((ex b)^[j] z).re < p.re)
    (h2 : p.re ≤ ((ex b)^[k] z).re) : PS b p Φ z = PH b p Φ ((ex b)^[k] z) - k := by
  rw [PS, TT_eq h1 h2]

lemma PS_right {Φ : ℂ → ℂ} {z : ℂ} (h : p.re ≤ z.re) : PS b p Φ z = PH b p Φ z := by
  rw [PS_eq (k := 0) (by simp) h]; simp

section
variable (B : Base b p)
include B

lemma TT_spec {z : ℂ} (hz : z ∈ DD p) : (∀ j < TT b p z, ((ex b)^[j] z).re < p.re) ∧
    p.re ≤ ((ex b)^[TT b p z] z).re :=
  ⟨fun _ hj => not_le.1 (Nat.notMem_of_lt_sInf hj), Nat.sInf_mem (s := {k | p.re ≤ ((ex b)^[k] z).re}) (exists_exit B hz)⟩

/-- The orbit reaches `HE p`. -/
lemma mem_HE_of_exit {z : ℂ} (hz : z ∈ DD p) {k : ℕ} (h1 : ∀ j < k, ((ex b)^[j] z).re < p.re)
    (h2 : p.re ≤ ((ex b)^[k] z).re) : (ex b)^[k] z ∈ HE p := by
  cases k with
  | zero => exact ⟨h2, hz.1, hz.2.1, hz.2.2⟩
  | succ n =>
    have h3 : ‖(ex b)^[n + 1] z‖ < ‖p‖ := by
      rw [Function.iterate_succ_apply']; exact (norm_ex_lt B).2 (h1 n (Nat.lt_succ_self n))
    refine ⟨h2, h3.le, fun h => ?_, fun h => ?_⟩
    · rw [h] at h3; exact lt_irrefl _ h3
    · rw [h, RCLike.norm_conj] at h3; exact lt_irrefl _ h3

lemma ex_mem_DD {z : ℂ} (h : z.re < p.re) : ex b z ∈ DD p := by
  have h3 := (norm_ex_lt B).2 h
  refine ⟨h3.le, fun h => ?_, fun h => ?_⟩
  · rw [h] at h3; exact lt_irrefl _ h3
  · rw [h, RCLike.norm_conj] at h3; exact lt_irrefl _ h3

/-- Abel's equation to the left of the line. -/
theorem PS_abel {Φ : ℂ → ℂ} {z : ℂ} (h : z.re < p.re) :
    PS b p Φ (ex b z) = PS b p Φ z + 1 := by
  obtain ⟨h1, h2⟩ := TT_spec B (ex_mem_DD B h)
  rw [PS_eq h1 h2, PS_eq (k := TT b p (ex b z) + 1) ?_ (by rwa [Function.iterate_succ_apply]),
    Function.iterate_succ_apply]
  · push_cast; ring
  · intro j hj
    cases j with
    | zero => exact h
    | succ j => rw [Function.iterate_succ_apply]; exact h1 j (by omega)

omit B in
lemma ex_an (z : ℂ) : AnalyticAt ℂ (ex b) z := by
  have : Differentiable ℂ (ex b) := by unfold ex; fun_prop
  exact this.analyticAt z

omit B in
lemma iter_an (k : ℕ) (z : ℂ) : AnalyticAt ℂ ((ex b)^[k]) z := by
  have : Differentiable ℂ (ex b) := by unfold ex; fun_prop
  exact (this.iterate k).analyticAt z

/-- **Lemma 2 (1) of the article.** The continuation is holomorphic in a neighborhood of the closed disc
without `p` and `p̄`. -/
theorem PS_an {Φ : ℂ → ℂ} (K : Kneser b p Φ) : AnalyticOnNhd ℂ (PS b p Φ) (DD p) := by
  intro z hz
  obtain ⟨h1, h2⟩ := TT_spec B hz
  set k := TT b p z
  have hH := mem_HE_of_exit B hz h1 h2
  have han : AnalyticAt ℂ (fun w => PH b p Φ ((ex b)^[k] w) - k) z :=
    ((PH_an B K _ hH).comp (iter_an k z)).sub analyticAt_const
  refine han.congr ?_
  have hc : ∀ j, ContinuousAt (fun w => ((ex b)^[j] w).re) z := fun j =>
    (continuous_re.comp (continuous_iter_ex b j)).continuousAt
  have e1 : ∀ᶠ w in 𝓝 z, ∀ j < k, ((ex b)^[j] w).re < p.re := by
    have := (Set.finite_Iio k).eventually_all (l := 𝓝 z) (p := fun j w => ((ex b)^[j] w).re < p.re)
    exact this.2 fun j hj => (hc j).eventually (gt_mem_nhds (h1 j hj))
  rcases h2.lt_or_eq with h3 | h3
  · filter_upwards [e1, (hc k).eventually (lt_mem_nhds h3)] with w a c
    exact (PS_eq a c.le).symm
  · have hG : (ex b)^[k] z ∈ GE p := ⟨h3.symm, im_abs_of_re B hH h3.symm⟩
    have e2 : ∀ᶠ w in 𝓝 z, p.re < ((ex b)^[k + 1] w).re := by
      refine (hc (k + 1)).eventually (lt_mem_nhds ?_)
      change _ < ((ex b)^[k + 1] z).re
      rw [Function.iterate_succ_apply']; exact ex_re_gt B hG
    have e3 : ∀ᶠ w in 𝓝 z, |((ex b)^[k] w).im| < p.im :=
      ((continuous_iter_ex b k).tendsto z).eventually (isOpen_TT.mem_nhds hG.2)
    filter_upwards [e1, e2, e3] with w a c d
    rcases le_or_gt p.re ((ex b)^[k] w).re with h4 | h4
    · exact (PS_eq a h4).symm
    · rw [PS_eq (k := k + 1) ?_ c.le, Function.iterate_succ_apply', PH_abel B K d]
      · push_cast; ring
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact a j h
        · exact h4

/-- The continuation agrees with `Φ` in the strip. -/
theorem PS_strip {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : ‖z‖ < ‖p‖) (hi : |z.im| < p.im) :
    PS b p Φ z = Φ z := by
  have hd := B.im_pos
  have hr := rho_pos B
  set S : Set ℂ := ball 0 ‖p‖ ∩ {z | |z.im| < p.im} with hS
  have hconv : Convex ℝ S := (convex_ball _ _).inter (by
    have : {z : ℂ | |z.im| < p.im} = {z | -p.im < z.im} ∩ {z | z.im < p.im} := by
      ext z; simp [abs_lt]
    rw [this]; exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have ha1 : AnalyticOnNhd ℂ (PS b p Φ) S := fun w hw => by
    have h1 : ‖w‖ < ‖p‖ := by simpa using hw.1
    exact PS_an B K w ⟨h1.le, fun h => by rw [h] at h1; exact lt_irrefl _ h1,
      fun h => by rw [h, RCLike.norm_conj] at h1; exact lt_irrefl _ h1⟩
  have ha2 : AnalyticOnNhd ℂ Φ S := fun w hw => K.holo.analyticAt (isOpen_TT.mem_nhds hw.2)
  -- a real point to the right of the line
  have ha := abs_lt.1 (abs_re_lt B)
  set c : ℝ := (p.re + ‖p‖) / 2 with hc
  have hcS : (c : ℂ) ∈ S := by
    refine ⟨?_, by simpa using hd⟩
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  refine ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hconv.isPreconnected hcS ?_ ⟨by simpa using hz, hi⟩
  have e1 : ∀ᶠ w : ℂ in 𝓝 (c : ℂ), p.re < w.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show p.re < ((c : ℝ) : ℂ).re by
      rw [ofReal_re]; linarith [ha.2])
  filter_upwards [e1, isOpen_TT.mem_nhds hcS.2] with w h1 h2
  rw [PS_right h1.le, PH_eq h2]

omit B in
lemma conj_mem_DD {z : ℂ} (h : z ∈ DD p) : conj z ∈ DD p :=
  ⟨by simpa using h.1, fun h1 => h.2.2 (by rw [← h1, conj_conj]),
    fun h1 => h.2.1 ((starRingEnd ℂ).injective h1)⟩

theorem PS_conj {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) :
    PS b p Φ (conj z) = conj (PS b p Φ z) := by
  obtain ⟨h1, h2⟩ := TT_spec B hz
  rw [PS_eq h1 h2, PS_eq (k := TT b p z) (fun j hj => by rw [iter_conj]; simpa using h1 j hj)
    (by rw [iter_conj]; simpa using h2), iter_conj, PH_conj B K (mem_HE_of_exit B hz h1 h2)]
  simp

end
end InfMat
