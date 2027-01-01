/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Symbol
import FiniteJulia

/-!
# The limit profile of the boundary layer vanishes

The case `N t_N` bounded of the main estimate. In contrast to the Julia equation the jump is
`Q(ζ) - Q(ζ - 2πi)`. The weight `exp (ζ/8)` makes the profile decay at both ends of the strip.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Set Topology MeasureTheory
open scoped FourierTransform ComplexConjugate Real
noncomputable section

/-- The profile with the weight `exp (ζ/8)`. -/
def damp (Q : ℂ → ℂ) (z : ℂ) : ℂ := exp (z / 8) * Q z

private theorem norm_exp_eighth (z : ℂ) : ‖exp (z / 8)‖ = Real.exp (z.re / 8) := by
  rw [norm_exp]
  congr 1
  rw [show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, div_ofReal_re]

private theorem damp_decay {Q : ℂ → ℂ} {a b B C : ℝ}
    (hl : ∀ z : ℂ, z.im ∈ Icc a b → z.re ≤ 0 → ‖Q z‖ ≤ B)
    (hr : ∀ z : ℂ, z.im ∈ Icc a b → ‖Q z‖ ≤ C * Real.exp (-z.re / 4)) :
    bandDecay (damp Q) a b := by
  refine ⟨|B| + |C| + 1, 1 / 8, by positivity, by norm_num, fun y hy x => ?_⟩
  have hi : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have hx : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  rw [lineAt, damp, norm_mul, norm_exp_eighth, hx]
  rcases le_total x 0 with h | h
  · have h1 := (hl _ (hi.symm ▸ hy) (hx.symm ▸ h)).trans (le_abs_self B)
    rw [abs_of_nonpos h, show -(1 / 8) * -x = x / 8 by ring, mul_comm]
    have := abs_nonneg C
    gcongr
    linarith
  · have h1 := hr _ (hi.symm ▸ hy)
    rw [hx] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))
    rw [abs_of_nonneg h]
    calc _ ≤ Real.exp (x / 8) * (|C| * Real.exp (-x / 4)) := by gcongr
      _ = |C| * Real.exp (-(1 / 8) * x) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
        have := abs_nonneg B
        gcongr
        linarith

/-- The real part of the quadratic form in the transforms. -/
private theorem form_re (U : ℂ) (k p d e θ : ℝ) :
    let ω := exp ((π / 8 : ℝ) * I)
    let W := ((Real.exp (-(d / 8) - k * p) : ℝ) : ℂ) * exp (θ * I) * U
    ((conj ω * U - ω * ((Real.exp (k * π) : ℝ) * W)) * conj ((Real.exp (-k * e) : ℂ) * U) +
      (ω * W - conj ω * ((Real.exp (-(k * π)) : ℝ) * U)) * conj ((Real.exp (k * e) : ℂ) * W)).re =
    2 * Real.exp (-(d / 8) - k * p) * normSq U *
      (Real.cos (π / 8) * Real.cosh (k * (p - e) + d / 8) -
        Real.cos (θ + π / 8) * Real.cosh (k * (π - e))) := by
  dsimp only
  have e1 : Real.exp (-k * e) = Real.exp (-(d / 8) - k * p) * Real.exp (k * (p - e) + d / 8) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(d / 8) - k * p) * Real.exp (k * e) =
      Real.exp (-(k * (p - e) + d / 8)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (k * π) * Real.exp (-k * e) = Real.exp (k * (π - e)) := by
    rw [← Real.exp_add]; ring_nf
  have e4 : Real.exp (-(k * π)) * Real.exp (k * e) = Real.exp (-(k * (π - e))) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.cosh_eq, Real.cosh_eq, Real.cos_add, ← e3, ← e4, ← e2]
  have h1 : Real.exp (-k * e) * Real.cos (π / 8) * normSq U =
      Real.exp (-(d / 8) - k * p) * Real.exp (k * (p - e) + d / 8) * Real.cos (π / 8) * normSq U := by
    rw [e1]
  have hs := Real.sin_sq_add_cos_sq θ
  generalize hE1 : Real.exp (k * (p - e) + d / 8) = E1 at *
  generalize hE2 : Real.exp (-(d / 8) - k * p) = r at *
  generalize Real.exp (-k * e) = E3 at *
  generalize Real.exp (k * e) = E4 at *
  generalize Real.exp (k * π) = E5 at *
  generalize Real.exp (-(k * π)) = E6 at *
  rw [normSq_apply] at h1 ⊢
  simp only [exp_mul_I, ← ofReal_cos, ← ofReal_sin, map_add, map_mul, conj_ofReal, conj_I]
  generalize Real.cos (π / 8) = c at *
  generalize Real.sin (π / 8) = s at *
  generalize Real.cos θ = c' at *
  generalize Real.sin θ = s' at *
  simp only [add_re, sub_re, mul_re, mul_im, add_im, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    conj_re, conj_im, neg_re, neg_im]
  linear_combination h1 + (c * r ^ 2 * E4 * (U.re * U.re + U.im * U.im)) * hs

variable {Q : ℂ → ℂ} {C : ℝ}

set_option maxHeartbeats 1000000 in
/-- A periodic entire profile with the bounds of the boundary layer is zero. -/
theorem flat_zero (hol : Differentiable ℂ Q) (per : ∀ z, Q (z + tipPeriod) = Q z)
    (left : ∃ B : ℝ, ∀ z : ℂ, z.re ≤ 0 → z.im ∈ Icc (-2 * π) π → ‖Q z‖ ≤ B)
    (band : ∀ z : ℂ, z.im ∈ Icc 0 π → ‖Q z‖ ≤ C * Real.exp (-z.re / 4) ∧
      ‖Q (z - fullTurn)‖ ≤ C * Real.exp (-z.re / 4))
    (jump : ∀ z : ℂ, z.im ∈ Icc 0 π → ‖Q z - Q (z - fullTurn)‖ * ‖Q (conj z)‖ ≤
      (C * Real.exp (-z.re / 4)) ^ 2) (z : ℂ) : Q z = 0 := by
  obtain ⟨⟨hd1, hd2⟩, hτ1, hτ2⟩ := tipPeriod_bounds
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  obtain ⟨B, hB⟩ := left
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (band 0 ⟨by simp, by simp [Real.pi_pos.le]⟩).1
    simpa using h
  set d := tipPeriod.re with hd
  set τ := tipPeriod.im with hτ
  have lower (z : ℂ) (hz : z.im ∈ Icc (-2 * π) (-π)) : ‖Q z‖ ≤ C * Real.exp (-z.re / 4) := by
    have h := (band (z + fullTurn) (by
      rw [add_im, fullTurn_im]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)).2
    rwa [add_sub_cancel_right, add_re, fullTurn_re, add_zero] at h
  have hol' : Differentiable ℂ (damp Q) := (differentiable_id.div_const 8).cexp.mul hol
  have per' (z : ℂ) : Q (z - tipPeriod) = Q z := by rw [← per, sub_add_cancel]
  -- the profile is bounded between 0 and τ - π
  have pos : bandDecay (damp Q) 0 (τ - π) := by
    refine damp_decay (B := B) (C := C * Real.exp (d / 4)) (fun z hz hr => ?_) fun z hz => ?_
    · rcases le_total z.im π with h | h
      · exact hB z hr ⟨by linarith [hz.1], h⟩
      · rw [← per']
        refine hB _ (by rw [sub_re]; linarith) ?_
        rw [sub_im]
        exact ⟨by linarith, by linarith [hz.2]⟩
    · rcases le_total z.im π with h | h
      · refine (band z ⟨hz.1, h⟩).1.trans ?_
        rw [mul_assoc]
        gcongr
        exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by linarith))
      · rw [← per']
        refine (lower _ ?_).trans (le_of_eq ?_)
        · rw [sub_im]
          exact ⟨by linarith, by linarith [hz.2]⟩
        · rw [mul_assoc, ← Real.exp_add, sub_re, ← hd]
          ring_nf
  have neg : bandDecay (damp Q) (-2 * π) (-π) :=
    damp_decay (B := B) (fun z hz hr => hB z hr ⟨hz.1, by linarith [hz.2]⟩) lower
  have cont := hol'.continuous
  have i0 := pos.integrable cont (y := 0) ⟨le_rfl, by linarith⟩
  have i1 := pos.integrable cont (y := π) ⟨by linarith, by linarith⟩
  have i2 := neg.integrable cont (y := -2 * π) ⟨le_rfl, by linarith⟩
  have i3 := neg.integrable cont (y := -π) ⟨by linarith, le_rfl⟩
  set ω := exp ((π / 8 : ℝ) * I) with hω
  have hωω : conj ω * ω = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hω, norm_exp_ofReal_mul_I]; norm_num
  have hconj : conj ω = exp (-(π / 8 : ℝ) * I) := by
    rw [hω, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]
  -- the two boundary integrals of the jump
  let J : ℂ → ℂ := fun z => exp (z / 4) * ((Q z - Q (z - fullTurn)) * conj (Q (conj z)))
  have hJ : Differentiable ℂ J := by
    have h1 : Differentiable ℂ (fun z => conj (Q (conj z))) := by
      intro z
      have h := (hol (conj z)).hasDerivAt.conj_conj
      rw [conj_conj] at h
      exact h.differentiableAt
    exact (differentiable_id.div_const 4).cexp.mul
      ((hol.sub (hol.comp (differentiable_id.sub_const _))).mul h1)
  have hJd : bandDecay J 0 π := by
    refine ⟨(2 * |B|) * |B| + C ^ 2 + 1, 1 / 4, by positivity, by norm_num, fun y hy x => ?_⟩
    have hi : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    have hx : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have hn : ‖exp (((x : ℂ) + (y : ℂ) * I) / 4)‖ = Real.exp (x / 4) := by
      rw [norm_exp, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, div_ofReal_re, hx]
    rw [lineAt, norm_mul, hn, norm_mul, norm_conj]
    set z := (x : ℂ) + (y : ℂ) * I
    rcases le_total x 0 with h | h
    · have b1 := (hB z (hx.symm ▸ h) (by rw [hi]; exact ⟨by linarith [hy.1], hy.2⟩)).trans
        (le_abs_self B)
      have b2 := (hB (z - fullTurn) (by rw [sub_re, fullTurn_re, hx]; linarith) (by
        rw [sub_im, fullTurn_im, hi]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans
        (le_abs_self B)
      have b3 := (hB (conj z) (by rw [conj_re, hx]; exact h) (by
        rw [conj_im, hi]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)).trans (le_abs_self B)
      rw [abs_of_nonpos h, show -(1 / 4) * -x = x / 4 by ring, mul_comm]
      gcongr
      calc _ ≤ (|B| + |B|) * |B| := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add b1 b2)
        _ ≤ _ := by nlinarith [sq_nonneg C]
    · have b := jump z (hi.symm ▸ hy)
      rw [hx] at b
      rw [abs_of_nonneg h]
      calc _ ≤ Real.exp (x / 4) * (C * Real.exp (-x / 4)) ^ 2 := by gcongr
        _ = C ^ 2 * Real.exp (-(1 / 4) * x) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
          congr 2; push_cast; ring
        _ ≤ _ := by
          gcongr
          nlinarith [abs_nonneg B]
  let f : ℝ → ℂ := fun x => conj ω * lineAt (damp Q) 0 x - ω * lineAt (damp Q) (-2 * π) x
  let g : ℝ → ℂ := fun x => ω * lineAt (damp Q) (-π) x - conj ω * lineAt (damp Q) π x
  have hf : Integrable f := (i0.const_mul _).sub (i2.const_mul _)
  have hg : Integrable g := (i3.const_mul _).sub (i1.const_mul _)
  have orth : (∫ x, f x * conj (lineAt (damp Q) 0 x)) +
      (∫ x, g x * conj (lineAt (damp Q) (-π) x)) = 0 := by
    have h := line_integrals_equal hJ Real.pi_pos.le hJd
    have h1 (x : ℝ) : f x * conj (lineAt (damp Q) 0 x) = conj ω * lineAt J 0 x := by
      have e1 : ω * exp ((x + ((-2 * π : ℝ) : ℂ) * I) / 8) = conj ω * exp ((x : ℂ) / 8) := by
        rw [hconj, hω, ← exp_add, ← exp_add]; push_cast; ring_nf
      have e2 : exp ((x : ℂ) / 4) = exp ((x : ℂ) / 8) * exp ((x : ℂ) / 8) := by
        rw [← exp_add]; ring_nf
      have e3 : conj (exp ((x : ℂ) / 8)) = exp ((x : ℂ) / 8) := by
        rw [← exp_conj, map_div₀, conj_ofReal, map_ofNat]
      simp only [f, J, lineAt, damp, ofReal_zero, zero_mul, add_zero, map_mul, e3, conj_ofReal]
      rw [show (x : ℂ) + ((-2 * π : ℝ) : ℂ) * I = x - fullTurn by
        rw [fullTurn]; push_cast; ring] at e1 ⊢
      rw [e2]
      linear_combination (-(Q (x - fullTurn) * exp (x / 8) * conj (Q x))) * e1
    have h2 (x : ℝ) : g x * conj (lineAt (damp Q) (-π) x) = -(conj ω * lineAt J π x) := by
      have e1 : exp ((x + ((-π : ℝ) : ℂ) * I) / 8) = conj ω * exp ((x : ℂ) / 8) := by
        rw [hconj, ← exp_add]; push_cast; ring_nf
      have e1' : exp ((x + (π : ℂ) * I) / 8) = ω * exp ((x : ℂ) / 8) := by
        rw [hω, ← exp_add]; push_cast; ring_nf
      have e2 : exp ((x + (π : ℂ) * I) / 4) = ω * ω * (exp ((x : ℂ) / 8) * exp ((x : ℂ) / 8)) := by
        rw [hω, ← exp_add, ← exp_add, ← exp_add]; push_cast; ring_nf
      have e3 : conj (exp ((x : ℂ) / 8)) = exp ((x : ℂ) / 8) := by
        rw [← exp_conj, map_div₀, conj_ofReal, map_ofNat]
      have e4 : conj ((x : ℂ) + (π : ℂ) * I) = x + ((-π : ℝ) : ℂ) * I := by
        simp
      have e5 : (x : ℂ) + (π : ℂ) * I - fullTurn = x + ((-π : ℝ) : ℂ) * I := by
        rw [fullTurn]; push_cast; ring
      simp only [g, J, lineAt, damp, e4, e5, e1, e1', e2, map_mul, e3, conj_conj]
      ring
    simp_rw [h1, h2]
    rw [integral_neg, integral_const_mul, integral_const_mul, h, add_neg_cancel]
  -- the transforms
  set U := 𝓕 (lineAt (damp Q) 0) with hU
  have f1 (ξ : ℝ) : 𝓕 (lineAt (damp Q) π) ξ = (Real.exp (-(2 * π * ξ * π)) : ℝ) * U ξ := by
    rw [line_fourier_shift hol' Real.pi_pos.le (pos.mono le_rfl (by linarith)) ξ, sub_zero, ← hU]
    ring_nf
  have f2 (ξ : ℝ) : 𝓕 (lineAt (damp Q) (-2 * π)) ξ =
      (Real.exp (2 * π * ξ * π) : ℝ) * 𝓕 (lineAt (damp Q) (-π)) ξ := by
    rw [line_fourier_shift hol' (by linarith) neg ξ, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    ring_nf
    simp
  have smul (c : ℂ) (h : ℝ → ℂ) (ξ : ℝ) : 𝓕 (fun x => c * h x) ξ = c * 𝓕 h ξ := by
    simp_rw [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
      mul_left_comm _ c, integral_const_mul]
  have sub {h₁ h₂ : ℝ → ℂ} (j₁ : Integrable h₁) (j₂ : Integrable h₂) (ξ : ℝ) :
      𝓕 (fun x => h₁ x - h₂ x) ξ = 𝓕 h₁ ξ - 𝓕 h₂ ξ := by
    rw [Real.fourierIntegral_eq, Real.fourierIntegral_eq, Real.fourierIntegral_eq]
    simp_rw [smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr j₁)
      ((Real.fourierIntegral_convergent_iff ξ).mpr j₂)
  have f3 (ξ : ℝ) : 𝓕 (lineAt (damp Q) (-π)) ξ =
      ((Real.exp (-(d / 8) - 2 * π * ξ * (τ - π)) : ℝ) : ℂ) *
        exp (((2 * π * ξ * d - τ / 8 : ℝ) : ℂ) * I) * U ξ := by
    have h : lineAt (damp Q) (-π) =
        fun x => exp (-(tipPeriod / 8)) * lineAt (damp Q) (τ - π) (x + d) := by
      funext x
      have e1 : ((x + d : ℝ) : ℂ) + ((τ - π : ℝ) : ℂ) * I = (x + ((-π : ℝ) : ℂ) * I) + tipPeriod := by
        push_cast
        linear_combination re_add_im tipPeriod
      rw [lineAt, lineAt, e1, damp, damp, per, ← mul_assoc, ← exp_add]
      ring_nf
    rw [h, smul, fourier_translate, line_fourier_shift hol' (by linarith) pos ξ, ← mul_assoc,
      ← mul_assoc, ofReal_exp, ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    have h2 := re_add_im tipPeriod
    rw [← hd, ← hτ] at h2
    push_cast
    linear_combination (1 / 8) * h2
  have spec (e ξ : ℝ) :
      (stripSpectrum f g (lineAt (damp Q) 0) (lineAt (damp Q) (-π)) e ξ).re =
      2 * Real.exp (-(d / 8) - 2 * π * ξ * (τ - π)) * normSq (U ξ) *
      (Real.cos (π / 8) * Real.cosh (2 * π * ξ * (τ - π - e) + d / 8) -
        Real.cos (2 * π * ξ * d - (τ - π) / 8) * Real.cosh (2 * π * ξ * (π - e))) := by
    have h := form_re (U ξ) (2 * π * ξ) (τ - π) d e (2 * π * ξ * d - τ / 8)
    dsimp only at h
    have hf1 : 𝓕 f ξ = conj ω * U ξ - ω * ((Real.exp (2 * π * ξ * π) : ℝ) *
        𝓕 (lineAt (damp Q) (-π)) ξ) := by
      rw [sub (i0.const_mul _) (i2.const_mul _), smul, smul, f2]
    have hg1 : 𝓕 g ξ = ω * 𝓕 (lineAt (damp Q) (-π)) ξ -
        conj ω * ((Real.exp (-(2 * π * ξ * π)) : ℝ) * U ξ) := by
      rw [sub (i3.const_mul _) (i1.const_mul _), smul, smul, f1]
    rw [show 2 * π * ξ * d - (τ - π) / 8 = 2 * π * ξ * d - τ / 8 + π / 8 by ring, ← h,
      stripSpectrum, hf1, hg1, f3, ← hU, neg_mul (2 * π * ξ) e]
  have pos' (e : ℝ) (he : e ∈ Icc (0 : ℝ) 1) (ξ : ℝ) := sub_pos.mpr (symbol_pos (p := τ - π)
    (d := d) ⟨by linarith, by linarith⟩ ⟨hd1, hd2⟩ he (2 * π * ξ))
  have hU0 (ξ : ℝ) : U ξ = 0 := by
    have h := band_pairing_nonpos hol' hf hg (pos.mono le_rfl (by linarith))
      (neg.mono (by linarith) le_rfl) orth (fun e he ξ => by
        rw [spec]
        exact mul_nonneg (mul_nonneg (by positivity) (normSq_nonneg _))
          (pos' e ⟨he.1.le, he.2⟩ ξ).le) ξ
    rw [spec] at h
    by_contra hn
    exact h.not_gt (mul_pos (mul_pos (by positivity) (normSq_pos.mpr hn))
      (pos' 0 ⟨le_rfl, zero_le_one⟩ ξ))
  have hU1 : U = fun _ => 0 := funext hU0
  have real (x : ℝ) : Q x = 0 := by
    have h := i0.fourier_inversion (by rw [← hU, hU1]; exact integrable_zero _ _ _)
      ((lineAt_continuous cont 0).continuousAt (x := x))
    rw [← hU, hU1, Real.fourierIntegralInv_eq] at h
    simp only [smul_zero, integral_zero, lineAt, ofReal_zero, zero_mul, add_zero, damp] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (exp_ne_zero _)
  have hlim : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using ofReal_ne_zero.mpr hx
  have ha : AnalyticOnNhd ℂ Q univ := fun x _ => hol.analyticAt x
  exact ha.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    isPreconnected_univ (mem_univ 0) (hlim.frequently (Frequently.of_forall real)) (mem_univ z)

end
end IntuitiveBaseE
