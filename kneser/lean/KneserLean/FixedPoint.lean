import KneserLean.Koenigs

/-!
# The primary fixed point of `b^z` exists for every `b > η = e^{1/e}`
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

theorem exists_base {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) : ∃ p, Base b p := by
  have hb0 : 0 < b := (Real.exp_pos _).trans hb
  have hL1 : Real.exp (-1) < Real.log b := (Real.lt_log_iff_exp_lt hb0).2 hb
  have hL : 0 < Real.log b := (Real.exp_pos _).trans hL1
  set L := Real.log b with hLdef
  have hπ := Real.pi_pos
  -- `ln b` as a function of `y = Im p · ln b`
  let h : ℝ → ℝ := fun y => (Real.sinc y)⁻¹ * Real.exp (-(Real.cos y / Real.sinc y))
  have hs : ∀ y ∈ Ico (0 : ℝ) π, 0 < Real.sinc y := by
    intro y hy
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, Real.sinc_zero]; exact one_pos
    · rw [Real.sinc_of_ne_zero h0.ne']
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 hy.2) h0
  have hc : ContinuousOn h (Ico 0 π) := by
    have h1 : ∀ y ∈ Ico (0 : ℝ) π, Real.sinc y ≠ 0 := fun y hy => (hs y hy).ne'
    exact (Real.continuous_sinc.continuousOn.inv₀ h1).mul
      ((Real.continuous_cos.continuousOn.div Real.continuous_sinc.continuousOn h1).neg.rexp)
  have h0 : h 0 < L := by simpa [h] using hL1
  -- large values near `π`
  set δ := min 1 (1 / L) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * L ≤ 1 := by
    have := min_le_right 1 (1 / L)
    calc δ * L ≤ 1 / L * L := by gcongr
      _ = 1 := by field_simp
  have hπ3 := Real.pi_gt_three
  have hy2 : π - δ ∈ Ico (0 : ℝ) π := ⟨by linarith, by linarith⟩
  have h2 : L < h (π - δ) := by
    have hs2 := hs _ hy2
    have h3 : Real.sinc (π - δ) ≤ δ / 2 := by
      rw [Real.sinc_of_ne_zero (by linarith), Real.sin_pi_sub, div_le_div_iff₀ (by linarith) two_pos]
      have := Real.sin_le hδ0.le
      nlinarith
    have h4 : Real.cos (π - δ) ≤ 0 := by
      rw [Real.cos_pi_sub, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have h5 : 1 ≤ Real.exp (-(Real.cos (π - δ) / Real.sinc (π - δ))) :=
      Real.one_le_exp (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h4 hs2.le))
    have h6 : 2 / δ ≤ (Real.sinc (π - δ))⁻¹ := by
      rw [← one_div, div_le_div_iff₀ hδ0 hs2]; linarith
    have h7 : L < 2 / δ := by rw [lt_div_iff₀ hδ0]; linarith
    calc L < 2 / δ := h7
      _ ≤ (Real.sinc (π - δ))⁻¹ * 1 := by rw [mul_one]; exact h6
      _ ≤ _ := by simp only [h]; gcongr
  obtain ⟨y, hy, hyL⟩ := intermediate_value_Ioo hy2.1
    (hc.mono fun t ht => ⟨ht.1, ht.2.trans_lt hy2.2⟩) ⟨h0, h2⟩
  have hy0 : 0 < y := hy.1
  have hyπ : y < π := hy.2.trans hy2.2
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 hyπ
  have hval : L = y / Real.sin y * Real.exp (-(y * Real.cos y / Real.sin y)) := by
    rw [← hyL]
    simp only [h]
    rw [Real.sinc_of_ne_zero hy0.ne', inv_div]
    congr 3
    field_simp
  set E := Real.exp (y * Real.cos y / Real.sin y) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hLE : L * E * Real.sin y = y := by
    rw [hval, Real.exp_neg, ← hE]; field_simp
  refine ⟨⟨y * Real.cos y / Real.sin y / L, y / L⟩, ?_, ?_, ?_, ?_⟩
  · have : 1 < Real.exp (Real.exp (-1)) := Real.one_lt_exp_iff.2 (Real.exp_pos _)
    linarith
  · have e1 : ((⟨y * Real.cos y / Real.sin y / L, y / L⟩ : ℂ) * (L : ℂ)).re
        = y * Real.cos y / Real.sin y := by simp; field_simp
    have e2 : ((⟨y * Real.cos y / Real.sin y / L, y / L⟩ : ℂ) * (L : ℂ)).im = y := by
      simp; field_simp
    apply Complex.ext
    · rw [Complex.exp_re, e1, e2, ← hE]
      simp only
      rw [eq_div_iff hL.ne', eq_div_iff hsin.ne']
      linear_combination Real.cos y * hLE
    · rw [Complex.exp_im, e1, e2, ← hE]
      simp only
      rw [eq_div_iff hL.ne']
      linear_combination hLE
  · simp only; positivity
  · simp only
    rw [div_mul_cancel₀ _ hL.ne']; exact hyπ

end Levenstein
