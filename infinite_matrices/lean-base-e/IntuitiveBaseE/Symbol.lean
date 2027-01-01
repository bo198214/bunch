/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import Mathlib

/-!
# The symbol inequality

With `p = Im K - π`, `d = Re K` and the weight `exp (ζ/8)` the quadratic form of the paper has the
symbol `cos(π/8) cosh(k(p-e)+d/8) - cos(kd-p/8) cosh(k(π-e))`. It is positive for all real `k`.
-/

namespace IntuitiveBaseE
open Real

private theorem cos_le' {x : ℝ} (hx : |x| ≤ 1) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
  have h := (abs_le.mp (cos_bound hx)).2
  rw [Even.pow_abs ⟨2, rfl⟩] at h
  linarith

private theorem one_add_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h := cosh_sq (x / 2)
  have h2 : cosh x = cosh (x / 2) ^ 2 + sinh (x / 2) ^ 2 := by
    rw [← cosh_two_mul]; ring_nf
  have h3 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := sq_le_sq.mpr (by
    rw [abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _))
  nlinarith

private theorem cosh_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cosh a * cosh b ≤ cosh (a + b) := by
  rw [cosh_add]
  nlinarith [mul_nonneg (sinh_nonneg_iff.mpr ha) (sinh_nonneg_iff.mpr hb)]

private theorem cos_pi_eighth : 0.9229 ≤ cos (π / 8) := by
  rw [cos_pi_div_eight]
  have h1 : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have h2 : 1.8458 ≤ √(2 + √2) := le_sqrt_of_sq_le (by norm_num; linarith)
  linarith

private theorem cos_small : cos 0.47 ≤ 0.893 := by
  have h := cos_le' (x := 0.47) (by rw [abs_of_nonneg] <;> norm_num)
  norm_num at h ⊢
  linarith

private theorem cos_mid : cos 0.5997 ≤ 0.827 := by
  have h := cos_le' (x := 0.5997) (by rw [abs_of_nonneg] <;> norm_num)
  norm_num at h ⊢
  linarith

private theorem cosh_small : cosh 0.13 ≤ 1.01 := by
  have h := cosh_le_exp_half_sq 0.13
  have h2 := exp_bound_div_one_sub_of_interval (x := 0.13 ^ 2 / 2) (by norm_num) (by norm_num)
  norm_num at h h2 ⊢
  linarith

set_option maxHeartbeats 1000000 in
/-- The symbol is positive. -/
theorem symbol_pos {p d e : ℝ} (hp : p ∈ Set.Icc 4.798 4.819) (hd : d ∈ Set.Icc 0.51 0.513)
    (he : e ∈ Set.Icc (0 : ℝ) 1) (k : ℝ) :
    cos (k * d - p / 8) * cosh (k * (π - e)) < cos (π / 8) * cosh (k * (p - e) + d / 8) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hd1, hd2⟩ := hd
  obtain ⟨he1, he2⟩ := he
  have hπ1 := pi_gt_d4
  have hπ2 := pi_lt_d4
  have h8 := cos_pi_eighth
  have hc1 := one_le_cosh (k * (π - e))
  have key : ∀ q r : ℝ, cos (k * d - p / 8) ≤ q → cosh (k * (π - e)) * r ≤ cosh (k * (p - e) + d / 8)
      → 0 ≤ r → q < 0.9229 * r →
      cos (k * d - p / 8) * cosh (k * (π - e)) < cos (π / 8) * cosh (k * (p - e) + d / 8) := by
    intro q r h1 h2 h3 h4
    calc _ ≤ q * cosh (k * (π - e)) := by gcongr
      _ < (0.9229 * r) * cosh (k * (π - e)) := by gcongr
      _ = 0.9229 * (cosh (k * (π - e)) * r) := by ring
      _ ≤ _ := mul_le_mul h8 h2 (by positivity) (by linarith)
  rcases le_or_gt 0 k with hk | hk
  · have h1 : cosh (k * (π - e)) * cosh (k * (p - π)) ≤ cosh (k * (p - e) + d / 8) := by
      refine (cosh_mul_le (by nlinarith) (by nlinarith)).trans ?_
      rw [cosh_le_cosh, abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
      nlinarith
    rcases le_or_gt (1 / 4) k with hk4 | hk4
    · refine key 1 _ (cos_le_one _) h1 (cosh_pos _).le ?_
      have h2 := one_add_le_cosh (k * (p - π))
      have h3 : 0.414 ≤ k * (p - π) := by nlinarith
      nlinarith
    · refine key 0.893 _ ?_ h1 (cosh_pos _).le (by nlinarith [one_le_cosh (k * (p - π))])
      refine le_trans ?_ cos_small
      rw [← cos_neg]
      exact cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by nlinarith) (by nlinarith)
  · obtain ⟨m, rfl⟩ : ∃ m, k = -m := ⟨-k, (neg_neg k).symm⟩
    have hm : 0 < m := by linarith
    have hcc : cosh (-m * (π - e)) = cosh (m * (π - e)) := by rw [neg_mul, cosh_neg]
    have hcos : m ≤ 1 → cos (-m * d - p / 8) ≤ 0.827 := fun h1 => by
      refine le_trans ?_ cos_mid
      rw [← cos_neg]
      exact cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by nlinarith) (by nlinarith)
    rcases le_or_gt (d / 8) (m * (p - π)) with hs | hs
    · have h1 : cosh (-m * (π - e)) * cosh (m * (p - π) - d / 8) ≤ cosh (-m * (p - e) + d / 8) := by
        rw [hcc]
        refine (cosh_mul_le (by nlinarith) (by linarith)).trans (le_of_eq ?_)
        rw [← cosh_neg]; ring_nf
      rcases le_or_gt m 1 with h2 | h2
      · exact key _ _ (hcos h2) h1 (cosh_pos _).le (by nlinarith [one_le_cosh (m * (p - π) - d / 8)])
      · refine key _ _ (cos_le_one _) h1 (cosh_pos _).le ?_
        have h3 := one_add_le_cosh (m * (p - π) - d / 8)
        have h4 : 1.5 ≤ m * (p - π) - d / 8 := by nlinarith
        nlinarith
    · have hm2 : m < 0.0389 := by nlinarith
      have h1 : cosh (-m * (π - e)) ≤ 1.01 := by
        rw [hcc]
        refine le_trans ?_ cosh_small
        rw [cosh_le_cosh, abs_of_nonneg (by nlinarith), abs_of_nonneg (by norm_num)]
        nlinarith
      have h2 := one_le_cosh (-m * (p - e) + d / 8)
      have h3 := hcos (by linarith)
      calc _ ≤ 0.827 * cosh (-m * (π - e)) := by gcongr
        _ ≤ 0.827 * 1.01 := by gcongr
        _ < 0.9229 * 1 := by norm_num
        _ ≤ _ := mul_le_mul h8 h2 zero_le_one (by linarith)

end IntuitiveBaseE
