import Mathlib

/-! Discrete Fourier analysis at the midpoints: orthogonality and Bessel's inequality. -/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein

/-- The unit complex number `e^{2πi m t}`. -/
noncomputable def ep (m : ℕ) (t : ℝ) : ℂ := cexp (2 * π * I * m * t)

/-- The `j`-th midpoint `(2j+1)/(2Q)`, `0 ≤ j < Q`. -/
noncomputable def mid (Q : ℕ) (j : ℕ) : ℝ := (2 * j + 1) / (2 * Q)

lemma norm_ep (m : ℕ) (t : ℝ) : ‖ep m t‖ = 1 := by
  rw [ep, show (2 * π * I * m * t : ℂ) = ((2 * π * m * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_ep (m : ℕ) (t : ℝ) : conj (ep m t) = cexp (-(2 * π * I * m * t)) := by
  rw [ep, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofNat]

lemma ep_pow (m k : ℕ) (t : ℝ) : (ep m t) ^ k = ep (m * k) t := by
  rw [ep, ep, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma ep_one_pow (k : ℕ) (t : ℝ) : (ep 1 t) ^ k = ep k t := by simp [ep_pow]

/-- Geometric sum of the exponentials over the first `n` of the `Q` midpoints. -/
lemma geom (Q n : ℕ) (d : ℤ) :
    (∑ j ∈ range n, cexp (2 * π * I * d * (mid Q j))) * (cexp (2 * π * I * d / Q) - 1)
      = cexp (π * I * d / Q) * (cexp (2 * π * I * d * n / Q) - 1) := by
  have h : ∀ j : ℕ, cexp (2 * π * I * d * (mid Q j))
      = cexp (π * I * d / Q) * (cexp (2 * π * I * d / Q)) ^ j := by
    intro j
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1
    simp only [mid]; push_cast
    rcases eq_or_ne (Q : ℂ) 0 with h | h
    · simp [h]
    · field_simp; ring
  simp_rw [h, ← mul_sum]
  rw [mul_assoc, geom_sum_mul, ← Complex.exp_natCast_mul]
  congr 3; ring

lemma exp_ne_one {Q : ℕ} {d : ℤ} (hd : d ≠ 0) (hdQ : |d| < Q) :
    cexp (2 * π * I * d / Q) ≠ 1 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have hQ : (Q : ℂ) ≠ 0 := by
    have : (0 : ℤ) < Q := (abs_nonneg d).trans_lt hdQ
    exact_mod_cast this.ne'
  have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : (d : ℂ) = k * Q := by
    field_simp at hk
    have h3 : (2 * π * I : ℂ) * d = (2 * π * I) * (k * Q) := by linear_combination (2 * π * I : ℂ) * hk
    exact mul_left_cancel₀ h2 h3
  have h' : d = k * Q := by exact_mod_cast this
  have hk0 : k ≠ 0 := by rintro rfl; simp at h'; exact hd h'
  have : (Q : ℤ) ≤ |d| := by
    rw [h', abs_mul]; have := Int.one_le_abs hk0; simp; nlinarith [Int.natCast_nonneg Q]
  omega

/-- Full orthogonality at the `Q` midpoints. -/
lemma orth_full {Q : ℕ} {k l : ℕ} (hk : k < Q) (hl : l < Q) :
    ∑ j ∈ range Q, conj (ep k (mid Q j)) * ep l (mid Q j) = if k = l then (Q : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ j, conj (ep k (mid Q j)) * ep k (mid Q j) = 1 := by
      intro j; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]; simp
    simp [this]
  · have h1 : ∀ j, conj (ep k (mid Q j)) * ep l (mid Q j)
        = cexp (2 * π * I * ((l - k : ℤ) : ℂ) * (mid Q j)) := by
      intro j; rw [conj_ep, ep, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [h1]
    have hg := geom Q Q (l - k : ℤ)
    have hQ : (Q : ℂ) ≠ 0 := by have : Q ≠ 0 := by omega
                                exact_mod_cast this
    have h2 : cexp (2 * π * I * ((l - k : ℤ) : ℂ) * Q / Q) = 1 := by
      rw [mul_div_cancel_right₀ _ hQ, Complex.exp_eq_one_iff]; exact ⟨(l - k : ℤ), by ring⟩
    rw [h2, sub_self, mul_zero] at hg
    refine (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 (exp_ne_one (by omega) ?_))
    rw [abs_lt]; omega

/-- Real orthogonality at the `n` upper ones of the `2n` nodes. -/
lemma orth_half {n : ℕ} {k l : ℕ} (hk : k < 2 * n) (hl : l < 2 * n) :
    ∑ j ∈ range n, (conj (ep (k + 1) (mid (2 * n) j)) * ep (l + 1) (mid (2 * n) j)).re
      = if k = l then (n : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have : ∀ j, conj (ep (k + 1) (mid (2 * n) j)) * ep (k + 1) (mid (2 * n) j) = 1 := by
      intro j; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ep]; simp
    simp [this]
  · set d : ℤ := (l : ℤ) - k with hd
    have h1 : ∀ j, conj (ep (k + 1) (mid (2 * n) j)) * ep (l + 1) (mid (2 * n) j)
        = cexp (2 * π * I * (d : ℂ) * (mid (2 * n) j)) := by
      intro j; rw [conj_ep, ep, ← Complex.exp_add]; congr 1; rw [hd]; push_cast; ring
    simp_rw [h1]
    rw [← Complex.re_sum]
    have hn : (n : ℂ) ≠ 0 := by have : n ≠ 0 := by omega
                                exact_mod_cast this
    have hg := geom (2 * n) n d
    set S := ∑ j ∈ range n, cexp (2 * π * I * d * (mid (2 * n) j)) with hS
    set θ : ℝ := π * d / (2 * n) with hθ
    have e1 : cexp (2 * π * I * d / ((2 * n : ℕ) : ℂ)) = cexp (θ * I) * cexp (θ * I) := by
      rw [← Complex.exp_add]; congr 1; rw [hθ]; push_cast; field_simp; ring
    have e2 : cexp (π * I * d / ((2 * n : ℕ) : ℂ)) = cexp (θ * I) := by
      congr 1; rw [hθ]; push_cast; field_simp
    have e3 : cexp (2 * π * I * d * n / ((2 * n : ℕ) : ℂ)) = ((-1 : ℝ) ^ d : ℝ) := by
      have : (2 * π * I * d * n / ((2 * n : ℕ) : ℂ)) = d * (π * I) := by push_cast; field_simp
      rw [this, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]; push_cast; rfl
    have hne : cexp (θ * I) * cexp (θ * I) - 1 ≠ 0 := by
      rw [← e1]; exact sub_ne_zero.2 (exp_ne_one (by omega) (by rw [abs_lt]; push_cast; omega))
    rw [e1, e2, e3] at hg
    have hs2 : (cexp (θ * I) * cexp (θ * I) - 1) = cexp (θ * I) * (2 * I * Real.sin θ) := by
      have : (Real.sin θ : ℂ) = (cexp (-θ * I) - cexp (θ * I)) * I / 2 := by
        rw [Complex.ofReal_sin, Complex.sin]
      rw [this]
      have h3 : cexp (θ * I) * cexp (-θ * I) = 1 := by rw [← Complex.exp_add]; simp
      linear_combination h3 - (cexp (θ * I) * cexp (-θ * I) - cexp (θ * I) * cexp (θ * I)) * I_mul_I
    rw [hs2] at hg hne
    have hE : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    have hsin : Real.sin θ ≠ 0 := by rintro h0; apply hne; simp [h0]
    have : S = ((-(((-1 : ℝ) ^ d) - 1) / (2 * Real.sin θ) : ℝ) : ℂ) * I := by
      have h4 : S * (2 * I * Real.sin θ) = (((-1 : ℝ) ^ d : ℝ) : ℂ) - 1 :=
        mul_left_cancel₀ hE (by linear_combination hg)
      have hsin' : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hsin
      have h5 : S * (2 * (Real.sin θ : ℂ)) = -((((-1 : ℝ) ^ d : ℝ) : ℂ) - 1) * I := by
        linear_combination (-I) * h4 + 2 * S * (Real.sin θ : ℂ) * I_mul_I
      rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (by push_cast; exact mul_ne_zero two_ne_zero (by exact_mod_cast hsin'))]
      push_cast at h5 ⊢
      linear_combination h5
    rw [this, Complex.re_ofReal_mul]; simp

end Levenstein
