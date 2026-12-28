import LevensteinConvergence.Fourier

/-! Parseval's identity for the two discrete transforms used by the algorithm. -/

open Complex Finset
open scoped Real BigOperators ComplexConjugate

namespace Levenstein

/-- Bessel's inequality at all `Q` midpoints (used for the `θ` coefficients). -/
lemma bessel_full {Q : ℕ} (hQ : 0 < Q) (g : ℕ → ℂ) :
    ∑ k ∈ range Q, ‖(1 / (Q : ℂ)) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))‖ ^ 2
      ≤ (1 / (Q : ℝ)) * ∑ i ∈ range Q, ‖g i‖ ^ 2 := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  let v : Fin Q → EuclideanSpace ℂ (Fin Q) := fun k =>
    WithLp.toLp 2 fun i => ((1 / √(Q : ℝ) : ℝ) : ℂ) * ep k (mid Q i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k l
    have h := orth_full k.2 l.2
    rw [← Fin.sum_univ_eq_sum_range (fun j => conj (ep k (mid Q j)) * ep l (mid Q j))] at h
    have : inner ℂ (v k) (v l) = ((1 / (Q : ℝ) : ℝ) : ℂ) *
        ∑ j : Fin Q, conj (ep k (mid Q j)) * ep l (mid Q j) := by
      simp only [v, PiLp.inner_apply, RCLike.inner_apply, mul_sum, map_mul, Complex.conj_ofReal]
      refine sum_congr rfl fun j _ => ?_
      have : ((1 / √(Q : ℝ) : ℝ) : ℂ) * ((1 / √(Q : ℝ) : ℝ) : ℂ) = ((1 / (Q : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [div_mul_div_comm, Real.mul_self_sqrt hQ'.le, one_mul]
      rw [← this]; ring
    rw [this, h]
    by_cases hkl : k = l
    · subst hkl; simp [hQ.ne']
    · have : (k : ℕ) ≠ l := fun h => hkl (Fin.ext h)
      simp [hkl, this]
  let x : EuclideanSpace ℂ (Fin Q) := WithLp.toLp 2 fun i => g i
  have hb := hv.sum_inner_products_le x (s := Finset.univ)
  have hin : ∀ k : Fin Q, inner ℂ (v k) x
      = ((√(Q : ℝ) : ℝ) : ℂ) * ((1 / (Q : ℂ)) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))) := by
    intro k
    rw [← Fin.sum_univ_eq_sum_range (fun i => g i * conj (ep k (mid Q i)))]
    simp only [v, x, PiLp.inner_apply, RCLike.inner_apply, mul_sum, map_mul, Complex.conj_ofReal]
    refine sum_congr rfl fun j _ => ?_
    have : ((1 / √(Q : ℝ) : ℝ) : ℂ) = ((√(Q : ℝ) : ℝ) : ℂ) * (1 / (Q : ℂ)) := by
      have h2 : (1 / √(Q : ℝ) : ℝ) = √(Q : ℝ) * (1 / Q) := by
        have := Real.mul_self_sqrt hQ'.le
        have h0 : √(Q : ℝ) ≠ 0 := (Real.sqrt_pos.2 hQ').ne'
        field_simp; nlinarith
      rw [h2]; push_cast; ring
    rw [this]; ring
  have hx : ‖x‖ ^ 2 = ∑ i ∈ range Q, ‖g i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range (fun i => ‖g i‖ ^ 2)]
  rw [hx] at hb
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => ‖(1 / (Q : ℂ)) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))‖ ^ 2)]
  have h3 : ∀ k : Fin Q, ‖inner ℂ (v k) x‖ ^ 2
      = Q * ‖(1 / (Q : ℂ)) * ∑ i ∈ range Q, g i * conj (ep k (mid Q i))‖ ^ 2 := by
    intro k
    rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hQ'.le]
  simp_rw [h3, ← mul_sum] at hb
  exact ((le_div_iff₀' hQ').2 hb).trans_eq (by ring)

/-- The real coefficient functional belonging to the upper `n` of `2n` nodes. -/
noncomputable def proj (n : ℕ) (g : ℕ → ℂ) (m : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ range n, (conj (ep (m + 1) (mid (2 * n) j)) * g j).re

/-- Parseval's identity for `proj`: real coefficients against values at the upper nodes. -/
lemma parseval_half {n : ℕ} (hn : 0 < n) (g : ℕ → ℂ) :
    ∑ m : Fin (2 * n), proj n g m ^ 2 = (1 / (n : ℝ)) * ∑ j ∈ range n, ‖g j‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let v : Fin (2 * n) → PiLp 2 (fun _ : Fin n => ℂ) := fun m =>
    WithLp.toLp 2 fun j => ((1 / √(n : ℝ) : ℝ) : ℂ) * ep ((m : ℕ) + 1) (mid (2 * n) j)
  have hs : (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = 1 / (n : ℝ) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hn'.le, one_mul]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k l
    have h := orth_half (n := n) k.2 l.2
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => (conj (ep ((k : ℕ) + 1) (mid (2 * n) j)) * ep ((l : ℕ) + 1) (mid (2 * n) j)).re)] at h
    have : inner ℝ (v k) (v l) = (1 / (n : ℝ)) *
        ∑ j : Fin n, (conj (ep ((k : ℕ) + 1) (mid (2 * n) j)) * ep ((l : ℕ) + 1) (mid (2 * n) j)).re := by
      simp only [v, PiLp.inner_apply, Complex.inner, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have e : conj (((1 / √(n : ℝ) : ℝ) : ℂ) * ep ((k : ℕ) + 1) (mid (2 * n) j)) *
          (((1 / √(n : ℝ) : ℝ) : ℂ) * ep ((l : ℕ) + 1) (mid (2 * n) j)) = ((1 / (n : ℝ) : ℝ) : ℂ) *
          (conj (ep ((k : ℕ) + 1) (mid (2 * n) j)) * ep ((l : ℕ) + 1) (mid (2 * n) j)) := by
        rw [← hs, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [mul_comm, e, Complex.re_ofReal_mul]
    rw [this, h]
    by_cases hkl : (k : ℕ) = l
    · rw [ite_eq_left hkl, ite_eq_left (Fin.ext hkl), one_div, inv_mul_cancel₀ hn'.ne']
    · rw [ite_eq_right hkl, ite_eq_right (fun h => hkl (congrArg _ h)), mul_zero]
  have hcard : Fintype.card (Fin (2 * n)) = Module.finrank ℝ (PiLp 2 (fun _ : Fin n => ℂ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin n → ℂ)).finrank_eq, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let B := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hB : ⇑B = v := coe_basisOfOrthonormalOfCardEqFinrank hv hcard
  let OB : OrthonormalBasis (Fin (2 * n)) ℝ (PiLp 2 (fun _ : Fin n => ℂ)) :=
    B.toOrthonormalBasis (by rw [hB]; exact hv)
  have hOB : ⇑OB = v := by simp [OB, hB]
  let x : PiLp 2 (fun _ : Fin n => ℂ) := WithLp.toLp 2 fun i => g i
  have hp := OB.sum_sq_norm_inner_right x
  have hx : ‖x‖ ^ 2 = ∑ i ∈ range n, ‖g i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range (fun i => ‖g i‖ ^ 2)]
  have hin : ∀ m : Fin (2 * n), ‖inner ℝ (OB m) x‖ ^ 2 = n * proj n g m ^ 2 := by
    intro m
    have : inner ℝ (OB m) x = √(n : ℝ) * proj n g m := by
      rw [hOB, proj, ← Fin.sum_univ_eq_sum_range
        (fun j => (conj (ep ((m : ℕ) + 1) (mid (2 * n) j)) * g j).re)]
      simp only [v, x, PiLp.inner_apply, Complex.inner, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have h2 : (1 / √(n : ℝ) : ℝ) = √(n : ℝ) * (1 / n) := by
        have := Real.mul_self_sqrt hn'.le
        have h0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
        field_simp; nlinarith
      rw [map_mul, Complex.conj_ofReal, ← mul_assoc (√(n : ℝ)), ← h2, ← Complex.re_ofReal_mul]
      congr 1; ring
    rw [this, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hn'.le]
  simp_rw [hin, ← mul_sum] at hp
  rw [hx] at hp
  rw [← hp]; field_simp

end Levenstein
