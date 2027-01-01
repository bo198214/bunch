/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import Mathlib

/-!
# The systems of the intuitive method for base `e`

`IsIntuitive N p` is the truncated Abel equation for the polynomial `p` at the expansion point `0`,
`intMatrix N` is the matrix of this system.
-/

namespace IntuitiveBaseE
open Complex Filter Topology Polynomial Asymptotics Matrix
open scoped ComplexConjugate Nat
noncomputable section

/-- `p` has degree at most `N`, `p(0) = 0`, and `p(exp z) - p(z)` has the same Taylor coefficients
of order `0, …, N - 1` at `0` as the constant `η`. -/
structure Approx (N : ℕ) (η : ℂ) (p : ℂ[X]) : Prop where
  deg : p.natDegree ≤ N
  zero : p.eval 0 = 0
  abel : (fun z => p.eval (exp z) - p.eval z - η) =O[𝓝 0] fun z => z ^ N

/-- `p` is a solution of the `N × N` system of the intuitive method for base `e` at the expansion
point `0`. -/
def IsIntuitive (N : ℕ) (p : ℂ[X]) : Prop := Approx N 1 p

variable {N : ℕ} {η η' : ℂ} {p p' : ℂ[X]}

theorem exists_factor {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (h : G =O[𝓝 0] fun z => z ^ N) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), G z = z ^ N * g z := by
  have h1 : (N : ℕ∞) ≤ analyticOrderAt G 0 := by
    by_contra! hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    rw [← hk, Nat.cast_lt] at hlt
    obtain ⟨g, hg, hg0, he⟩ := (hG.analyticOrderAt_eq_natCast (n := k)).mp hk.symm
    obtain ⟨C, hC⟩ := h.bound
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖g z‖ ≤ C * ‖z‖ ^ (N - k) := by
      filter_upwards [hC.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z h3 h4 h5
      have h6 : 0 < ‖z‖ ^ k := pow_pos (norm_pos_iff.mpr h5) _
      rw [h4, sub_zero, smul_eq_mul, norm_mul, norm_pow, norm_pow,
        ← Nat.add_sub_cancel' hlt.le, pow_add] at h3
      refine le_of_mul_le_mul_left ?_ h6
      linarith
    have h3 : Tendsto (fun z : ℂ => C * ‖z‖ ^ (N - k)) (𝓝[≠] 0) (𝓝 0) := by
      have h : Continuous fun z : ℂ => C * ‖z‖ ^ (N - k) := by fun_prop
      refine (h.tendsto' _ _ ?_).mono_left nhdsWithin_le_nhds
      rw [norm_zero, zero_pow (by omega), mul_zero]
    have h4 := le_of_tendsto_of_tendsto (hg.continuousAt.norm.tendsto.mono_left
      nhdsWithin_le_nhds) h3 h2
    exact hg0 (norm_le_zero_iff.mp h4)
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hG).mp h1
  exact ⟨g, hg, by simpa using he⟩

theorem Approx.factor (h : Approx N η p) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), p.eval (exp z) - p.eval z - η = z ^ N * g z := by
  refine exists_factor (Differentiable.analyticAt ?_ 0) h.abel
  exact ((p.differentiable.comp differentiable_exp).sub p.differentiable).sub_const _

theorem Approx.smul (h : Approx N η p) (c : ℂ) : Approx N (c * η) (C c * p) where
  deg := (natDegree_C_mul_le _ _).trans h.deg
  zero := by simp [h.zero]
  abel := by
    refine (h.abel.const_mul_left c).congr_left fun z => ?_
    simp only [eval_mul, eval_C]; ring

theorem Approx.add (h : Approx N η p) (h' : Approx N η' p') : Approx N (η + η') (p + p') where
  deg := (natDegree_add_le _ _).trans (max_le h.deg h'.deg)
  zero := by simp [h.zero, h'.zero]
  abel := by
    refine (h.abel.add h'.abel).congr_left fun z => ?_
    simp only [eval_add]; ring

/-- The polynomial with conjugate coefficients -/
def star' (p : ℂ[X]) : ℂ[X] := p.map (starRingEnd ℂ)

theorem star'_eval (p : ℂ[X]) (z : ℂ) : (star' p).eval z = conj (p.eval (conj z)) := by
  have h := Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) (conj z)
  rw [conj_conj] at h
  rw [star', eval_map]
  exact h.symm

theorem Approx.star (h : Approx N η p) : Approx N (conj η) (star' p) where
  deg := natDegree_map_le.trans h.deg
  zero := by rw [star'_eval, map_zero, h.zero, map_zero]
  abel := by
    have h1 := h.abel.comp_tendsto (continuous_conj.tendsto' (0 : ℂ) 0 (map_zero _))
    refine IsBigO.of_norm_norm (h1.norm_norm.congr (fun z => ?_) fun z => ?_)
    · simp only [Function.comp_apply]
      rw [star'_eval, star'_eval, Complex.exp_conj, ← map_sub, ← map_sub, norm_conj]
    · simp

/-! ### The matrix -/

/-- The matrix of the system: the unknown `j` is the coefficient of `z ^ (j + 1)`, the equation
`i` belongs to the coefficient of `z ^ i` of `q (exp z) - q z`. -/
def intMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ((j : ℝ) + 1) ^ (i : ℕ) / ((i : ℕ)! : ℝ) - if (i : ℕ) = j + 1 then 1 else 0

/-- The polynomial without constant term with given coefficients -/
def polyOf (v : Fin N → ℝ) : ℂ[X] := ∑ j, C (v j : ℂ) * X ^ ((j : ℕ) + 1)

theorem polyOf_eval (v : Fin N → ℝ) (z : ℂ) :
    (polyOf v).eval z = ∑ j, (v j : ℂ) * z ^ ((j : ℕ) + 1) := by
  simp [polyOf, eval_finset_sum]

theorem polyOf_coeff (v : Fin N → ℝ) (j : Fin N) : (polyOf v).coeff ((j : ℕ) + 1) = v j := by
  rw [polyOf, finset_sum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [coeff_C_mul_X_pow, if_neg]
    exact fun h => hi (Fin.ext (by omega))
  · simp

theorem polyOf_deg (v : Fin N → ℝ) : (polyOf v).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2

theorem polyOf_real (v : Fin N → ℝ) (z : ℂ) :
    (polyOf v).eval (conj z) = conj ((polyOf v).eval z) := by
  simp [polyOf_eval, map_sum]

/-- Solutions of the linear system are solutions of the truncated equation. -/
theorem approx_of_matrix (hN : 0 < N) {v : Fin N → ℝ} {η : ℝ}
    (h : intMatrix N *ᵥ v = fun i : Fin N => if (i : ℕ) = 0 then η else 0) : Approx N η (polyOf v) where
  deg := polyOf_deg v
  zero := by simp [polyOf_eval]
  abel := by
    let T (x : ℂ) : ℂ := ∑ i ∈ Finset.range N, x ^ i / (i ! : ℂ)
    have h1 (j : Fin N) : (fun z : ℂ => (v j : ℂ) * (exp (((j : ℂ) + 1) * z) -
        T (((j : ℂ) + 1) * z))) =O[𝓝 0] fun z => z ^ N := by
      have h2 := (Complex.exp_sub_sum_range_isBigO_pow N).comp_tendsto
        ((continuous_const.mul continuous_id).tendsto' (0 : ℂ) 0 (mul_zero _) :
          Tendsto (fun z : ℂ => ((j : ℂ) + 1) * z) (𝓝 0) (𝓝 0))
      refine ((h2.trans ?_).const_mul_left _)
      refine ((isBigO_refl (fun z : ℂ => z ^ N) (𝓝 0)).const_mul_left
        (((j : ℂ) + 1) ^ N)).congr_left fun z => ?_
      simp [mul_pow]
    have h2 (j : Fin N) : (fun z : ℂ => if (j : ℕ) + 1 = N then (v j : ℂ) * z ^ N else 0)
        =O[𝓝 0] fun z => z ^ N := by
      split_ifs
      · exact (isBigO_refl _ _).const_mul_left _
      · exact isBigO_zero _ _
    refine ((IsBigO.sum fun j (_ : j ∈ Finset.univ) => h1 j).sub
      (IsBigO.sum fun j (_ : j ∈ Finset.univ) => h2 j)).congr_left fun z => ?_
    have h3 : ∑ i : Fin N, (∑ j, ((intMatrix N i j : ℝ) : ℂ) * v j) * z ^ (i : ℕ) = η := by
      have h4 (i : Fin N) : ∑ j, ((intMatrix N i j : ℝ) : ℂ) * v j =
          ((if (i : ℕ) = 0 then η else 0 : ℝ) : ℂ) := by
        rw [← congrFun h i, mulVec, dotProduct]; push_cast; rfl
      simp_rw [h4]
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · simp
      · intro i _ hi
        rw [if_neg fun h0 => hi (Fin.ext h0)]; simp
      · simp
    have h5 : ∑ i : Fin N, (∑ j, ((intMatrix N i j : ℝ) : ℂ) * v j) * z ^ (i : ℕ) =
        ∑ j, (v j : ℂ) * T (((j : ℂ) + 1) * z) - ∑ j, (v j : ℂ) * z ^ ((j : ℕ) + 1) +
          ∑ j : Fin N, if (j : ℕ) + 1 = N then (v j : ℂ) * z ^ N else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h6 : ∑ i : Fin N, (if (i : ℕ) = j + 1 then (1 : ℂ) else 0) * v j * z ^ (i : ℕ) =
          (v j : ℂ) * z ^ ((j : ℕ) + 1) - if (j : ℕ) + 1 = N then (v j : ℂ) * z ^ N else 0 := by
        rcases eq_or_ne ((j : ℕ) + 1) N with h7 | h7
        · rw [if_pos h7, h7, sub_self]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg (by have := i.2; omega)]; ring
        · rw [if_neg h7, sub_zero, Finset.sum_eq_single ⟨(j : ℕ) + 1, by have := j.2; omega⟩]
          · simp
          · intro i _ hi
            rw [if_neg fun h0 => hi (Fin.ext h0)]; ring
          · simp
      have h8 : (v j : ℂ) * T (((j : ℂ) + 1) * z) =
          ∑ i : Fin N, ((j : ℂ) + 1) ^ (i : ℕ) / ((i : ℕ)! : ℂ) * v j * z ^ (i : ℕ) := by
        rw [Finset.mul_sum, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow]; ring
      rw [h8, sub_add, ← h6, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intMatrix, Matrix.of_apply]
      split_ifs <;> push_cast <;> ring
    rw [h3] at h5
    have h9 (j : Fin N) : exp z ^ ((j : ℕ) + 1) = exp (((j : ℂ) + 1) * z) := by
      rw [← exp_nat_mul]; push_cast; rfl
    rw [polyOf_eval, polyOf_eval]
    simp_rw [h9, mul_sub]
    rw [Finset.sum_sub_distrib]
    linear_combination h5

end
end IntuitiveBaseE
