import Mathlib

/-!
# Two facts about Hilbert spaces

`x` is determined by countably many bounded functionals `Λ n`. A bounded sequence that satisfies more and
more of the equations `Λ n y = Λ n x` converges weakly to `x`. If the norms are asymptotically at most
`‖x‖`, it converges in norm.
-/

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace InfMat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If only `0` is annihilated by all `Λ n`, their representing vectors span a dense subspace. -/
lemma dense_of_unique (Λ : ℕ → H →L[ℂ] ℂ) (hu : ∀ y, (∀ n, Λ n y = 0) → y = 0) :
    (Submodule.span ℂ (Set.range fun n => (InnerProductSpace.toDual ℂ H).symm (Λ n))).topologicalClosure
      = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  refine hu y fun n => ?_
  have := (Submodule.mem_orthogonal _ _).1 hy _ (Submodule.subset_span ⟨n, rfl⟩)
  simpa using this

/-- Weak convergence. -/
theorem tendsto_inner (Λ : ℕ → H →L[ℂ] ℂ) (hu : ∀ y, (∀ n, Λ n y = 0) → y = 0) {ι : Type*}
    {l : Filter ι} {X : ι → H} {x : H} (hX : ∀ n, ∀ᶠ i in l, Λ n (X i) = Λ n x) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖X i‖ ≤ C) (y : H) :
    Tendsto (fun i => ⟪y, X i⟫_ℂ) l (𝓝 ⟪y, x⟫_ℂ) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range fun n => (InnerProductSpace.toDual ℂ H).symm (Λ n)),
      ∀ᶠ i in l, ⟪g, X i⟫_ℂ = ⟪g, x⟫_ℂ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨n, rfl⟩ := hg
      filter_upwards [hX n] with i hi
      simpa using hi
    | zero => simp
    | add a b _ _ ha hb =>
      filter_upwards [ha, hb] with i h1 h2
      rw [inner_add_left, inner_add_left, h1, h2]
    | smul c a _ ha =>
      filter_upwards [ha] with i h1
      rw [inner_smul_left, inner_smul_left, h1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := |C| + ‖x‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  have hy : y ∈ (Submodule.span ℂ
      (Set.range fun n => (InnerProductSpace.toDual ℂ H).symm (Λ n))).topologicalClosure := by
    rw [dense_of_unique Λ hu]; trivial
  obtain ⟨g, hg, hyg⟩ := Metric.mem_closure_iff.1 hy (ε / D) (by positivity)
  filter_upwards [hspan g hg, hC] with i h1 h2
  have e : ⟪y, X i⟫_ℂ - ⟪y, x⟫_ℂ = ⟪y - g, X i - x⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1]; ring
  rw [dist_eq_norm, e]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [dist_eq_norm] at hyg
  have h3 : ‖X i - x‖ < D := by
    have := norm_sub_le (X i) x
    have := le_abs_self C
    linarith
  calc ‖y - g‖ * ‖X i - x‖ ≤ ‖y - g‖ * D := by gcongr
    _ < ε / D * D := by gcongr
    _ = ε := by field_simp

/-- Convergence in norm. -/
theorem tendsto_of_norm_le (Λ : ℕ → H →L[ℂ] ℂ) (hu : ∀ y, (∀ n, Λ n y = 0) → y = 0) {ι : Type*}
    {l : Filter ι} {X : ι → H} {x : H} (hX : ∀ n, ∀ᶠ i in l, Λ n (X i) = Λ n x) {N : ι → ℝ}
    (hN : Tendsto N l (𝓝 ‖x‖)) (hC : ∀ᶠ i in l, ‖X i‖ ≤ N i) :
    Tendsto X l (𝓝 x) := by
  have hb : ∀ᶠ i in l, ‖X i‖ ≤ ‖x‖ + 1 := by
    filter_upwards [hC, hN.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with i h1 h2
    exact h1.trans h2.le
  have hw := (Complex.continuous_re.tendsto _).comp (tendsto_inner Λ hu hX hb x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun i => (N i) ^ 2 - 2 * (⟪x, X i⟫_ℂ).re + ‖x‖ ^ 2) l
      (𝓝 (‖x‖ ^ 2 - 2 * (⟪x, x⟫_ℂ).re + ‖x‖ ^ 2)) :=
    ((hN.pow 2).sub (hw.const_mul 2)).add_const _
  have h2 : ‖x‖ ^ 2 - 2 * (⟪x, x⟫_ℂ).re + ‖x‖ ^ 2 = 0 := by
    have : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [this]; ring
  rw [h2] at h1
  have h3 : Tendsto (fun i => ‖X i - x‖ ^ 2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h1
    filter_upwards [hC] with i hi
    have h4 := norm_sub_sq (𝕜 := ℂ) (X i) x
    have h5 : RCLike.re ⟪X i, x⟫_ℂ = (⟪x, X i⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [h5] at h4
    rw [h4]
    have := pow_le_pow_left₀ (norm_nonneg _) hi 2
    linarith
  have h4 := h3.sqrt
  simpa using h4

/-- The point of smallest norm in a closed subspace shifted by a vector: existence and uniqueness. -/
theorem existsUnique_min {S : Set H} (hne : S.Nonempty) (hc : IsClosed S) (hS : Convex ℝ S) :
    ∃! x, x ∈ S ∧ ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hS 0
  have hmin : ∀ y ∈ S, ‖x‖ ≤ ‖y‖ := by
    intro y hy
    simp only [zero_sub, norm_neg] at h
    rw [h]
    exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨y, hy⟩ : S)
  refine ⟨x, ⟨hx, hmin⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  have e : ‖x‖ = ‖y‖ := le_antisymm (hmin y hy) (hy' x hx)
  have hm := hmin _ (hS hx hy (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num))
  have h5 := parallelogram_law_with_norm ℝ x y
  have h6 : ‖(1/2 : ℝ) • x + (1/2 : ℝ) • y‖ = 1/2 * ‖x + y‖ := by
    rw [← smul_add, norm_smul]; norm_num
  rw [h6] at hm
  have h7 : ‖x - y‖ = 0 := by
    nlinarith [norm_nonneg (x - y), norm_nonneg x, norm_nonneg (x + y)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h7)).symm

end InfMat
