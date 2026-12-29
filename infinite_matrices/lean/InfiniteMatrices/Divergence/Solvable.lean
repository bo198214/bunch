import InfiniteMatrices.Divergence.Main

/-!
# The truncated systems are uniquely solvable for large `N`

So the hypothesis of the divergence theorems (solutions exist for all large `N`) is satisfied.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-- The polynomial with constant term `0` and the coefficients `c 0, c 1, …` of `X, X², …`. -/
noncomputable def polyOf {N : ℕ} (c : Fin N → ℂ) : ℂ[X] := ∑ i, C (c i) * X ^ ((i : ℕ) + 1)

theorem polyOf_eval {N : ℕ} (c : Fin N → ℂ) (x : ℂ) :
    (polyOf c).eval x = ∑ i, c i * x ^ ((i : ℕ) + 1) := by
  simp [polyOf, eval_finsetSum]

theorem polyOf_natDegree {N : ℕ} (c : Fin N → ℂ) : (polyOf c).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2

theorem polyOf_coeff {N : ℕ} (c : Fin N → ℂ) (i : Fin N) :
    (polyOf c).coeff ((i : ℕ) + 1) = c i := by
  rw [polyOf, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro h; exact hj (Fin.ext (by omega))
  · simp

/-- The equations of the truncated system as a linear map. -/
noncomputable def abelMap (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (N : ℕ) :
    (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun c n := iteratedDeriv n (fun x => (polyOf c).eval (f x) - (polyOf c).eval x) 0
  map_add' c d := by
    funext n
    have ha : ∀ c : Fin N → ℂ,
        AnalyticAt ℂ (fun x => (polyOf c).eval (f x) - (polyOf c).eval x) 0 := fun c =>
      ((polyOf c).differentiable.analyticAt _ |>.comp hf).sub
        ((polyOf c).differentiable.analyticAt _)
    rw [Pi.add_apply, ← iteratedDeriv_fun_add (ha c).contDiffAt (ha d).contDiffAt]
    congr 1; funext x
    simp only [polyOf_eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' a c := by
    funext n
    have ha : AnalyticAt ℂ (fun x => (polyOf c).eval (f x) - (polyOf c).eval x) 0 :=
      ((polyOf c).differentiable.analyticAt _ |>.comp hf).sub
        ((polyOf c).differentiable.analyticAt _)
    rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← iteratedDeriv_const_mul_field]
    congr 1; funext x
    simp only [polyOf_eval, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_assoc]

theorem isBigO_of_iteratedDeriv {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) {N : ℕ}
    (h : ∀ n < N, iteratedDeriv n G 0 = 0) : G =O[𝓝 0] fun x => x ^ N := by
  have h1 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).2 h
  obtain ⟨g, hg, hgG⟩ := (natCast_le_analyticOrderAt hG).1 h1
  have h2 : (fun x : ℂ => x ^ N * g x) =O[𝓝 0] fun x => x ^ N * (1 : ℂ) :=
    (isBigO_refl _ _).mul (hg.continuousAt.isBigO_one ℂ)
  simp only [mul_one] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [hgG] with x hx
  rw [hx]; simp

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

/-- For large `N` the homogeneous system has only constant solutions. -/
theorem exists_const_of_homogeneous : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P : ℂ[X], P.natDegree ≤ N →
    ((fun x => P.eval (f x) - P.eval x) =O[𝓝 0] fun x => x ^ N) → P = C (P.eval p) := by
  obtain ⟨K, N₀, _, herr⟩ := h.exists_error
  refine ⟨N₀, fun N hN P hdeg hO => ?_⟩
  have h1 : ∀ x ∈ closedBall (0 : ℂ) r, P.eval (f x) = P.eval x := by
    intro x hx
    have := herr N hN P 0 hdeg (by simpa using hO) x hx
    simp only [zero_add, zero_mul, sub_zero, norm_zero, mul_zero] at this
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 this)).symm
  have h2 : ∀ x ∈ closedBall (0 : ℂ) r, P.eval x = P.eval p := by
    intro x hx
    have h3 : ∀ k, P.eval (f^[k] x) = P.eval x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', h1 _ (h.iter_mem hx k), ih]
    have h4 := (P.continuous.tendsto p).comp (h.tendsto_iter hx)
    simp only [Function.comp_def, h3] at h4
    exact tendsto_nhds_unique tendsto_const_nhds h4
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := closedBall (0 : ℂ) r) ?_ ?_)
  · intro x hx; simpa using h2 x hx
  · exact infinite_of_mem_nhds 0 (closedBall_mem_nhds _ h.r_pos)

theorem exists_unique : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃! P : ℂ[X], IsIntuitive f 0 N P := by
  obtain ⟨N₀, hhom⟩ := h.exists_const_of_homogeneous
  have hf : AnalyticAt ℂ f 0 := h.ana 0 (by simpa using h.R_pos.le)
  refine ⟨N₀, fun N hN => ?_⟩
  have hana : ∀ Q : ℂ[X], AnalyticAt ℂ (fun x => Q.eval (f x) - Q.eval x) 0 := fun Q =>
    (Q.differentiable.analyticAt _ |>.comp hf).sub (Q.differentiable.analyticAt _)
  have hinj : Function.Injective (abelMap f hf N) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h1 := hhom N hN (polyOf c) (polyOf_natDegree c)
      (isBigO_of_iteratedDeriv (hana _) fun n hn => congrFun hc ⟨n, hn⟩)
    funext i
    rw [← polyOf_coeff c i, h1, coeff_C_succ]; rfl
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj
    fun n => iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0
  have hP : IsIntuitive f 0 N (polyOf c) := by
    refine ⟨polyOf_natDegree c, by simp [polyOf_eval], ?_⟩
    have := isBigO_of_iteratedDeriv (N := N)
      ((hana (polyOf c)).sub (analyticAt_const (v := (1 : ℂ)))) fun n hn => by
        have h2 := congrFun hc ⟨n, hn⟩
        have h3 := iteratedDeriv_fun_sub (n := n) (hana (polyOf c)).contDiffAt
          (contDiffAt_const (c := (1 : ℂ)))
        exact h3.trans (sub_eq_zero.2 h2)
    simp only [sub_zero]
    exact this
  refine ⟨polyOf c, hP, ?_⟩
  · intro Q hQ
    have h4 := hhom N hN (Q - polyOf c)
      ((natDegree_sub_le _ _).trans (max_le hQ.deg hP.deg)) (by
        have := hQ.abel.sub hP.abel
        simp only [sub_zero] at this
        refine this.congr_left fun x => ?_
        simp only [eval_sub]; ring)
    have h5 : (Q - polyOf c).eval 0 = 0 := by simp [hQ.zero, hP.zero]
    rw [h4, eval_C] at h5
    rw [h5, C_0] at h4
    exact sub_eq_zero.1 h4

end DiscMap

/-- **Unique solvability.** Under the hypotheses of `intuitive_diverges` the `N × N` system has
exactly one solution if `N` is large. -/
theorem SelfMapOfDisc.exists_unique {f : ℂ → ℂ} {x₀ p : ℂ} {R : ℝ} (h : SelfMapOfDisc f x₀ R p) :
    ∀ᶠ N in atTop, ∃! P : ℂ[X], IsIntuitive f x₀ N P := by
  obtain ⟨r, _, hD⟩ := h.discMap (r₀ := 0) h.R_pos
  obtain ⟨N₀, hN₀⟩ := hD.exists_unique
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨P, hP, huni⟩ := hN₀ N hN
  refine ⟨_, hP.unshift, fun Q hQ => ?_⟩
  rw [← huni _ hQ.shift, comp_assoc]
  simp

/-- Unique solvability in the repelling case. -/
theorem SelfMapOfDisc.exists_unique_repelling {f g : ℂ → ℂ} {x₀ c p : ℂ} {R : ℝ}
    (h : SelfMapOfDisc g c R p) (hgc : g c = x₀) (hfc : f x₀ = c) (hf : DifferentiableAt ℂ f x₀)
    (hfg : ∀ᶠ y in 𝓝 c, f (g y) = y) (hgf : ∀ᶠ x in 𝓝 x₀, g (f x) = x) :
    ∀ᶠ N in atTop, ∃! P : ℂ[X], IsIntuitive f x₀ N P := by
  have hg : DifferentiableAt ℂ g c :=
    (h.ana c (mem_closedBall_self h.R_pos.le)).differentiableAt
  filter_upwards [h.exists_unique] with N hN
  obtain ⟨Q, hQ, huni⟩ := hN
  refine ⟨_, hQ.inverse hfc hf hgf, fun P hP => ?_⟩
  have h1 := huni _ (hP.inverse hgc hg hfg)
  rw [← h1]
  simp [hP.zero]

end IntuitiveDivergence
