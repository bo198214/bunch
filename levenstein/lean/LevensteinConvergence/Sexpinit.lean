import LevensteinConvergence.Final

/-!
# `sexpinit` converges for base `e`

The iteration of `sexpinit` with its correction step and with numbers `n k`, `Q k` of sample points
that change from step to step.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- A sequence with `x (k+1) ≤ κ x k + d k`, `κ < 1`, `d → 0` tends to `0`. -/
lemma tendsto_of_rec {x d : ℕ → ℝ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (hx : ∀ k, 0 ≤ x k)
    (h : ∀ k, x (k + 1) ≤ κ * x k + d k) (hd : Tendsto d atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hκ : 0 < 1 - κ := sub_pos.2 h1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hd (ε / 2 * (1 - κ)) (by positivity)
  have h2 : ∀ j, x (K + j) ≤ κ ^ j * x K + ε / 2 := by
    intro j
    induction j with
    | zero => simp; positivity
    | succ j ih =>
      have h3 := hK (K + j) (by omega)
      rw [Real.dist_eq, sub_zero] at h3
      have h4 := (le_abs_self _).trans h3.le
      calc x (K + (j + 1)) ≤ κ * x (K + j) + d (K + j) := h (K + j)
        _ ≤ κ * (κ ^ j * x K + ε / 2) + ε / 2 * (1 - κ) := by gcongr
        _ = _ := by ring
  have h3 : Tendsto (fun j => κ ^ j * x K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (x K)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 h3 (ε / 2) (by positivity)
  refine ⟨K + J, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = K + j := ⟨k - K, by omega⟩
  have h4 := hJ j (by omega)
  rw [Real.dist_eq, sub_zero] at h4 ⊢
  rw [abs_of_nonneg (hx _)]
  linarith [h2 j, le_abs_self (κ ^ j * x K)]

/-- **Convergence of the corrected iteration**, given the estimates `Corrected` and Kneser's function.
The numbers `n k` of sample points and `Q k` of `θ` terms are arbitrary, except that they tend to
infinity; the start `q 0` is arbitrary. -/
theorem sexpinit_convergence {D : Data} {κ : ℝ} (B : Base D.b D.p)
    (hα : D.αp = regularAbel D.b D.p) (hR : D.R < 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, D.w t ∈ Str D.p ∧ D.αp (D.w t) = D.a0 + t)
    (G : D.Corrected κ) {Φ : ℂ → ℂ} (K : Kneser D.b D.p Φ) :
    ∃ t : ℝ, ∀ (n Q : ℕ → ℕ), (∀ k, 0 < n k) → (∀ k, 0 < Q k) →
      ∀ q : (k : ℕ) → EuclideanSpace ℝ (Fin (2 * n k)),
      (∀ k, q (k + 1) = D.cstep (Q k) (n (k + 1)) (q k)) →
      Tendsto n atTop atTop → Tendsto Q atTop atTop →
      ∀ δ < 1, TendstoUniformlyOn (fun k z => D.approx (q k) z) (fun z => Φ z - t) atTop
        {z | ‖D.X z‖ ≤ δ} := by
  have h0 : |(D.c : ℂ).im| < D.p.im := by simpa using B.im_pos
  have hc : conj (D.c : ℂ) = D.c := Complex.conj_ofReal _
  have h1 : conj (Φ D.c - D.Lf D.c) = Φ D.c - D.Lf D.c := by
    rw [map_sub, ← K.symm _ h0, ← Data.Lf_symm B h0, hc]
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h1
  obtain ⟨s, m, hs0, hs, -, hη, -, -⟩ := G.theta
  obtain ⟨qs, cs, C, R', σ, E, a1, a2, a3, a4, a5, a6, -⟩ := Data.exact_of_kneser B hα (K.sub_const t)
    (by rw [← ht]; ring) G.r_pos hR G.ρ_lt.le hw
    fun z b1 b2 b3 b4 => (hη z b1 b2 b3 b4).trans hs.le
  have hrp : D.r < D.p.im := mul_lt_of_lt_one_left B.im_pos hR
  have hdisk : ∀ z, ‖D.X z‖ ≤ 1 → |z.im| < D.p.im := by
    intro z hz
    rw [Data.X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos,
      div_le_one G.r_pos] at hz
    exact Data.im_lt_of_disk hz hrp
  have hj : D.jump (fun z => Φ z - t) = 1 := by
    have h2 := K.abel (D.w 0) (hdisk _ (G.curve 0 (by simp))) (hdisk _ G.start)
    change Φ (D.expb (D.w 0)) = Φ (D.w 0) + 1 at h2
    simp only [Data.jump, h2]; ring
  obtain ⟨K0, hK0, hrec⟩ := Data.cstep_error G
  refine ⟨t, fun n Q hn hQ q hq hnt hQt δ hδ => ?_⟩
  set τ : ℕ → ℝ := fun j => ∑' m, |qs (m + 2 * j)| with hτ
  set τ' : ℕ → ℝ := fun j => ∑' k, ‖cs (k + j)‖ with hτ'
  have T1 : Tendsto (fun k => τ (n k)) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add fun m => |qs m|).comp
      (tendsto_id.const_mul_atTop' (r := 2) (by norm_num) : Tendsto (fun j : ℕ => 2 * j) atTop atTop)
    exact this.comp hnt
  have T2 : Tendsto (fun k => τ' (Q k)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun m => ‖cs m‖).comp hQt
  set x : ℕ → ℝ := fun k => ‖q k - Data.trunc qs (n k)‖ with hx
  have hx0 : Tendsto x atTop (𝓝 0) := by
    refine tendsto_of_rec (d := fun k => K0 * (τ (n k) + τ (n (k + 1)) + τ' (Q k))) G.κ_nonneg G.κ_lt
      (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · simp only [hx]; rw [hq k]
      exact hrec _ qs cs E hj (Q k) (n k) (n (k + 1)) (hQ _) (hn _) (hn _) (q k)
    · simpa using ((T1.add (T1.comp (tendsto_add_atTop_nat 1))).add T2).const_mul K0
  have hδ1 : max δ 0 < 1 := max_lt hδ one_pos
  set γ := max δ 0
  have hγ0 : 0 ≤ γ := le_max_right _ _
  have hγ2 : 0 < 1 - γ ^ 2 := by nlinarith
  set A := √(γ ^ 2 / (1 - γ ^ 2)) with hA
  have hlim : Tendsto (fun k => τ (n k) + A * x k) atTop (𝓝 0) := by
    simpa using T1.add (hx0.const_mul A)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with k hk z hz
  have hz1 : ‖D.X z‖ ≤ γ := (show ‖D.X z‖ ≤ δ from hz).trans (le_max_left _ _)
  have e1 := Data.trunc_err E (n k) (hz1.trans hδ1.le)
  have e2 : ‖D.poly (Data.trunc qs (n k) - q k) z‖ ≤ A * x k := by
    refine le_of_sq_le_sq ((Data.poly_bound _ (hz1.trans_lt hδ1)).trans ?_)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, hA, Real.sq_sqrt (by positivity)]
    simp only [hx]
    rw [norm_sub_rev (q k)]
    gcongr
  refine lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm]
  calc _ = ‖(Φ z - t - D.approx (Data.trunc qs (n k)) z) + D.poly (Data.trunc qs (n k) - q k) z‖ := by
        congr 1; rw [← Data.poly_sub]; simp only [Data.approx]; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add e1 e2)

/-- **`sexpinit` converges for base `e`.** There are a fixed point `p` of `exp` in the upper half
plane, a curve as the program uses it, and Kneser's Abel function `Φ` such that
* the correction of an approximation is always possible, and it makes `α(e^{w(0)}) = α(w(0)) + 1` exact;
* if every `q (k+1)` is computed from `q k` by one step of the program (correction, equations at
  `2 n (k+1)` sample points with `Q k` terms of the `θ` series, interpolation), from any start `q 0`,
  and if `n k` and `Q k` tend to infinity, then the approximations converge to `Φ - t` with a real
  constant `t`, uniformly on `|z - Re p| ≤ δ r` for each `δ < 1`, `r = 4/5 Im p`. -/
theorem sexpinit_convergence_e : ∃ (p : ℂ) (w : ℝ → ℂ) (Φ : ℂ → ℂ),
    Base (Real.exp 1) p ∧ IsCurve p w ∧
    Kneser (Real.exp 1) p Φ ∧ (∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re) ∧
    (∀ f : ℂ → ℂ, (dataE p w).corr f (cexp (w 0)) = (dataE p w).corr f (w 0) + 1) ∧
    ∃ t : ℝ, ∀ (n Q : ℕ → ℕ), (∀ k, 0 < n k) → (∀ k, 0 < Q k) →
      ∀ q : (k : ℕ) → EuclideanSpace ℝ (Fin (2 * n k)),
      (∀ k, q (k + 1) = (dataE p w).cstep (Q k) (n (k + 1)) (q k)) →
      Tendsto n atTop atTop → Tendsto Q atTop atTop →
      ∀ δ < 1, TendstoUniformlyOn (fun k z => (dataE p w).approx (q k) z) (fun z => Φ z - t) atTop
        {z | ‖(dataE p w).X z‖ ≤ δ} := by
  obtain ⟨p, B⟩ := exists_base (b := Real.exp 1) (Real.exp_lt_exp.2 (Real.exp_lt_one_iff.2 (by norm_num)))
  obtain ⟨Φ, K, -, hder⟩ := B.exists_kneser
  obtain ⟨w, hw, -, G⟩ := Num.geometry_e B
  refine ⟨p, w, Φ, B, hw, K, hder, fun f => ?_, sexpinit_convergence (D := dataE p w) B rfl
    (by change (4 / 5 : ℝ) < 1; norm_num) (fun t ht => ⟨hw.strip t ht, hw.abel t ht⟩) G K⟩
  have h := Data.jump_shift G.det_ne (1 - (dataE p w).jump f) f
  have e1 : (dataE p w).expb (w 0) = cexp (w 0) := by simp [Data.expb, dataE]
  change (dataE p w).jump ((dataE p w).corr f) = _ at h
  rw [Data.jump, add_sub_cancel] at h
  change (dataE p w).corr f ((dataE p w).expb (w 0)) - (dataE p w).corr f (w 0) = 1 at h
  rw [e1] at h; linear_combination h

end Levenstein
