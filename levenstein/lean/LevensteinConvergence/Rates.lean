import LevensteinConvergence.Sexpinit

/-!
# Rates of convergence for base `e`

The error bounds of Theorems 5 and 7 of the article for the coefficients, with every rate
`R' ∈ (4/5, 1)` for the number of sample points. The coefficients `qs` are those of the power series
of `Φ - t - L`, and `Data.trunc qs n` consists of the first `2n` of them.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- `x (k+1) ≤ κ x k + d` gives a bound for all `x k` -/
lemma bound_of_rec {x : ℕ → ℝ} {κ d : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1)
    (h : ∀ k, x (k + 1) ≤ κ * x k + d) (hd : 0 ≤ d) (k : ℕ) : x k ≤ κ ^ k * x 0 + d / (1 - κ) := by
  have hκ : 0 < 1 - κ := sub_pos.2 h1
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    calc x (k + 1) ≤ κ * x k + d := h k
      _ ≤ κ * (κ ^ k * x 0 + d / (1 - κ)) + d := by gcongr
      _ = _ := by field_simp; ring

/-- Kneser's function minus a real constant solves the equations exactly; its power series has every
rate `R' > R`. -/
lemma exists_exact {D : Data} (B : Base D.b D.p)
    (hα : D.αp = regularAbel D.b D.p) (hr : 0 < D.r) (hR : D.R < 1) (hρ : D.ρ ≤ 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, D.w t ∈ Str D.p ∧ D.αp (D.w t) = D.a0 + t)
    (hη : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ 1)
    {Φ : ℂ → ℂ} (K : Kneser D.b D.p Φ) :
    ∃ (t : ℝ) (qs : ℕ → ℝ) (cs : ℕ → ℂ) (C σ : ℝ), Data.Exact D (fun z => Φ z - t) qs cs ∧
      0 ≤ σ ∧ σ < 1 ∧ (∀ k, ‖cs k‖ ≤ C * σ ^ k) ∧
      ∀ R', D.R < R' → ∃ C', ∀ m, |qs m| ≤ C' * R' ^ m := by
  have h0 : |(D.c : ℂ).im| < D.p.im := by simpa using B.im_pos
  have hc : conj (D.c : ℂ) = D.c := Complex.conj_ofReal _
  have h1 : conj (Φ D.c - D.Lf D.c) = Φ D.c - D.Lf D.c := by
    rw [map_sub, ← K.symm _ h0, ← Data.Lf_symm B h0, hc]
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h1
  obtain ⟨qs, cs, C, -, σ, E, -, -, a3, a4, -, a6, a7⟩ := Data.exact_of_kneser B hα (K.sub_const t)
    (by rw [← ht]; ring) hr hR hρ hw hη
  exact ⟨t, qs, cs, C, σ, E, a3, a4, a6, a7⟩

/-- **Theorem 5, part 2**, for a rate `R'` of the exact power series. -/
theorem levenstein_rates {D : Data} {κ : ℝ} (G : D.Geometry κ) {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ}
    (E : Data.Exact D Φ qs cs) {C σ R' C' : ℝ} (a1 : 0 ≤ σ) (a2 : σ < 1)
    (a3 : ∀ k, ‖cs k‖ ≤ C * σ ^ k) (hR'0 : 0 ≤ R') (h2 : R' < 1) (hC' : ∀ m, |qs m| ≤ C' * R' ^ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Q n : ℕ, 0 < Q → 0 < n →
      ∀ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q →
        ‖q - Data.trunc qs n‖ ≤ K * (R' ^ (2 * n) + σ ^ Q) := by
  obtain ⟨K0, hK0, hK⟩ := Data.solution_error G
  have c1 : 0 ≤ C' := by simpa using (abs_nonneg _).trans (hC' 0)
  have c2 : 0 ≤ C := by simpa using (norm_nonneg _).trans (a3 0)
  have e1 : 0 ≤ C' / (1 - R') := div_nonneg c1 (sub_pos.2 h2).le
  have e2 : 0 ≤ C / (1 - σ) := div_nonneg c2 (sub_pos.2 a2).le
  refine ⟨K0 * (C' / (1 - R') + C / (1 - σ)), by positivity, fun Q n hQ hn q hq => ?_⟩
  have t1 := Data.geom_tail (fun k => abs_nonneg (qs k)) hR'0 h2 hC' (2 * n)
  have t2 := Data.geom_tail (fun k => norm_nonneg (cs k)) a1 a2 a3 Q
  have p1 : 0 ≤ R' ^ (2 * n) := by positivity
  have p2 : 0 ≤ σ ^ Q := by positivity
  calc _ ≤ K0 * (∑' m, |qs (m + 2 * n)| + ∑' k, ‖cs (k + Q)‖) := hK _ qs cs E Q n hQ hn q hq
    _ ≤ K0 * (C' / (1 - R') * R' ^ (2 * n) + C / (1 - σ) * σ ^ Q) := by gcongr
    _ ≤ K0 * ((C' / (1 - R') + C / (1 - σ)) * (R' ^ (2 * n) + σ ^ Q)) := by
        gcongr; nlinarith [mul_nonneg e1 p2, mul_nonneg e2 p1]
    _ = _ := by ring

/-- **Theorem 7, the error recursion and the bound for bounded numbers of points**, for a rate `R'` of
the exact power series. -/
theorem sexpinit_rates {D : Data} {κ : ℝ} (G : D.Corrected κ) {Φ : ℂ → ℂ} {qs : ℕ → ℝ} {cs : ℕ → ℂ}
    (E : Data.Exact D Φ qs cs) (hj : D.jump Φ = 1) {C σ R' C' : ℝ} (a1 : 0 ≤ σ) (a2 : σ < 1)
    (a3 : ∀ k, ‖cs k‖ ≤ C * σ ^ k) (hR'0 : 0 ≤ R') (h2 : R' < 1) (hC' : ∀ m, |qs m| ≤ C' * R' ^ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n Q : ℕ → ℕ), (∀ k, 0 < n k) → (∀ k, 0 < Q k) →
      ∀ q : (k : ℕ) → EuclideanSpace ℝ (Fin (2 * n k)),
      (∀ k, q (k + 1) = D.cstep (Q k) (n (k + 1)) (q k)) →
      (∀ k, ‖q (k + 1) - Data.trunc qs (n (k + 1))‖ ≤ κ * ‖q k - Data.trunc qs (n k)‖
        + K * (R' ^ (2 * n k) + R' ^ (2 * n (k + 1)) + σ ^ Q k)) ∧
      ∀ n₀ Q₀ : ℕ, (∀ k, n₀ ≤ n k) → (∀ k, Q₀ ≤ Q k) → ∀ k,
        ‖q k - Data.trunc qs (n k)‖ ≤ κ ^ k * ‖q 0 - Data.trunc qs (n 0)‖
          + 2 * K * (R' ^ (2 * n₀) + σ ^ Q₀) / (1 - κ) := by
  obtain ⟨K0, hK0, hrec⟩ := Data.cstep_error G
  have c1 : 0 ≤ C' := by simpa using (abs_nonneg _).trans (hC' 0)
  have c2 : 0 ≤ C := by simpa using (norm_nonneg _).trans (a3 0)
  have e1 : 0 ≤ C' / (1 - R') := div_nonneg c1 (sub_pos.2 h2).le
  have e2 : 0 ≤ C / (1 - σ) := div_nonneg c2 (sub_pos.2 a2).le
  set A := K0 * (C' / (1 - R') + C / (1 - σ)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hκ : 0 < 1 - κ := sub_pos.2 G.κ_lt
  refine ⟨A, hA0, fun n Q hn hQ q hq => ?_⟩
  have hstep : ∀ k, ‖q (k + 1) - Data.trunc qs (n (k + 1))‖ ≤ κ * ‖q k - Data.trunc qs (n k)‖
      + A * (R' ^ (2 * n k) + R' ^ (2 * n (k + 1)) + σ ^ Q k) := by
    intro k
    have t0 := Data.geom_tail (fun k => abs_nonneg (qs k)) hR'0 h2 hC' (2 * n k)
    have t1 := Data.geom_tail (fun k => abs_nonneg (qs k)) hR'0 h2 hC' (2 * n (k + 1))
    have t2 := Data.geom_tail (fun k => norm_nonneg (cs k)) a1 a2 a3 (Q k)
    have p0 : 0 ≤ R' ^ (2 * n k) := by positivity
    have p1 : 0 ≤ R' ^ (2 * n (k + 1)) := by positivity
    have p2 : 0 ≤ σ ^ Q k := by positivity
    rw [hq k]
    refine (hrec _ qs cs E hj (Q k) (n k) (n (k + 1)) (hQ _) (hn _) (hn _) (q k)).trans ?_
    rw [hA, mul_assoc]
    gcongr
    nlinarith [mul_nonneg e1 p2, mul_nonneg e2 p0, mul_nonneg e2 p1]
  refine ⟨hstep, fun n₀ Q₀ hn₀ hQ₀ k => ?_⟩
  have p1 : 0 ≤ R' ^ (2 * n₀) := by positivity
  have p2 : 0 ≤ σ ^ Q₀ := by positivity
  refine bound_of_rec (x := fun k => ‖q k - Data.trunc qs (n k)‖) G.κ_nonneg G.κ_lt (fun k => ?_)
    (by positivity) k
  refine (hstep k).trans ?_
  have g0 : R' ^ (2 * n k) ≤ R' ^ (2 * n₀) :=
    pow_le_pow_of_le_one hR'0 h2.le (by have := hn₀ k; omega)
  have g1 : R' ^ (2 * n (k + 1)) ≤ R' ^ (2 * n₀) :=
    pow_le_pow_of_le_one hR'0 h2.le (by have := hn₀ (k + 1); omega)
  have g2 : σ ^ Q k ≤ σ ^ Q₀ := pow_le_pow_of_le_one a1 a2.le (hQ₀ k)
  have : A * (R' ^ (2 * n k) + R' ^ (2 * n (k + 1)) + σ ^ Q k)
      ≤ A * (2 * (R' ^ (2 * n₀) + σ ^ Q₀)) := by gcongr; linarith
  linarith

/-- **Rates for base `e`.** For Kneser's Abel function `Φ` there are a real constant `t`, the
coefficients `qs` of `Φ - t - L` and `σ < 1` such that for every `R'` with `4/5 < R' < 1` there is a
constant `C` with
* `‖q - trunc qs n‖ ≤ C (R'^(2n) + σ^Q)` for the solution `q` of the linear system;
* `‖q (k+1) - trunc‖ ≤ 91/100 ‖q k - trunc‖ + C (R'^(2 n k) + R'^(2 n (k+1)) + σ^(Q k))` for the
  iteration of `sexpinit`, from any start and with any numbers `n k`, `Q k ≥ 1`;
* if `n k ≥ n₀` and `Q k ≥ Q₀` for all `k`, a bound for `‖q k - trunc‖` that tends to
  `2 C (R'^(2 n₀) + σ^Q₀) / (1 - 91/100)`. -/
theorem rates_e : ∃ (p : ℂ) (w : ℝ → ℂ) (Φ : ℂ → ℂ),
    Base (Real.exp 1) p ∧ IsCurve p w ∧ Kneser (Real.exp 1) p Φ ∧
    ∃ (t : ℝ) (qs : ℕ → ℝ) (σ : ℝ), 0 ≤ σ ∧ σ < 1 ∧
      (∀ z, ‖(dataE p w).X z‖ ≤ 1 →
        Φ z - t = (dataE p w).Lf z + ∑' m, (qs m : ℂ) * (dataE p w).X z ^ (m + 1)) ∧
      ∀ R' : ℝ, 4 / 5 < R' → R' < 1 → ∃ C : ℝ, 0 ≤ C ∧
        (∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)),
          (dataE p w).IsSolution Q q → ‖q - Data.trunc qs n‖ ≤ C * (R' ^ (2 * n) + σ ^ Q)) ∧
        ∀ (n Q : ℕ → ℕ), (∀ k, 0 < n k) → (∀ k, 0 < Q k) →
        ∀ q : (k : ℕ) → EuclideanSpace ℝ (Fin (2 * n k)),
        (∀ k, q (k + 1) = (dataE p w).cstep (Q k) (n (k + 1)) (q k)) →
        (∀ k, ‖q (k + 1) - Data.trunc qs (n (k + 1))‖ ≤ 91 / 100 * ‖q k - Data.trunc qs (n k)‖
          + C * (R' ^ (2 * n k) + R' ^ (2 * n (k + 1)) + σ ^ Q k)) ∧
        ∀ n₀ Q₀ : ℕ, (∀ k, n₀ ≤ n k) → (∀ k, Q₀ ≤ Q k) → ∀ k,
          ‖q k - Data.trunc qs (n k)‖ ≤ (91 / 100) ^ k * ‖q 0 - Data.trunc qs (n 0)‖
            + 2 * C * (R' ^ (2 * n₀) + σ ^ Q₀) / (1 - 91 / 100) := by
  obtain ⟨p, B⟩ := exists_base (b := Real.exp 1) (Real.exp_lt_exp.2 (Real.exp_lt_one_iff.2 (by norm_num)))
  obtain ⟨Φ, K, -, -⟩ := B.exists_kneser
  obtain ⟨w, hw, G, G'⟩ := Num.geometry_e B
  obtain ⟨s, M, hs, hη, -, -⟩ := G.theta
  have hR : (dataE p w).R < 1 := by change (4 / 5 : ℝ) < 1; norm_num
  obtain ⟨t, qs, cs, C, σ, E, a1, a2, a3, a4⟩ := exists_exact (D := dataE p w) B rfl G.r_pos hR
    G.ρ_lt.le (fun t ht => ⟨hw.strip t ht, hw.abel t ht⟩)
    (fun z b1 b2 b3 b4 => (hη z b1 b2 b3 b4).trans hs.le) K
  have hrp : (dataE p w).r < (dataE p w).p.im := mul_lt_of_lt_one_left B.im_pos hR
  have hdisk : ∀ z, ‖(dataE p w).X z‖ ≤ 1 → |z.im| < p.im := by
    intro z hz
    rw [Data.X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.r_pos,
      div_le_one G.r_pos] at hz
    exact Data.im_lt_of_disk hz hrp
  have hj : (dataE p w).jump (fun z => Φ z - t) = 1 := by
    have h2 := K.abel (w 0) (hdisk _ (G'.curve 0 (by simp))) (hdisk _ G'.start)
    change Φ ((dataE p w).expb ((dataE p w).w 0)) = Φ ((dataE p w).w 0) + 1 at h2
    simp only [Data.jump, h2]; ring
  refine ⟨p, w, Φ, B, hw, K, t, qs, σ, a1, a2, E.series, fun R' h1 h2 => ?_⟩
  obtain ⟨C', hC'⟩ := a4 R' h1
  have h0 : 0 ≤ R' := by linarith
  obtain ⟨K1, k1, H1⟩ := levenstein_rates G E a1 a2 a3 h0 h2 hC'
  obtain ⟨K2, k2, H2⟩ := sexpinit_rates G' E hj a1 a2 a3 h0 h2 hC'
  refine ⟨max K1 K2, k1.trans (le_max_left _ _), fun Q n hQ hn q hq => (H1 Q n hQ hn q hq).trans ?_,
    fun n Q hn hQ q hq => ⟨fun k => ((H2 n Q hn hQ q hq).1 k).trans ?_,
      fun n₀ Q₀ h3 h4 k => ((H2 n Q hn hQ q hq).2 n₀ Q₀ h3 h4 k).trans ?_⟩⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
  · have : (0 : ℝ) < 1 - 91 / 100 := by norm_num
    gcongr; exact le_max_right _ _

end Levenstein
