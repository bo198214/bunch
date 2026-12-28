import LevensteinConvergence.BaseE
import KneserLean.Main

/-!
# Levenstein's algorithm converges for base `e`

No hypotheses are left: the geometric estimates are proved in `BaseE.lean`, Kneser's function is
constructed in `KneserLean`.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- The data of the program for base `e`: sampling radius `4/5 Im p`, inner radius `7/10` of it. -/
noncomputable def dataE (p : ℂ) (w : ℝ → ℂ) : Data where
  b := Real.exp 1
  p := p
  αp := regularAbel (Real.exp 1) p
  w := w
  R := 4 / 5
  ρ := 7 / 10

/-- What the program requires of the curve: it starts at the point with
`|w(0) - Re p| = |e^{w(0)} - Re p| = ρ r`, and `α_p(w(t)) = α_p(w(0)) + t`. -/
structure IsCurve (p : ℂ) (w : ℝ → ℂ) : Prop where
  start : ‖w 0 - p.re‖ = (dataE p w).ρ * (dataE p w).r
  start' : ‖cexp (w 0) - p.re‖ = (dataE p w).ρ * (dataE p w).r
  strip : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ Str p
  abel : ∀ t ∈ Icc (0 : ℝ) 1, regularAbel (Real.exp 1) p (w t) = regularAbel (Real.exp 1) p (w 0) + t

/-- average of a function which is `≤ a` in the middle half and `≤ A` everywhere -/
lemma avg_bound {f : ℝ → ℝ} {a A : ℝ} (haA : a ≤ A) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ A)
    (h2 : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), f t ≤ a) {Q : ℕ} (hQ : 0 < Q) :
    1 / (Q : ℝ) * ∑ i ∈ Finset.range Q, f (mid Q i) ≤ (2 * A + a) / 3 := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  set S := Finset.Icc ((Q + 1) / 4) ((3 * Q - 2) / 4) with hS
  have hsub : S ⊆ Finset.range Q := by
    intro i hi; rw [hS, Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  have hcard : (Q : ℝ) ≤ 3 * S.card := by
    have : Q ≤ 3 * S.card := by
      rw [hS, Nat.card_Icc]
      obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ Q = 4 * k + r := ⟨Q / 4, Q % 4, by omega, by omega⟩
      interval_cases r <;> omega
    exact_mod_cast this
  have h3 : ∀ i ∈ Finset.range Q, f (mid Q i) ≤ A - (if i ∈ S then A - a else 0) := by
    intro i hi
    split_ifs with h
    · rw [sub_sub_cancel]
      refine h2 _ ?_
      rw [hS, Finset.mem_Icc] at h
      have h4 : Q ≤ 2 * (2 * i + 1) := by omega
      have h5 : 2 * (2 * i + 1) ≤ 3 * Q := by omega
      have h4' : (Q : ℝ) ≤ 2 * (2 * i + 1) := by exact_mod_cast h4
      have h5' : 2 * (2 * (i : ℝ) + 1) ≤ 3 * Q := by exact_mod_cast h5
      unfold mid
      constructor
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · rw [sub_zero]; exact h1 _ (Ioo_subset_Icc_self (Data.mid_mem (Finset.mem_range.1 hi)))
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
    Finset.sum_const, nsmul_eq_mul] at h4
  rw [one_div, inv_mul_le_iff₀ hQ']
  nlinarith [sub_nonneg.2 haA]

namespace Num
variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma ll_eq : ll (Real.exp 1) p = p := by simp [ll, B.log_p]

/-- **Lemma 2 of the draft for base `e`** -/
theorem geometry_e : ∃ w : ℝ → ℂ, IsCurve p w ∧ (dataE p w).Geometry (99 / 100) := by
  have hd := B.im_pos
  have hp0 := B.p_ne
  obtain ⟨w0, a1, a2, a3⟩ := exists_w0 B
  have hS0 := (w0_val B a3).1
  have hex : ∀ t : ℝ, ∃ z : ℂ, (t = 0 → z = w0) ∧ (t ∈ Icc (0 : ℝ) 1 → z ∈ Str p ∧
      AA (Real.exp 1) p z = AA (Real.exp 1) p w0 + t * p ∧ ‖z - p.re‖ ≤ 0.568 * p.im ∧
      (t ∈ Icc (1 / 4 : ℝ) (3 / 4) → ‖z - p.re‖ ≤ 0.484 * p.im)) := by
    intro t
    by_cases h0 : t = 0
    · refine ⟨w0, fun _ => rfl, fun _ => ⟨hS0, by simp [h0], by rw [a1]; gcongr; norm_num, ?_⟩⟩
      intro h; rw [h0] at h; norm_num at h
    by_cases h1 : t ∈ Icc (1 / 4 : ℝ) (3 / 4)
    · obtain ⟨z, z1, z2, z3⟩ := curve_pt B a3 (a := 8) (b := 24) (by norm_num) (by norm_num)
        (t := t) (by have := h1.1; norm_num; linarith) (by have := h1.2; norm_num; linarith)
      norm_num at z3
      exact ⟨z, fun h => absurd h h0, fun _ => ⟨z1, z2, by linarith, fun _ => by linarith⟩⟩
    by_cases h2 : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨z, z1, z2, z3⟩ := curve_pt B a3 (a := 0) (b := 32) (by norm_num) (by norm_num)
        (t := t) (by simpa using h2.1) (by simpa using h2.2)
      norm_num at z3
      exact ⟨z, fun h => absurd h h0, fun _ => ⟨z1, z2, by linarith, fun h => absurd h h1⟩⟩
    · exact ⟨0, fun h => absurd h h0, fun h => absurd h h2⟩
  choose w hw0 hw using hex
  have hw00 : w 0 = w0 := hw0 0 rfl
  have hr : (dataE p w).r = 4 / 5 * p.im := rfl
  have hc : (dataE p w).c = p.re := rfl
  have hρ : (dataE p w).ρ = 7 / 10 := rfl
  have hr0 : 0 < (dataE p w).r := by rw [hr]; positivity
  have hαA : ∀ z, regularAbel (Real.exp 1) p z = AA (Real.exp 1) p z / p := by
    intro z; rw [regularAbel, ll_eq B]; rfl
  have hX : ∀ z, ‖(dataE p w).X z‖ = ‖z - p.re‖ / (4 / 5 * p.im) := by
    intro z; rw [Data.X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hr, hc]
  have hXb : ∀ {z : ℂ} {f g : ℝ}, ‖z - p.re‖ ≤ f * p.im → f = g * (4 / 5) →
      ‖(dataE p w).X z‖ ≤ g := by
    intro z f g h e
    rw [hX, div_le_iff₀ (by positivity)]; rw [e] at h; linarith
  have hk : ∀ {x g m : ℝ}, 0 ≤ x → x ≤ g → g < 1 → g ^ 2 / (1 - g ^ 2) ≤ m →
      x ^ 2 / (1 - x ^ 2) ≤ m := by
    intro x g m h0 h1 h2 h3
    have h4 : x ^ 2 ≤ g ^ 2 := by gcongr
    have h5 : g ^ 2 < 1 := by nlinarith
    refine le_trans ?_ h3
    gcongr
  refine ⟨w, ⟨?_, ?_, fun t ht => (hw t ht).1, fun t ht => ?_⟩, ?_⟩
  · rw [hw00, a1, hr, hρ]; ring
  · rw [hw00, a2, hr, hρ]; ring
  · rw [hαA, hαA, (hw t ht).2.1, hw00]; field_simp
  refine ⟨hr0, by rw [hρ]; norm_num, by rw [hρ]; norm_num, by norm_num, by norm_num,
    by rw [hρ]; norm_num, fun t ht => ?_, ⟨1 / 3, (2 * (1017 / 1000) + 5775 / 10000) / 3,
      by norm_num, ?_, fun Q hQ => ?_, by norm_num⟩⟩
  · exact (hXb (g := 0.71) (hw t ht).2.2.1 (by norm_num)).trans_lt (by norm_num)
  · intro z hz hi hE hL
    have hz' : ‖z - p.re‖ = 0.8 * p.im := by rw [hc, hr] at hz; rw [hz]; ring
    have e1 : (dataE p w).expb z = cexp z := by simp [Data.expb, dataE]
    have e2 : (dataE p w).logb z = Complex.log z := by simp [Data.logb, dataE]
    have hρr : (dataE p w).ρ * (dataE p w).r = 0.56 * p.im := by rw [hr, hρ]; ring
    rw [Data.CondE, e1, hc, hρr] at hE
    rw [Data.CondL, e2, hc, hρr] at hL
    have h1 := ((arc_cases B a3 hz' hi).resolve_left hE).resolve_left hL
    have h2 : ‖(dataE p w).η z‖ = Real.exp (-(2 * π * ((AA (Real.exp 1) p z
        - AA (Real.exp 1) p w0) / p).im)) := by
      have e3 : (dataE p w).αp z - (dataE p w).a0
          = (AA (Real.exp 1) p z - AA (Real.exp 1) p w0) / p := by
        change regularAbel _ p z - regularAbel _ p (w 0) = _
        rw [hαA, hαA, hw00, sub_div]
      rw [Data.η, Complex.norm_exp, e3]
      congr 1
      simp [Complex.mul_re, Complex.mul_im]
    rw [h2]
    have hπ := Real.pi_gt_d4
    have h3 : 1.13 ≤ 2 * π * ((AA (Real.exp 1) p z - AA (Real.exp 1) p w0) / p).im := by
      calc (1.13 : ℝ) ≤ 2 * 3.1415 * 0.18 := by norm_num
        _ ≤ _ := by gcongr
    have h4 : (3 : ℝ) ≤ Real.exp 1.13 := by
      have e4 : Real.exp 1.13 = Real.exp 1 * Real.exp 0.13 := by rw [← Real.exp_add]; norm_num
      have := Real.exp_one_gt_d9
      have h5 := Real.add_one_le_exp (0.13 : ℝ)
      rw [e4]; nlinarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (h4.trans (Real.exp_le_exp.2 h3))
  · refine avg_bound (f := fun t => ‖(dataE p w).X (w t)‖ ^ 2 / (1 - ‖(dataE p w).X (w t)‖ ^ 2))
      (by norm_num) (fun t ht => ?_) (fun t ht => ?_) hQ
    · exact hk (norm_nonneg _) (hXb (g := 0.71) (hw t ht).2.2.1 (by norm_num)) (by norm_num)
        (by norm_num)
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hk (norm_nonneg _) (hXb (g := 0.605) ((hw t ht').2.2.2 ht) (by norm_num))
        (by norm_num) (by norm_num)

end Num

/-- **Levenstein's algorithm converges for base `e`.** There are a fixed point `p` of `exp` in the
upper half plane, a curve as the program uses it, and Kneser's Abel function `Φ` such that
* for all numbers `n`, `Q ≥ 1` the equations of the program have exactly one solution, and the
  iteration converges to it from every start value, by a factor `99/100` at least in every step;
* the solutions converge to `Φ - t` with a real constant `t`, geometrically in `n` and `Q`,
  uniformly on `|z - Re p| ≤ δ r` for each `δ < 1`, `r = 4/5 Im p`. -/
theorem levenstein_convergence_e : ∃ (p : ℂ) (w : ℝ → ℂ) (Φ : ℂ → ℂ),
    Base (Real.exp 1) p ∧ IsCurve p w ∧
    Kneser (Real.exp 1) p Φ ∧ (∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re) ∧
    (∀ Q n : ℕ, 0 < Q → 0 < n → ∃ q : EuclideanSpace ℝ (Fin (2 * n)), (dataE p w).IsSolution Q q ∧
      (∀ q', (dataE p w).IsSolution Q q' → q' = q) ∧
      ∀ (q₀ : EuclideanSpace ℝ (Fin (2 * n))) (k : ℕ),
        ‖((dataE p w).iter Q)^[k] q₀ - q‖ ≤ (99 / 100) ^ k * ‖q₀ - q‖) ∧
    ∃ t R' σ : ℝ, 0 ≤ R' ∧ R' < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧ ∀ δ < 1, ∃ C : ℝ,
      ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)), (dataE p w).IsSolution Q q →
        ∀ z, ‖(dataE p w).X z‖ ≤ δ →
          ‖(dataE p w).approx q z - (Φ z - t)‖ ≤ C * (R' ^ (2 * n) + σ ^ Q) := by
  obtain ⟨p, B⟩ := exists_base (b := Real.exp 1) (Real.exp_lt_exp.2 (Real.exp_lt_one_iff.2 (by norm_num)))
  obtain ⟨Φ, K, -, hder⟩ := B.exists_kneser
  obtain ⟨w, hw, G⟩ := Num.geometry_e B
  obtain ⟨h1, h2⟩ := levenstein_convergence (D := dataE p w) B rfl
    (by change (4 / 5 : ℝ) < 1; norm_num) (fun t ht => ⟨hw.strip t ht, hw.abel t ht⟩) G K
  exact ⟨p, w, Φ, B, hw, K, hder, h1, h2⟩

/-- For every base `b > e^{1/e}` Kneser's function exists, so only the geometric estimates remain as
a hypothesis. -/
theorem levenstein_convergence_of_geometry {D : Data} {κ : ℝ} (B : Base D.b D.p)
    (hα : D.αp = regularAbel D.b D.p) (hR : D.R < 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, D.w t ∈ Str D.p ∧ D.αp (D.w t) = D.a0 + t) (G : D.Geometry κ) :
    ∃ Φ : ℂ → ℂ, Kneser D.b D.p Φ ∧
      ∃ t R' σ : ℝ, 0 ≤ R' ∧ R' < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧ ∀ δ < 1, ∃ C : ℝ,
      ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q →
        ∀ z, ‖D.X z‖ ≤ δ → ‖D.approx q z - (Φ z - t)‖ ≤ C * (R' ^ (2 * n) + σ ^ Q) := by
  obtain ⟨Φ, K, -⟩ := B.exists_kneser
  exact ⟨Φ, K, (levenstein_convergence B hα hR hw G K).2⟩

end Levenstein
