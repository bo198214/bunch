import KneserLean

/-!
Independent check of the main results. Every statement below uses only definitions of Mathlib,
none of this project. Run with `lake env lean Check.lean`.
-/

/-- Kneser's title problem: a real analytic `φ` with `φ(φ(x)) = e^x`. -/
theorem check_half_iterate_exp :
    ∃ φ : ℝ → ℝ, (∀ x, AnalyticAt ℝ φ x) ∧ (∀ x, 0 < deriv φ x) ∧ ∀ x, φ (φ x) = Real.exp x :=
  Levenstein.kneser_half_iterate_exp

/-- The same for every base `b > e^(1/e)`. -/
theorem check_half_iterate (b : ℝ) (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ φ : ℝ → ℝ, (∀ x, AnalyticAt ℝ φ x) ∧ (∀ x, 0 < deriv φ x) ∧ ∀ x, φ (φ x) = b ^ x :=
  Levenstein.exists_half_iterate hb

/-- A real analytic Abel function of `b^x` with range `(0, ∞)`. -/
theorem check_abel (b : ℝ) (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧
      (∀ x, A (b ^ x) = A x + 1) ∧ Set.range A = Set.Ioi 0 :=
  Levenstein.exists_real_abel_range hb

#print axioms check_half_iterate_exp
#print axioms check_half_iterate
#print axioms check_abel
