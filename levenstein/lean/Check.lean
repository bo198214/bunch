import LevensteinConvergence

/-!
# What is proved about Levenstein's algorithm

This file states the two main results for base `e` using only notions of Mathlib and the
definitions below. No definition of the project occurs in the statements, so to know what is proved
it is enough to read part 1 and part 3. Part 2 is checked by Lean and can be skipped.

Run with `lake env lean Check.lean`. The notation is that of
`levenstein/text/levenstein-convergence.tex` ("the article") for `b = e`, `R = 4/5`, `ϱ = 7/10`.
As `e^p = p` and `Im p < π`, the multiplier is `λ = p` and `log λ = p`.

Not contained in the statements: other bases, other radii, rounding errors, the rule by which the
program chooses its numbers of points, and any program code.
-/

open Complex Set Filter Topology
open scoped Real ComplexConjugate

namespace Check

/-! ## Part 1: definitions -/

/-! ### Kneser's function -/

/-- `p` is the primary fixed point of `exp`: `e^p = p`, `0 < Im p < π`. -/
def IsFixedPoint (p : ℂ) : Prop := cexp p = p ∧ 0 < p.im ∧ p.im < π

/-- The strip `Σ = {0 < Im z < Im p}`. -/
def strip (p : ℂ) : Set ℂ := {z | 0 < z.im ∧ z.im < p.im}

/-- `α` is the regular Abel function `α_p = log χ / log λ` on the strip, where
`χ(z) = lim λⁿ (logⁿ z - p)` is the Schröder function (`logⁿ` is the `n`-th iterate). The branch of
`log χ` is the one that belongs to the principal value of `log (z - p)` near `p`. These conditions
determine `α` on the strip. -/
structure IsRegularAbel (p : ℂ) (α : ℂ → ℂ) : Prop where
  continuous : ContinuousOn α (strip p)
  schroeder : ∀ z ∈ strip p,
    Tendsto (fun n : ℕ => p ^ n * (Complex.log^[n] z - p)) atTop (𝓝 (cexp (p * α z)))
  branch : Tendsto (fun z => p * α z - Complex.log (z - p)) (𝓝[strip p] p) (𝓝 0)

/-- `Φ` is Kneser's super-logarithm up to a real additive constant (Theorem 1 of the article):
a holomorphic Abel function of `exp` on `|Im z| < Im p`, real and increasing on the real axis, with
`Φ = α + u(e^{2πiα})` on the strip, where `u` is holomorphic on `W = e^{2πi α(Σ)} ∪ {0}`.
The article says that `W` is open and simply connected. Here this is expressed by: `W` is open and
every holomorphic function without zeros on `W` has a holomorphic logarithm. -/
structure IsKneser (p : ℂ) (α Φ : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ Φ {z | |z.im| < p.im}
  real : ∀ z : ℂ, |z.im| < p.im → Φ (conj z) = conj (Φ z)
  increasing : ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re
  abel : ∀ z : ℂ, |z.im| < p.im → |(cexp z).im| < p.im → Φ (cexp z) = Φ z + 1
  theta : ∃ W : Set ℂ, W = insert 0 ((fun z => cexp (2 * π * I * α z)) '' strip p) ∧ IsOpen W ∧
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f W → (∀ y ∈ W, f y ≠ 0) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ ∀ y ∈ W, cexp (g y) = f y) ∧
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u W ∧ ∀ z ∈ strip p, Φ z = α z + u (cexp (2 * π * I * α z))

/-! ### The equations of the program (section 3 of the article) -/

/-- Radius `r = R Im p` of the sampling circle, `R = 4/5` (`ctr` in the program). Its centre is
`c = Re p`. -/
noncomputable def r (p : ℂ) : ℝ := 4 / 5 * p.im

/-- The coordinate `x = (z - c) / r`. -/
noncomputable def x (p z : ℂ) : ℂ := (z - p.re) / r p

/-- The curve `w(t)`, `0 ≤ t ≤ 1`, with `α(w(t)) = α(w(0)) + t`. It starts at a point `w(0)` with
`|w(0) - c| = |e^{w(0)} - c| = ϱ r`, `ϱ = 7/10` (`ir` in the program). -/
structure IsCurve (p : ℂ) (α : ℂ → ℂ) (w : ℝ → ℂ) : Prop where
  start : ‖w 0 - p.re‖ = 7 / 10 * r p
  start_exp : ‖cexp (w 0) - p.re‖ = 7 / 10 * r p
  mem : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ strip p
  abel : ∀ t ∈ Icc (0 : ℝ) 1, α (w t) = α (w 0) + t

/-- The approximation `L + q` of the super-logarithm,
`L(z) = log(z-p)/log λ + log(z-p̄)/log λ̄`, `q = ∑ q_m x^m`, `m = 1, …, N`, with real `q_m`.
(`q m` with `m = 0, …, N-1` is the coefficient of `x^(m+1)`.) -/
noncomputable def approx (p : ℂ) {N : ℕ} (q : EuclideanSpace ℝ (Fin N)) (z : ℂ) : ℂ :=
  Complex.log (z - p) / p + Complex.log (z - conj p) / conj p
    + ∑ m : Fin N, (q m : ℂ) * x p z ^ ((m : ℕ) + 1)

/-- The sample point `c + r e^{πi(2j+1)/N}`, `N = 2n`. Those with `j < n` are in the upper half
plane. At the others the program uses the conjugate equations, which hold automatically because
the `q_m` are real. -/
noncomputable def node (p : ℂ) (n j : ℕ) : ℂ := p.re + r p * cexp (π * I * (2 * j + 1) / (2 * n))

/-- The point `t_i = (2i+1)/(2Q)`, `0 ≤ i < Q`, of the unit interval. -/
noncomputable def mid (Q i : ℕ) : ℝ := (2 * i + 1) / (2 * Q)

/-- `c_k = 1/Q ∑ (f(w(t_i)) - α(w(0)) - t_i) e^{-2πi k t_i}` -/
noncomputable def thetaCoeff (α : ℂ → ℂ) (w : ℝ → ℂ) (Q : ℕ) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  1 / Q * ∑ i ∈ Finset.range Q,
    (f (w (mid Q i)) - α (w 0) - mid Q i) * cexp (-(2 * π * I * k * mid Q i))

open Classical in
/-- The right side of the equation used at `z`, computed from the approximation `f`:
* (E) `f(e^z) - 1` if `|e^z - c| ≤ ϱ r`,
* (L) `f(log z) + 1` if not (E) and `|log z - c| ≤ ϱ r`,
* (Θ) `α(z) + ∑ c_k e^{2πi k (α(z) - α(w(0)))}`, `0 ≤ k < Q`, otherwise. -/
noncomputable def rhs (p : ℂ) (α : ℂ → ℂ) (w : ℝ → ℂ) (Q : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖cexp z - p.re‖ ≤ 7 / 10 * r p then f (cexp z) - 1
  else if ‖Complex.log z - p.re‖ ≤ 7 / 10 * r p then f (Complex.log z) + 1
  else α z + ∑ k ∈ Finset.range Q, thetaCoeff α w Q f k * cexp (2 * π * I * (α z - α (w 0))) ^ k

/-- `L + q'` takes at the sample points the values computed from `f`. With `f = L + q` this is one
step `q ↦ q'` of the iteration, and with `f = L + q'` it is the linear system. -/
def Interpolates (p : ℂ) (α : ℂ → ℂ) (w : ℝ → ℂ) (Q : ℕ) (f : ℂ → ℂ) {n : ℕ}
    (q' : EuclideanSpace ℝ (Fin (2 * n))) : Prop :=
  ∀ j < n, approx p q' (node p n j) = rhs p α w Q f (node p n j)

/-- The correction (`renormr` in the program): `g = f + a₁ x + a₂ x²` with real `a₁`, `a₂` such that
the Abel equation holds exactly at `w(0)`. -/
def IsCorrection (p : ℂ) (w : ℝ → ℂ) (f g : ℂ → ℂ) : Prop :=
  (∃ a₁ a₂ : ℝ, ∀ z, g z = f z + a₁ * x p z + a₂ * x p z ^ 2) ∧ g (cexp (w 0)) = g (w 0) + 1

/-! ## Part 2: the definitions agree with those of the project (can be skipped) -/

section Bridge
open Levenstein

lemma lg_eq : lg (Real.exp 1) = Complex.log := by funext z; simp [lg]
lemma ex_eq (z : ℂ) : ex (Real.exp 1) z = cexp z := by simp [ex]

variable {p : ℂ} {w : ℝ → ℂ}

lemma p_regularAbel (B : Base (Real.exp 1) p) (z : ℂ) :
    p * regularAbel (Real.exp 1) p z = Complex.log (z - p) + GG (Real.exp 1) p z := by
  rw [regularAbel, Num.ll_eq B, mul_div_cancel₀ _ B.p_ne]

lemma isRegularAbel (B : Base (Real.exp 1) p) : IsRegularAbel p (regularAbel (Real.exp 1) p) where
  continuous := by
    have h1 : ContinuousOn (GG (Real.exp 1) p) (strip p) :=
      B.GG_diffOn.continuousOn.mono fun z hz => hz.1
    refine ((ContinuousOn.clog (by fun_prop) fun z hz => Str_slit hz).add h1).div_const _
  schroeder := by
    intro z hz
    have hm : ∀ n, (lg (Real.exp 1))^[n] z ∈ HH := by
      intro n
      induction n with
      | zero => exact hz.1
      | succ n ih => rw [Function.iterate_succ_apply']; exact B.lg_mem ih
    have h1 : ∀ n : ℕ, p ^ n * (Complex.log^[n] z - p)
        = (z - p) * cexp (∑ k ∈ Finset.range n, gk p ((lg (Real.exp 1))^[k] z)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h := B.gk_key (hm n)
        rw [← Function.iterate_succ_apply' (lg (Real.exp 1))] at h
        rw [Finset.sum_range_succ, Complex.exp_add, ← mul_assoc, ← ih, ← lg_eq, mul_assoc, h]
        simp; ring
    simp_rw [h1]
    rw [p_regularAbel B, Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (Str_slit hz))]
    exact ((B.GG_summable hz.1).hasSum.tendsto_sum_nat.cexp).const_mul _
  branch := by
    have h : ContinuousAt (GG (Real.exp 1) p) p :=
      (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
    have h2 := h.tendsto
    rw [B.GG_p] at h2
    refine (h2.mono_left nhdsWithin_le_nhds).congr fun z => ?_
    rw [p_regularAbel B]; ring

lemma isFixedPoint (B : Base (Real.exp 1) p) : IsFixedPoint p :=
  ⟨by simpa using B.fix, B.im_pos, by simpa using B.im_lt⟩

lemma isKneser {Φ : ℂ → ℂ} (K : Kneser (Real.exp 1) p Φ)
    (h : ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re) :
    IsKneser p (regularAbel (Real.exp 1) p) Φ where
  holomorphic := K.holo
  real := K.symm
  increasing := h
  abel := fun z h1 h2 => by have := K.abel z h1; rw [ex_eq] at this; exact this h2
  theta := ⟨_, rfl, K.isOpen_W, K.log_W, K.theta⟩

lemma isCurve (h : Levenstein.IsCurve p w) : IsCurve p (regularAbel (Real.exp 1) p) w :=
  ⟨h.start, h.start', h.strip, h.abel⟩

lemma approx_eq (B : Base (Real.exp 1) p) {n : ℕ} (q : EuclideanSpace ℝ (Fin (2 * n))) :
    approx p q = (dataE p w).approx q := by
  have h : (dataE p w).lam = p := by simp [Data.lam, dataE]
  have h1 : Complex.log p = p := by simpa using B.log_p
  have h2 : Complex.log (conj p) = conj p := by
    rw [Complex.log_conj _ (slitPlane_arg_ne_pi (slit_of_HH B.p_mem)), h1]
  funext z
  simp only [Data.approx, Data.Lf, h, h1, h2]; rfl

lemma node_eq (n j : ℕ) : node p n j = (dataE p w).node n j := by
  simp only [node, Data.node, ep, Levenstein.mid]
  have : (π * I * (2 * j + 1) / (2 * n) : ℂ)
      = 2 * π * I * (1 : ℕ) * (((2 * j + 1) / (2 * (2 * n : ℕ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this]; rfl

lemma rhs_eq (Q : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    rhs p (regularAbel (Real.exp 1) p) w Q f z = (dataE p w).rhs Q f z := by
  have e1 : (dataE p w).expb z = cexp z := by simp [Data.expb, dataE]
  have e2 : (dataE p w).logb z = Complex.log z := by simp [Data.logb, dataE]
  have e3 : ∀ k, thetaCoeff (regularAbel (Real.exp 1) p) w Q f k = (dataE p w).θcoef Q f k := by
    intro k; simp only [thetaCoeff, Data.θcoef, conj_ep]; rfl
  simp only [rhs, Data.rhs, Data.CondE, Data.CondL, e1, e2, e3]; rfl

/-- the interpolating polynomial is given by the projection -/
lemma interp_iff {D : Data} (hr : D.r ≠ 0) {n : ℕ} (hn : 0 < n) (g : ℕ → ℂ)
    (q : EuclideanSpace ℝ (Fin (2 * n))) :
    (∀ j < n, D.poly q (D.node n j) = g j) ↔ q = WithLp.toLp 2 fun m : Fin (2 * n) => proj n g m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h; ext m
    rw [← Data.proj_poly hr hn q m]
    simp only [proj]
    congr 1; exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]
  · intro h
    have h0 : ∀ m : Fin (2 * n), proj n (fun j => g j - D.poly q (D.node n j)) m = 0 := by
      intro m
      rw [← Data.proj_sub, Data.proj_poly hr hn, sub_eq_zero, h]
    have h1 := parseval_half hn fun j => g j - D.poly q (D.node n j)
    simp only [h0] at h1
    have h2 : ∑ j ∈ Finset.range n, ‖g j - D.poly q (D.node n j)‖ ^ 2 = 0 := by
      simpa [hn.ne'] using h1.symm
    intro j hj
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h2 j
      (Finset.mem_range.2 hj)
    exact (sub_eq_zero.1 (by simpa using h3)).symm

lemma interpolates_iff (B : Base (Real.exp 1) p) {Q n : ℕ} (hn : 0 < n) (f : ℂ → ℂ)
    (q : EuclideanSpace ℝ (Fin (2 * n))) :
    Interpolates p (regularAbel (Real.exp 1) p) w Q f q ↔ q = WithLp.toLp 2 fun m : Fin (2 * n) =>
      proj n (fun j => (dataE p w).rhs Q f ((dataE p w).node n j)
        - (dataE p w).Lf ((dataE p w).node n j)) m := by
  have hr : (dataE p w).r ≠ 0 := (mul_pos (by norm_num) B.im_pos : (0 : ℝ) < 4 / 5 * p.im).ne'
  rw [← interp_iff hr hn]
  simp only [Interpolates, approx_eq (w := w) B, node_eq (w := w), rhs_eq, Data.approx]
  exact forall₂_congr fun j _ => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

lemma isCorrection_iff (h : (dataE p w).det ≠ 0) (f g : ℂ → ℂ) :
    IsCorrection p w f g ↔ g = (dataE p w).corr f := by
  have e1 : (dataE p w).expb (w 0) = cexp (w 0) := by simp [Data.expb, dataE]
  have hw : (dataE p w).w = w := rfl
  have hx : ∀ z, (dataE p w).X z = x p z := fun _ => rfl
  constructor
  · rintro ⟨⟨a, b, hg⟩, h1⟩
    have h2 : (a : ℂ) * (dataE p w).du + b * (dataE p w).dv = 1 - (dataE p w).jump f := by
      simp only [Data.du, Data.dv, Data.jump, e1, hw, hx]
      rw [hg, hg] at h1; linear_combination h1
    have ha : (dataE p w).cA (1 - (dataE p w).jump f) = a := by
      rw [Data.cA, ← h2, div_eq_iff h, Data.det]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hb : (dataE p w).cB (1 - (dataE p w).jump f) = b := by
      rw [Data.cB, ← h2, div_eq_iff h, Data.det]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    funext z
    rw [hg, Data.corr, Data.shift, ha, hb, hx]
  · rintro rfl
    refine ⟨⟨_, _, fun z => rfl⟩, ?_⟩
    have h2 := Data.jump_shift h (1 - (dataE p w).jump f) f
    change (dataE p w).jump ((dataE p w).corr f) = _ at h2
    rw [add_sub_cancel, Data.jump, hw, e1] at h2
    change (dataE p w).corr f (cexp (w 0)) - (dataE p w).corr f (w 0) = 1 at h2
    linear_combination h2

end Bridge

/-! ## Part 3: the theorems -/

/-- **The linear system** (Theorem 5 of the article for `b = e`; `matrix_ir` with radii `8/10, 7/10`).

There are `p`, `α`, `w`, `Φ` as described above such that for every even number `N = 2n ≥ 2` of
coefficients and every number `Q ≥ 1` of `θ` terms
1. the values computed from any `f` are interpolated by exactly one `q'`, so that a step of the
   iteration is always possible,
2. the linear system has exactly one solution `q`,
3. the iteration converges to `q` from every start `s 0`; the distance in the norm
   `(∑ q_m²)^(1/2)` is at most `0.99^k` times the initial distance after `k` steps,

and the solutions converge to Kneser's function minus a real constant `t`, with an error of at most
`C (R'^N + σ^Q)` on the disk `|z - c| ≤ δ r`, for every `δ < 1`. The numbers `R', σ < 1` do not
depend on `δ`, and `C` depends only on `δ`.

The article claims more in two places: the factor `0.9803` in 3, and that every `R' > 4/5` is
possible, with the error measured in the coefficients. Here only the existence of some `R' < 1` is
stated. -/
theorem check_linear_system : ∃ (p : ℂ) (α : ℂ → ℂ) (w : ℝ → ℂ) (Φ : ℂ → ℂ),
    IsFixedPoint p ∧ IsRegularAbel p α ∧ IsCurve p α w ∧ IsKneser p α Φ ∧
    (∀ Q n : ℕ, 0 < Q → 0 < n →
      (∀ f : ℂ → ℂ, ∃! q' : EuclideanSpace ℝ (Fin (2 * n)), Interpolates p α w Q f q') ∧
      ∃ q : EuclideanSpace ℝ (Fin (2 * n)), Interpolates p α w Q (approx p q) q ∧
        (∀ q' : EuclideanSpace ℝ (Fin (2 * n)), Interpolates p α w Q (approx p q') q' → q' = q) ∧
        ∀ s : ℕ → EuclideanSpace ℝ (Fin (2 * n)),
          (∀ k, Interpolates p α w Q (approx p (s k)) (s (k + 1))) →
          ∀ k, ‖s k - q‖ ≤ (99 / 100) ^ k * ‖s 0 - q‖) ∧
    ∃ t R' σ : ℝ, 0 ≤ R' ∧ R' < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧ ∀ δ < 1, ∃ C : ℝ,
      ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)),
        Interpolates p α w Q (approx p q) q →
        ∀ z, ‖x p z‖ ≤ δ → ‖approx p q z - (Φ z - t)‖ ≤ C * (R' ^ (2 * n) + σ ^ Q) := by
  obtain ⟨p, w, Φ, B, hw, K, hd, h1, t, R', σ, a1, a2, a3, a4, h2⟩ :=
    Levenstein.levenstein_convergence_e
  have hsol : ∀ (Q n : ℕ) (q : EuclideanSpace ℝ (Fin (2 * n))),
      Interpolates p (Levenstein.regularAbel (Real.exp 1) p) w Q (approx p q) q ↔
        (Levenstein.dataE p w).IsSolution Q q := by
    intro Q n q
    simp only [Interpolates, Levenstein.Data.IsSolution, approx_eq (w := w) B, node_eq (w := w),
      rhs_eq]
  refine ⟨p, _, w, Φ, isFixedPoint B, isRegularAbel B, isCurve hw, isKneser K hd,
    fun Q n hQ hn => ⟨fun f => ?_, ?_⟩, t, R', σ, a1, a2, a3, a4, fun δ hδ => ?_⟩
  · simp only [interpolates_iff B hn]; exact existsUnique_eq
  · obtain ⟨q, b1, b2, b3⟩ := h1 Q n hQ hn
    refine ⟨q, (hsol Q n q).2 b1, fun q' h => b2 q' ((hsol Q n q').1 h), fun s hs k => ?_⟩
    have e : s k = ((Levenstein.dataE p w).iter Q)^[k] (s 0) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih, (interpolates_iff B hn _ _).1 (hs k),
          approx_eq (w := w) B]
        rfl
    rw [e]; exact b3 (s 0) k
  · obtain ⟨C, hC⟩ := h2 δ hδ
    refine ⟨C, fun Q n hQ hn q hq z hz => ?_⟩
    rw [approx_eq (w := w) B]
    exact hC Q n hQ hn q ((hsol Q n q).1 hq) z hz

/-- **The iteration `sexpinit`** (Theorem 7 of the article for `b = e`).

There are `p`, `α`, `w`, `Φ` as described above such that
1. every `f` has exactly one correction,
2. if `q (k+1)` is computed from `q k` by the correction and one step with `N = 2 n(k+1)` coefficients
   and `Q k` terms of the `θ` series, then `L + q k` converges to Kneser's function minus a real
   constant `t`, uniformly on the disk `|z - c| ≤ δ r` for every `δ < 1`. The start `q 0` is
   arbitrary, and so are the numbers `n k`, `Q k ≥ 1`, except that they tend to infinity.

The article also gives the rate: the error is multiplied by at most `0.867` in every step, up to a
small term, and it bounds the error if `n k`, `Q k` stay bounded. This is not stated here. -/
theorem check_sexpinit : ∃ (p : ℂ) (α : ℂ → ℂ) (w : ℝ → ℂ) (Φ : ℂ → ℂ),
    IsFixedPoint p ∧ IsRegularAbel p α ∧ IsCurve p α w ∧ IsKneser p α Φ ∧
    (∀ f : ℂ → ℂ, ∃! g : ℂ → ℂ, IsCorrection p w f g) ∧
    ∃ t : ℝ, ∀ n Q : ℕ → ℕ, (∀ k, 0 < n k) → (∀ k, 0 < Q k) →
      Tendsto n atTop atTop → Tendsto Q atTop atTop →
      ∀ q : (k : ℕ) → EuclideanSpace ℝ (Fin (2 * n k)),
      (∀ k, ∃ g, IsCorrection p w (approx p (q k)) g ∧ Interpolates p α w (Q k) g (q (k + 1))) →
      ∀ δ < 1, TendstoUniformlyOn (fun k => approx p (q k)) (fun z => Φ z - t) atTop
        {z | ‖x p z‖ ≤ δ} := by
  obtain ⟨p, B⟩ := Levenstein.exists_base (b := Real.exp 1)
    (Real.exp_lt_exp.2 (Real.exp_lt_one_iff.2 (by norm_num)))
  obtain ⟨Φ, K, -, hd⟩ := B.exists_kneser
  obtain ⟨w, hw, -, G⟩ := Levenstein.Num.geometry_e B
  obtain ⟨t, ht⟩ := Levenstein.sexpinit_convergence (D := Levenstein.dataE p w) B rfl
    (by change (4 / 5 : ℝ) < 1; norm_num) (fun t ht => ⟨hw.strip t ht, hw.abel t ht⟩) G K
  refine ⟨p, _, w, Φ, isFixedPoint B, isRegularAbel B, isCurve hw, isKneser K hd, fun f => ?_,
    t, fun n Q hn hQ hnt hQt q hq δ hδ => ?_⟩
  · simp only [isCorrection_iff G.det_ne]; exact existsUnique_eq
  · have h := ht n Q hn hQ q (fun k => ?_) hnt hQt δ hδ
    · have e : (fun k => approx p (q k)) = fun k z => (Levenstein.dataE p w).approx (q k) z := by
        funext k; exact approx_eq B _
      rw [e]; exact h
    · obtain ⟨g, h1, h2⟩ := hq k
      rw [isCorrection_iff G.det_ne, approx_eq (w := w) B] at h1
      rw [(interpolates_iff B (hn _) _ _).1 h2, h1]
      rfl

end Check

#print axioms Check.check_linear_system
#print axioms Check.check_sexpinit
