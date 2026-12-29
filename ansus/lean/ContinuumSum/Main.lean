import ContinuumSum.Sexp
import ContinuumSum.Periodic

/-!
# The continuum sum of Kneser's super-exponential

Ansus' formula `σ'(z) = σ'(0) ln(b)^z b^{S(z)}`, where `S` is a continuum sum of `σ`: `S(z+1) - S(z) = σ(z)`,
`S(0) = 0`. For Kneser's super-exponential the formula holds with the continuum sum of least growth, and this
continuum sum is unique. This is the proposition on Kneser's super-exponential in the section
"The Continuum Sum Approach" of the overview paper.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Ansus

variable {b : ℝ} {p : ℂ} {Φ σ : ℂ → ℂ}

/-- `σ` is **Kneser's super-exponential** to base `b`: it is holomorphic on `Re z > -2`, and on the real axis
it is the inverse of `Φ - Φ(1)`, where `Φ` is Kneser's Abel function. -/
structure IsKneserSexp (b : ℝ) (p : ℂ) (Φ σ : ℂ → ℂ) : Prop where
  kneser : Kneser b p Φ
  holo : DifferentiableOn ℂ σ {z | -2 < z.re}
  inv : ∀ x : ℝ, σ (Φ x - Φ 1) = x

/-- `S` is a **continuum sum** of `σ` on `Re z > -2`. -/
structure IsContinuumSum (σ S : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ S {z | -2 < z.re}
  zero : S 0 = 0
  step : ∀ z : ℂ, -2 < z.re → S (z + 1) - S z = σ z

/-- `G(z) = ∫_{-1}^z ln(b)^w b^{S(w)} dw`, along the line segment from `-1` to `z`. -/
noncomputable def ansusIntegral (b : ℝ) (S : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0:ℝ)..1, (z + 1) * ((Real.log b : ℂ) ^ (-1 + t * (z + 1)) * (b : ℂ) ^ S (-1 + t * (z + 1)))

lemma isOpen_half : IsOpen {z : ℂ | -2 < z.re} := isOpen_lt continuous_const Complex.continuous_re

lemma convex_half : Convex ℝ {z : ℂ | -2 < z.re} := convex_halfSpace_re_gt _

/-- Kneser's super-exponential is unique; it does not depend on the choice of `Φ`. -/
theorem IsKneserSexp.unique (B : Base b p) {Φ' σ' : ℂ → ℂ} (h : IsKneserSexp b p Φ σ)
    (h' : IsKneserSexp b p Φ' σ') {z : ℂ} (hz : -2 < z.re) : σ z = σ' z := by
  have G := good B h.kneser
  obtain ⟨c, -, hc⟩ := unique_const B h'.kneser h.kneser
  have h1 : ∀ x : ℝ, -2 < x → σ x = σ' x := by
    intro x hx
    obtain ⟨t, ht⟩ := Sexp.real_eq B G hx
    have e : (x:ℂ) = Φ' t - Φ' 1 := by
      rw [hc t (strip_real B t), hc 1 (by simpa using B.im_pos), ht]; ring
    rw [ht, h.inv, ← ht, e, h'.inv]
  refine (h.holo.analyticOnNhd isOpen_half).eqOn_of_preconnected_of_frequently_eq
    (h'.holo.analyticOnNhd isOpen_half) convex_half.isPreconnected
    (show (0:ℂ) ∈ {z : ℂ | -2 < z.re} by simp) ?_ hz
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-2:ℝ) < 0 by norm_num))] with t ht
  exact h1 t ht

/-- The function constructed in `Sexp.lean` is Kneser's super-exponential. -/
lemma Sexp.isKneserSexp (B : Base b p) (G : Good b p Φ) {E v : ℂ → ℂ} (S : Sexp b p Φ σ E v) :
    IsKneserSexp b p Φ σ :=
  ⟨G.K, fun z hz => (S.diff z (Or.inr hz)).differentiableWithinAt, fun x => S.inv x (strip_real B x)⟩

/-- **Kneser's super-exponential exists** for every base `b > e^{1/e}`. -/
theorem exists_kneser_sexp (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ p Φ σ, Base b p ∧ IsKneserSexp b p Φ σ := by
  obtain ⟨p, B⟩ := exists_base hb
  obtain ⟨Φ, K, -⟩ := B.exists_kneser
  obtain ⟨σ, E, v, S⟩ := exists_sexp B (good B K)
  exact ⟨p, Φ, σ, B, S.isKneserSexp B (good B K)⟩

/-- **Uniqueness.** Two continuum sums of the same function whose growth on the strip `0 ≤ Re z ≤ 1` is
`o(e^{2π|Im z|})` are equal. -/
theorem IsContinuumSum.unique {S T : ℂ → ℂ} (hS : IsContinuumSum σ S) (hT : IsContinuumSum σ T)
    (gS : SmallGrowth S 0 1) (gT : SmallGrowth T 0 1) {z : ℂ} (hz : -2 < z.re) : T z = S z := by
  obtain ⟨D, hD, hDp, hDe⟩ := extend_periodic (d := fun z => T z - S z) (a := -2)
    (hT.holo.sub hS.holo) (fun z hz => by linear_combination hT.step z hz - hS.step z hz)
  have hg : SmallGrowth D 0 1 := by
    intro ε hε
    obtain ⟨R₁, h1⟩ := gS (ε / 2) (by positivity)
    obtain ⟨R₂, h2⟩ := gT (ε / 2) (by positivity)
    refine ⟨max R₁ R₂, fun z a c d => ?_⟩
    rw [hDe z (by linarith)]
    have e1 := h1 z a c ((le_max_left _ _).trans d)
    have e2 := h2 z a c ((le_max_right _ _).trans d)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h1 := periodic_const hD hDp hg z
  rw [hDe z hz, hDe 0 (by simp), hS.zero, hT.zero, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-- Linear growth is small. -/
lemma smallGrowth_of_linear {S : ℂ → ℂ} {x₁ x₂ C : ℝ}
    (h : ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → ‖S z‖ ≤ C * (1 + ‖z‖)) : SmallGrowth S x₁ x₂ := by
  intro ε hε
  set M := |x₁| + |x₂|
  have hM : 0 ≤ M := by positivity
  refine ⟨max 1 (|C| * (2 + M) / ε), fun z h1 h2 h3 => ?_⟩
  have h4 : 1 ≤ |z.im| := (le_max_left _ _).trans h3
  have h5 : |C| * (2 + M) / ε ≤ |z.im| := (le_max_right _ _).trans h3
  rw [div_le_iff₀ hε] at h5
  have h6 : |z.re| ≤ M := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le x₁, abs_nonneg x₂]
    · linarith [le_abs_self x₂, abs_nonneg x₁]
  have h7 : ‖z‖ ≤ M + |z.im| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
  have h8 : 1 + ‖z‖ ≤ (2 + M) * |z.im| := by nlinarith
  -- `y² ≤ e^{2πy}`
  have h9 : |z.im| * |z.im| ≤ Real.exp (2 * π * |z.im|) := by
    have e1 := Real.add_one_le_exp |z.im|
    have e2 : Real.exp |z.im| * Real.exp |z.im| ≤ Real.exp (2 * π * |z.im|) := by
      rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [Real.pi_gt_three]
    nlinarith
  calc ‖S z‖ ≤ C * (1 + ‖z‖) := h z h1 h2
    _ ≤ |C| * (1 + ‖z‖) := by gcongr; exact le_abs_self C
    _ ≤ |C| * ((2 + M) * |z.im|) := by gcongr
    _ = |C| * (2 + M) * |z.im| := by ring
    _ ≤ |z.im| * ε * |z.im| := by gcongr
    _ = ε * (|z.im| * |z.im|) := by ring
    _ ≤ ε * Real.exp (2 * π * |z.im|) := by gcongr

/-- The logarithm of `σ'/σ'(0)`: it exists on `Re z > -2`, is real on the real axis and grows linearly. -/
lemma exists_log (B : Base b p) (G : Good b p Φ) {E v : ℂ → ℂ} (S : Sexp b p Φ σ E v) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {z | -2 < z.re} ∧ L 0 = 0 ∧
      (∀ z : ℂ, -2 < z.re → cexp (L z) = deriv σ z / deriv σ 0) ∧
      (∀ z : ℂ, -2 < z.re → L (conj z) = conj (L z)) ∧
      ∀ x₁ x₂ : ℝ, -2 < x₁ → ∃ C, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → ‖L z‖ ≤ C * (1 + ‖z‖) := by
  set U := {z : ℂ | -2 < z.re} with hU
  have h0U : (0:ℂ) ∈ U := by simp [hU]
  have hσ : DifferentiableOn ℂ σ U := fun z hz => (S.diff z (Or.inr hz)).differentiableWithinAt
  have hd : DifferentiableOn ℂ (deriv σ) U := hσ.deriv isOpen_half
  have hne : ∀ z ∈ U, deriv σ z ≠ 0 := fun z hz => S.deriv_ne B G (Or.inr hz)
  have hq : DifferentiableOn ℂ (fun z => deriv σ z / deriv σ 0) U := hd.div_const _
  obtain ⟨L₀, hL₀, hL₀e⟩ := exists_log_convex convex_half isOpen_half ⟨0, h0U⟩ hq.continuousOn
    fun z hz => div_ne_zero (hne z hz) (hne 0 h0U)
  let L : ℂ → ℂ := fun z => L₀ z - L₀ 0
  have hLc : ContinuousOn L U := hL₀.sub continuousOn_const
  have hL0 : L 0 = 0 := sub_self _
  have hLe : ∀ z ∈ U, cexp (L z) = deriv σ z / deriv σ 0 := fun z hz => by
    simp only [L]
    rw [Complex.exp_sub, hL₀e z hz, hL₀e 0 h0U, div_self (hne 0 h0U), div_one]
  have hLd : DifferentiableOn ℂ L U := fun z hz =>
    (differentiableAt_of_exp (hLc.continuousAt (isOpen_half.mem_nhds hz))
      (hq.differentiableAt (isOpen_half.mem_nhds hz))
      (eventually_of_mem (isOpen_half.mem_nhds hz) hLe)).differentiableWithinAt
  have hcU : ∀ z ∈ U, conj z ∈ U := fun z hz => by simpa [hU] using hz
  have hsymm : ∀ z ∈ U, L (conj z) = conj (L z) := by
    intro z hz
    have h1 : ContinuousOn (fun z => L (conj z) - conj (L z)) U :=
      (hLc.comp Complex.continuous_conj.continuousOn hcU).sub
        (Complex.continuous_conj.comp_continuousOn hLc)
    have h2 := const_of_exp_eq_one convex_half.isPreconnected h1 (fun w hw => by
      have h3 := S.deriv_symm 0
      rw [map_zero] at h3
      rw [Complex.exp_sub, Complex.exp_conj, hLe w hw, hLe _ (hcU w hw), S.deriv_symm, map_div₀, ← h3]
      exact div_self (div_ne_zero ((map_ne_zero _).2 (hne w hw)) (hne 0 h0U))) h0U hz
    simp only [map_zero, hL0, sub_zero] at h2
    exact sub_eq_zero.1 h2
  refine ⟨L, hLd, hL0, hLe, hsymm, fun x₁ x₂ hx => ?_⟩
  rcases lt_or_ge x₂ x₁ with h12 | h12
  · exact ⟨0, fun z a c => absurd (a.trans c) (not_le.2 h12)⟩
  obtain ⟨m, hm, hlim⟩ := S.asymp B G
  -- far up in the strip
  have h1 : Tendsto (fun z => Complex.log (deriv σ z * cexp (-(ll b p * z)) / m)) (Sexp.top x₁ x₂)
      (𝓝 0) := by
    have := ((hlim x₁ x₂).div_const m)
    rw [div_self hm] at this
    have h2 := this.clog (by simp)
    rwa [Complex.log_one] at h2
  have h1s : ∀ᶠ z in Sexp.top x₁ x₂, deriv σ z * cexp (-(ll b p * z)) / m ∈ slitPlane := by
    have := ((hlim x₁ x₂).div_const m)
    rw [div_self hm] at this
    exact this.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have h2 := (h1.norm.eventually_lt_const (show ‖(0:ℂ)‖ < 1 by simp)).and h1s
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → R ≤ z.im →
      ‖Complex.log (deriv σ z * cexp (-(ll b p * z)) / m)‖ < 1 ∧
        deriv σ z * cexp (-(ll b p * z)) / m ∈ slitPlane := by
    rw [Sexp.top, eventually_inf_principal, eventually_comap, eventually_atTop] at h2
    obtain ⟨R, hR⟩ := h2
    exact ⟨R, fun z a c d => hR z.im d z rfl ⟨a, c⟩⟩
  set A : Set ℂ := {z | x₁ ≤ z.re} ∩ {z | z.re ≤ x₂} ∩ {z | R ≤ z.im} with hA
  have hAc : IsPreconnected A := (((convex_halfSpace_re_ge x₁).inter
    (convex_halfSpace_re_le x₂)).inter (convex_halfSpace_im_ge R)).isPreconnected
  have hAU : A ⊆ U := fun z hz => hx.trans_le hz.1.1
  let D : ℂ → ℂ := fun z => L z - ll b p * z - Complex.log (deriv σ z * cexp (-(ll b p * z)) / m)
  have hDc : ContinuousOn D A := by
    refine ((hLc.mono hAU).sub (by fun_prop)).sub (ContinuousOn.clog ?_ fun z hz =>
      (hR z hz.1.1 hz.1.2 hz.2).2)
    exact ((hd.continuousOn.mono hAU).mul (by fun_prop)).div_const _
  have hDe : ∀ z ∈ A, cexp (D z) = m / deriv σ 0 := by
    intro z hz
    have e1 := hne z (hAU hz)
    have e2 := hne 0 h0U
    have e3 := Complex.exp_ne_zero (ll b p * z)
    simp only [D]
    rw [Complex.exp_sub, Complex.exp_sub, hLe z (hAU hz),
      Complex.exp_log (slitPlane_ne_zero (hR z hz.1.1 hz.1.2 hz.2).2), Complex.exp_neg]
    field_simp
  set a : ℂ := ⟨x₁, R⟩
  have ha : a ∈ A := ⟨⟨le_refl x₁, h12⟩, le_refl R⟩
  have hDa : ∀ z ∈ A, D z = D a := by
    intro z hz
    have := const_of_exp_eq_one hAc (hDc.sub (continuousOn_const (c := D a))) (fun w hw => by
      change cexp (D w - D a) = 1
      rw [Complex.exp_sub, hDe w hw, hDe a ha]
      exact div_self (div_ne_zero hm (hne 0 h0U))) ha hz
    simpa [sub_eq_zero] using this
  have hup : ∀ z ∈ A, ‖L z‖ ≤ (‖ll b p‖ + 1 + ‖D a‖) * (1 + ‖z‖) := by
    intro z hz
    have e1 : L z = ll b p * z + Complex.log (deriv σ z * cexp (-(ll b p * z)) / m) + D a := by
      rw [← hDa z hz]; simp only [D]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have e2 := norm_add_le (ll b p * z) (Complex.log (deriv σ z * cexp (-(ll b p * z)) / m))
    rw [norm_mul] at e2
    have e3 := (hR z hz.1.1 hz.1.2 hz.2).1
    nlinarith [norm_nonneg z, norm_nonneg (ll b p), norm_nonneg (D a),
      mul_nonneg (norm_nonneg (D a)) (norm_nonneg z)]
  -- the compact part
  have hK : IsCompact (Icc x₁ x₂ ×ℂ Icc (-|R|) |R|) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hLc.mono fun z hz => hx.trans_le hz.1.1)
  refine ⟨max C (‖ll b p‖ + 1 + ‖D a‖), fun z h3 h4 => ?_⟩
  have h5 : 0 ≤ ‖z‖ := norm_nonneg z
  have hbig : (‖ll b p‖ + 1 + ‖D a‖) * (1 + ‖z‖) ≤ max C (‖ll b p‖ + 1 + ‖D a‖) * (1 + ‖z‖) := by
    gcongr; exact le_max_right _ _
  rcases le_or_gt |z.im| |R| with h6 | h6
  · have h7 := hC z ⟨⟨h3, h4⟩, abs_le.1 h6⟩
    have h8 : 0 ≤ max C (‖ll b p‖ + 1 + ‖D a‖) := le_trans (by positivity) (le_max_right _ _)
    nlinarith [le_max_left C (‖ll b p‖ + 1 + ‖D a‖)]
  · rcases le_or_gt 0 z.im with h7 | h7
    · rw [abs_of_nonneg h7] at h6
      exact (hup z ⟨⟨h3, h4⟩, (le_abs_self R).trans h6.le⟩).trans hbig
    · rw [abs_of_neg h7] at h6
      have h8 := hup (conj z) ⟨⟨by simpa using h3, by simpa using h4⟩, by
        simpa using (le_abs_self R).trans h6.le⟩
      rw [hsymm z (hx.trans_le h3), Complex.norm_conj, Complex.norm_conj] at h8
      exact h8.trans hbig

/-- The segment from `-1` to `z` lies in the half-plane. -/
lemma segment_half {z : ℂ} (hz : -2 < z.re) {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) :
    -2 < (-1 + t * (z + 1) : ℂ).re := by
  rw [uIcc_of_le zero_le_one] at ht
  have : (-1 + t * (z + 1) : ℂ).re = -1 + t * (z.re + 1) := by simp
  rw [this]
  rcases le_or_gt 0 (z.re + 1) with h | h
  · linarith [mul_nonneg ht.1 h]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 h.le)]

set_option maxHeartbeats 1000000 in
/-- `σ` is the integral of its derivative from the zero `-1`. -/
lemma integral_deriv (hσ : DifferentiableOn ℂ σ {z | -2 < z.re}) (h1 : σ (-1) = 0) {z : ℂ}
    (hz : -2 < z.re) :
    σ z = ∫ t : ℝ in (0:ℝ)..1, deriv σ (-1 + t * (z + 1)) * (z + 1) := by
  have hd1 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => σ (-1 + t * (z + 1)))
      (deriv σ (-1 + t * (z + 1)) * (z + 1)) t := by
    intro t ht
    have e1 : HasDerivAt σ (deriv σ (-1 + t * (z + 1))) (-1 + t * (z + 1)) :=
      (hσ.differentiableAt (isOpen_half.mem_nhds (segment_half hz ht))).hasDerivAt
    have e2 : HasDerivAt (fun t : ℝ => -1 + (t:ℂ) * (z + 1)) (z + 1) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z + 1)).const_add (-1)
    exact e1.comp t e2
  have hc : ContinuousOn (fun t : ℝ => deriv σ (-1 + t * (z + 1)) * (z + 1)) (uIcc (0:ℝ) 1) :=
    ((hσ.deriv isOpen_half).continuousOn.comp (by fun_prop) fun t ht =>
      segment_half hz ht).mul_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc.intervalIntegrable]
  simp [h1]

set_option maxHeartbeats 1000000 in
/-- **The proposition.** Let `σ` be Kneser's super-exponential to a base `b > e^{1/e}`. Then `σ'` has no zeros,
and there is a continuum sum `S` of `σ` such that

1. `S(x) = log_b(σ'(x)/σ'(0)) - x log_b(ln b)` for real `x`;
2. Ansus' formula `σ'(z) = σ'(0) ln(b)^z b^{S(z)}` holds for `Re z > -2`;
3. `σ(z) = G(z)/G(0)` with `G(z) = ∫_{-1}^z ln(b)^w b^{S(w)} dw`;
4. `S(z) = O(|z|)` on every strip `x₁ ≤ Re z ≤ x₂`, `x₁ > -2`;
5. `S` is the only continuum sum of `σ` with growth `o(e^{2π|Im z|})` on the strip `0 ≤ Re z ≤ 1`. -/
theorem kneser_continuum_sum (B : Base b p) (h : IsKneserSexp b p Φ σ) :
    σ 0 = 1 ∧ (∀ z : ℂ, -2 < z.re → σ (z + 1) = (b : ℂ) ^ σ z) ∧
    (∀ z : ℂ, -2 < z.re → deriv σ z ≠ 0) ∧
    ∃ S : ℂ → ℂ, IsContinuumSum σ S ∧
      (∀ x : ℝ, -2 < x → S x =
        (Real.logb b ((deriv σ x).re / (deriv σ 0).re) - x * Real.logb b (Real.log b) : ℝ)) ∧
      (∀ z : ℂ, -2 < z.re → deriv σ z = deriv σ 0 * (Real.log b : ℂ) ^ z * (b : ℂ) ^ S z) ∧
      (∀ z : ℂ, -2 < z.re → σ z = ansusIntegral b S z / ansusIntegral b S 0) ∧
      (∀ x₁ x₂ : ℝ, -2 < x₁ → ∃ C, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → ‖S z‖ ≤ C * (1 + ‖z‖)) ∧
      ∀ T : ℂ → ℂ, IsContinuumSum σ T → SmallGrowth T 0 1 → ∀ z : ℂ, -2 < z.re → T z = S z := by
  have G := good B h.kneser
  obtain ⟨σ₀, E, v, S₀⟩ := exists_sexp B G
  have heq : EqOn σ σ₀ {z | -2 < z.re} := fun z hz => h.unique B (S₀.isKneserSexp B G) hz
  have hder : ∀ z : ℂ, -2 < z.re → deriv σ z = deriv σ₀ z := fun z hz =>
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_half.mem_nhds hz) heq)
  have hstep1 : ∀ z : ℂ, -2 < z.re → -2 < (z + 1).re := fun z hz => by simp; linarith
  have hb0 : (0:ℝ) < b := one_pos.trans B.one_lt
  have hbC : (b:ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  have hlb : Complex.log (b:ℂ) = (Real.log b : ℂ) := (Complex.ofReal_log hb0.le).symm
  have hlL : Complex.log (Real.log b : ℂ) = (Real.log (Real.log b) : ℂ) :=
    (Complex.ofReal_log B.L_pos.le).symm
  have hpow : ∀ w : ℂ, (b:ℂ) ^ w = ex b w := fun w => by
    rw [Complex.cpow_def_of_ne_zero hbC, hlb, ex, mul_comm]
  have hne : ∀ z : ℂ, -2 < z.re → deriv σ z ≠ 0 := fun z hz => by
    rw [hder z hz]; exact S₀.deriv_ne B G (Or.inr hz)
  have h0 : (-2:ℝ) < (0:ℂ).re := by simp
  have hσ0 : σ 0 = 1 := by simpa using h.inv 1
  have hσ1 : σ (-1) = 0 := by
    have := h.inv 0
    rwa [Complex.ofReal_zero, G.one B, show Φ 0 - (Φ 0 + 1) = -1 by ring] at this
  obtain ⟨L, hLd, hL0, hLe, hLs, hLg⟩ := exists_log B G S₀
  have hL := B.L_ne
  let S : ℂ → ℂ := fun z => (L z - z * Real.log (Real.log b)) / Real.log b
  -- `L` is real on the real axis
  have hLr : ∀ x : ℝ, -2 < x → L x = ((L x).re : ℂ) := fun x hx => by
    have := hLs x (by simpa using hx)
    rw [Complex.conj_ofReal] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  have hσr : ∀ x : ℝ, -2 < x → σ₀ x = ((σ₀ x).re : ℂ) := fun x hx => by
    have := S₀.symm x
    rw [Complex.conj_ofReal] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  have hSd : DifferentiableOn ℂ S {z | -2 < z.re} :=
    (hLd.sub (differentiableOn_id.mul_const _)).div_const _
  have hS : IsContinuumSum σ S := by
    refine ⟨hSd, by simp [S, hL0], fun z hz => ?_⟩
    let Δ : ℂ → ℂ := fun z => L (z + 1) - L z - Real.log (Real.log b) - σ₀ z * Real.log b
    have hΔc : ContinuousOn Δ {z | -2 < z.re} := by
      refine ((ContinuousOn.sub ?_ hLd.continuousOn).sub continuousOn_const).sub
        ((h.holo.continuousOn.congr heq.symm).mul_const _)
      exact hLd.continuousOn.comp (by fun_prop) hstep1
    have hΔe : ∀ z ∈ {z : ℂ | -2 < z.re}, cexp (Δ z) = 1 := by
      intro z hz
      have e1 := S₀.deriv_ne B G (Or.inr hz)
      have e2 := S₀.deriv_ne B G (Or.inr h0)
      simp only [Δ]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, hLe z hz, hLe _ (hstep1 z hz),
        S₀.deriv_step B G (Or.inr hz), ← Complex.ofReal_exp, Real.exp_log B.L_pos]
      change _ / _ / _ / ex b (σ₀ z) = 1
      have e3 : ex b (σ₀ z) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    have hΔ0 : Δ 0 = 0 := by
      have e1 : Δ 0 = (((L 1).re - Real.log (Real.log b) - (σ₀ 0).re * Real.log b : ℝ) : ℂ) := by
        have a1 := hLr 1 (by norm_num)
        have a2 := hσr 0 (by norm_num)
        rw [Complex.ofReal_one] at a1
        rw [Complex.ofReal_zero] at a2
        simp only [Δ]
        rw [zero_add, hL0, sub_zero]
        push_cast
        rw [← a1, ← a2]
      have e2 := hΔe 0 h0
      rw [e1, ← Complex.ofReal_exp] at e2
      have e3 : Real.exp ((L 1).re - Real.log (Real.log b) - (σ₀ 0).re * Real.log b) = 1 := by
        exact_mod_cast e2
      rw [e1, Real.exp_eq_one_iff _ |>.1 e3, Complex.ofReal_zero]
    have h1 := const_of_exp_eq_one convex_half.isPreconnected hΔc hΔe
      (show (0:ℂ) ∈ {z : ℂ | -2 < z.re} from h0) hz
    rw [hΔ0] at h1
    simp only [Δ] at h1
    rw [heq hz]
    simp only [S]
    field_simp
    linear_combination h1
  have hform : ∀ z : ℂ, -2 < z.re →
      deriv σ z = deriv σ 0 * ((Real.log b : ℂ) ^ z * (b : ℂ) ^ S z) := by
    intro z hz
    have e1 : (Real.log b : ℂ) ^ z * (b : ℂ) ^ S z = cexp (L z) := by
      rw [Complex.cpow_def_of_ne_zero hL, hpow, ex, hlL, ← Complex.exp_add]
      congr 1; simp only [S]; rw [div_mul_cancel₀ _ hL]; ring
    rw [e1, hLe z hz, hder z hz, hder 0 h0, mul_div_cancel₀ _ (S₀.deriv_ne B G (Or.inr h0))]
  have hgrow : ∀ x₁ x₂ : ℝ, -2 < x₁ → ∃ C, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → ‖S z‖ ≤ C * (1 + ‖z‖) := by
    intro x₁ x₂ hx
    obtain ⟨C, hC⟩ := hLg x₁ x₂ hx
    refine ⟨(C + |Real.log (Real.log b)|) / Real.log b, fun z a c => ?_⟩
    simp only [S]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg B.L_pos.le, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ B.L_pos.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := hC z a c
    nlinarith [norm_nonneg z, abs_nonneg (Real.log (Real.log b))]
  -- integration
  have hint : ∀ z : ℂ, -2 < z.re → σ z = deriv σ 0 * ansusIntegral b S z := by
    intro z hz
    have h1 := integral_deriv h.holo hσ1 hz
    rw [h1, ansusIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [hform _ (segment_half hz ht)]; ring
  refine ⟨hσ0, fun z hz => ?_, hne, S, hS, fun x hx => ?_, fun z hz => ?_, fun z hz => ?_, hgrow,
    fun T hT gT z hz => ?_⟩
  · rw [heq hz, heq (hstep1 z hz), hpow]; exact S₀.step B G (Or.inr hz)
  · have e1 := hLe x (by simpa using hx)
    have r1 := S₀.deriv_real B G hx
    have r2 := S₀.deriv_real B G (show (-2:ℝ) < 0 by norm_num)
    rw [Complex.ofReal_zero] at r2
    have q1 : deriv σ₀ x = ((deriv σ₀ x).re : ℂ) := Complex.ext (by simp) (by simpa using r1.1)
    have q2 : deriv σ₀ 0 = ((deriv σ₀ 0).re : ℂ) := Complex.ext (by simp) (by simpa using r2.1)
    rw [hder x (by simpa using hx), hder 0 h0]
    have e2 : (L x).re = Real.log ((deriv σ₀ x).re / (deriv σ₀ 0).re) := by
      rw [hLr x hx, q1, q2, ← Complex.ofReal_div, ← Complex.ofReal_exp] at e1
      have e3 : Real.exp (L x).re = (deriv σ₀ x).re / (deriv σ₀ 0).re := by exact_mod_cast e1
      rw [← e3, Real.log_exp]
    simp only [S]
    rw [hLr x hx, e2, Real.logb, Real.logb]
    push_cast; ring
  · rw [hform z hz]; ring
  · have e1 := hint z hz
    have e2 := hint 0 h0
    rw [hσ0] at e2
    have e3 : ansusIntegral b S 0 ≠ 0 := fun h => by rw [h, mul_zero] at e2; exact one_ne_zero e2
    rw [eq_div_iff e3, e1]
    linear_combination -(ansusIntegral b S z) * e2
  · obtain ⟨C, hC⟩ := hgrow 0 1 (by norm_num)
    exact hS.unique hT (smallGrowth_of_linear hC) gT hz

end Ansus

#print axioms Ansus.exists_kneser_sexp
#print axioms Ansus.IsKneserSexp.unique
#print axioms Ansus.IsContinuumSum.unique
#print axioms Ansus.kneser_continuum_sum
