import Mathlib

/-!
# Periodic functions with small growth are constant

An entire function with period 1 that is `o(e^{2π|Im z|})` on the strip `0 ≤ Re z ≤ 1` is constant.
Hence two continuum sums of the same function with this growth are equal.
-/

open Complex Set Metric Filter Topology Function
open scoped Real

namespace Ansus

/-- `f(z) = o(e^{2π|Im z|})` for `Im z → ±∞`, uniformly for `x₁ ≤ Re z ≤ x₂`. -/
def SmallGrowth (f : ℂ → ℂ) (x₁ x₂ : ℝ) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → R ≤ |z.im| →
    ‖f z‖ ≤ ε * Real.exp (2 * π * |z.im|)

/-- An entire function that is `o(|q|)` for `q → ∞` is constant. -/
lemma const_of_littleO {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ ε > 0, ∃ R : ℝ, ∀ q : ℂ, R ≤ ‖q‖ → ‖F q‖ ≤ ε * ‖q‖) (q : ℂ) : F q = F 0 := by
  have hd : Differentiable ℂ (dslope F 0) := by
    rw [← differentiableOn_univ] at hF ⊢
    exact (Complex.differentiableOn_dslope univ_mem).2 hF
  have ht : Tendsto (dslope F 0) (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := h (ε / 4) (by positivity)
    have h1 : ∀ᶠ q : ℂ in cocompact ℂ, max (max R 1) (4 * ‖F 0‖ / ε) ≤ ‖q‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop _
    filter_upwards [h1] with q hq
    have h2 : R ≤ ‖q‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
    have h3 : 1 ≤ ‖q‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
    have h4 : 4 * ‖F 0‖ / ε ≤ ‖q‖ := (le_max_right _ _).trans hq
    rw [div_le_iff₀ hε] at h4
    have h0 : q ≠ 0 := by rintro rfl; norm_num at h3
    rw [dist_zero_right, dslope_of_ne _ h0, slope_def_field, sub_zero, norm_div,
      div_lt_iff₀ (by linarith)]
    have h5 := (norm_sub_le (F q) (F 0)).trans (add_le_add_left (hR q h2) _)
    nlinarith
  have h0 : dslope F 0 q = 0 := hd.apply_eq_of_tendsto_cocompact q ht
  have := sub_smul_dslope F 0 q
  rw [h0, smul_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- **Uniqueness.** An entire function with period 1 and growth `o(e^{2π|Im z|})` is constant. -/
theorem periodic_const {D : ℂ → ℂ} (hD : Differentiable ℂ D) (hp : ∀ z, D (z + 1) = D z)
    (hg : SmallGrowth D 0 1) (z : ℂ) : D z = D 0 := by
  have hper : Periodic D ((1:ℝ):ℂ) := fun z => by simpa using hp z
  -- the bound holds everywhere
  have hg' : ∀ ε > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ |z.im| → ‖D z‖ ≤ ε * Real.exp (2 * π * |z.im|) := by
    intro ε hε
    obtain ⟨R, hR⟩ := hg ε hε
    refine ⟨R, fun z hz => ?_⟩
    have h1 : D (z - (⌊z.re⌋ : ℂ)) = D z := by
      have := hper.sub_int_mul_eq ⌊z.re⌋ (x := z)
      simpa using this
    have h2 := hR (z - (⌊z.re⌋ : ℂ)) (by simp)
      (by
        have : (z - (⌊z.re⌋ : ℂ)).re = z.re - ⌊z.re⌋ := by simp
        rw [this]; linarith [Int.lt_floor_add_one z.re]) (by simpa using hz)
    rw [h1] at h2; simpa using h2
  set f := Periodic.cuspFunction 1 D with hf
  have hfd : ∀ q : ℂ, q ≠ 0 → DifferentiableAt ℂ f q := by
    intro q hq
    have := Periodic.differentiableAt_cuspFunction one_ne_zero hper (hD (Periodic.invQParam 1 q))
    rwa [Periodic.qParam_right_inv one_ne_zero hq] at this
  have hfq : ∀ q : ℂ, q ≠ 0 → f q = D (Periodic.invQParam 1 q) := fun q hq =>
    Periodic.cuspFunction_eq_of_ne_zero 1 D hq
  have him : ∀ q : ℂ, 2 * π * (Periodic.invQParam 1 q).im = - Real.log ‖q‖ := by
    intro q
    rw [Periodic.im_invQParam]; field_simp
  -- `f` is `o(1/|q|)` at `0`
  have h0 : ∀ ε > 0, ∃ δ > 0, ∀ q : ℂ, q ≠ 0 → ‖q‖ < δ → ‖f q‖ ≤ ε * ‖q‖⁻¹ := by
    intro ε hε
    obtain ⟨R, hR⟩ := hg' ε hε
    refine ⟨min 1 (Real.exp (-(2 * π * R))), by positivity, fun q hq h => ?_⟩
    have hq0 := norm_pos_iff.2 hq
    have h1 : Real.log ‖q‖ < 0 := Real.log_neg hq0 (h.trans_le (min_le_left _ _))
    have h2 : Real.log ‖q‖ < -(2 * π * R) := by
      rw [Real.log_lt_iff_lt_exp hq0]; exact h.trans_le (min_le_right _ _)
    have h3 := him q
    have h4 : 0 < (Periodic.invQParam 1 q).im := by
      by_contra hc
      nlinarith [Real.pi_pos, not_lt.1 hc]
    have h5 := hR (Periodic.invQParam 1 q) (by
      rw [abs_of_pos h4]
      by_contra hc
      nlinarith [Real.pi_pos, not_le.1 hc])
    rw [hfq q hq]
    rwa [abs_of_pos h4, h3, Real.exp_neg, Real.exp_log hq0] at h5
  -- and `o(|q|)` at `∞`
  have h1 : ∀ ε > 0, ∃ M : ℝ, 0 < M ∧ ∀ q : ℂ, M ≤ ‖q‖ → ‖f q‖ ≤ ε * ‖q‖ := by
    intro ε hε
    obtain ⟨R, hR⟩ := hg' ε hε
    refine ⟨max 2 (Real.exp (2 * π * R)), by positivity, fun q h => ?_⟩
    have hq1 : 2 ≤ ‖q‖ := (le_max_left _ _).trans h
    have hq0 : 0 < ‖q‖ := by linarith
    have h1 : 0 < Real.log ‖q‖ := Real.log_pos (by linarith)
    have h2 : 2 * π * R ≤ Real.log ‖q‖ := by
      rw [Real.le_log_iff_exp_le hq0]; exact (le_max_right _ _).trans h
    have h3 := him q
    have h4 : (Periodic.invQParam 1 q).im < 0 := by
      by_contra hc
      nlinarith [Real.pi_pos, not_lt.1 hc]
    have h5 := hR (Periodic.invQParam 1 q) (by
      rw [abs_of_neg h4]
      by_contra hc
      nlinarith [Real.pi_pos, not_le.1 hc])
    rw [hfq q (norm_pos_iff.1 hq0)]
    rwa [abs_of_neg h4, mul_neg, h3, neg_neg, Real.exp_log hq0] at h5
  -- the singularity at `0` is removable
  set F := update f 0 (limUnder (𝓝[≠] 0) f) with hFdef
  have hFd : Differentiable ℂ F := by
    rw [← differentiableOn_univ]
    refine Complex.differentiableOn_update_limUnder_of_isLittleO univ_mem
      (fun q hq => (hfd q hq.2).differentiableWithinAt) ?_
    have e1 : (fun q => f q) =o[𝓝[≠] 0] fun q : ℂ => (q - 0)⁻¹ := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := h0 ε hε
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hδ)]
        with q hq hq'
      simpa using h q hq (by simpa using hq')
    refine e1.sub ?_
    rw [Asymptotics.isLittleO_const_left]
    right
    have : Tendsto (fun q : ℂ => ‖q‖⁻¹) (𝓝[≠] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    simpa [Function.comp_def] using this
  have hFf : ∀ q : ℂ, q ≠ 0 → F q = f q := fun q hq => update_of_ne hq _ _
  have hconst := const_of_littleO hFd fun ε hε => by
    obtain ⟨M, hM, h⟩ := h1 ε hε
    exact ⟨M, fun q hq => by
      rw [hFf q (norm_pos_iff.1 (hM.trans_le hq))]; exact h q hq⟩
  have hval : ∀ z, D z = F 0 := by
    intro z
    rw [← Periodic.eq_cuspFunction one_ne_zero hper z, ← hconst (Periodic.qParam 1 z),
      hFf _ (Periodic.qParam_ne_zero z)]
  rw [hval z, hval 0]

/-- A holomorphic function on `Re z > a` with period 1 extends to an entire one. -/
lemma extend_periodic {d : ℂ → ℂ} {a : ℝ} (hd : DifferentiableOn ℂ d {z | a < z.re})
    (hp : ∀ z : ℂ, a < z.re → d (z + 1) = d z) :
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ (∀ z, D (z + 1) = D z) ∧ ∀ z : ℂ, a < z.re → D z = d z := by
  have hpn : ∀ (n : ℕ) (z : ℂ), a < z.re → d (z + n) = d z := by
    intro n z hz
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a < (z + n).re := by
        have : (0:ℝ) ≤ n := n.cast_nonneg
        simp; linarith
      rw [← ih, ← hp (z + n) h1]
      congr 1; push_cast; ring
  have hex : ∀ x : ℝ, ∃ n : ℕ, a < x + n := fun x => by
    obtain ⟨n, hn⟩ := exists_nat_gt (a - x)
    exact ⟨n, by linarith⟩
  choose N hN using hex
  have key : ∀ (z : ℂ) (n : ℕ), a < z.re + n → d (z + N z.re) = d (z + n) := by
    intro z n hn
    have h1 := hpn (N z.re) (z + n) (by simpa using hn)
    have h2 := hpn n (z + N z.re) (by simpa using hN z.re)
    rw [← h1, ← h2]; congr 1; ring
  refine ⟨fun z => d (z + N z.re), fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · have h1 : (fun z => d (z + N z.re)) =ᶠ[𝓝 z] fun w => d (w + N z.re) := by
      have h2 : ∀ᶠ w : ℂ in 𝓝 z, a < w.re + N z.re :=
        (Complex.continuous_re.add continuous_const).continuousAt.eventually_const_lt (hN z.re)
      filter_upwards [h2] with w hw using key w _ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h3 : DifferentiableAt ℂ d (z + N z.re) :=
      hd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using hN z.re))
    exact h3.comp z (differentiableAt_id.add_const _)
  · have h1 := key (z + 1) (N z.re) (by simp; linarith [hN z.re])
    change d (z + 1 + N (z + 1).re) = d (z + N z.re)
    rw [h1, ← hp (z + N z.re) (by simpa using hN z.re)]
    congr 1; ring
  · have := key z 0 (by simpa using hz)
    simpa using this

end Ansus
