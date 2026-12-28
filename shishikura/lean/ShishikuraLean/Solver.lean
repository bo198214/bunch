import ShishikuraLean.Energy

/-!
# The Beltrami equation in a weighted `L²` space

`nu ρ` is the measure `ρ(Im w) dA` on the strip. `Gam ρ` is the closure of the pairs `(∂φ, ∂̄φ)`,
`φ` a test function, in `L² × L²`. If the `∂̄φ` are dense then the equation `b = μ a + f` has a
solution `(a, b)` in `Gam ρ` for each `f`, by Banach's fixed point theorem.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace Shishikura

/-- The weighted measure on the strip. -/
noncomputable def nu (ρ : ℝ → ℝ) : Measure ℂ :=
  (volume.restrict S).withDensity fun w => ENNReal.ofReal (ρ w.im)

variable {ε : ℝ} {ρ : ℝ → ℝ}

section nu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Weight.meas (W : Weight ε ρ) : Measurable fun w : ℂ => ENNReal.ofReal (ρ w.im) :=
  (W.smooth.continuous.comp continuous_im).measurable.ennreal_ofReal

lemma integral_nu (W : Weight ε ρ) (F : ℂ → E) : ∫ w, F w ∂nu ρ = ∫ w in S, ρ w.im • F w := by
  rw [nu, integral_withDensity_eq_integral_toReal_smul W.meas (by simp)]
  simp [ENNReal.toReal_ofReal (W.pos _).le]

lemma integrable_nu (W : Weight ε ρ) (F : ℂ → E) :
    Integrable F (nu ρ) ↔ IntegrableOn (fun w => ρ w.im • F w) S := by
  rw [nu, integrable_withDensity_iff_integrable_smul' W.meas (by simp)]
  simp [ENNReal.toReal_ofReal (W.pos _).le, IntegrableOn]

lemma nu_ac (ρ : ℝ → ℝ) : nu ρ ≪ volume.restrict S := withDensity_absolutelyContinuous _ _

lemma ac_nu (W : Weight ε ρ) : volume.restrict S ≪ nu ρ :=
  withDensity_absolutelyContinuous' W.meas.aemeasurable (by simp [W.pos])

end nu

lemma memLp_nu (W : Weight ε ρ) {F : ℂ → ℂ} (hF : Continuous F) {N : ℝ}
    (h0 : ∀ w : ℂ, N < |w.im| → F w = 0) : MemLp F 2 (nu ρ) := by
  rw [memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable, integrable_nu W]
  have := W.smooth.continuous
  exact integrableOn_S (N := N) (by fun_prop) fun w hw => by simp [h0 w hw]

lemma IsTest.supp_D {φ : ℂ → ℂ} (h : IsTest φ) :
    ∃ N : ℝ, ∀ w : ℂ, N < |w.im| → Dw φ w = 0 ∧ Db φ w = 0 := by
  obtain ⟨N, hN⟩ := h.supp
  exact ⟨N, fun w hw => by simp [Dw, Db, hN w hw]⟩

lemma IsTest.memLp_Dw {φ : ℂ → ℂ} (h : IsTest φ) (W : Weight ε ρ) : MemLp (Dw φ) 2 (nu ρ) := by
  obtain ⟨N, hN⟩ := h.supp_D
  exact memLp_nu W (contDiff_Dw h.smooth).continuous fun w hw => (hN w hw).1

lemma IsTest.memLp_Db {φ : ℂ → ℂ} (h : IsTest φ) (W : Weight ε ρ) : MemLp (Db φ) 2 (nu ρ) := by
  obtain ⟨N, hN⟩ := h.supp_D
  exact memLp_nu W (contDiff_Db h.smooth).continuous fun w hw => (hN w hw).2

lemma isTest_zero : IsTest 0 := ⟨contDiff_const, fun _ => rfl, 0, fun w _ => by simp⟩

lemma IsTest.add {φ ψ : ℂ → ℂ} (h : IsTest φ) (h' : IsTest ψ) :
    IsTest (fun w => φ w + ψ w) := by
  obtain ⟨N, hN⟩ := h.supp
  obtain ⟨M, hM⟩ := h'.supp
  refine ⟨h.smooth.add h'.smooth, fun w => by simp only [h.per, h'.per], max N M, fun w hw => ?_⟩
  rw [fderiv_fun_add (h.smooth.differentiable (by simp) w) (h'.smooth.differentiable (by simp) w),
    hN w ((le_max_left _ _).trans_lt hw), hM w ((le_max_right _ _).trans_lt hw), add_zero]

lemma IsTest.smul {φ : ℂ → ℂ} (c : ℂ) (h : IsTest φ) : IsTest (fun w => c * φ w) := by
  obtain ⟨N, hN⟩ := h.supp
  refine ⟨contDiff_const.mul h.smooth, fun w => by simp only [h.per], N, fun w hw => ?_⟩
  rw [fderiv_const_mul (h.smooth.differentiable (by simp) w), hN w hw, smul_zero]

lemma wirtinger_const_mul {f : ℂ → ℂ} {w : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f w) :
    Dw (fun z => c * f z) w = c * Dw f w ∧ Db (fun z => c * f z) w = c * Db f w := by
  have := wirtinger_mul (differentiableAt_const (𝕜 := ℝ) c) hf
  simpa [wirtinger_const] using this

/-- `L²(ρ dA)` on the strip. -/
noncomputable abbrev L2 (ρ : ℝ → ℝ) := Lp ℂ 2 (nu ρ)

/-- The pairs `(∂φ, ∂̄φ)`. -/
noncomputable def Gam0 (ρ : ℝ → ℝ) : Submodule ℂ (L2 ρ × L2 ρ) where
  carrier := {p | ∃ φ, IsTest φ ∧ p.1 =ᵐ[nu ρ] Dw φ ∧ p.2 =ᵐ[nu ρ] Db φ}
  zero_mem' := ⟨fun _ => 0, isTest_zero, by
    have := wirtinger_const 0
    constructor
    · filter_upwards [Lp.coeFn_zero ℂ 2 (nu ρ)] with w hw
      rw [(this w).1]; exact hw
    · filter_upwards [Lp.coeFn_zero ℂ 2 (nu ρ)] with w hw
      rw [(this w).2]; exact hw⟩
  add_mem' := by
    rintro p q ⟨φ, h, h1, h2⟩ ⟨ψ, h', h1', h2'⟩
    refine ⟨_, h.add h', ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add p.1 q.1, h1, h1'] with w hw e1 e2
      rw [(wirtinger_add (h.smooth.differentiable (by simp) w)
        (h'.smooth.differentiable (by simp) w)).1, Prod.fst_add, hw, Pi.add_apply, e1, e2]
    · filter_upwards [Lp.coeFn_add p.2 q.2, h2, h2'] with w hw e1 e2
      rw [(wirtinger_add (h.smooth.differentiable (by simp) w)
        (h'.smooth.differentiable (by simp) w)).2, Prod.snd_add, hw, Pi.add_apply, e1, e2]
  smul_mem' := by
    rintro c p ⟨φ, h, h1, h2⟩
    refine ⟨_, h.smul c, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c p.1, h1] with w hw e1
      rw [(wirtinger_const_mul c (h.smooth.differentiable (by simp) w)).1, Prod.smul_fst, hw,
        Pi.smul_apply, e1, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c p.2, h2] with w hw e1
      rw [(wirtinger_const_mul c (h.smooth.differentiable (by simp) w)).2, Prod.smul_snd, hw,
        Pi.smul_apply, e1, smul_eq_mul]

/-- The closure of the pairs `(∂φ, ∂̄φ)`. -/
noncomputable def Gam (ρ : ℝ → ℝ) : Submodule ℂ (L2 ρ × L2 ρ) := (Gam0 ρ).topologicalClosure

lemma norm_sq_L2 (f : L2 ρ) : ‖f‖ ^ 2 = ∫ w, ‖f w‖ ^ 2 ∂nu ρ := by
  have h1 : (inner ℂ f f : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [L2.inner_def] at h1
  have h2 : ∀ w, (inner ℂ (f w) (f w) : ℂ) = ((‖f w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp only [h2] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1.symm

lemma norm_sq_of_ae (W : Weight ε ρ) (f : L2 ρ) {g : ℂ → ℂ} (h : f =ᵐ[nu ρ] g) :
    ‖f‖ ^ 2 = ∫ w in S, ρ w.im * ‖g w‖ ^ 2 := by
  rw [norm_sq_L2, integral_congr_ae (g := fun w => ‖g w‖ ^ 2) (h.mono fun w hw => by
    simp only [hw]), integral_nu W]
  rfl

lemma Gam_apriori (W : Weight ε ρ) {p : L2 ρ × L2 ρ} (hp : p ∈ Gam ρ) :
    (1 - ε) * ‖p.1‖ ^ 2 ≤ (1 + ε) * ‖p.2‖ ^ 2 := by
  have hc : IsClosed {p : L2 ρ × L2 ρ | (1 - ε) * ‖p.1‖ ^ 2 ≤ (1 + ε) * ‖p.2‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hc hp
  rintro q ⟨φ, h, h1, h2⟩
  simp only [mem_ofPred_eq]
  rw [norm_sq_of_ae W _ h1, norm_sq_of_ae W _ h2]
  exact apriori h W

/-- Linear bound in place of the quadratic one. -/
lemma Gam_bound (W : Weight ε ρ) {κ : ℝ} (hκ : 0 ≤ κ) (hε : ε < 1)
    (hκε : (1 + ε) ≤ κ ^ 2 * (1 - ε)) {p : L2 ρ × L2 ρ} (hp : p ∈ Gam ρ) :
    ‖p.1‖ ≤ κ * ‖p.2‖ := by
  have h := Gam_apriori W hp
  have h1 : (1 - ε) * ‖p.1‖ ^ 2 ≤ (1 - ε) * (κ * ‖p.2‖) ^ 2 := by
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_right hκε (sq_nonneg ‖p.2‖)
    calc _ ≤ _ := this
      _ = _ := by ring
  exact le_of_sq_le_sq (le_of_mul_le_mul_left h1 (by linarith)) (by positivity)

/-- If the `∂̄φ` are dense, each `b` belongs to a pair of `Gam`. -/
lemma Gam_surj (W : Weight ε ρ) (hε : ε < 1)
    (hd : ∀ b : L2 ρ, b ∈ closure {b | ∃ p ∈ Gam0 ρ, p.2 = b}) (b : L2 ρ) :
    ∃ a, (a, b) ∈ Gam ρ := by
  have hpos : 0 < 1 - ε := by linarith
  have h1ε : 0 ≤ (1 + ε) / (1 - ε) := by
    have : 0 ≤ ε := by
      by_contra h
      have := (abs_nonneg _).trans (W.deriv_le 0)
      nlinarith [W.pos 0]
    positivity
  set κ := Real.sqrt ((1 + ε) / (1 - ε)) with hκ
  have hκ2 : (1 + ε) ≤ κ ^ 2 * (1 - ε) := by
    rw [hκ, Real.sq_sqrt h1ε, div_mul_cancel₀ _ hpos.ne']
  obtain ⟨bn, hbn, hlim⟩ := mem_closure_iff_seq_limit.1 (hd b)
  choose p hp hpb using hbn
  have hG : ∀ n, p n ∈ Gam ρ := fun n => Submodule.le_topologicalClosure _ (hp n)
  have hb : CauchySeq fun n => (p n).2 := by simp only [hpb]; exact hlim.cauchySeq
  have ha : CauchySeq fun n => (p n).1 := by
    rw [Metric.cauchySeq_iff'] at hb ⊢
    intro e he
    obtain ⟨N, hN⟩ := hb (e / (κ + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Gam_bound W (Real.sqrt_nonneg _) hε hκ2 ((Gam ρ).sub_mem (hG n) (hG N))
    have h2 := hN n hn
    rw [dist_eq_norm] at h2 ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at h1
    refine h1.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg ((p n).2 - (p N).2), Real.sqrt_nonneg ((1 + ε) / (1 - ε))]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete ha
  refine ⟨a, ?_⟩
  refine (Submodule.isClosed_topologicalClosure (Gam0 ρ)).mem_of_tendsto
    (b := atTop) (f := p) ?_ (Eventually.of_forall hG)
  refine Prod.mk.eta (p := (a, b)) ▸ ha.prodMk_nhds ?_
  simpa only [hpb] using hlim

/-- Multiplication by a bounded measurable function. -/
lemma mul_L2 {μ : ℂ → ℂ} (hμ : Measurable μ) {k : ℝ} (hk : ∀ w, ‖μ w‖ ≤ k) (a : L2 ρ) :
    MemLp (fun w => μ w * a w) 2 (nu ρ) :=
  (Lp.memLp a).of_le_mul (c := k) (hμ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable a))
    (Eventually.of_forall fun w => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hk w) (norm_nonneg _))

/-- **Solution of the Beltrami equation in `L²`.** -/
theorem solve (W : Weight ε ρ) {κ : ℝ} (hκ : 0 ≤ κ) (hε : ε < 1)
    (hκε : (1 + ε) ≤ κ ^ 2 * (1 - ε))
    (hd : ∀ b : L2 ρ, b ∈ closure {b | ∃ p ∈ Gam0 ρ, p.2 = b})
    {μ : ℂ → ℂ} (hμ : Measurable μ) {k : ℝ} (hk0 : 0 ≤ k) (hk : ∀ w, ‖μ w‖ ≤ k)
    (hkκ : k * κ < 1) (f : L2 ρ) :
    ∃ p ∈ Gam ρ, p.2 =ᵐ[nu ρ] fun w => μ w * p.1 w + f w := by
  choose T hT using Gam_surj W hε hd
  let Θ : L2 ρ → L2 ρ := fun b => (mul_L2 hμ hk (T b)).toLp _ + f
  have hΘ : ContractingWith (k * κ).toNNReal Θ := by
    refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; exact hkκ, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun b b' => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
    have h1 := Gam_bound W hκ hε hκε ((Gam ρ).sub_mem (hT b) (hT b'))
    simp only [Prod.fst_sub, Prod.snd_sub] at h1
    have h2 : ‖Θ b - Θ b'‖ ≤ k * ‖T b - T b'‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      simp only [Θ, add_sub_add_right_eq_sub]
      filter_upwards [Lp.coeFn_sub ((mul_L2 hμ hk (T b)).toLp _) ((mul_L2 hμ hk (T b')).toLp _),
        (mul_L2 hμ hk (T b)).coeFn_toLp, (mul_L2 hμ hk (T b')).coeFn_toLp,
        Lp.coeFn_sub (T b) (T b')] with w e1 e2 e3 e4
      rw [e1, Pi.sub_apply, e2, e3, e4, Pi.sub_apply, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hk w) (norm_nonneg _)
    calc _ ≤ _ := h2
      _ ≤ k * (κ * ‖b - b'‖) := mul_le_mul_of_nonneg_left h1 hk0
      _ = _ := by ring
  have hfix := hΘ.fixedPoint_isFixedPt
  set b := ContractingWith.fixedPoint Θ hΘ
  refine ⟨(T b, b), hT b, ?_⟩
  have h1 : b = (mul_L2 hμ hk (T b)).toLp _ + f := hfix.symm
  change (b : ℂ → ℂ) =ᵐ[nu ρ] fun w => μ w * T b w + f w
  conv_lhs => rw [h1]
  filter_upwards [Lp.coeFn_add ((mul_L2 hμ hk (T b)).toLp _) f,
    (mul_L2 hμ hk (T b)).coeFn_toLp] with w e1 e2
  rw [e1, Pi.add_apply, e2]

end Shishikura
