import ShishikuraLean.Density
import ShishikuraLean.Local

/-!
# Smooth solutions of the inhomogeneous Beltrami equation on the cylinder

If `f` is locally of the form `∂̄q - μ ∂q` with smooth `q`, then there is a smooth function `u` with
period `1`, `∂̄u = μ ∂u + f`, and `∂u` is square integrable against the weight `ρ`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

variable {ε : ℝ} {ρ : ℝ → ℝ}

section pairing

lemma memLp_dual (W : Weight ε ρ) {g : ℂ → ℂ} (hg : Continuous g) {N : ℝ}
    (h0 : ∀ w : ℂ, N < |w.im| → g w = 0) :
    MemLp (fun w => conj (g w) * ((ρ w.im)⁻¹ : ℝ)) 2 (nu ρ) := by
  refine memLp_nu W (N := N) ?_ fun w hw => by simp [h0 w hw]
  have h1 : Continuous fun y => (ρ y)⁻¹ := W.smooth.continuous.inv₀ fun y => (W.pos y).ne'
  exact (continuous_conj.comp hg).mul (continuous_ofReal.comp (h1.comp continuous_im))

lemma pairing (W : Weight ε ρ) {g : ℂ → ℂ} (hg : Continuous g) {N : ℝ}
    (h0 : ∀ w : ℂ, N < |w.im| → g w = 0) (a : L2 ρ) :
    IntegrableOn (fun w => a w * g w) S ∧
    ∫ w in S, a w * g w = inner ℂ ((memLp_dual W hg h0).toLp _) a := by
  have h1 := L2.integrable_inner (𝕜 := ℂ) ((memLp_dual W hg h0).toLp _) a
  have h2 : (fun w => inner ℂ (((memLp_dual W hg h0).toLp _ : L2 ρ) w) (a w)) =ᵐ[nu ρ]
      fun w => ((ρ w.im)⁻¹ : ℝ) * (a w * g w) := by
    filter_upwards [(memLp_dual W hg h0).coeFn_toLp] with w hw
    simp only [hw, RCLike.inner_apply, map_mul, conj_conj, conj_ofReal]; ring
  have h3 : ∀ w : ℂ, ρ w.im • ((((ρ w.im)⁻¹ : ℝ) : ℂ) * (a w * g w)) = a w * g w := by
    intro w
    have : (ρ w.im : ℂ) ≠ 0 := by exact_mod_cast (W.pos w.im).ne'
    rw [real_smul, ofReal_inv]; field_simp
  constructor
  · have := (integrable_nu W _).1 (h1.congr h2)
    simpa only [h3] using this
  · rw [L2.inner_def, integral_congr_ae h2, integral_nu W]
    simp only [h3]

/-- Linear relations between `∂φ` and `∂̄φ` pass to the closure. -/
lemma Gam_functional (W : Weight ε ρ) {g₁ g₂ : ℂ → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    {N : ℝ} (h₁0 : ∀ w : ℂ, N < |w.im| → g₁ w = 0) (h₂0 : ∀ w : ℂ, N < |w.im| → g₂ w = 0)
    (h : ∀ φ, IsTest φ → (∫ w in S, Dw φ w * g₁ w) + ∫ w in S, Db φ w * g₂ w = 0)
    {p : L2 ρ × L2 ρ} (hp : p ∈ Gam ρ) :
    (∫ w in S, p.1 w * g₁ w) + ∫ w in S, p.2 w * g₂ w = 0 := by
  rw [(pairing W h₁ h₁0 p.1).2, (pairing W h₂ h₂0 p.2).2]
  have hc : IsClosed {p : L2 ρ × L2 ρ | inner ℂ ((memLp_dual W h₁ h₁0).toLp _) p.1 +
      inner ℂ ((memLp_dual W h₂ h₂0).toLp _) p.2 = (0 : ℂ)} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hc hp
  rintro q ⟨φ, hφ, e1, e2⟩
  rw [mem_ofPred_eq, ← (pairing W h₁ h₁0 q.1).2, ← (pairing W h₂ h₂0 q.2).2, ← h φ hφ]
  congr 1
  · exact integral_congr_ae (((ac_nu W).ae_eq e1).mono fun w hw => by simp only [hw])
  · exact integral_congr_ae (((ac_nu W).ae_eq e2).mono fun w hw => by simp only [hw])

lemma L2_int (W : Weight ε ρ) (a : L2 ρ) (N : ℝ) : IntegrableOn a (S ∩ {w : ℂ | |w.im| ≤ N}) := by
  have hm : MeasurableSet {w : ℂ | |w.im| ≤ N} :=
    measurableSet_le (measurable_im.abs) measurable_const
  have h := (pairing W (g := fun w : ℂ => ((max 0 (min 1 (N + 1 - |w.im|)) : ℝ) : ℂ)) (by fun_prop)
    (N := N + 1) (fun w hw => by
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), ofReal_zero]) a).1
  refine (h.mono_set inter_subset_left).congr_fun (fun w hw => ?_) (measurableSet_S.inter hm)
  have : |w.im| ≤ N := hw.2
  simp only []
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, ofReal_one, mul_one]

end pairing

lemma cont_int {g : ℂ → ℂ} (hg : Continuous g) (N : ℝ) :
    IntegrableOn g (S ∩ {w : ℂ | |w.im| ≤ N}) := by
  have hc : IsCompact (uIcc (0:ℝ) 1 ×ℂ uIcc (-N) N) := isCompact_uIcc.reProdIm isCompact_uIcc
  refine (hg.continuousOn.integrableOn_compact hc).mono_set ?_
  rintro w ⟨h', h⟩
  have h : |w.im| ≤ N := h
  have hN := (abs_nonneg _).trans h
  rw [abs_le] at h
  exact ⟨by rw [uIcc_of_le zero_le_one]; exact ⟨h'.1, h'.2.le⟩,
    by rw [uIcc_of_le (by linarith)]; exact h⟩

lemma split_test {A A' χ : ℂ → ℂ} (hA : LocallyIntegrable A) (hA' : LocallyIntegrable A')
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ w, (A w * Db χ w - A' w * Dw χ w) = (∫ w, A w * Db χ w) - ∫ w, A' w * Dw χ w := by
  have d1 : HasCompactSupport (Db χ) := hc.mono' ((subset_tsupport _).trans (tsupport_Db χ))
  have d2 : HasCompactSupport (Dw χ) := hc.mono' ((subset_tsupport _).trans (tsupport_Dw χ))
  refine integral_sub ?_ ?_
  · simpa [mul_comm] using
      hA.integrable_smul_left_of_hasCompactSupport (contDiff_Db hχ).continuous d1
  · simpa [mul_comm] using
      hA'.integrable_smul_left_of_hasCompactSupport (contDiff_Dw hχ).continuous d2

lemma per_D {φ : ℂ → ℂ} (h : ∀ w, φ (w + 1) = φ w) (w : ℂ) :
    Dw φ (w + 1) = Dw φ w ∧ Db φ (w + 1) = Db φ w := by
  rw [← Dw_translate, ← Db_translate]
  have : (fun z => φ (z + 1)) = φ := funext h
  rw [this]; exact ⟨rfl, rfl⟩

/-- Elements of `Gam` are weakly closed forms on the cylinder. -/
lemma Gam_closed (W : Weight ε ρ) {p : L2 ρ × L2 ρ} (hp : p ∈ Gam ρ) :
    WeakClosed (fun w => p.1 (fold w)) (fun w => p.2 (fold w)) := by
  intro χ hχ hc
  have hψ := isTest_periodize hχ hc
  obtain ⟨N, hN⟩ := hψ.supp_D
  rw [split_test (locallyIntegrable_fold (L2_int W p.1)) (locallyIntegrable_fold (L2_int W p.2))
    hχ hc, integral_unfold (L2_int W p.1) hχ hc, integral_unfold' (L2_int W p.2) hχ hc]
  have h := Gam_functional W (g₁ := Db (periodize χ)) (g₂ := fun w => -Dw (periodize χ) w)
    (contDiff_Db hψ.smooth).continuous (contDiff_Dw hψ.smooth).continuous.neg (N := N)
    (fun w hw => (hN w hw).2) (fun w hw => by simp only [(hN w hw).1, neg_zero]) ?_ hp
  · simp only [mul_neg, integral_neg] at h
    rw [sub_eq_add_neg]; exact h
  · intro φ hφ
    have c1 := (contDiff_Dw hφ.smooth).continuous
    have c2 := (contDiff_Db hφ.smooth).continuous
    have h1 := ibp hφ.smooth hχ hc
    rw [split_test c1.locallyIntegrable c2.locallyIntegrable hχ hc] at h1
    have h2 := integral_unfold (r := Dw φ) (cont_int c1) hχ hc
    have h3 := integral_unfold' (r := Db φ) (cont_int c2) hχ hc
    simp only [per_fold fun w => (per_D hφ.per w).1] at h2
    simp only [per_fold fun w => (per_D hφ.per w).2] at h3
    simp only [mul_neg, integral_neg]
    rw [← h2, ← h3, ← sub_eq_add_neg, h1]

/-- The real part of `w` changes `u` by the period. -/
lemma integral_period {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) {c : ℂ} (hc : ∀ w, u (w + 1) = u w + c) :
    ∫ w in S, (Dw u w + Db u w) * Db step w = c * (I / 2) := by
  obtain ⟨N, hN⟩ := isTest_step.supp_D
  have hud := hu.differentiable (by simp)
  have hsum : ∀ w, Dw u w + Db u w = fderiv ℝ u w 1 := fun w => by simp only [Dw, Db]; ring
  have c1 := (continuous_fderiv_apply' hu 1).continuous
  have c2 := (contDiff_Db isTest_step.smooth).continuous
  have hs : ∀ x y : ℝ, Db step (x + y * I) = Db step (y * I) := by
    intro x y
    have h1 := fun a : ℝ => Db_translate step (a : ℂ) (y * I)
    have h2 : (fun z => step (z + (x : ℂ))) = step := by ext z; simp [step]
    have := h1 x
    rw [h2] at this
    rw [add_comm, ← this]
  simp only [hsum]
  have c3 : Continuous fun w => fderiv ℝ u w 1 * Db step w := c1.mul c2
  rw [← integral_Db_step,
    integral_S (N := max N 0) c3 (le_max_right _ _)
      fun w hw => by rw [(hN w ((le_max_left _ _).trans_lt hw)).2, mul_zero],
    integral_S (N := max N 0) c2 (le_max_right _ _)
      fun w hw => (hN w ((le_max_left _ _).trans_lt hw)).2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [hs, intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_hor hud x y)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := hc (y * I)
  rw [ofReal_one, ofReal_zero, zero_add, add_comm (1:ℂ), this]; ring

variable {μ : ℂ → ℂ} {k : ℝ}

/-- **Smooth solutions** of the inhomogeneous equation. -/
theorem regular (B : Beltrami μ k) (W : Weight ε ρ) {κ : ℝ} (hκ : 0 ≤ κ) (hε : ε < 1)
    (hκε : (1 + ε) ≤ κ ^ 2 * (1 - ε)) (hkκ : k * κ < 1) {f : ℂ → ℂ} (hfp : ∀ w, f (w + 1) = f w)
    (hf2 : MemLp f 2 (nu ρ))
    (hfl : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ q : ℂ → ℂ, ContDiffOn ℝ ∞ q O ∧
      ∀ w ∈ O, Db q w - μ w * Dw q w = f w) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ w, u (w + 1) = u w) ∧
      (∀ w, Db u w = μ w * Dw u w + f w) ∧
      IntegrableOn (fun w => ρ w.im * ‖Dw u w‖ ^ 2) S := by
  obtain ⟨p, hp, hpe⟩ := solve W hκ hε hκε (dense_Db W hε.le) B.cont.measurable B.k_nonneg B.bound
    hkκ (hf2.toLp f)
  have hpe' : ∀ᵐ w ∂(volume.restrict S), p.2 w = μ w * p.1 w + f w := by
    refine ac_nu W ?_
    filter_upwards [hpe, hf2.coeFn_toLp] with w h1 h2
    rw [h1, h2]
  set A : ℂ → ℂ := fun w => p.1 (fold w) with hA
  set A' : ℂ → ℂ := fun w => p.2 (fold w) with hA'
  have lA : LocallyIntegrable A := locallyIntegrable_fold (L2_int W p.1)
  have lA' : LocallyIntegrable A' := locallyIntegrable_fold (L2_int W p.2)
  -- null sets of the strip and of the plane
  have hAA : ∀ᵐ w, A' w = μ w * A w + f w := by
    have h1 : ∀ n : ℤ, ∀ᵐ w : ℂ, w + n ∈ S → p.2 (w + n) = μ (w + n) * p.1 (w + n) + f (w + n) := by
      intro n
      rw [ae_restrict_iff' measurableSet_S] at hpe'
      exact (measurePreserving_add_right volume (n:ℂ)).quasiMeasurePreserving.ae hpe'
    filter_upwards [ae_all_iff.2 h1] with w hw
    have h2 : w + ((-⌊w.re⌋ : ℤ) : ℂ) = fold w := by simp [fold, sub_eq_add_neg]
    have h3 := hw (-⌊w.re⌋) (h2 ▸ fold_mem w)
    rw [h2, per_fold B.per, per_fold hfp] at h3
    exact h3
  have hloc : ∀ z, ∃ W, IsOpen W ∧ z ∈ W ∧ ∃ v, ContDiffOn ℝ ∞ v W ∧
      (∀ᵐ w, w ∈ W → A w = Dw v w) ∧ ∀ᵐ w, w ∈ W → A' w = Db v w := fun z => by
    obtain ⟨O, hO, hz, q, hq, hqf⟩ := hfl z
    exact local_exact B lA lA' (Gam_closed W hp) hAA hO hz hq hqf
  -- smooth representatives
  have hcD : ∀ {v : ℂ → ℂ} {O : Set ℂ}, IsOpen O → ContDiffOn ℝ ∞ v O →
      ContinuousOn (Dw v) O ∧ ContinuousOn (Db v) O := by
    intro v O hO hv
    have h := hv.continuousOn_fderiv_of_isOpen hO (by simp)
    have h1 := h.clm_apply (continuousOn_const (c := (1:ℂ)))
    have h2 := h.clm_apply (continuousOn_const (c := I))
    unfold Dw Db
    exact ⟨(h1.sub (continuousOn_const.mul h2)).div_const _,
      (h1.add (continuousOn_const.mul h2)).div_const _⟩
  obtain ⟨α, hα, hαl⟩ := patch (g := A) fun z => by
    obtain ⟨V, hV, hz, v, hv, h1, h2⟩ := hloc z
    exact ⟨V, hV, hz, Dw v, (hcD hV hv).1, h1⟩
  obtain ⟨β, hβ, hβl⟩ := patch (g := A') fun z => by
    obtain ⟨V, hV, hz, v, hv, h1, h2⟩ := hloc z
    exact ⟨V, hV, hz, Db v, (hcD hV hv).2, h2⟩
  have hform : ∀ z, ∃ V, IsOpen V ∧ z ∈ V ∧ ∃ v, ContDiffOn ℝ ∞ v V ∧
      ∀ w ∈ V, lin (α w) (β w) = fderiv ℝ v w := by
    intro z
    obtain ⟨V, hV, hz, v, hv, h1, h2⟩ := hloc z
    refine ⟨V, hV, hz, v, hv, fun w hw => ?_⟩
    rw [fderiv_eq_lin, hαl V _ hV (hcD hV hv).1 h1 hw, hβl V _ hV (hcD hV hv).2 h2 hw]
  have hev : ∀ z, ∃ v, ContDiffAt ℝ ∞ v z ∧ ContDiffAt ℝ ∞ (fderiv ℝ v) z ∧
      (fun w => lin (α w) (β w)) =ᶠ[𝓝 z] fderiv ℝ v := by
    intro z
    obtain ⟨V, hV, hz, v, hv, h⟩ := hform z
    exact ⟨v, hv.contDiffAt (hV.mem_nhds hz),
      (hv.fderiv_of_isOpen hV (m := ∞) (by simp)).contDiffAt (hV.mem_nhds hz),
      eventuallyEq_of_mem (hV.mem_nhds hz) h⟩
  have hωs : ContDiff ℝ ∞ fun w => lin (α w) (β w) := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨v, _, hv, h⟩ := hev z
    exact hv.congr_of_eventuallyEq h
  obtain ⟨u, hu⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hωs.differentiable (by simp)).differentiableOn (fun z _ x y => by
      obtain ⟨v, hv, _, h⟩ := hev z
      rw [h.fderiv_eq]
      exact (hv.isSymmSndFDerivAt (by simp)) x y)
  have hu' : ∀ w, HasFDerivAt u (lin (α w) (β w)) w := fun w => hu w (mem_univ w)
  have hus : ContDiff ℝ ∞ u := by
    rw [contDiff_infty_iff_fderiv]
    refine ⟨fun w => (hu' w).differentiableAt, ?_⟩
    have : fderiv ℝ u = fun w => lin (α w) (β w) := funext fun w => (hu' w).fderiv
    rw [this]; exact hωs
  have hud := hus.differentiable (by simp)
  have hDu : ∀ w, Dw u w = α w ∧ Db u w = β w := fun w => (hu' w).wirtinger
  have cα : Continuous α := by
    have := (contDiff_Dw hus).continuous
    rwa [show Dw u = α from funext fun w => (hDu w).1] at this
  have cβ : Continuous β := by
    have := (contDiff_Db hus).continuous
    rwa [show Db u = β from funext fun w => (hDu w).2] at this
  have pα : ∀ w, α (w + 1) = α w := by
    have h1 : (fun w => α (w + 1)) =ᵐ[volume] α := by
      filter_upwards [hα, ae_shift (p := fun w => A w = α w) hα] with w e1 e2
      rw [← e2, ← e1, hA]; simp only [fold_add_one]
    exact congrFun (Measure.eq_of_ae_eq h1 (cα.comp (by fun_prop)) cα)
  have pβ : ∀ w, β (w + 1) = β w := by
    have h1 : (fun w => β (w + 1)) =ᵐ[volume] β := by
      filter_upwards [hβ, ae_shift (p := fun w => A' w = β w) hβ] with w e1 e2
      rw [← e2, ← e1, hA']; simp only [fold_add_one]
    exact congrFun (Measure.eq_of_ae_eq h1 (cβ.comp (by fun_prop)) cβ)
  -- the period
  obtain ⟨c, hc⟩ : ∃ c, ∀ w, u (w + 1) = u w + c := by
    have h1 : ∀ w, HasFDerivAt (fun w => u (w + 1) - u w) (0 : ℂ →L[ℝ] ℂ) w := by
      intro w
      have h2 : HasFDerivAt (fun w => u (w + 1)) (lin (α w) (β w)) w := by
        have h3 : HasFDerivAt (fun w : ℂ => w + 1) (ContinuousLinearMap.id ℝ ℂ) w :=
          (hasFDerivAt_id w).add_const 1
        have := (hu' (w + 1)).comp w h3
        rwa [pα, pβ, ContinuousLinearMap.comp_id] at this
      have h4 := h2.sub (hu' w)
      rwa [sub_self] at h4
    refine ⟨u (0 + 1) - u 0, fun w => ?_⟩
    have := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun w => (h1 w).differentiableAt)
      (fun w => (h1 w).fderiv) w 0
    linear_combination this
  have e1 : ∀ᵐ w ∂(volume.restrict S), p.1 w = α w := by
    rw [ae_restrict_iff' measurableSet_S]
    filter_upwards [hα] with w hw hS
    rw [← hw, hA]; simp only [fold_of_mem hS]
  have e2 : ∀ᵐ w ∂(volume.restrict S), p.2 w = β w := by
    rw [ae_restrict_iff' measurableSet_S]
    filter_upwards [hβ] with w hw hS
    rw [← hw, hA']; simp only [fold_of_mem hS]
  have hc0 : c = 0 := by
    obtain ⟨N, hN⟩ := isTest_step.supp_D
    have cs := (contDiff_Db isTest_step.smooth).continuous
    have h0 : ∀ w : ℂ, N < |w.im| → Db step w = 0 := fun w hw => (hN w hw).2
    have comb : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → (∫ w in S, Dw v w * Db step w) +
        ∫ w in S, Db v w * Db step w = ∫ w in S, (Dw v w + Db v w) * Db step w := by
      intro v hv
      rw [← integral_add]
      · simp only [add_mul]
      · exact integrableOn_S (N := N) ((contDiff_Dw hv).continuous.mul cs)
          fun w hw => by simp [h0 w hw]
      · exact integrableOn_S (N := N) ((contDiff_Db hv).continuous.mul cs)
          fun w hw => by simp [h0 w hw]
    have h := Gam_functional W cs cs h0 h0 (fun φ hφ => by
      rw [comb φ hφ.smooth, integral_period hφ.smooth (c := 0) (by simpa using hφ.per),
        zero_mul]) hp
    have j1 : ∫ w in S, p.1 w * Db step w = ∫ w in S, Dw u w * Db step w :=
      integral_congr_ae (e1.mono fun w hw => by simp only [hw, (hDu w).1])
    have j2 : ∫ w in S, p.2 w * Db step w = ∫ w in S, Db u w * Db step w :=
      integral_congr_ae (e2.mono fun w hw => by simp only [hw, (hDu w).2])
    rw [j1, j2, comb u hus, integral_period hus hc] at h
    simpa using h
  refine ⟨u, hus, fun w => by rw [hc, hc0, add_zero], ?_, ?_⟩
  · -- the equation holds almost everywhere, and `f` is locally smooth
    have cf : Continuous f := continuous_iff_continuousAt.2 fun z => by
      obtain ⟨O, hO, hz, q, hq, hqf⟩ := hfl z
      have h1 : ContinuousOn (fun w => Db q w - μ w * Dw q w) O :=
        (hcD hO hq).2.sub (B.cont.continuousOn.mul (hcD hO hq).1)
      exact (h1.continuousAt (hO.mem_nhds hz)).congr
        (eventuallyEq_of_mem (hO.mem_nhds hz) hqf)
    have h1 : β =ᵐ[volume] fun w => μ w * α w + f w := by
      filter_upwards [hα, hβ, hAA] with w a1 a2 a3
      rw [← a1, ← a2, a3]
    have h2 := Measure.eq_of_ae_eq h1 cβ ((B.cont.mul cα).add cf)
    intro w
    rw [(hDu w).1, (hDu w).2, h2]
  · have h1 : Integrable (fun w => ‖p.1 w‖ ^ 2) (nu ρ) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.1)).1 (Lp.memLp p.1)
    rw [integrable_nu W] at h1
    refine h1.congr (e1.mono fun w hw => ?_)
    simp only [smul_eq_mul, hw, (hDu w).1]

end Shishikura
