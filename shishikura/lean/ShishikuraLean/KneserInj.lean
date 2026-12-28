import KneserLean

/-!
# Kneser's Abel function with injectivity

`Levenstein.Base.exists_kneser` does not state that Kneser's function is injective on the orbits.
Here we repeat its proof and keep this information: `e^{2πiΦ} = g(e^{2πiα_p})` with an injective `g`.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Shishikura

variable {b : ℝ} {p : ℂ}

theorem exists_kneser_inj (B : Base b p) :
    ∃ Φ : ℂ → ℂ, Kneser b p Φ ∧ (∀ z ∈ Str p, 0 < (Φ z).im) ∧
      (∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re) ∧
      ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
        qq b p z = qq b p w := by
  have hd := B.im_pos
  have hWo := B.isOpen_WW
  have h0W : (0 : ℂ) ∈ WW b p := mem_insert _ _
  -- square roots from logarithms
  have hsq : _root_.Kneser.HasSqrts (WW b p) := by
    intro f hf hf0
    obtain ⟨g, hg, hge⟩ := B.log_WW f hf hf0
    refine ⟨fun v => cexp (g v / 2), (hg.div_const 2).cexp, fun v hv => ?_⟩
    rw [← hge v hv, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  obtain ⟨g, hgd, hgi, hg0, hg0', hgW⟩ :=
    _root_.Kneser.riemann_mapping (WW b p) hWo B.isPreconnected_WW h0W B.WW_ne_univ hsq
  -- `g(v)/v` has a logarithm
  have hhd : DifferentiableOn ℂ (dslope g 0) (WW b p) :=
    (Complex.differentiableOn_dslope (hWo.mem_nhds h0W)).2 hgd
  have hgv : ∀ v, g v = v * dslope g 0 v := by
    intro v
    have := sub_smul_dslope g 0 v
    simpa [hg0] using this.symm
  have hh0 : ∀ v ∈ WW b p, dslope g 0 v ≠ 0 := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · rwa [dslope_same]
    · intro h
      have h1 := hgv v
      rw [h, mul_zero] at h1
      exact hv0 (hgi hv h0W (h1.trans hg0.symm))
  obtain ⟨L, hLd, hL⟩ := B.log_WW _ hhd hh0
  set u : ℂ → ℂ := fun v => L v / (2 * π * I) with hu
  have hud : DifferentiableOn ℂ u (WW b p) := hLd.div_const _
  -- Kneser's function in the upper strip
  let Φ₀ : ℂ → ℂ := fun z => regularAbel b p z + u (qq b p z)
  have hΦd : DifferentiableOn ℂ Φ₀ (Str p) :=
    (B.AA_diffOn.div_const _).add (hud.comp B.qq_diffOn fun z hz => qq_mem_WW hz)
  have hΦe : ∀ z ∈ Str p, cexp (2 * π * I * Φ₀ z) = g (qq b p z) := by
    intro z hz
    have e1 : 2 * π * I * u (qq b p z) = L (qq b p z) := mul_div_cancel₀ _ Complex.two_pi_I_ne_zero
    simp only [Φ₀]
    rw [mul_add, Complex.exp_add, e1, hL _ (qq_mem_WW hz), hgv (qq b p z)]
    rfl
  have hnorm : ∀ z ∈ Str p, ‖g (qq b p z)‖ = Real.exp (-(2 * π * (Φ₀ z).im)) := by
    intro z hz
    rw [← hΦe z hz, Complex.norm_exp]; congr 1; simp
  have hΦpos : ∀ z ∈ Str p, 0 < (Φ₀ z).im := by
    intro z hz
    have h1 : g (qq b p z) ∈ ball (0 : ℂ) 1 := by rw [← hgW]; exact mem_image_of_mem g (qq_mem_WW hz)
    rw [mem_ball_zero_iff, hnorm z hz, Real.exp_lt_one_iff, neg_lt_zero] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (by positivity)
  have hΦlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ Str p, (Φ₀ z).im < ε := by
    intro x ε hε
    have hr : Real.exp (-(2 * π * ε)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    obtain ⟨V, hV, h⟩ := B.leave_compact (isCompact_sublevel hWo hgd hgi hgW hr)
      (fun v hv => hv.1) x
    refine ⟨V, hV, fun z hz => ?_⟩
    by_contra hc
    refine h z hz ⟨qq_mem_WW hz.2, ?_⟩
    rw [hnorm z hz.2, Real.exp_le_exp, neg_le_neg_iff]
    have := not_lt.1 hc
    gcongr
  have hΦabel : ∀ z ∈ Str p, Φ₀ (ex b z) = Φ₀ z + 1 := by
    intro z hz
    simp only [Φ₀]
    rw [B.regularAbel_ex hz, B.qq_ex hz]; ring
  -- continuation to the lower half of the strip
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3⟩ := _root_.Kneser.reflection hd hΦd hΦpos hΦlim
  have hSo : IsOpen {z : ℂ | |z.im| < p.im} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hreal : ∀ t : ℝ, (Φ t).im = 0 := by
    intro t
    have := hΦ3 t
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have hexS : ∀ z : ℂ, 0 < z.im → |z.im| < p.im → |(ex b z).im| < p.im → ex b z ∈ Str p :=
    fun z h1 h2 h3 => ⟨B.im_ex_pos h1 ((le_abs_self _).trans h2.le), (le_abs_self _).trans_lt h3⟩
  have habelup : ∀ z : ℂ, 0 < z.im → |z.im| < p.im → |(ex b z).im| < p.im →
      Φ (ex b z) = Φ z + 1 := by
    intro z h1 h2 h3
    have hz : z ∈ Str p := ⟨h1, (le_abs_self _).trans_lt h2⟩
    rw [hΦ2 _ (hexS z h1 h2 h3), hΦ2 z hz, hΦabel z hz]
  refine ⟨Φ, ⟨hΦ1, fun z _ => hΦ3 z, ?_, hWo, B.log_WW, u, hud, fun z hz => hΦ2 z hz⟩,
    fun z hz => by rw [hΦ2 z hz]; exact hΦpos z hz, fun x => ?_, fun z hz w hw h => ?_⟩
  · intro z h1 h2
    rcases lt_trichotomy z.im 0 with h | h | h
    · have e : ex b (conj z) = conj (ex b z) := by
        rw [ex, ex, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
      have h3 := habelup (conj z) (by simpa using h) (by simpa using h1)
        (by rw [e]; simpa using h2)
      rw [e, hΦ3, hΦ3] at h3
      have h4 := congrArg conj h3
      simpa using h4
    · -- limit from above
      have hc1 : ContinuousAt Φ z := (hΦ1.differentiableAt (hSo.mem_nhds h1)).continuousAt
      have hc2 : ContinuousAt (fun z => Φ (ex b z)) z :=
        ContinuousAt.comp (g := Φ) (f := ex b)
          (hΦ1.differentiableAt (hSo.mem_nhds h2)).continuousAt (continuous_ex b).continuousAt
      have ht : Tendsto (fun t : ℝ => z + t * I) (𝓝[>] 0) (𝓝 z) := by
        have : Continuous fun t : ℝ => z + t * I := by fun_prop
        have h3 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (hc2.tendsto.comp ht)
        (((hc1.tendsto.comp ht).add_const 1).congr' ?_)
      filter_upwards [ht.eventually (hSo.mem_nhds h1),
        ht.eventually ((hSo.preimage (continuous_ex b)).mem_nhds h2), self_mem_nhdsWithin]
        with t e1 e2 e3
      have e3' : 0 < t := e3
      exact (habelup _ (by simp [h, e3']) e1 e2).symm
    · exact habelup z h h1 h2
  · refine deriv_pos_of_im_pos (hΦ1.analyticAt (hSo.mem_nhds (by simpa using hd))) hreal ?_
    have h1 : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), z.im < p.im :=
      Complex.continuous_im.continuousAt.eventually_lt_const (by simpa using hd)
    filter_upwards [h1] with z h2 h3
    have hz : z ∈ Str p := ⟨h3, h2⟩
    rw [hΦ2 z hz]; exact hΦpos z hz
  · rw [hΦ2 z hz, hΦ2 w hw, hΦe z hz, hΦe w hw] at h
    exact hgi (qq_mem_WW hz) (qq_mem_WW hw) h

end Shishikura
