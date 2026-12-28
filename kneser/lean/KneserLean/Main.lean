import KneserLean.Domain
import KneserLean.Reflection
import KneserLean.FixedPoint

/-!
# Kneser's real analytic Abel function of `b^x`, `b > e^{1/e}`

H. Kneser, *Reelle analytische Lösungen der Gleichung `φ(φ(x)) = e^x` und verwandter
Funktionalgleichungen*, J. reine angew. Math. 187 (1950), 56-67.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- An injective holomorphic function onto the disk is proper. -/
lemma isCompact_sublevel {W : Set ℂ} {g : ℂ → ℂ} (hW : IsOpen W) (hg : DifferentiableOn ℂ g W)
    (hi : InjOn g W) (himg : g '' W = ball 0 1) {r : ℝ} (hr : r < 1) :
    IsCompact {v ∈ W | ‖g v‖ ≤ r} := by
  set G := Function.invFunOn g W with hG
  have hleft : ∀ v ∈ W, G (g v) = v := fun v hv => hi.leftInvOn_invFunOn hv
  have hcont : ContinuousOn G (ball 0 1) := by
    intro w hw
    rw [← himg] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    have h1 : 𝓝 (g v) ≤ map g (𝓝 v) := by
      refine ((hg.analyticAt (hW.mem_nhds hv)).eventually_constant_or_nhds_le_map_nhds).resolve_left
        fun h => ?_
      have h2 : ∀ᶠ w in 𝓝[≠] v, False := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [h, hW.mem_nhds hv] with w h3 h4 h5
        exact h5 (hi h4 hv h3)
      exact (eventually_false_iff_eq_bot.not.2 (NeBot.ne inferInstance)) h2
    have h2 : Tendsto G (𝓝 (g v)) (𝓝 (G (g v))) := by
      refine Tendsto.mono_left ?_ h1
      rw [tendsto_map'_iff, hleft v hv]
      exact tendsto_id.congr' (eventually_of_mem (hW.mem_nhds hv) fun w hw => (hleft w hw).symm)
    exact h2.mono_left nhdsWithin_le_nhds
  have hset : {v ∈ W | ‖g v‖ ≤ r} = G '' closedBall 0 r := by
    ext v
    constructor
    · rintro ⟨hv, h⟩
      exact ⟨g v, by simpa using h, hleft v hv⟩
    · rintro ⟨w, hw, rfl⟩
      have h1 : w ∈ g '' W := by rw [himg]; exact closedBall_subset_ball hr hw
      obtain ⟨v, hv, rfl⟩ := h1
      rw [hleft v hv]
      exact ⟨hv, by simpa using hw⟩
  rw [hset]
  exact (isCompact_closedBall 0 r).image_of_continuousOn (hcont.mono (closedBall_subset_ball hr))

/-- A function which is real on the real axis and maps the upper side to the upper half-plane has
positive derivative on the real axis. -/
lemma deriv_pos_of_im_pos {Ψ : ℂ → ℂ} {x : ℝ} (ha : AnalyticAt ℂ Ψ x)
    (hreal : ∀ t : ℝ, (Ψ t).im = 0) (hpos : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → 0 < (Ψ z).im) :
    (deriv Ψ x).im = 0 ∧ 0 < (deriv Ψ x).re := by
  -- the direction `e^{iθ}`
  have hdir : ∀ θ : ℝ, 0 < θ → θ < π → ∀ (k : ℕ) (h : ℂ → ℂ), ContinuousAt h x →
      (∀ᶠ z in 𝓝 (x : ℂ), Ψ z - Ψ x = (z - x) ^ k * h z) →
      0 ≤ (cexp (θ * I) ^ k * h x).im := by
    intro θ h0 h1 k h hh he
    have ht : Tendsto (fun t : ℝ => (x : ℂ) + t * cexp (θ * I)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * cexp (θ * I) := by fun_prop
      have h2 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t : ℝ => (cexp (θ * I) ^ k * h (x + t * cexp (θ * I))).im) (𝓝[>] 0)
        (𝓝 (cexp (θ * I) ^ k * h x).im) :=
      (Complex.continuous_im.tendsto _).comp ((hh.tendsto.comp ht).const_mul _)
    refine ge_of_tendsto h3 ?_
    filter_upwards [ht.eventually he, ht.eventually hpos, self_mem_nhdsWithin] with t e1 e2 e3
    have ht0 : 0 < t := e3
    have e4 : 0 < ((x : ℂ) + t * cexp (θ * I)).im := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        zero_add]
      exact mul_pos ht0 (Real.sin_pos_of_pos_of_lt_pi h0 h1)
    have e5 := e2 e4
    have e6 : (Ψ (x + t * cexp (θ * I))).im
        = t ^ k * (cexp (θ * I) ^ k * h (x + t * cexp (θ * I))).im := by
      have e7 : Ψ (x + t * cexp (θ * I)) - Ψ x
          = ((t ^ k : ℝ) : ℂ) * (cexp (θ * I) ^ k * h (x + t * cexp (θ * I))) := by
        rw [e1, add_sub_cancel_left, mul_pow]; push_cast; ring
      have e8 := congrArg Complex.im e7
      rw [Complex.sub_im, hreal x, sub_zero, Complex.im_ofReal_mul] at e8
      exact e8
    rw [e6] at e5
    exact ((pos_iff_pos_of_mul_pos e5).1 (by positivity)).le
  -- not constant near `x`
  have hnc : ¬ ∀ᶠ z in 𝓝 (x : ℂ), Ψ z - Ψ x = 0 := by
    intro h
    have ht : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
      have h2 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2, h3⟩ := ((ht.eventually h).and
      ((ht.eventually hpos).and self_mem_nhdsWithin)).exists
    have h4 := h2 (by simpa using h3)
    rw [sub_eq_zero.1 h1, hreal] at h4
    exact lt_irrefl _ h4
  obtain ⟨k, h, hha, hh0, he⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff (ha.sub analyticAt_const)).2 hnc
  replace he : ∀ᶠ z in 𝓝 (x : ℂ), Ψ z - Ψ x = (z - x) ^ k * h z := he
  have hD := fun θ h0 h1 => hdir θ h0 h1 k h hha.continuousAt he
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := he.self_of_nhds
    simp at this
    exact hh0 this.symm
  set A := h x with hA
  have hAp : A = (‖A‖ : ℂ) * cexp (A.arg * I) := (Complex.norm_mul_exp_arg_mul_I A).symm
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hh0
  have him : ∀ θ : ℝ, (cexp (θ * I) ^ k * A).im = ‖A‖ * Real.sin (k * θ + A.arg) := by
    intro θ
    have : cexp (θ * I) ^ k * A = (‖A‖ : ℂ) * cexp (((k * θ + A.arg : ℝ) : ℂ) * I) := by
      conv_lhs => rw [hAp]
      rw [← Complex.exp_natCast_mul]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring_nf
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hπ := Real.pi_pos
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : (2 : ℝ) ≤ k := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by linarith
    have ha1 := Complex.neg_pi_lt_arg A
    have ha2 := Complex.arg_le_pi A
    -- it suffices to find an angle with negative sine
    have key : ∀ s : ℝ, 0 < s → s < 2 * π → Real.sin (s + A.arg) < 0 → False := by
      intro s hs0 hs1 hs
      have h1 := hD (s / k) (by positivity) (by rw [div_lt_iff₀ hkpos]; nlinarith)
      rw [him, mul_div_cancel₀ _ hkpos.ne'] at h1
      exact absurd h1 (not_le.2 (mul_neg_of_pos_of_neg hAn hs))
    rcases le_or_gt A.arg (-(π / 4)) with h1 | h1
    · refine key (π / 8) (by positivity) (by linarith) ?_
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    · refine key (3 * π / 2 - A.arg) (by linarith) (by linarith) ?_
      have : 3 * π / 2 - A.arg + A.arg = π / 2 + π := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num
  subst hk1
  have hder : HasDerivAt Ψ A x := by
    have h1 : HasDerivAt (fun z => (z - x) * h z + Ψ x) (1 * h x + (x - x) * deriv h x) x :=
      (((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).mul hha.differentiableAt.hasDerivAt).add_const _
    rw [one_mul, sub_self, zero_mul, add_zero] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [he] with z hz
    rw [pow_one] at hz
    linear_combination hz
  rw [hder.deriv]
  have hAim : A.im = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Ψ t) A x := hder.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => (Ψ t).im) A.im x :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1)
    have h3 : (fun t : ℝ => (Ψ t).im) = fun _ => 0 := funext hreal
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const x 0)
  refine ⟨hAim, ?_⟩
  have h1 := hD (π / 2) (by positivity) (by linarith)
  have h2 : cexp (((π / 2 : ℝ) : ℂ) * I) = I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [h2, pow_one, Complex.I_mul_im] at h1
  refine lt_of_le_of_ne h1 fun h3 => hh0 ?_
  exact Complex.ext h3.symm hAim

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B

/-- **Kneser's construction**, with the Riemann mapping theorem as a hypothesis. -/
theorem exists_kneser_of_riemann (hR : _root_.Kneser.RiemannMappingTheorem) :
    ∃ Φ : ℂ → ℂ, Kneser b p Φ ∧ (∀ z ∈ Str p, 0 < (Φ z).im) ∧
      ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re := by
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
  obtain ⟨g, hgd, hgi, hg0, hg0', hgW⟩ := hR (WW b p) hWo B.isPreconnected_WW h0W B.WW_ne_univ hsq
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
    fun z hz => by rw [hΦ2 z hz]; exact hΦpos z hz, fun x => ?_⟩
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

/-- **Kneser's construction**, unconditional. -/
theorem exists_kneser : ∃ Φ : ℂ → ℂ, Kneser b p Φ ∧ (∀ z ∈ Str p, 0 < (Φ z).im) ∧
    ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re :=
  B.exists_kneser_of_riemann _root_.Kneser.riemann_mapping

end Base

/-- **Kneser's theorem, real form.** For every `b > e^{1/e}` there is a real analytic function `A`
on `ℝ` with positive derivative and `A(b^x) = A(x) + 1`. -/
theorem exists_real_abel {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧ ∀ x, A (b ^ x) = A x + 1 := by
  obtain ⟨p, B⟩ := exists_base hb
  obtain ⟨Φ, K, -, hder⟩ := B.exists_kneser
  have hb0 : 0 < b := one_pos.trans B.one_lt
  have hd := B.im_pos
  have hSo : IsOpen {z : ℂ | |z.im| < p.im} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have han : ∀ x : ℝ, AnalyticAt ℂ Φ x := fun x =>
    K.holo.analyticAt (hSo.mem_nhds (by simpa using hd))
  refine ⟨fun x => (Φ x).re, fun x => (han x).re_ofReal, fun x => ?_, fun x => ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => (Φ x).re) (deriv Φ x).re x :=
      (han x).differentiableAt.hasDerivAt.real_of_complex
    rw [h1.deriv]; exact (hder x).2
  · have h1 : ((b ^ x : ℝ) : ℂ) = ex b x := by
      rw [ex_ofReal, Real.rpow_def_of_pos hb0, mul_comm]
    have h2 := K.abel x (by simpa using hd) (by rw [← h1]; simpa using hd)
    change (Φ ((b ^ x : ℝ) : ℂ)).re = (Φ x).re + 1
    rw [h1, h2]; simp

/-- **Kneser's Satz 9** for general base, on the real axis: the Abel function can be normalized so that it
increases from `0` to `∞`. -/
theorem exists_real_abel_range {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ A : ℝ → ℝ, (∀ x, AnalyticAt ℝ A x) ∧ (∀ x, 0 < deriv A x) ∧
      (∀ x, A (b ^ x) = A x + 1) ∧ range A = Ioi 0 := by
  obtain ⟨A, hA, hA', hAb⟩ := exists_real_abel hb
  have hb1 : 1 < b := (Real.one_lt_exp_iff.2 (Real.exp_pos _)).trans hb
  have hb0 : 0 < b := one_pos.trans hb1
  have hmono : StrictMono A := strictMono_of_deriv_pos hA'
  have hcont : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have hlow : ∀ x, A 0 - 1 < A x := fun x => by
    have := hmono (Real.rpow_pos_of_pos hb0 x); rw [hAb] at this; linarith
  have hbot : Tendsto A atBot (𝓝 (A 0 - 1)) := by
    have h1 : Tendsto (fun x : ℝ => b ^ x) atBot (𝓝 0) := tendsto_rpow_atBot_of_base_gt_one b hb1
    have h2 := ((hcont.tendsto 0).comp h1).sub_const 1
    exact h2.congr fun x => by simp [hAb]
  have hbig : ∀ n : ℕ, ∃ x, A 0 + n ≤ A x := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨b ^ x, by rw [hAb]; push_cast; linarith⟩
  refine ⟨fun x => A x - (A 0 - 1), fun x => (hA x).sub analyticAt_const, fun x => ?_,
    fun x => by simp only [hAb]; ring, ?_⟩
  · rw [deriv_sub_const]; exact hA' x
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact sub_pos.2 (hlow x)
    · intro hy
      have hy' : 0 < y := hy
      obtain ⟨x₁, h1⟩ := (hbot.eventually_lt_const (show A 0 - 1 < A 0 - 1 + y by linarith)).exists
      obtain ⟨n, hn⟩ := exists_nat_ge y
      obtain ⟨x₂, h2⟩ := hbig n
      obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x₁, h1.le⟩
        ⟨x₂, (show A 0 - 1 + y ≤ A x₂ by linarith)⟩
      exact ⟨x, by simp only [hx]; ring⟩

/-- **Kneser's theorem.** For every `b > e^{1/e}`, in particular for `b = e`, there is a real analytic,
`φ : ℝ → ℝ` with positive derivative and `φ(φ(x)) = b^x`. -/
theorem exists_half_iterate {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ φ : ℝ → ℝ, (∀ x, AnalyticAt ℝ φ x) ∧ (∀ x, 0 < deriv φ x) ∧ ∀ x, φ (φ x) = b ^ x := by
  obtain ⟨A, hA, hA', hAb⟩ := exists_real_abel hb
  have hmono : StrictMono A := strictMono_of_deriv_pos hA'
  have hcont : Continuous A := continuous_iff_continuousAt.2 fun x => (hA x).continuousAt
  have hex : ∀ x, ∃ y, A y = A x + 1 / 2 := by
    intro x
    have h1 : A x + 1 / 2 ∈ Icc (A x) (A (b ^ x)) := by rw [hAb]; constructor <;> linarith
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, h1.1⟩ ⟨_, h1.2⟩
    exact ⟨y, hy⟩
  choose φ hφ using hex
  have han : ∀ x, AnalyticAt ℝ φ x := by
    intro x
    -- the local inverse of `A` is analytic
    have hs : HasStrictDerivAt A (deriv A (φ x)) (φ x) := (hA (φ x)).hasStrictDerivAt
    have hs' := hs.hasStrictFDerivAt_equiv (hA' (φ x)).ne'
    set e := hs'.toOpenPartialHomeomorph A with he
    have hmem : φ x ∈ e.source := hs'.mem_toOpenPartialHomeomorph_source
    have hcoe : (e : ℝ → ℝ) = A := hs'.toOpenPartialHomeomorph_coe
    have hsymm : AnalyticAt ℝ e.symm (A (φ x)) := by
      have h1 := e.analyticAt_symm' (i := ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 _ (hA' (φ x)).ne')) hmem (by rw [hcoe]; exact hA _)
        (by rw [hcoe]; exact hs'.hasFDerivAt.fderiv)
      rwa [hcoe] at h1
    have h2 : AnalyticAt ℝ (fun t => e.symm (A t + 1 / 2)) x := by
      rw [hφ x] at hsymm
      exact AnalyticAt.comp (g := e.symm) (f := fun t => A t + 1 / 2) hsymm
        ((hA x).add analyticAt_const)
    refine h2.congr ?_
    have h3 : ∀ᶠ t in 𝓝 x, A t + 1 / 2 ∈ e.target := by
      have h4 : A x + 1 / 2 ∈ e.target := by
        rw [← hφ x, ← hcoe]; exact e.map_source hmem
      exact (hcont.add continuous_const).continuousAt.eventually_mem (e.open_target.mem_nhds h4)
    filter_upwards [h3] with t ht
    refine hmono.injective ?_
    have h5 := e.right_inv ht
    rw [hcoe] at h5
    rw [hφ t]; exact h5
  have hφφ : ∀ x, φ (φ x) = b ^ x := fun x => hmono.injective (by rw [hφ, hφ, hAb]; ring)
  refine ⟨φ, han, fun x => ?_, hφφ⟩
  -- `A ∘ φ = A + 1/2`, so `φ'` has no zero
  have h1 : HasDerivAt (fun t => A (φ t)) (deriv A (φ x) * deriv φ x) x :=
    (hA (φ x)).differentiableAt.hasDerivAt.comp x (han x).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t => A (φ t)) (deriv A x) x := by
    simp only [hφ]
    exact (hA x).differentiableAt.hasDerivAt.add_const _
  have h3 : 0 < deriv A (φ x) * deriv φ x := by rw [h1.unique h2]; exact hA' x
  exact (pos_iff_pos_of_mul_pos h3).1 (hA' _)

/-- Kneser's equation `φ(φ(x)) = e^x`. -/
theorem kneser_half_iterate_exp :
    ∃ φ : ℝ → ℝ, (∀ x, AnalyticAt ℝ φ x) ∧ (∀ x, 0 < deriv φ x) ∧ ∀ x, φ (φ x) = Real.exp x := by
  have h : Real.exp (Real.exp (-1)) < Real.exp 1 :=
    Real.exp_lt_exp.2 (Real.exp_lt_one_iff.2 (by norm_num))
  obtain ⟨φ, h1, h2, h3⟩ := exists_half_iterate h
  exact ⟨φ, h1, h2, fun x => by rw [h3, Real.exp_one_rpow]⟩

end Levenstein

#print axioms Levenstein.Base.exists_kneser_of_riemann
#print axioms Levenstein.Base.exists_kneser
#print axioms Levenstein.exists_real_abel
#print axioms Levenstein.exists_real_abel_range
#print axioms Levenstein.kneser_half_iterate_exp
