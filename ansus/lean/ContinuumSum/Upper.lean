import ShishikuraLean.ExpSickle
import ContinuumSum.Super

/-!
# Kneser's super-exponential in the upper half-plane

For every Kneser function `Φ` we find `v`, holomorphic on the unit disc, such that
`H(ζ) = E(λ^(ζ + v(e^{2πiζ})))` is the inverse of `Φ` on the upper half-plane.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Ansus

variable {b : ℝ} {p : ℂ} {Φ : ℂ → ℂ}

/-- The inverse of an injective holomorphic function is holomorphic. -/
lemma inv_differentiableAt {g R : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : DifferentiableOn ℂ g W)
    (hi : InjOn g W) (hR : ∀ w ∈ W, R (g w) = w) {w : ℂ} (hw : w ∈ W) :
    HasDerivAt R (deriv g w)⁻¹ (g w) ∧ deriv g w ≠ 0 := by
  have ha : AnalyticAt ℂ g w := hg.analyticAt (hW.mem_nhds hw)
  have hd : deriv g w ≠ 0 := Shishikura.deriv_ne_zero_of_injOn ha (hW.mem_nhds hw) hi
  have hs := ha.hasStrictDerivAt
  refine ⟨?_, hd⟩
  have h1 := (hs.to_localInverse hd).hasDerivAt
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ y in 𝓝 (g w), g (hs.localInverse g _ w hd y) = y := hs.eventually_right_inverse hd
  have h3 : hs.localInverse g _ w hd (g w) = w := (hs.eventually_left_inverse hd).self_of_nhds
  have h4 : ∀ᶠ y in 𝓝 (g w), hs.localInverse g _ w hd y ∈ W :=
    h1.continuousAt.eventually_mem (hW.mem_nhds (by rwa [h3]))
  filter_upwards [h2, h4] with y e1 e2
  nth_rw 1 [← e1]; exact hR _ e2

/-- The properties of Kneser's function that follow from its uniqueness. -/
structure Good (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) : Prop where
  K : Kneser b p Φ
  pos : ∀ z ∈ Str p, 0 < (Φ z).im
  der : ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re
  inj : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
    qq b p z = qq b p w

/-- **Kneser's function is unique up to a real constant.** -/
theorem unique_const {Ψ : ℂ → ℂ} (B : Base b p) (K : Kneser b p Φ) (KΨ : Kneser b p Ψ) :
    ∃ c : ℂ, c.im = 0 ∧ ∀ z : ℂ, |z.im| < p.im → Φ z = Ψ z + c := by
  have hd := B.im_pos
  have S := Shishikura.sickle_ex B
  have A := Shishikura.PH_isAbel B KΨ
  have A' := Shishikura.PH_isAbel B K
  obtain ⟨C, hC⟩ := Shishikura.PH_near B KΨ
  obtain ⟨C', hC'⟩ := Shishikura.PH_near' B KΨ
  obtain ⟨D, hD⟩ := Shishikura.PH_near B K
  obtain ⟨D', hD'⟩ := Shishikura.PH_near' B K
  obtain ⟨c, hc⟩ := S.unique A A'.an A'.abel (C := max (D + C) (D' + C'))
    (by
      filter_upwards [hC, hD] with z a c
      refine le_trans ?_ (le_max_left _ _)
      rw [← sub_sub_sub_cancel_right _ _ (Complex.log (z - p) / ll b p)]
      exact (norm_sub_le _ _).trans (add_le_add c a))
    (by
      filter_upwards [hC', hD'] with z a c
      refine le_trans ?_ (le_max_right _ _)
      rw [← sub_sub_sub_cancel_right _ _ (Complex.log (z - conj p) / conj (ll b p))]
      exact (norm_sub_le _ _).trans (add_le_add c a))
  have hTo : IsOpen {z : ℂ | |z.im| < p.im} := Shishikura.isOpen_TT
  have hreal : ∀ {F : ℂ → ℂ}, Kneser b p F → ∀ x : ℝ, (F x).im = 0 := by
    intro F KF x
    have := KF.symm x (by simpa using hd)
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  -- a real interior point of the sickle
  obtain ⟨x, hx1, hx2⟩ := exists_between ((abs_lt.1 (Shishikura.abs_re_lt (p := p) B)).2)
  have hx3 : |x| < ‖p‖ := abs_lt.2 ⟨by linarith [(abs_lt.1 (Shishikura.abs_re_lt (p := p) B)).1], hx2⟩
  have hU : {z : ℂ | p.re < z.re ∧ ‖z‖ < ‖p‖} ∈ 𝓝 (x : ℂ) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds
      ⟨by simpa using hx1, by
        change ‖(x:ℂ)‖ < ‖p‖
        rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  have hev : ∀ᶠ z in 𝓝 (x : ℂ), Φ z = Ψ z + c := by
    filter_upwards [hU, hTo.mem_nhds (show (x:ℂ) ∈ {z : ℂ | |z.im| < p.im} by simpa using hd)]
      with z h1 h2
    have := hc z (Shishikura.open_sub B h1)
    rwa [Shishikura.PH_eq h2, Shishikura.PH_eq h2] at this
  have hconv : Convex ℝ {z : ℂ | |z.im| < p.im} := by
    have : {z : ℂ | |z.im| < p.im} = {z | -p.im < z.im} ∩ {z | z.im < p.im} := by
      ext z; simp [abs_lt]
    rw [this]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have heq : EqOn Φ (fun z => Ψ z + c) {z : ℂ | |z.im| < p.im} :=
    (K.holo.analyticOnNhd hTo).eqOn_of_preconnected_of_eventuallyEq
      ((KΨ.holo.add_const c).analyticOnNhd hTo) hconv.isPreconnected
      (by simpa using hd) hev
  have hcim : c.im = 0 := by
    have h1 := heq (show (x:ℂ) ∈ {z : ℂ | |z.im| < p.im} by simpa using hd)
    have h2 := congrArg Complex.im h1
    simpa [hreal K x, hreal KΨ x] using h2.symm
  exact ⟨c, hcim, heq⟩

/-- All functions with the properties `Kneser` are the one that was constructed, up to a real constant. -/
theorem good (B : Base b p) (K : Kneser b p Φ) : Good b p Φ := by
  obtain ⟨Ψ, KΨ, hpos, hder, hq⟩ := Shishikura.exists_kneser_inj B
  obtain ⟨c, hcim, heq⟩ := unique_const B K KΨ
  have hd := B.im_pos
  have hTo : IsOpen {z : ℂ | |z.im| < p.im} := Shishikura.isOpen_TT
  have hSt : ∀ z ∈ Str p, |z.im| < p.im := fun z hz => by rw [abs_of_pos hz.1]; exact hz.2
  refine ⟨K, fun z hz => ?_, fun x => ?_, fun z hz w hw h => ?_⟩
  · rw [heq z (hSt z hz)]; simpa [hcim] using hpos z hz
  · have h1 : Φ =ᶠ[𝓝 (x:ℂ)] fun z => Ψ z + c :=
      eventually_of_mem (hTo.mem_nhds (by simpa using hd)) heq
    rw [h1.deriv_eq, deriv_add_const]; exact hder x
  · refine hq z hz w hw ?_
    rw [heq z (hSt z hz), heq w (hSt w hw)] at h
    simp only [mul_add, Complex.exp_add] at h
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h

/-- Every point of the upper half-plane is a value of `Φ`, up to an integer. -/
lemma cover (B : Base b p) (G : Good b p Φ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∃ z ∈ Str p, ∃ n : ℤ, Φ z = ζ + n := by
  obtain ⟨z, hz, n, hn⟩ := (Shishikura.sickle_ex B).cover (Shishikura.PH_isAbel B G.K) ζ
  have him : 0 < (Shishikura.PH b p Φ z).im := by rw [hn]; simpa using hζ
  have hz0 : 0 < z.im := by
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h | h
    · have h1 := Shishikura.conj_mem_HE hz
      have h2 : 0 < (Shishikura.PH b p Φ (conj z)).im := by
        rcases Shishikura.upper B G.K h1 (by simpa using h) with ⟨a, a'⟩ | ⟨a, a'⟩
        · rw [a']; exact G.pos _ a
        · rw [a']; simpa using G.pos _ a
      rw [Shishikura.PH_conj B G.K hz] at h2
      simp at h2; linarith
    · have h1 := Shishikura.PH_conj B G.K hz
      rw [Complex.conj_eq_iff_im.2 h] at h1
      have := Complex.conj_eq_iff_im.1 h1.symm
      linarith
  rcases Shishikura.upper B G.K hz hz0 with ⟨a, a'⟩ | ⟨a, a'⟩
  · exact ⟨z, a, n, by rw [← a', hn]⟩
  · refine ⟨lg b z, a, n - 1, ?_⟩
    rw [a'] at hn; push_cast; linear_combination hn

/-- the variable `λ^(ζ + v(e^{2πiζ}))` -/
noncomputable def XX (b : ℝ) (p : ℂ) (v : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  cexp (ll b p * (ζ + v (cexp (2 * π * I * ζ))))

theorem exists_v (B : Base b p) (G : Good b p Φ) : ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (ball 0 1) ∧
    (∀ y ∈ ball (0:ℂ) 1, 1 + 2 * π * I * y * deriv v y ≠ 0) ∧
    ∀ z ∈ Str p, XX b p v (Φ z) = chi b p z := by
  obtain ⟨u, hu, hΦ⟩ := G.K.theta
  have hW := G.K.isOpen_W
  have h0W : (0 : ℂ) ∈ WW b p := mem_insert _ _
  set g : ℂ → ℂ := fun w => w * cexp (2 * π * I * u w) with hg
  have hgd : DifferentiableOn ℂ g (WW b p) :=
    differentiableOn_id.mul ((hu.const_mul _).cexp)
  have hge : ∀ z ∈ Str p, cexp (2 * π * I * Φ z) = g (qq b p z) := by
    intro z hz
    rw [hΦ z hz, mul_add, Complex.exp_add]; rfl
  have hg0 : ∀ w, g w = 0 → w = 0 := fun w h =>
    (mul_eq_zero.1 h).resolve_right (Complex.exp_ne_zero _)
  have hcase : ∀ w ∈ WW b p, w = 0 ∨ ∃ z ∈ Str p, qq b p z = w := fun w hw => hw
  have hgi : InjOn g (WW b p) := by
    intro w hw w' hw' h
    rcases hcase w hw with rfl | ⟨z, hz, rfl⟩
    · exact (hg0 w' (by rw [← h]; simp [hg])).symm
    · rcases hcase w' hw' with rfl | ⟨z', hz', rfl⟩
      · exact hg0 _ (by rw [h]; simp [hg])
      · exact G.inj z hz z' hz' (by rw [hge z hz, hge z' hz', h])
  have hsurj : ∀ y ∈ ball (0:ℂ) 1, ∃ w ∈ WW b p, g w = y := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, h0W, by simp [hg]⟩
    have h2 : cexp (2 * π * I * (Complex.log y / (2 * π * I))) = y := by
      rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hy0]
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Complex.log y / (2 * π * I) := ⟨_, rfl⟩
    rw [← hζ] at h2
    have h3 : 0 < ζ.im := by
      have h4 : ‖y‖ = Real.exp (-(2 * π * ζ.im)) := by
        rw [← h2, Complex.norm_exp]; congr 1; simp
      rw [mem_ball_zero_iff, h4, Real.exp_lt_one_iff, neg_lt_zero] at hy
      exact (pos_iff_pos_of_mul_pos hy).1 (by positivity)
    obtain ⟨z, hz, n, hn⟩ := cover B G h3
    refine ⟨qq b p z, qq_mem_WW hz, ?_⟩
    rw [← hge z hz, hn, ← h2, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n, by ring⟩
  set R := Function.invFunOn g (WW b p) with hR
  have hRl : ∀ w ∈ WW b p, R (g w) = w := fun w hw => hgi.leftInvOn_invFunOn hw
  have hRd : ∀ y ∈ ball (0:ℂ) 1, R y ∈ WW b p ∧ g (R y) = y ∧ DifferentiableAt ℂ R y ∧
      deriv R y ≠ 0 := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hsurj y hy
    have h1 := inv_differentiableAt hW hgd hgi hRl hw
    rw [hRl w hw]
    exact ⟨hw, rfl, h1.1.differentiableAt, by rw [h1.1.deriv]; exact inv_ne_zero h1.2⟩
  have hvd : ∀ y ∈ ball (0:ℂ) 1, DifferentiableAt ℂ (fun y => - u (R y)) y := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := hRd y hy
    exact ((hu.differentiableAt (hW.mem_nhds h1)).comp y h3).neg
  refine ⟨fun y => - u (R y), fun y hy => (hvd y hy).differentiableWithinAt, fun y hy => ?_,
    fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hRd y hy
    have e1 : R =ᶠ[𝓝 y] fun y => y * cexp (2 * π * I * - u (R y)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      obtain ⟨-, a2, -, -⟩ := hRd x hx
      nth_rw 2 [← a2]
      simp only [hg]
      rw [mul_assoc, ← Complex.exp_add]
      ring_nf; simp
    have e2 := (hasDerivAt_id y).mul (((hvd y hy).hasDerivAt.const_mul (2 * π * I)).cexp)
    have e3 := (e2.congr_of_eventuallyEq e1).deriv
    intro h
    apply h4
    rw [e3]
    simp only [id]
    linear_combination cexp (2 * π * I * - u (R y)) * h
  · have h1 : cexp (2 * π * I * Φ z) = g (qq b p z) := hge z hz
    have h2 : Φ z = regularAbel b p z + u (qq b p z) := hΦ z hz
    rw [XX, h1, hRl _ (qq_mem_WW hz), h2, add_neg_cancel_right]
    change cexp (ll b p * (AA b p z / ll b p)) = _
    rw [mul_div_cancel₀ _ B.ll_ne, AA, Complex.exp_add,
      Complex.exp_log (sub_ne_zero.2 (B.ne_p_of_Str hz)), chi]

end Ansus
