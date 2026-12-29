import InfiniteMatrices.MinimalNorm.NearP
import InfiniteMatrices.Julia.Deriv

/-!
# The solution `J = 1/Φ'` of Julia's equation that belongs to Kneser's function

* `JJ b p Φ = 1/Φ'` on the disc (`J` in the article), `JJ_julia`: Julia's equation.
* `near_J`: near `p` it is the sum of a function that is holomorphic at `p` and a function `O(|z-p|^{1+σ})`, and
  `|J(z)| ≥ c |z-p|`.
* `coeff_J`: its coefficients are `O(ρ^{-m} m^{-σ-2})`.
* `JJ_lower`: `|J(z)| ≥ c |z-p| |z-p̄|` on the disc.

This is Lemma 1 of the article.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

variable {b : ℝ} {p : ℂ}

/-- `J = 1/Φ'` -/
noncomputable def JJ (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (z : ℂ) : ℂ := (deriv (PS b p Φ) z)⁻¹

section
variable (B : Base b p)
include B

lemma JJ_an {Φ : ℂ → ℂ} (K : Kneser b p Φ) : AnalyticOnNhd ℂ (JJ b p Φ) (DD p) := fun z hz =>
  (PS_an B K z hz).deriv.inv (PS_deriv_ne B K hz)

lemma JJ_ne {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) : JJ b p Φ z ≠ 0 :=
  inv_ne_zero (PS_deriv_ne B K hz)

lemma JJ_julia {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) (h : z.re < p.re) :
    JJ b p Φ (ex b z) = deriv (ex b) z * JJ b p Φ z := by
  have h1 := PS_deriv_abel B K h
  have h2 := PS_deriv_ne B K hz
  have h3 := PS_deriv_ne B K (ex_mem_DD B h)
  rw [JJ, JJ]
  field_simp
  rw [← h1]

lemma JJ_conj {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ DD p) :
    JJ b p Φ (conj z) = conj (JJ b p Φ z) := by
  -- first in the open disc, then by continuity
  have key : ∀ w, ‖w‖ < ‖p‖ → JJ b p Φ (conj w) = conj (JJ b p Φ w) := by
    intro w hw
    have h1 : PS b p Φ =ᶠ[𝓝 w] fun v => conj (PS b p Φ (conj v)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
      rw [PS_conj B K (mem_DD_of_lt hv), conj_conj]
    have h2 : (fun v => conj (PS b p Φ (conj v))) = conj ∘ PS b p Φ ∘ conj := rfl
    rw [JJ, JJ, h1.deriv_eq, h2, deriv_conj_conj, map_inv₀]; simp
  have hc1 : ContinuousAt (fun w => JJ b p Φ (conj w)) z :=
    (JJ_an B K _ (conj_mem_DD hz)).continuousAt.comp continuous_conj.continuousAt
  have hc2 : ContinuousAt (fun w => conj (JJ b p Φ w)) z :=
    continuous_conj.continuousAt.comp (JJ_an B K _ hz).continuousAt
  have hcl : z ∈ closure (ball (0 : ℂ) ‖p‖) := by
    rw [closure_ball _ (rho_pos B).ne']; simpa using hz.1
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have e : (fun w => conj (JJ b p Φ w)) =ᶠ[𝓝[ball (0 : ℂ) ‖p‖] z] fun w => JJ b p Φ (conj w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw using (key w (by simpa using hw)).symm
  exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' e)

theorem near_J {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ h g : ℂ → ℂ, ∃ r₀ > 0, ∃ C, ∃ c > 0, AnalyticAt ℂ h p ∧
    DifferentiableOn ℂ g (NN p r₀) ∧ (∀ w ∈ NN p r₀, ‖g w‖ ≤ C * ‖w - p‖ ^ (sig b p + 1)) ∧
    ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → JJ b p Φ w = h w + g w ∧ c * ‖w - p‖ ≤ ‖JJ b p Φ w‖ := by
  obtain ⟨u, hu, C₀, hC₀, hf⟩ := near_form B K
  have hl : 0 < ‖ll b p‖ := norm_pos_iff.2 B.ll_ne
  -- the factor `E(y) = 1 / (1 + 2πi y u'(y))`
  set E : ℂ → ℂ := fun y => (1 + 2 * π * I * y * deriv u y)⁻¹ with hE
  have hv : AnalyticAt ℂ (fun y => 1 + 2 * π * I * y * deriv u y) 0 :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_id).mul hu.deriv)
  have hEan : AnalyticAt ℂ E 0 := hv.inv (by simp)
  have hE0 : E 0 = 1 := by simp [hE]
  obtain ⟨c₁, hc₁⟩ := hEan.differentiableAt.isBigO_sub.bound
  have hEh : ∀ᶠ y in 𝓝 (0 : ℂ), 1 / 2 < ‖E y‖ :=
    hEan.continuousAt.norm.eventually (lt_mem_nhds (show 1 / 2 < ‖E 0‖ by rw [hE0]; norm_num))
  obtain ⟨η, hη, hηE⟩ := Metric.eventually_nhds_iff.1
    ((hc₁.and hEh).and hEan.eventually_analyticAt)
  obtain ⟨r₁, hr₁, hN, hform⟩ := hf η hη
  -- the factor `H`
  set D : ℂ → ℂ := fun w => 1 + (w - p) * deriv (GG b p) w with hD
  have hGan : ∀ w ∈ HH, AnalyticAt ℂ (GG b p) w := fun w hw => B.GG_diffOn.analyticAt (isOpen_HH.mem_nhds hw)
  have hDan : ∀ w ∈ HH, AnalyticAt ℂ D w := fun w hw =>
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul (hGan w hw).deriv)
  have hD1 : D p = 1 := by simp [hD]
  have hDc := (hDan p B.p_mem).continuousAt.norm
  obtain ⟨r₂, hr₂, hr₂D⟩ := Metric.eventually_nhds_iff.1
    ((hDc.eventually (lt_mem_nhds (show 1 / 2 < ‖D p‖ by rw [hD1]; norm_num))).and
      (hDc.eventually (gt_mem_nhds (show ‖D p‖ < 2 by rw [hD1]; norm_num))))
  set H : ℂ → ℂ := fun w => ll b p * (w - p) * (D w)⁻¹ with hH
  have hHan : ∀ w ∈ HH, D w ≠ 0 → AnalyticAt ℂ H w := fun w hw h =>
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).mul ((hDan w hw).inv h)
  set r₀ := min r₁ r₂ with hr₀
  have hDw : ∀ w, ‖w - p‖ < r₀ → 1 / 2 < ‖D w‖ ∧ ‖D w‖ < 2 := fun w hw =>
    hr₂D (by rw [dist_eq_norm]; exact hw.trans_le (min_le_right _ _))
  have hDn : ∀ w, ‖w - p‖ < r₀ → D w ≠ 0 := fun w hw => norm_pos_iff.1 (by linarith [(hDw w hw).1])
  have hHn : ∀ w, ‖H w‖ = ‖ll b p‖ * ‖w - p‖ * ‖D w‖⁻¹ := fun w => by rw [hH, norm_mul, norm_mul, norm_inv]
  have hsub : ∀ w ∈ NN p r₀, w ∈ NN p r₁ := fun w hw => ⟨hw.1.trans_le (min_le_left _ _), hw.2⟩
  have hEY : ∀ w ∈ NN p r₀, (‖E (YF b p w) - 1‖ ≤ c₁ * ‖YF b p w‖ ∧ 1 / 2 < ‖E (YF b p w)‖) ∧
      AnalyticAt ℂ E (YF b p w) := fun w hw => by
    have := hηE (by rw [dist_zero_right]; exact (hN w (hsub w hw)).2.2.2.2.2)
    rwa [hE0, sub_zero] at this
  have hform2 : ∀ w, ‖w‖ < ‖p‖ → ‖w - p‖ < r₀ → JJ b p Φ w = H w * E (YF b p w) := by
    intro w hw hwr
    have hwN : w ∈ NN p r₁ := ⟨hwr.trans_le (min_le_left _ _), Or.inl (re_pos_of_norm_lt hw)⟩
    obtain ⟨h1, -, -, h2, -⟩ := hN w hwN
    have hwp : w - p ≠ 0 := sub_ne_zero.2 (mem_DD_of_lt hw).2.1
    have d1 : HasDerivAt (NF b p) ((w - p)⁻¹ + deriv (GG b p) w) w :=
      ((deriv_logD B.p_ne hwN.2).sub_const _).add (hGan w h1).differentiableAt.hasDerivAt
    have d2 := ((d1.div_const (ll b p)).const_mul (2 * π * I)).cexp
    have d3 := (d1.div_const (ll b p)).add (h2.hasDerivAt.comp w d2)
    have e : PS b p Φ =ᶠ[𝓝 w] fun v => NF b p v / ll b p + u (YF b p v) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw,
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds
          (show ‖w - p‖ < r₁ from hwN.1)] with v a c using hform v a c
    have d4 : deriv (PS b p Φ) w = ((w - p)⁻¹ + deriv (GG b p) w) / ll b p *
        (1 + 2 * π * I * YF b p w * deriv u (YF b p w)) := by
      rw [e.deriv_eq]
      refine (HasDerivAt.deriv d3).trans ?_
      change _ + deriv u (YF b p w) * (YF b p w * _) = _
      ring
    have e2 : (w - p)⁻¹ + deriv (GG b p) w = D w * (w - p)⁻¹ := by
      simp only [hD]; field_simp
    rw [JJ, d4, e2]
    simp only [hH, hE, mul_inv, inv_div, inv_inv, div_eq_mul_inv]
    ring
  have hc₁0 : ∀ w ∈ NN p r₀, 0 ≤ c₁ := fun w hw =>
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hEY w hw).1.1) (norm_pos_iff.2 (exp_ne_zero _))
  refine ⟨H, fun w => H w * (E (YF b p w) - 1), r₀, lt_min hr₁ hr₂, 2 * ‖ll b p‖ * (c₁ * C₀), ‖ll b p‖ / 4,
    by positivity, hHan p B.p_mem (by rw [hD1]; exact one_ne_zero), ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h1, -, h2, -⟩ := hN w (hsub w hw)
    exact ((hHan w h1 (hDn w hw.1)).differentiableAt.mul
      (((hEY w hw).2.differentiableAt.comp w h2).sub_const _)).differentiableWithinAt
  · intro w hw
    have hne : w - p ≠ 0 := fun h => by
      have h2 := hw.2
      rw [sub_eq_zero.1 h, div_self B.p_ne, sub_self] at h2
      exact slitPlane_ne_zero h2 rfl
    have hd : 0 < ‖w - p‖ := norm_pos_iff.2 hne
    have hc0 := hc₁0 w hw
    obtain ⟨h1, h2⟩ := hDw w hw.1
    have h3 : ‖D w‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h4 := (hN w (hsub w hw)).2.2.2.2.1
    rw [norm_mul, hHn]
    calc _ ≤ ‖ll b p‖ * ‖w - p‖ * 2 * (c₁ * (C₀ * ‖w - p‖ ^ sig b p)) := by
          gcongr; exact (hEY w hw).1.1.trans (by gcongr)
      _ = _ := by rw [Real.rpow_add hd, Real.rpow_one]; ring
  · intro w hw hwr
    have hwN : w ∈ NN p r₀ := ⟨hwr, Or.inl (re_pos_of_norm_lt hw)⟩
    refine ⟨by rw [hform2 w hw hwr]; ring, ?_⟩
    obtain ⟨h1, h2⟩ := hDw w hwr
    have h3 : 1 / 2 ≤ ‖D w‖⁻¹ := by
      rw [one_div, inv_le_inv₀ two_pos (by linarith)]; exact h2.le
    rw [hform2 w hw hwr, norm_mul, hHn]
    calc ‖ll b p‖ / 4 * ‖w - p‖ = ‖ll b p‖ * ‖w - p‖ * (1 / 2) * (1 / 2) := by ring
      _ ≤ _ := by gcongr; exact (hEY w hwN).1.2.le

/-- The coefficients of `J` are `O(ρ^{-m} m^{-σ-2})`. -/
theorem coeff_J {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ C, ∀ m : ℕ, 1 ≤ m →
    ‖tc (JJ b p Φ) 0 m‖ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-(sig b p + 1) - 1) := by
  obtain ⟨h, g, r₀, hr₀, C, c, -, h1, h2, h3, h4⟩ := near_J B K
  exact coeff_of_near B (by linarith [sig_pos B]) (JJ_an B K) (JJ_conj B K)
    ⟨h, g, r₀, hr₀, C, h1, h2, h3, fun w a d => (h4 w a d).1⟩

/-- `J` vanishes at most of the first order at `p` and `p̄`. -/
theorem JJ_lower {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ c > 0, ∀ z, ‖z‖ < ‖p‖ →
    c * (‖z - p‖ * ‖z - conj p‖) ≤ ‖JJ b p Φ z‖ := by
  obtain ⟨h, g, ε, hε, C, c, hc, -, -, -, h4⟩ := near_J B K
  have hρ := rho_pos B
  set T : Set ℂ := closedBall 0 ‖p‖ \ (ball p ε ∪ ball (conj p) ε) with hT
  have hTc : IsCompact T := (isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)
  have hTD : T ⊆ DD p := fun z hz => ⟨by simpa using hz.1,
    fun h => hz.2 (Or.inl (by rw [h]; exact mem_ball_self hε)),
    fun h => hz.2 (Or.inr (by rw [h]; exact mem_ball_self hε))⟩
  obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn (f := deriv (PS b p Φ)) fun z hz =>
    (PS_an B K z (hTD hz)).deriv.continuousAt.continuousWithinAt
  refine ⟨min (c / (2 * ‖p‖)) ((|M| + 1)⁻¹ / (2 * ‖p‖ * (2 * ‖p‖))), by positivity, fun z hz => ?_⟩
  have a1 : ‖z - p‖ ≤ 2 * ‖p‖ := by linarith [norm_sub_le z p]
  have a2 : ‖z - conj p‖ ≤ 2 * ‖p‖ := by
    have := norm_sub_le z (conj p); rw [RCLike.norm_conj] at this; linarith
  by_cases h1 : ‖z - p‖ < ε
  · refine le_trans ?_ (h4 z hz h1).2
    calc _ ≤ c / (2 * ‖p‖) * (‖z - p‖ * (2 * ‖p‖)) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  by_cases h2 : ‖z - conj p‖ < ε
  · have e2 : ‖conj z - p‖ = ‖z - conj p‖ := by
      rw [← RCLike.norm_conj, map_sub, conj_conj]
    have h5 := (h4 (conj z) (by simpa using hz) (by rw [e2]; exact h2)).2
    rw [JJ_conj B K (mem_DD_of_lt hz), RCLike.norm_conj, e2] at h5
    refine le_trans ?_ h5
    calc _ ≤ c / (2 * ‖p‖) * (2 * ‖p‖ * ‖z - conj p‖) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  · have hzT : z ∈ T := ⟨by simpa using hz.le, by
      rintro (h | h)
      · exact h1 (by simpa [dist_eq_norm] using h)
      · exact h2 (by simpa [dist_eq_norm] using h)⟩
    have h3 : (|M| + 1)⁻¹ ≤ ‖JJ b p Φ z‖ := by
      rw [JJ, norm_inv]
      have := norm_pos_iff.2 (PS_deriv_ne B K (mem_DD_of_lt hz))
      gcongr
      linarith [hM z hzT, le_abs_self M]
    refine le_trans ?_ h3
    calc _ ≤ (|M| + 1)⁻¹ / (2 * ‖p‖ * (2 * ‖p‖)) * (2 * ‖p‖ * (2 * ‖p‖)) := by
          gcongr; exact min_le_right _ _
      _ = _ := by field_simp

end
end InfMat
