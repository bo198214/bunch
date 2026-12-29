import InfiniteMatrices.MinimalNorm.Unique

/-!
# The homogeneous system has only the solution zero

An invariant function `e` of the disc is a function `G` of `y = e^{2πi Φ}`. `G` is holomorphic on `ℂ \ {0}`,
grows slower than `1/|y|` at `0` and slower than `|y|` at infinity, thus it is constant.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

/-- Liouville's theorem for functions that grow slower than `|y|`. -/
lemma liouville_lt {G : ℂ → ℂ} (hG : Differentiable ℂ G) {C θ R : ℝ} (hθ : θ < 1)
    (h : ∀ y, R ≤ ‖y‖ → ‖G y‖ ≤ C * ‖y‖ ^ θ) (y : ℂ) : G y = G 0 := by
  have hF : Differentiable ℂ (dslope G 0) := by
    rw [← differentiableOn_univ] at hG ⊢
    exact (Complex.differentiableOn_dslope univ_mem).2 hG
  have h1 : Tendsto (dslope G 0) (cocompact ℂ) (𝓝 0) := by
    have h2 : Tendsto (fun y : ℂ => C * ‖y‖ ^ (-(1 - θ)) + ‖G 0‖ * ‖y‖⁻¹) (cocompact ℂ)
        (𝓝 (C * 0 + ‖G 0‖ * 0)) :=
      (((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - θ)).comp
        (tendsto_norm_cocompact_atTop)).const_mul C).add
        ((tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop)).const_mul _)
    rw [mul_zero, mul_zero, add_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (max R 1)] with y hy
    have hy1 : 1 ≤ ‖y‖ := (le_max_right _ _).trans hy
    have hy0 : 0 < ‖y‖ := by linarith
    rw [dslope_of_ne _ (norm_pos_iff.1 hy0), slope_def_field, sub_zero, norm_div, div_eq_mul_inv]
    have h3 : ‖y‖ ^ (-(1 - θ)) = ‖y‖ ^ θ * ‖y‖⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy0]; congr 1; ring
    rw [h3, ← mul_assoc, ← add_mul]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact h y ((le_max_left _ _).trans hy))
  have h2 : dslope G 0 y = 0 := hF.apply_eq_of_tendsto_cocompact y h1
  have h3 := sub_smul_dslope G 0 y
  rw [h2, smul_zero] at h3
  exact (sub_eq_zero.1 h3.symm)

variable {b : ℝ} {p : ℂ}

section
variable (B : Base b p)
include B

omit B in
lemma Inv.star {e : ℂ → ℂ} (E : Inv b p e) : Inv b p (fun z => conj (e (conj z))) where
  an := by
    intro z hz
    have h1 : DifferentiableOn ℂ (fun z => conj (e (conj z))) (ball 0 ‖p‖) := by
      intro w hw
      have h2 : ‖conj w‖ < ‖p‖ := by simpa using hw
      have h3 := (E.an _ h2).differentiableAt.conj_conj
      rw [conj_conj] at h3
      exact h3.differentiableWithinAt
    exact h1.analyticAt (isOpen_ball.mem_nhds (by simpa using hz))
  inv := by
    intro z hz hr
    rw [← ex_conj, E.inv _ (by simpa using hz) (by simpa using hr)]

lemma EX_star {e : ℂ → ℂ} {z : ℂ} (hz : z ∈ HE p) :
    EX b p (fun z => conj (e (conj z))) (conj z) = conj (EX b p e z) := by
  unfold EX
  rw [RCLike.norm_conj]
  split_ifs with h
  · simp
  · obtain ⟨g, hg, rfl⟩ := arc_eq B hz h
    rw [lg_conj (ex_mem_EE B hg.2).1.1]
    simp only [conj_conj]

/-- **An invariant function that grows slower than `(ρ - |z|)^{-σ}` is constant.** -/
theorem const_of_inv {e : ℂ → ℂ} (E : Inv b p e) {C₀ τ : ℝ} (hτ : 0 < τ) (hτσ : τ < sig b p)
    (hC₀ : 0 ≤ C₀) (he : ∀ z, ‖z‖ < ‖p‖ → ‖e z‖ ≤ C₀ * (1 - ‖z‖ / ‖p‖) ^ (-τ)) :
    ∃ c, ∀ z, ‖z‖ < ‖p‖ → e z = c := by
  obtain ⟨Φ, K, hpos, hder, hq⟩ := exists_kneser_inj B
  have S := sickle_ex B
  have A := PH_isAbel B K
  have hπ := Real.pi_pos
  have hinj := PH_injOn B K hpos hder hq
  set Y : ℂ → ℂ := fun z => cexp (2 * π * I * PH b p Φ z) with hY
  have hYn : ∀ z, ‖Y z‖ = Real.exp (-(2 * π * (PH b p Φ z).im)) := fun z => by
    simp only [hY]; rw [norm_exp]; congr 1; simp
  -- the function `G`
  have hcov : ∀ y : ℂ, ∃ z, y ≠ 0 → z ∈ HE p ∧ Y z = y := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, fun h => absurd hy h⟩
    obtain ⟨z, hz, n, hn⟩ := S.cover A (log y / (2 * π * I))
    refine ⟨z, fun _ => ⟨hz, ?_⟩⟩
    simp only [hY]
    rw [hn, mul_add, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_add, exp_log hy, mul_comm _ (n : ℂ),
      exp_int_mul_two_pi_mul_I, mul_one]
  choose ζ hζ using hcov
  set G : ℂ → ℂ := fun y => EX b p e (ζ y) with hG
  have hGY : ∀ z ∈ HE p, G (Y z) = EX b p e z := by
    have key : ∀ z ∈ HE p, ∀ w ∈ HE p, ∀ n : ℕ, PH b p Φ w = PH b p Φ z + n →
        EX b p e w = EX b p e z := by
      intro z hz w hw n h
      cases n with
      | zero => rw [hinj hw hz (by simpa using h)]
      | succ n =>
        obtain ⟨h1, h2⟩ := step B K hpos hder hq hz hw (n := n) (by rw [h]; push_cast; ring)
        rw [h2]; exact (EX_inv B E h1).self_of_nhds
    intro z hz
    obtain ⟨h1, h2⟩ := hζ (Y z) (exp_ne_zero _)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
    have h3 : PH b p Φ (ζ (Y z)) = PH b p Φ z + n := by
      refine mul_left_cancel₀ two_pi_I_ne_zero ?_
      rw [hn]; ring
    rcases Int.le_total 0 n with h4 | h4
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h4
      exact key z hz _ h1 m (by simpa using h3)
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h4)
      refine (key _ h1 z hz m ?_).symm
      have : (n : ℂ) = -(m : ℂ) := by
        have : n = -(m : ℤ) := by omega
        rw [this]; push_cast; rfl
      rw [h3, this]; ring
  have hYan : ∀ z ∈ HE p, AnalyticAt ℂ Y z := fun z hz => (analyticAt_const.mul (A.an z hz)).cexp
  have hEan := EX_an B E
  have hYnc : ∀ z ∈ HE p, ¬ ∀ᶠ w in 𝓝 z, Y w = Y z := by
    intro z hz h
    have h1 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hYan analyticOnNhd_const S.conn hz h
    have := S.p_end
    obtain ⟨w, hw, hw'⟩ := ((A.top.eventually_gt_atTop (PH b p Φ z).im).and
      self_mem_nhdsWithin).exists
    have h2 := congrArg norm (h1 hw')
    simp only at h2
    rw [hYn, hYn, Real.exp_eq_exp] at h2
    nlinarith
  have hGd : ∀ y, y ≠ 0 → DifferentiableAt ℂ G y := by
    have onG : ∀ g ∈ GE p, DifferentiableAt ℂ G (Y g) := by
      intro g hg
      have hgH := S.sub hg
      refine factor (hYan g hgH) (hEan g hgH) ?_ (hYnc g hgH)
      filter_upwards [S.glue g hg, A.abel g hg, EX_inv B E hg] with z h1 h2 h3
      rcases h1 with h1 | h1
      · exact hGY z h1
      · have : Y (ex b z) = Y z := by
          simp only [hY]; rw [h2, mul_add, exp_add, mul_one, exp_two_pi_mul_I, mul_one]
        rw [← this, hGY _ h1, h3]
    intro y hy
    obtain ⟨hz, h1⟩ := hζ y hy
    rw [← h1]
    rcases S.bdry _ hz with h | h | ⟨g, hg, h⟩
    · refine factor (hYan _ hz) (hEan _ hz) ?_ (hYnc _ hz)
      filter_upwards [h] with z h2 using hGY z h2
    · exact onG _ h
    · have : Y (ex b g) = Y g := by
        simp only [hY]
        rw [(A.abel g hg).self_of_nhds, mul_add, exp_add, mul_one, exp_two_pi_mul_I, mul_one]
      rw [← h, this]; exact onG g hg
  -- growth at `0`
  set θ := τ / sig b p with hθ
  have hσ := sig_pos B
  have hθ1 : θ < 1 := (div_lt_one hσ).2 hτσ
  obtain ⟨C₁, h1⟩ := growth_p B K E hτ hC₀ he
  obtain ⟨M₁, h1⟩ := near_of_im B K h1
  have hY1 : ∀ z, ∀ M : ℝ, ‖Y z‖ ≤ Real.exp (-(2 * π * M)) ↔ M ≤ (PH b p Φ z).im := by
    intro z M
    rw [hYn, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_iff_right₀ (by positivity)
  have hG0 : ∀ y, y ≠ 0 → ‖y‖ ≤ Real.exp (-(2 * π * M₁)) → ‖G y‖ ≤ C₁ * ‖y‖ ^ (-θ) := by
    intro y hy h2
    obtain ⟨hz, h3⟩ := hζ y hy
    have h4 := h1 (ζ y) hz ((hY1 _ _).1 (by rw [h3]; exact h2))
    change ‖G y‖ ≤ C₁ * ‖Y (ζ y)‖ ^ (-θ) at h4
    rwa [h3] at h4
  -- growth at infinity
  obtain ⟨C₂, h2⟩ := growth_p B K (Inv.star E) hτ hC₀ (fun z hz => by
    rw [RCLike.norm_conj]
    simpa using he (conj z) (by simpa using hz))
  obtain ⟨M₂, h2⟩ := near_of_im B K h2
  have hGi : ∀ y, Real.exp (2 * π * M₂) ≤ ‖y‖ → ‖G y‖ ≤ C₂ * ‖y‖ ^ θ := by
    intro y h3
    have hy : y ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h3)
    obtain ⟨hz, h4⟩ := hζ y hy
    have h8 : ‖y‖ = Real.exp (-(2 * π * (PH b p Φ (ζ y)).im)) := by rw [← hYn, h4]
    have h5 : M₂ ≤ (PH b p Φ (conj (ζ y))).im := by
      rw [h8, Real.exp_le_exp, ← mul_neg] at h3
      rw [PH_conj B K hz, conj_im]
      exact le_of_mul_le_mul_left h3 (by positivity)
    have h6 := h2 _ (conj_mem_HE hz) h5
    rw [EX_star B hz, RCLike.norm_conj] at h6
    have h7 : ‖Y (conj (ζ y))‖ = ‖y‖⁻¹ := by
      rw [hYn, PH_conj B K hz, conj_im, h8, ← Real.exp_neg]; congr 1; ring
    change ‖G y‖ ≤ C₂ * ‖Y (conj (ζ y))‖ ^ (-θ) at h6
    rwa [h7, Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), neg_neg] at h6
  -- `0` is a removable singularity
  have hlo : (fun y => G y - G 0) =o[𝓝[≠] 0] fun y : ℂ => (y - 0)⁻¹ := by
    have h3 : Tendsto (fun y : ℂ => |C₁| * ‖y‖ ^ (1 - θ) + ‖G 0‖ * ‖y‖) (𝓝[≠] 0) (𝓝 0) := by
      have : ContinuousAt (fun y : ℂ => |C₁| * ‖y‖ ^ (1 - θ) + ‖G 0‖ * ‖y‖) 0 :=
        (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const
          (Or.inr (by linarith)))).add (continuousAt_const.mul continuous_norm.continuousAt)
      have h4 := this.tendsto
      simp only [norm_zero, mul_zero, add_zero, Real.zero_rpow (by linarith : 1 - θ ≠ 0)] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have h5 : ∀ᶠ y : ℂ in 𝓝 0, ‖y‖ ≤ Real.exp (-(2 * π * M₁)) := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (Real.exp_pos (-(2 * π * M₁)))] with y hy
      simpa using hy
    filter_upwards [h3.eventually (gt_mem_nhds hε), h5.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y a1 a2 hy
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [sub_zero, norm_inv, ← div_eq_mul_inv, le_div_iff₀ hy0]
    refine le_trans ?_ a1.le
    have h6 : ‖y‖ ^ (1 - θ) = ‖y‖ ^ (-θ) * ‖y‖ := by
      rw [sub_eq_neg_add, Real.rpow_add hy0, Real.rpow_one]
    rw [h6, ← mul_assoc, ← add_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (hG0 y hy a2).trans ?_
    gcongr; exact le_abs_self _
  have hG2 := differentiableOn_update_limUnder_of_isLittleO (s := univ) univ_mem
    (fun y hy => (hGd y hy.2).differentiableWithinAt) hlo
  rw [differentiableOn_univ] at hG2
  set c := limUnder (𝓝[≠] (0 : ℂ)) G with hc
  have hconst : ∀ y, y ≠ 0 → G y = c := by
    intro y hy
    have := liouville_lt hG2 (C := C₂) (R := Real.exp (2 * π * M₂)) hθ1 (fun y hy => by
      have hy0 : y ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hy)
      rw [Function.update_of_ne hy0]; exact hGi y hy) y
    rwa [Function.update_of_ne hy, Function.update_self] at this
  -- back to `e`
  refine ⟨c, fun z hz => ?_⟩
  have ha := abs_lt.1 (abs_re_lt B)
  set x : ℝ := (p.re + ‖p‖) / 2 with hx
  have hx1 : ‖(x : ℂ)‖ < ‖p‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  have hev : e =ᶠ[𝓝 (x : ℂ)] fun _ => c := by
    have e1 : ∀ᶠ w : ℂ in 𝓝 (x : ℂ), p.re < w.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (show p.re < ((x : ℝ) : ℂ).re by
        rw [ofReal_re]; linarith [ha.2])
    filter_upwards [e1, (isOpen_lt continuous_norm continuous_const).mem_nhds hx1] with w h3 h4
    have h4 : ‖w‖ < ‖p‖ := h4
    have h5 := hGY w (open_sub B ⟨h3, h4⟩)
    rw [hconst _ (exp_ne_zero _), EX, ite_eq_left h4] at h5
    exact h5.symm
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w hw => E.an w (by simpa using hw)) analyticOnNhd_const
    (convex_ball (0 : ℂ) ‖p‖).isPreconnected (by simpa using hx1) hev (by simpa using hz)

/-- the disc to the left of the line -/
lemma convex_left : Convex ℝ {z : ℂ | ‖z‖ < ‖p‖ ∧ z.re < p.re} := by
  have : {z : ℂ | ‖z‖ < ‖p‖ ∧ z.re < p.re} = ball 0 ‖p‖ ∩ {z | z.re < p.re} := by ext z; simp
  rw [this]
  exact (convex_ball _ _).inter (convex_halfSpace_re_lt _)

/-- The point `w₀` of the article; it may also be complex. -/
lemma pt_of {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) : Pt (ex b) ‖p‖ w₀ :=
  ⟨rho_pos B, ex_an w₀, hw, (norm_ex_lt B).2 hr⟩

/-- The linear system is equivalent to the functional equation. -/
theorem system_iff {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) {β : ℝ} {c : ℕ → ℂ}
    (hc : MemH ‖p‖ β c) {R : ℂ → ℂ} (hR : ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → AnalyticAt ℂ R z) :
    (∀ n, Lam (ex b) w₀ c n = tc R w₀ n) ↔
      ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → ev c (ex b z) - ev c z = R z := by
  have hρ := rho_pos B
  have hL : AnalyticOnNhd ℂ (fun z => ev c (ex b z) - ev c z) {z : ℂ | ‖z‖ < ‖p‖ ∧ z.re < p.re} :=
    fun z hz => ((pt_of B hz.1 hz.2).an_comp hc).sub (ev_an hρ hc hz.1)
  have hR' : AnalyticOnNhd ℂ R {z : ℂ | ‖z‖ < ‖p‖ ∧ z.re < p.re} := fun z hz => hR z hz.1 hz.2
  constructor
  · intro h z h1 h2
    have h3 : ∀ᶠ z in 𝓝 w₀, (ev c (ex b z) - ev c z) - R z = 0 := by
      refine eventually_zero_of_tc ((hL w₀ ⟨hw, hr⟩).sub (hR' w₀ ⟨hw, hr⟩)) fun n => ?_
      rw [tc_sub (hL w₀ ⟨hw, hr⟩) (hR' w₀ ⟨hw, hr⟩)]
      exact sub_eq_zero.2 (h n)
    exact hL.eqOn_of_preconnected_of_eventuallyEq hR' (convex_left B).isPreconnected ⟨hw, hr⟩
      (h3.mono fun z hz => sub_eq_zero.1 hz) ⟨h1, h2⟩
  · intro h n
    refine tc_congr ?_ n
    have h1 : ∀ᶠ z : ℂ in 𝓝 w₀, ‖z‖ < ‖p‖ := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
    have h2 : ∀ᶠ z : ℂ in 𝓝 w₀, z.re < p.re := (isOpen_lt continuous_re continuous_const).mem_nhds hr
    filter_upwards [h1, h2] with z a c using h z a c

/-- **Uniqueness**: the homogeneous system has only the solution `0` in `H_β`, `β > 1/2 - σ`. -/
theorem unique_zero {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) {β : ℝ} (hβ : 1 / 2 - sig b p < β)
    {c : ℕ → ℂ} (hc : MemH ‖p‖ β c) (h : ∀ n, Lam (ex b) w₀ c n = 0) : c = 0 := by
  have hρ := rho_pos B
  have hσ := sig_pos B
  have h1 := (system_iff B hw hr hc (R := fun _ => 0) fun z _ _ => analyticAt_const).1
    (fun n => by rw [h n]; simp [tc, iteratedDeriv_const])
  have E : Inv b p (ev c) := ⟨fun z hz => ev_an hρ hc hz, fun z h2 h3 => sub_eq_zero.1 (h1 z h2 h3)⟩
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ, max (1 / 2 - β) 0 < τ ∧ τ < sig b p :=
    exists_between (max_lt (by linarith) hσ)
  have hτ0 := (le_max_right _ _).trans_lt hτ
  obtain ⟨C, hC, hb⟩ := ev_bound (β := β) hρ hτ0 ((le_max_left _ _).trans_lt hτ)
  obtain ⟨d, hd⟩ := const_of_inv B E hτ0 hτσ (mul_nonneg hC (nrm_nonneg ‖p‖ β c)) fun z hz => by
    obtain ⟨a1, a2⟩ := hb c hc ‖z‖ (norm_nonneg z) hz
    exact (norm_ev_le a1).trans a2
  ext m
  rw [← tc_ev hρ hc m]
  cases m with
  | zero =>
    rw [tc_ev hρ hc, hc.1]; rfl
  | succ m =>
    rw [tc_congr (g := fun _ => d) ?_ (m + 1)]
    · simp [tc, iteratedDeriv_const]
    · filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz using hd z (by simpa using hz)

end
end InfMat
