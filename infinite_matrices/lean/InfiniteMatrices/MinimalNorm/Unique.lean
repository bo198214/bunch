import InfiniteMatrices.MinimalNorm.Factor
import InfiniteMatrices.MinimalNorm.Space

/-!
# Uniqueness

Theorem 3 of the article: a power series `e` in the space `H_β`, `β > 1/2 - σ`, with `e(b^z) = e(z)` is zero.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

variable {b : ℝ} {p : ℂ}

/-- the function `e` of the disc, continued to a neighborhood of `HE p` by `e(b^z) = e(z)` -/
noncomputable def EX (b : ℝ) (p : ℂ) (e : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ < ‖p‖ then e z else e (lg b z)

/-- `e` is holomorphic in the disc and invariant under `b^z`. -/
structure Inv (b : ℝ) (p : ℂ) (e : ℂ → ℂ) : Prop where
  an : ∀ z, ‖z‖ < ‖p‖ → AnalyticAt ℂ e z
  inv : ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → e (ex b z) = e z

section
variable (B : Base b p)
include B

lemma EX_eq' {e : ℂ → ℂ} (E : Inv b p e) {z : ℂ} (hz : z ∈ slitPlane) (h : ‖lg b z‖ < ‖p‖) :
    EX b p e z = e (lg b z) := by
  unfold EX
  split_ifs with h1
  · have h2 := B.ex_lg (slitPlane_ne_zero hz)
    have h3 : (lg b z).re < p.re := by rw [← norm_ex_lt B, h2]; exact h1
    have := E.inv _ h h3
    rwa [h2] at this
  · rfl

/-- a point of `HE p` on the circle is the image of a point of the line -/
lemma arc_eq {z : ℂ} (hz : z ∈ HE p) (h : ¬ ‖z‖ < ‖p‖) : ∃ g ∈ GE p, ex b g = z := by
  have hn : ‖z‖ = ‖p‖ := le_antisymm hz.2.1 (not_lt.1 h)
  have hρ := rho_pos B
  rcases (sickle_ex B).bdry z hz with h1 | h1 | h1
  · exfalso
    have ht : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * z) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * z := by fun_prop
      have h2 := this.tendsto 0
      simp only [add_zero, ofReal_one, one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := ((ht.eventually h1).and self_mem_nhdsWithin).exists
    have h4 := h2.2.1
    have ht0 : 0 < t := h3
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith), hn] at h4
    nlinarith
  · exact absurd (norm_lt_of_GE B h1) h
  · exact h1

lemma isOpen_lgset : IsOpen {z : ℂ | z ∈ slitPlane ∧ ‖lg b z‖ < ‖p‖} := by
  have h : ContinuousOn (fun z => ‖lg b z‖) slitPlane := fun z hz =>
    (B.lg_diff hz).continuousAt.norm.continuousWithinAt
  exact h.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

lemma EX_an {e : ℂ → ℂ} (E : Inv b p e) : AnalyticOnNhd ℂ (EX b p e) (HE p) := by
  intro z hz
  by_cases h : ‖z‖ < ‖p‖
  · refine (E.an z h).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with w hw
    exact (ite_eq_left hw).symm
  · obtain ⟨g, hg, rfl⟩ := arc_eq B hz h
    obtain ⟨h1, h2⟩ := ex_mem_EE B hg.2
    have h3 : ex b g ∈ {z : ℂ | z ∈ slitPlane ∧ ‖lg b z‖ < ‖p‖} :=
      ⟨h1.1, by rw [h2]; exact norm_lt_of_GE B hg⟩
    have h4 : DifferentiableOn ℂ (fun z => e (lg b z)) {z : ℂ | z ∈ slitPlane ∧ ‖lg b z‖ < ‖p‖} :=
      fun w hw => ((E.an _ hw.2).differentiableAt.comp w (B.lg_diff hw.1)).differentiableWithinAt
    refine (h4.analyticAt ((isOpen_lgset B).mem_nhds h3)).congr ?_
    filter_upwards [(isOpen_lgset B).mem_nhds h3] with w hw using (EX_eq' B E hw.1 hw.2).symm

/-- invariance near the line -/
lemma EX_inv {e : ℂ → ℂ} (E : Inv b p e) {g : ℂ} (hg : g ∈ GE p) :
    ∀ᶠ z in 𝓝 g, EX b p e (ex b z) = EX b p e z := by
  filter_upwards [isOpen_TT.mem_nhds hg.2,
    (isOpen_lt continuous_norm continuous_const).mem_nhds (norm_lt_of_GE B hg)] with z h1 h2
  obtain ⟨h3, h4⟩ := ex_mem_EE B h1
  have h2 : ‖z‖ < ‖p‖ := h2
  rw [EX_eq' B E h3.1 (by rw [h4]; exact h2), h4]
  exact (ite_eq_left h2).symm

/-! ### Geometry near `p` -/

omit B in
lemma norm_gap {ω : ℂ} {m d : ℝ} (hρ : 0 < ‖p‖) (hd : 0 ≤ m * d) (h1 : m * d ≤ -(ω * conj p).re)
    (h2 : ‖ω‖ ^ 2 ≤ m * d) : m * d / (2 * ‖p‖) ≤ ‖p‖ - ‖p + ω‖ := by
  have e : ‖p + ω‖ ^ 2 = ‖p‖ ^ 2 + 2 * (ω * conj p).re + ‖ω‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, norm_sq_eq]; simp; ring
  have h3 : ‖p + ω‖ ≤ ‖p‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (p + ω)]

omit B in
/-- elementary inequality for the two cases in `geom` -/
lemma geom_alg {s T d ρ a q : ℝ} (hρ : 0 < ρ) (hq : 0 < q) (hqρ : q ≤ ρ) (ha : |a| ≤ ρ) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hA : d * ρ ≤ |s| + |T|) (h3 : s * a + T * q ≤ 0) :
    q / 4 * d ≤ s ∨ q * (d * ρ) / 2 ≤ s * a - T * q := by
  by_cases hc : q / 4 * d ≤ s
  · exact Or.inl hc
  right
  rw [not_le] at hc
  rw [abs_of_nonneg hs] at hA
  have hdρ : 0 ≤ d * ρ := by positivity
  have hT1 : 3 / 4 * (d * ρ) ≤ |T| := by nlinarith
  have hsa : |s * a| ≤ q / 4 * (d * ρ) := by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |a| ≤ q / 4 * d * ρ := by gcongr
      _ = _ := by ring
  have hsa' := abs_le.1 hsa
  have h7 : 0 ≤ q * (d * ρ) := by positivity
  have hT2 : T ≤ 0 := by
    by_contra hT0
    rw [not_le] at hT0
    rw [abs_of_pos hT0] at hT1
    have h5 : 3 / 4 * (d * ρ) * q ≤ T * q := by gcongr
    have h6 : 0 < T * q := by positivity
    linarith
  rw [abs_of_nonpos hT2] at hT1
  have : 3 / 4 * (d * ρ) * q ≤ -T * q := by gcongr
  linarith

/-- the case where `z` is near the circle and `log_b z` near the line -/
lemma geom_log : ∃ m₂ > 0, ∀ᶠ z in 𝓝 p,
    p.im * (‖z - p‖ * ‖p‖) / 2 ≤
      -((z - p) * conj p).re * p.re - ((z - p) * conj p).im * p.im →
    m₂ * ‖z - p‖ / (2 * ‖p‖) ≤ ‖p‖ - ‖lg b z‖ := by
  have hρ := rho_pos B
  have hq := B.im_pos
  have hL := B.L_pos
  have hder : HasDerivAt (lg b) (p * Real.log b)⁻¹ p := by
    have := (hasDerivAt_log (slit_of_HH B.p_mem)).div_const (Real.log b : ℂ)
    refine this.congr_deriv ?_
    rw [mul_inv, div_eq_mul_inv]
  have hm₂0 : 0 < p.im / (4 * Real.log b * ‖p‖) := by positivity
  have hε0 : 0 < p.im / (4 * Real.log b * ‖p‖) / ‖p‖ := by positivity
  have hlo := (hasDerivAt_iff_isLittleO.1 hder).bound hε0
  rw [B.lg_p] at hlo
  have hN0 : 0 < ‖(p * Real.log b)⁻¹‖ + p.im / (4 * Real.log b * ‖p‖) / ‖p‖ := by positivity
  refine ⟨p.im / (4 * Real.log b * ‖p‖), hm₂0, ?_⟩
  have hpn : (p * conj p : ℂ) = ((‖p‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have e2 : ∀ ζ : ℂ, (ζ * (p * Real.log b)⁻¹ * conj p).re =
      -(-(ζ * conj p).re * p.re - (ζ * conj p).im * p.im) / (Real.log b * ‖p‖ ^ 2) := by
    intro ζ
    have hcp := conj_p_ne B
    have hp := B.p_ne
    have hLn := B.L_ne
    have e3 : ζ * (p * Real.log b)⁻¹ * conj p =
        (ζ * conj p * conj p) * (((Real.log b * ‖p‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      have h6 : (((Real.log b * ‖p‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) = (Real.log b * (p * conj p))⁻¹ := by
        rw [hpn]; push_cast; rfl
      rw [h6]; field_simp
    rw [e3, re_mul_ofReal, mul_re (ζ * conj p), conj_re, conj_im, div_eq_mul_inv]
    ring
  have hm₂eq : 2 * (p.im / (4 * Real.log b * ‖p‖)) * (Real.log b * ‖p‖ ^ 2) = p.im * ‖p‖ / 2 := by
    field_simp; norm_num
  have hεm : p.im / (4 * Real.log b * ‖p‖) / ‖p‖ * ‖p‖ = p.im / (4 * Real.log b * ‖p‖) :=
    div_mul_cancel₀ _ hρ.ne'
  have hnear : ∀ᶠ z in 𝓝 p, ‖z - p‖ < p.im / (4 * Real.log b * ‖p‖) /
      (‖(p * Real.log b)⁻¹‖ + p.im / (4 * Real.log b * ‖p‖) / ‖p‖) ^ 2 := by
    filter_upwards [ball_mem_nhds p (show 0 < p.im / (4 * Real.log b * ‖p‖) /
      (‖(p * Real.log b)⁻¹‖ + p.im / (4 * Real.log b * ‖p‖) / ‖p‖) ^ 2 by positivity)] with z hz
      using by simpa [dist_eq_norm] using hz
  generalize p.im / (4 * Real.log b * ‖p‖) / ‖p‖ = ε at *
  generalize p.im / (4 * Real.log b * ‖p‖) = m₂ at *
  filter_upwards [hlo, hnear] with z h1 h2 h5
  generalize hζ : z - p = ζ at *
  have hd0 := norm_nonneg ζ
  obtain ⟨ω, hω⟩ : ∃ ω, ω = lg b z - p := ⟨_, rfl⟩
  have h6 : ‖ω - ζ * (p * Real.log b)⁻¹‖ ≤ ε * ‖ζ‖ := by rw [hω]; simpa using h1
  have h7 : m₂ * ‖ζ‖ ≤ -(ω * conj p).re := by
    have e4 : ω * conj p = ζ * (p * Real.log b)⁻¹ * conj p + (ω - ζ * (p * Real.log b)⁻¹) * conj p := by
      ring
    have h8 : |((ω - ζ * (p * Real.log b)⁻¹) * conj p).re| ≤ m₂ * ‖ζ‖ := by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      calc _ ≤ ε * ‖ζ‖ * ‖p‖ := by gcongr
        _ = ε * ‖p‖ * ‖ζ‖ := by ring
        _ = _ := by rw [hεm]
    have h9 : 2 * (m₂ * ‖ζ‖) ≤
        (-(ζ * conj p).re * p.re - (ζ * conj p).im * p.im) / (Real.log b * ‖p‖ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) h5
      linear_combination ‖ζ‖ * hm₂eq
    rw [e4, add_re, e2, neg_div]
    linarith [(abs_le.1 h8).2]
  have h10 : ‖ω‖ ^ 2 ≤ m₂ * ‖ζ‖ := by
    have h11 : ‖ω‖ ≤ (‖(p * Real.log b)⁻¹‖ + ε) * ‖ζ‖ := by
      have : ω = ζ * (p * Real.log b)⁻¹ + (ω - ζ * (p * Real.log b)⁻¹) := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]; linarith
    rw [lt_div_iff₀ (by positivity)] at h2
    calc ‖ω‖ ^ 2 ≤ ((‖(p * Real.log b)⁻¹‖ + ε) * ‖ζ‖) ^ 2 := by gcongr
      _ = ‖ζ‖ * (‖(p * Real.log b)⁻¹‖ + ε) ^ 2 * ‖ζ‖ := by ring
      _ ≤ _ := by gcongr
  have := norm_gap hρ (by positivity) h7 h10
  rwa [show p + ω = lg b z by rw [hω]; ring] at this

/-- Near `p` a point of `HE p` or its logarithm is so far from the circle as from `p`, up to a factor. -/
lemma geom : ∃ κ > 0, ∀ᶠ z in 𝓝[HE p] p, κ * ‖z - p‖ ≤ ‖p‖ - ‖z‖ ∨
    (z ∈ slitPlane ∧ κ * ‖z - p‖ ≤ ‖p‖ - ‖lg b z‖) := by
  have hρ := rho_pos B
  have hq := B.im_pos
  obtain ⟨m₂, hm₂0, hlog⟩ := geom_log B
  have hm₁0 : 0 < p.im / 4 := by positivity
  refine ⟨min (p.im / 4 / (2 * ‖p‖)) (m₂ / (2 * ‖p‖)), by positivity, ?_⟩
  have hnear : ∀ᶠ z in 𝓝 p, ‖z - p‖ < p.im / 4 := by
    filter_upwards [ball_mem_nhds p hm₁0] with z hz using by simpa [dist_eq_norm] using hz
  have hup : ∀ᶠ z in 𝓝 p, z ∈ HH := isOpen_HH.mem_nhds B.p_mem
  filter_upwards [hlog.filter_mono nhdsWithin_le_nhds, hnear.filter_mono nhdsWithin_le_nhds,
    hup.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h1 h2 hHH hz
  have hd0 := norm_nonneg (z - p)
  have e1 : ‖z‖ ^ 2 = ‖p‖ ^ 2 + 2 * ((z - p) * conj p).re + ‖z - p‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, norm_sq_eq]; simp; ring
  have hs0 : 0 ≤ -((z - p) * conj p).re := by
    have := pow_le_pow_left₀ (norm_nonneg _) hz.2.1 2
    rw [e1] at this
    have : 0 ≤ ‖z - p‖ ^ 2 := by positivity
    linarith
  have h3 : -((z - p) * conj p).re * p.re + ((z - p) * conj p).im * p.im ≤ 0 := by
    have h4 : -((z - p) * conj p).re * p.re + ((z - p) * conj p).im * p.im
        = -((z.re - p.re) * ‖p‖ ^ 2) := by
      rw [norm_sq_eq p]; simp; ring
    rw [h4]; nlinarith [sq_nonneg ‖p‖, hz.1]
  have hA : ‖z - p‖ * ‖p‖ ≤ |-((z - p) * conj p).re| + |((z - p) * conj p).im| := by
    rw [abs_neg, ← RCLike.norm_conj p, ← norm_mul]; exact norm_le_abs_re_add_abs_im _
  rcases geom_alg hρ hq ((le_abs_self _).trans (abs_im_le_norm p)) (abs_re_le_norm p) hd0 hs0 hA h3
    with hc | hc
  · left
    have := norm_gap hρ (by positivity) hc (by nlinarith)
    rw [add_sub_cancel] at this
    refine le_trans ?_ this
    rw [mul_div_right_comm]
    gcongr; exact min_le_left _ _
  · right
    refine ⟨slit_of_HH hHH, le_trans ?_ (h1 hc)⟩
    rw [mul_div_right_comm]
    gcongr; exact min_le_right _ _

/-- `|e^{2πi Φ}|` is at most `C |z-p|^σ` near `p`. -/
lemma Y_size {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ C > 0, ∀ᶠ z in 𝓝[HE p] p,
    ‖cexp (2 * π * I * PH b p Φ z)‖ ≤ C * ‖z - p‖ ^ sig b p := by
  obtain ⟨C, hC⟩ := PH_near B K
  have hπ := Real.pi_pos
  refine ⟨Real.exp (2 * π * C) * Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * π),
    by positivity, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with z h1 hz
  have hzp : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.2.1)
  have e : cexp (2 * π * I * PH b p Φ z) = cexp (2 * π * I * (PH b p Φ z - log (z - p) / ll b p)) *
      cexp (2 * π * I * (log (z - p) / ll b p)) := by rw [← exp_add]; congr 1; ring
  have h2 : ‖cexp (2 * π * I * (PH b p Φ z - log (z - p) / ll b p))‖ ≤ Real.exp (2 * π * C) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg hπ.le, mul_one]
    gcongr
  have h3 := norm_exp_div_le (ll b p) (log (z - p))
  have e2 : Real.exp (2 * π * (ll b p).im / normSq (ll b p) * (log (z - p)).re) =
      ‖z - p‖ ^ sig b p := by
    rw [log_re, Real.rpow_def_of_pos hzp, mul_comm]; rfl
  rw [e2] at h3
  have h4 : |(log (z - p)).im| ≤ π := by rw [log_im]; exact abs_arg_le_pi _
  rw [e, norm_mul]
  calc _ ≤ Real.exp (2 * π * C) * (‖z - p‖ ^ sig b p *
        Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * |(log (z - p)).im|)) := by gcongr
    _ ≤ Real.exp (2 * π * C) * (‖z - p‖ ^ sig b p *
        Real.exp (|2 * π * (ll b p).re / normSq (ll b p)| * π)) := by gcongr
    _ = _ := by ring

/-- **The growth at `p`**, in terms of `y = e^{2πi Φ}`. -/
lemma growth_p {Φ : ℂ → ℂ} (K : Kneser b p Φ) {e : ℂ → ℂ} (E : Inv b p e) {C₀ τ : ℝ} (hτ : 0 < τ)
    (hC₀ : 0 ≤ C₀) (he : ∀ z, ‖z‖ < ‖p‖ → ‖e z‖ ≤ C₀ * (1 - ‖z‖ / ‖p‖) ^ (-τ)) :
    ∃ C, ∀ᶠ z in 𝓝[HE p] p,
      ‖EX b p e z‖ ≤ C * ‖cexp (2 * π * I * PH b p Φ z)‖ ^ (-(τ / sig b p)) := by
  obtain ⟨κ, hκ, h1⟩ := geom B
  obtain ⟨C₁, hC₁, h2⟩ := Y_size B K
  have hρ := rho_pos B
  have hσ := sig_pos B
  refine ⟨C₀ * (κ / ‖p‖) ^ (-τ) * C₁ ^ (τ / sig b p), ?_⟩
  filter_upwards [h1, h2, self_mem_nhdsWithin] with z a1 a2 hz
  have hd : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.2.1)
  have key : ∀ w, κ * ‖z - p‖ ≤ ‖p‖ - ‖w‖ → ‖w‖ < ‖p‖ ∧
      ‖e w‖ ≤ C₀ * (κ / ‖p‖) ^ (-τ) * ‖z - p‖ ^ (-τ) := by
    intro w hw
    have h3 : 0 < κ * ‖z - p‖ := by positivity
    have h4 : ‖w‖ < ‖p‖ := by linarith
    refine ⟨h4, (he w h4).trans ?_⟩
    rw [mul_assoc, ← Real.mul_rpow (by positivity) hd.le]
    gcongr ?_ * ?_
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    have e1 : 1 - ‖w‖ / ‖p‖ = (‖p‖ - ‖w‖) / ‖p‖ := by field_simp
    rw [e1, div_mul_eq_mul_div]
    gcongr
  have h5 : ‖EX b p e z‖ ≤ C₀ * (κ / ‖p‖) ^ (-τ) * ‖z - p‖ ^ (-τ) := by
    rcases a1 with a | ⟨a, a'⟩
    · obtain ⟨c1, c2⟩ := key z a
      rwa [EX, ite_eq_left c1]
    · obtain ⟨c1, c2⟩ := key _ a'
      rwa [EX_eq' B E a c1]
  refine h5.trans ?_
  rw [mul_assoc (C₀ * _)]
  gcongr
  set Y := ‖cexp (2 * π * I * PH b p Φ z)‖
  have hY : 0 < Y := norm_pos_iff.2 (exp_ne_zero _)
  have hts : 0 < τ / sig b p := by positivity
  -- `Y ≤ C₁ d^σ`
  have h6 := Real.rpow_le_rpow_of_nonpos hY a2 (by linarith : -(τ / sig b p) ≤ 0)
  rw [Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul hd.le] at h6
  have e3 : sig b p * -(τ / sig b p) = -τ := by field_simp
  rw [e3] at h6
  calc ‖z - p‖ ^ (-τ) = C₁ ^ (τ / sig b p) * (C₁ ^ (-(τ / sig b p)) * ‖z - p‖ ^ (-τ)) := by
        rw [← mul_assoc, ← Real.rpow_add hC₁]; simp
    _ ≤ _ := by gcongr

end
end InfMat
