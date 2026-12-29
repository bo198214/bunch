import InfiniteMatrices.Divergence.Growth

/-!
# The superattracting case

If `f'(p) = 0` and `f` is not constant, then every open set contains a point whose orbit leaves the
disc `|x| ≤ |p|`. Otherwise `u_j = 1 - f^j / p` would map a fixed disc into the right half plane,
so `|u_j'| / |u_j|` would be bounded at its centre; but this quotient grows like `d^j`, where
`d ≥ 2` is the order of `f - p` at `p`.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

/-- Schwarz lemma for maps into the right half plane. -/
theorem norm_deriv_le_of_re_nonneg {u : ℂ → ℂ} {y : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hu : DifferentiableOn ℂ u (ball y δ)) (hre : ∀ z ∈ ball y δ, 0 ≤ (u z).re)
    (hy : 0 < (u y).re) : ‖deriv u y‖ ≤ 2 / δ * ‖u y‖ := by
  set a := u y with ha
  have hden : ∀ z ∈ ball y δ, u z + (starRingEnd ℂ) a ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    simp at this
    linarith [hre z hz]
  have hyb : y ∈ ball y δ := mem_ball_self hδ
  set c : ℂ → ℂ := fun z => (u z - a) / (u z + (starRingEnd ℂ) a) with hc
  have hcd : DifferentiableOn ℂ c (ball y δ) := (hu.sub_const _).div (hu.add_const _) hden
  have hcy : c y = 0 := by simp [hc, ha]
  have hmaps : MapsTo c (ball y δ) (closedBall (c y) 1) := by
    intro z hz
    rw [hcy, mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 (hden z hz))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    nlinarith [hre z hz]
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball hcd hmaps hδ
  have hud : HasDerivAt u (deriv u y) y :=
    (hu.differentiableAt (isOpen_ball.mem_nhds hyb)).hasDerivAt
  have hsum : a + (starRingEnd ℂ) a = ((2 * a.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  have h2 : HasDerivAt c (deriv u y / ((2 * a.re : ℝ) : ℂ)) y := by
    have h3 := (hud.sub_const a).div (hud.add_const ((starRingEnd ℂ) a)) (hden y hyb)
    refine h3.congr_deriv ?_
    have h4 := hden y hyb
    rw [← ha] at h4 ⊢
    rw [← hsum, sub_self, zero_mul, sub_zero]
    field_simp
  rw [h2.deriv, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_div_iff₀ (by positivity) hδ] at h1
  have h5 := Complex.re_le_norm a
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- Near a zero of `f - p` of order at least two, the logarithmic derivative is large. -/
theorem exists_log_deriv_bound {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) (hfp : f p = p)
    (hd : deriv f p = 0) (hne : ¬ ∀ᶠ z in 𝓝 p, f z = p) :
    ∀ᶠ w in 𝓝[≠] p, 3 / 2 * ‖f w - p‖ ≤ ‖deriv f w‖ * ‖w - p‖ := by
  have hg : AnalyticAt ℂ (fun z => f z - p) p := hf.sub analyticAt_const
  have hord : analyticOrderAt (fun z => f z - p) p ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    exact fun h => hne (h.mono fun z hz => sub_eq_zero.1 hz)
  obtain ⟨g, hga, hg0, hfg⟩ := (hg.analyticOrderAt_ne_top).1 hord
  set d := analyticOrderNatAt (fun z => f z - p) p with hd'
  have hfg' : ∀ᶠ z in 𝓝 p, f z = p + (z - p) ^ d * g z := by
    filter_upwards [hfg] with z hz
    rw [smul_eq_mul] at hz
    rw [← hz]; ring
  have hder : ∀ᶠ z in 𝓝 p, HasDerivAt f
      (d * (z - p) ^ (d - 1) * g z + (z - p) ^ d * deriv g z) z := by
    filter_upwards [hfg'.eventually_nhds, hga.eventually_analyticAt] with z hz hgz
    have h1 : HasDerivAt (fun z => (z - p) ^ d) (d * (z - p) ^ (d - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const p).fun_pow d
    have h2 := (h1.mul hgz.differentiableAt.hasDerivAt).const_add p
    exact h2.congr_of_eventuallyEq hz
  -- the order is at least two
  have hd2 : 2 ≤ d := by
    by_contra hcon
    have h0 := hfg'.self_of_nhds
    have h1 := hder.self_of_nhds.deriv
    rw [hd] at h1
    interval_cases hdd : d
    · simp [hfp] at h0; exact hg0 h0
    · simp at h1; exact hg0 h1.symm
  have hlim : Tendsto (fun z => ‖(d : ℂ) * g z + (z - p) * deriv g z‖ - 3 / 2 * ‖g z‖) (𝓝 p)
      (𝓝 (‖(d : ℂ) * g p + (p - p) * deriv g p‖ - 3 / 2 * ‖g p‖)) := by
    have h3 : ContinuousAt (deriv g) p := hga.deriv.continuousAt
    have h4 : ContinuousAt g p := hga.continuousAt
    have h5 : ContinuousAt (fun z : ℂ => z - p) p := by fun_prop
    exact ((((continuousAt_const (y := (d : ℂ))).mul h4).add (h5.mul h3)).norm.sub
      ((continuousAt_const (y := (3 / 2 : ℝ))).mul h4.norm)).tendsto
  have hpos : 0 < ‖(d : ℂ) * g p + (p - p) * deriv g p‖ - 3 / 2 * ‖g p‖ := by
    rw [sub_self, zero_mul, add_zero, norm_mul, Complex.norm_natCast]
    have h5 : 0 < ‖g p‖ := norm_pos_iff.2 hg0
    have h6 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    nlinarith
  filter_upwards [(hlim.eventually_const_lt hpos).filter_mono nhdsWithin_le_nhds,
    hfg'.filter_mono nhdsWithin_le_nhds, hder.filter_mono nhdsWithin_le_nhds] with w h1 h2 h3
  have h7 : deriv f w * (w - p) = (w - p) ^ d * ((d : ℂ) * g w + (w - p) * deriv g w) := by
    rw [h3.deriv]
    obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [he]; simp only [Nat.add_sub_cancel]; ring
  have h8 : f w - p = (w - p) ^ d * g w := by rw [h2]; ring
  rw [← norm_mul, h7, h8, norm_mul, norm_mul]
  have := norm_nonneg ((w - p) ^ d)
  nlinarith

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

/-- In the superattracting case some orbit from `U` leaves the disc `|x| ≤ |p|`. -/
theorem exists_escape (hf : ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) R, f z = c) (hd : deriv f p = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUr : U ⊆ closedBall 0 r) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ j, ‖p‖ < ‖f^[j] x‖ := by
  by_contra hcon
  push Not at hcon
  have hp : 0 < ‖p‖ := norm_pos_iff.2 h.hp0
  have hpR : p ∈ ball (0 : ℂ) R := by simpa using h.hp.trans h.hrR
  have hin : ∀ i, f^[i] '' U ⊆ ball 0 ‖p‖ := by
    intro i
    rw [← interior_closedBall _ hp.ne']
    refine interior_maximal ?_ (h.iter_isOpen hf hU hUr i)
    rintro _ ⟨z, hz, rfl⟩; simpa using hcon z hz i
  have hnc : ¬ ∀ᶠ z in 𝓝 p, f z = p := by
    intro hev
    refine hf ⟨p, ?_⟩
    exact (h.ana.mono ball_subset_closedBall).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball 0 R).isPreconnected hpR hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (exists_log_deriv_bound (h.ana p (h.sub h.p_mem)) h.fix hd hnc)
  obtain ⟨C, q, hC, hq0, hq1, hgeo⟩ := h.exists_geometric
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ≥ n, C * q ^ i < ε := by
    have : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C
    rw [mul_zero] at this
    exact eventually_atTop.1 (this.eventually_lt_const hε)
  obtain ⟨x, hx⟩ := hne
  set V := f^[n] '' U with hV
  have hVo : IsOpen V := h.iter_isOpen hf hU hUr n
  have hVr : V ⊆ closedBall 0 r := by
    rintro _ ⟨z, hz, rfl⟩; exact h.iter_mem (hUr hz) n
  set y := f^[n] x with hy
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hVo y (mem_image_of_mem _ hx)
  have hyr : y ∈ closedBall (0 : ℂ) r := hVr (mem_image_of_mem _ hx)
  have hVin : ∀ j, ∀ z ∈ V, ‖f^[j] z‖ < ‖p‖ := by
    rintro j _ ⟨z, hz, rfl⟩
    have := hin (j + n) (mem_image_of_mem _ hz)
    rw [Function.iterate_add_apply] at this
    simpa using this
  have hyV : y ∈ V := mem_image_of_mem _ hx
  have hyp : ∀ j, f^[j] y ≠ p := fun j h0 => by
    have := hVin j y hyV; rw [h0] at this; exact lt_irrefl _ this
  -- growth of the logarithmic derivative
  have hdj : ∀ j, HasDerivAt f^[j] (deriv f^[j] y) y := fun j =>
    ((h.iter_ana j) y hyr).differentiableAt.hasDerivAt
  have hgrow : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖f^[j] y - p‖ ≤ ‖deriv f^[j] y‖ * ‖y - p‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      set w := f^[j] y with hw
      have hwr : w ∈ closedBall (0 : ℂ) r := h.iter_mem hyr j
      have h1 : deriv f^[j + 1] y = deriv f w * deriv f^[j] y := by
        rw [Function.iterate_succ']
        exact ((h.ana w (h.sub hwr)).differentiableAt.hasDerivAt.comp y (hdj j)).deriv
      have h2 : 3 / 2 * ‖f w - p‖ ≤ ‖deriv f w‖ * ‖w - p‖ := by
        refine hball ⟨?_, hyp j⟩
        rw [mem_ball, dist_eq_norm, hw, hy, ← Function.iterate_add_apply]
        exact (hgeo x (hUr hx) _).trans_lt (hn _ (Nat.le_add_left _ _))
      rw [Function.iterate_succ_apply', ← hw, h1, norm_mul]
      calc (3 / 2 : ℝ) ^ (j + 1) * ‖f w - p‖ = (3 / 2) ^ j * (3 / 2 * ‖f w - p‖) := by ring
        _ ≤ (3 / 2) ^ j * (‖deriv f w‖ * ‖w - p‖) := by gcongr
        _ = ‖deriv f w‖ * ((3 / 2) ^ j * ‖w - p‖) := by ring
        _ ≤ ‖deriv f w‖ * (‖deriv f^[j] y‖ * ‖y - p‖) := by gcongr
        _ = _ := by ring
  -- the bound from the half plane
  have hupp : ∀ j : ℕ, ‖deriv f^[j] y‖ ≤ 2 / δ * ‖f^[j] y - p‖ := by
    intro j
    have hre : ∀ z ∈ V, 0 < (1 - f^[j] z / p).re := by
      intro z hz
      have h3 : ‖f^[j] z / p‖ < 1 := by rw [norm_div, div_lt_one hp]; exact hVin j z hz
      have := (Complex.re_le_norm (f^[j] z / p)).trans_lt h3
      rw [Complex.sub_re, Complex.one_re]; linarith
    have h4 := norm_deriv_le_of_re_nonneg (u := fun z => 1 - f^[j] z / p) hδ
      ((differentiableOn_const 1).sub
        (((h.iter_ana j).differentiableOn.mono (hδV.trans hVr)).div_const p))
      (fun z hz => (hre z (hδV hz)).le) (hre y hyV)
    have h5 : deriv (fun z => 1 - f^[j] z / p) y = -(deriv f^[j] y / p) :=
      (((hdj j).div_const p).const_sub 1).deriv
    have h6 : 1 - f^[j] y / p = -((f^[j] y - p) / p) := by field_simp [h.hp0]; ring
    rw [h5, h6, norm_neg, norm_neg, norm_div, norm_div, ← mul_div_assoc,
      div_le_div_iff_of_pos_right hp] at h4
    exact h4
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / δ * ‖y - p‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h7 : 0 < ‖f^[j] y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 (hyp j))
  have h8 := hgrow j
  have h9 := mul_le_mul_of_nonneg_right (hupp j) (norm_nonneg (y - p))
  have h10 := mul_lt_mul_of_pos_right hj h7
  nlinarith

end DiscMap

end IntuitiveDivergence
