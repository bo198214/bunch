import Mathlib

/-!
# The Riemann mapping theorem

For an open, preconnected `W ≠ ℂ` with `0 ∈ W` on which every zero-free holomorphic function has a
holomorphic square root there is a biholomorphic map onto the unit disk that fixes `0`.

This is the usual proof with an extremal problem (Koebe, Carathéodory, Fejér-Riesz). Instead of
Montel's theorem we take the limit of a maximizing sequence along an ultrafilter.
-/

open Complex Metric Set Filter Topology ComplexConjugate

namespace Kneser

/-- Every zero-free holomorphic function on `W` has a holomorphic square root. -/
def HasSqrts (W : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f W → (∀ z ∈ W, f z ≠ 0) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ ∀ z ∈ W, g z ^ 2 = f z

/-- The Möbius map of the unit disk that maps `u` to `0`. -/
noncomputable def mob (u z : ℂ) : ℂ := (z - u) / (1 - conj u * z)

lemma mob_den {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) : 1 - conj u * z ≠ 0 := by
  intro h
  have h1 : conj u * z = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_conj, norm_one] at h2
  nlinarith [norm_nonneg u, norm_nonneg z]

lemma norm_mob_lt {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) : ‖mob u z‖ < 1 := by
  have h := mob_den hu hz
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 h)]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  have h1 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [← normSq_eq_norm_sq, normSq_apply] at h1 h2 ⊢
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

lemma mob_diff {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mob u) ((1 - conj u * u) / (1 - conj u * z) ^ 2) z := by
  have h := mob_den hu hz
  have := ((hasDerivAt_id z).sub_const u).div (((hasDerivAt_id z).const_mul (conj u)).const_sub 1) h
  refine this.congr_deriv ?_
  simp only [id]
  congr 1
  ring

lemma mob_inj {u z w : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : mob u z = mob u w) :
    z = w := by
  rw [mob, mob, div_eq_div_iff (mob_den hu hz) (mob_den hu hw)] at h
  have h1 : (z - w) * (1 - conj u * u) = 0 := by linear_combination h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (mob_den hu hu))

variable {W : Set ℂ}

/-- The competitors of the extremal problem. -/
structure Comp (W : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f W
  maps : ∀ z ∈ W, ‖f z‖ < 1
  inj : InjOn f W
  zero : f 0 = 0

lemma Comp.mob_comp {f : ℂ → ℂ} (hW : IsOpen W) (h0 : 0 ∈ W) (hd : DifferentiableOn ℂ f W)
    (hm : ∀ z ∈ W, ‖f z‖ < 1) (hi : InjOn f W) :
    Comp W (fun z => mob (f 0) (f z)) ∧
      deriv (fun z => mob (f 0) (f z)) 0 = deriv f 0 / (1 - conj (f 0) * f 0) := by
  have h1 := hm 0 h0
  refine ⟨⟨fun z hz => ?_, fun z hz => norm_mob_lt h1 (hm z hz), fun a ha b hb h => ?_, ?_⟩, ?_⟩
  · exact (mob_diff h1 (hm z hz)).differentiableAt.comp_differentiableWithinAt z (hd z hz)
  · exact hi ha hb (mob_inj h1 (hm a ha) (hm b hb) h)
  · simp [mob]
  · have h2 := (mob_diff h1 h1).comp 0 (hd.differentiableAt (hW.mem_nhds h0)).hasDerivAt
    have h3 := mob_den h1 h1
    rw [show (fun z => mob (f 0) (f z)) = mob (f 0) ∘ f from rfl, h2.deriv]
    field_simp

/-- There is a competitor with nonzero derivative. -/
lemma exists_comp (hW : IsOpen W) (h0 : 0 ∈ W) (hne : W ≠ univ) (hs : HasSqrts W) :
    ∃ f, Comp W f ∧ deriv f 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem W).1 hne
  obtain ⟨h, hhd, hh⟩ := hs (fun z => z - a) (differentiableOn_id.sub_const a)
    (fun z hz => sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha))
  have hh0 : ∀ z ∈ W, h z ≠ 0 := by
    intro z hz h1
    have := hh z hz
    rw [h1] at this
    exact sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha) (by simpa using this.symm)
  have hder : HasDerivAt h (deriv h 0) 0 := (hhd.differentiableAt (hW.mem_nhds h0)).hasDerivAt
  have hd0 : deriv h 0 ≠ 0 := by
    have h1 : HasDerivAt (fun z => h z ^ 2) (2 * h 0 * deriv h 0) 0 := by
      simpa using hder.fun_pow 2
    have h2 : HasDerivAt (fun z => h z ^ 2) 1 0 := by
      refine ((hasDerivAt_id (0 : ℂ)).sub_const a).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds h0] with z hz using hh z hz
    intro h3
    have := h1.unique h2
    rw [h3] at this
    simp at this
  -- `h` omits a disk around `-h 0`
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ W, r ≤ ‖h z + h 0‖ := by
    have hopen : h '' W ∈ 𝓝 (h 0) := by
      have hst : HasStrictDerivAt h (deriv h 0) 0 :=
        (hhd.analyticAt (hW.mem_nhds h0)).hasStrictDerivAt
      rw [← hst.map_nhds_eq hd0]
      exact image_mem_map (hW.mem_nhds h0)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hopen
    refine ⟨r, hr, fun z hz => ?_⟩
    by_contra hlt
    have : -h z ∈ ball (h 0) r := by
      rw [mem_ball, dist_eq_norm]
      rw [show -h z - h 0 = -(h z + h 0) by ring, norm_neg]
      exact not_le.1 hlt
    obtain ⟨w, hw, hwz⟩ := hb this
    have h1 : w = z := by
      have h2 := hh w hw
      rw [hwz, neg_sq, hh z hz] at h2
      simpa using h2.symm
    rw [h1] at hwz
    exact hh0 z hz (by linear_combination hwz / 2)
  have hne' : ∀ z ∈ W, h z + h 0 ≠ 0 := fun z hz =>
    norm_pos_iff.1 (hr.trans_le (hball z hz))
  let f : ℂ → ℂ := fun z => ((r / 2 : ℝ) : ℂ) / (h z + h 0)
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (r / 2 : ℝ) ≠ 0)
  have hfd : DifferentiableOn ℂ f W := (differentiableOn_const _).div (hhd.add_const _) hne'
  have hfm : ∀ z ∈ W, ‖f z‖ < 1 := by
    intro z hz
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne' z hz)), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [hball z hz]
  have hfi : InjOn f W := by
    intro x hx y hy hxy
    simp only [f] at hxy
    rw [div_eq_div_iff (hne' x hx) (hne' y hy)] at hxy
    have h1 : h x = h y := by
      have := mul_left_cancel₀ hr2 hxy
      linear_combination -this
    have h2 := hh x hx
    rw [h1, hh y hy] at h2
    simpa using h2.symm
  have hf' : deriv f 0 ≠ 0 := by
    have h1 := ((hasDerivAt_const (0 : ℂ) ((r / 2 : ℝ) : ℂ)).div (hder.add_const (h 0)) (hne' 0 h0))
    have h2 : deriv f 0 = _ := h1.deriv
    rw [h2]
    refine div_ne_zero ?_ (pow_ne_zero _ (hne' 0 h0))
    simp only [zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hr2 hd0
  obtain ⟨h1, h2⟩ := Comp.mob_comp hW h0 hfd hfm hfi
  refine ⟨_, h1, ?_⟩
  rw [h2]
  exact div_ne_zero hf' (mob_den (hfm 0 h0) (hfm 0 h0))

/-- If a competitor omits a point of the disk, there is one with bigger derivative. -/
lemma Comp.improve {f : ℂ → ℂ} (hW : IsOpen W) (h0 : 0 ∈ W) (hs : HasSqrts W) (hf : Comp W f)
    (hf' : deriv f 0 ≠ 0) {u : ℂ} (hu : ‖u‖ < 1) (hou : ∀ z ∈ W, f z ≠ u) :
    ∃ g, Comp W g ∧ ‖deriv f 0‖ < ‖deriv g 0‖ := by
  have hfa := hf.diff.differentiableAt (hW.mem_nhds h0)
  let F : ℂ → ℂ := fun z => mob u (f z)
  have hFd : DifferentiableOn ℂ F W := fun z hz =>
    (mob_diff hu (hf.maps z hz)).differentiableAt.comp_differentiableWithinAt z (hf.diff z hz)
  have hF0 : ∀ z ∈ W, F z ≠ 0 := fun z hz =>
    div_ne_zero (sub_ne_zero.2 (hou z hz)) (mob_den hu (hf.maps z hz))
  obtain ⟨g, hgd, hg⟩ := hs F hFd hF0
  have hga := hgd.differentiableAt (hW.mem_nhds h0)
  have hgm : ∀ z ∈ W, ‖g z‖ < 1 := by
    intro z hz
    have h1 : ‖g z‖ ^ 2 < 1 := by
      rw [← norm_pow, hg z hz]; exact norm_mob_lt hu (hf.maps z hz)
    nlinarith [norm_nonneg (g z)]
  have hgi : InjOn g W := by
    intro x hx y hy hxy
    refine hf.inj hx hy (mob_inj hu (hf.maps x hx) (hf.maps y hy) ?_)
    have := hg x hx
    rw [hxy, hg y hy] at this
    exact this.symm
  obtain ⟨h1, h2⟩ := Comp.mob_comp hW h0 hgd hgm hgi
  refine ⟨_, h1, ?_⟩
  rw [h2]
  -- compute
  have hg0 : g 0 ^ 2 = -u := by rw [hg 0 h0]; simp [F, mob, hf.zero]
  have hnorm : ‖g 0‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hg0, norm_neg]
  have hderiv : 2 * g 0 * deriv g 0 = (1 - conj u * u) * deriv f 0 := by
    have e1 : HasDerivAt (fun z => g z ^ 2) (2 * g 0 * deriv g 0) 0 := by
      simpa using hga.hasDerivAt.fun_pow 2
    have e2 : HasDerivAt F ((1 - conj u * u) / (1 - conj u * f 0) ^ 2 * deriv f 0) 0 :=
      (mob_diff hu (hf.maps 0 h0)).comp 0 hfa.hasDerivAt
    have e3 : HasDerivAt (fun z => g z ^ 2)
        ((1 - conj u * u) / (1 - conj u * f 0) ^ 2 * deriv f 0) 0 := by
      refine e2.congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds h0] with z hz using hg z hz
    have := e1.unique e3
    rw [this, hf.zero]; simp
  have hcn : ∀ v : ℂ, ‖v‖ < 1 → ‖1 - conj v * v‖ = 1 - ‖v‖ ^ 2 := by
    intro v hv
    have : 1 - conj v * v = ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg]
    nlinarith [norm_nonneg v]
  have h3 := congrArg norm hderiv
  rw [norm_mul, norm_mul, norm_mul, hcn u hu, ← hnorm] at h3
  rw [norm_div, hcn _ (hgm 0 h0)]
  have hu0 : u ≠ 0 := by rintro rfl; exact hou 0 h0 hf.zero
  have hs0 : 0 < ‖g 0‖ := norm_pos_iff.2 fun h => hu0 (by simpa [h] using hg0.symm)
  have hs1 := hgm 0 h0
  have hD : 0 < ‖deriv f 0‖ := norm_pos_iff.2 hf'
  set s := ‖g 0‖
  set D := ‖deriv f 0‖
  set G := ‖deriv g 0‖
  simp only [Complex.norm_ofNat] at h3
  have hp : 0 < 1 - s ^ 2 := by nlinarith
  rw [lt_div_iff₀ hp]
  have h4 : 2 * s * (D * (1 - s ^ 2)) < 2 * s * G := by
    rw [h3]
    have : 0 < D * (1 - s ^ 2) * (1 - s) ^ 2 := by
      have : 0 < 1 - s := by linarith
      positivity
    nlinarith
  exact lt_of_mul_lt_mul_left h4 (by positivity)

/-- Limits of injective holomorphic functions are injective or constant (Hurwitz). -/
lemma injOn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hW : IsOpen W) (hWc : IsPreconnected W)
    (hF : ∀ i, DifferentiableOn ℂ (F i) W) (hi : ∀ i, InjOn (F i) W)
    (hlim : TendstoLocallyUniformlyOn F f l W) (hnc : ∀ c, ¬ EqOn f (fun _ => c) W) :
    InjOn f W := by
  have hfd : DifferentiableOn ℂ f W := hlim.differentiableOn (Eventually.of_forall hF) hW
  intro a ha b hb hab
  by_contra hne
  -- `f - f a` has an isolated zero at `b`
  have han : AnalyticOnNhd ℂ (fun z => f z - f a) W := (hfd.sub_const _).analyticOnNhd hW
  have hiso : ∀ᶠ z in 𝓝[≠] b, f z - f a ≠ 0 := by
    rcases (han b hb).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      refine hnc (f a) fun z hz => ?_
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWc hb h hz
      simpa [sub_eq_zero] using this
    · exact h
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hiso.and ((hW.eventually_mem hb).and (eventually_ne_nhds (Ne.symm hne))))
  set r := ε / 2 with hrdef
  have hr : 0 < r := by positivity
  have hsub : closedBall b r ⊆ ball b ε := closedBall_subset_ball (by rw [hrdef]; linarith)
  have hcW : closedBall b r ⊆ W := fun z hz => (hball z (hsub hz)).2.1
  have hsph : ∀ z ∈ sphere b r, f z - f a ≠ 0 := fun z hz =>
    (hball z (hsub (sphere_subset_closedBall hz))).1 (ne_of_mem_sphere hz hr.ne')
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere b r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le)
    (((hfd.sub_const (f a)).continuousOn.mono (sphere_subset_closedBall.trans hcW)).norm)
  set δ := ‖f z₀ - f a‖ / 4 with hδdef
  have hδ : 0 < δ := by
    have := norm_pos_iff.2 (hsph z₀ hz₀)
    positivity
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 hlim _
    (insert_subset ha hcW) ((isCompact_closedBall b r).insert a)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu δ hδ
  obtain ⟨i, hi'⟩ := hev.exists
  have hia := hi' a (mem_insert _ _)
  have hib := hi' b (mem_insert_of_mem _ (mem_closedBall_self hr.le))
  rw [dist_eq_norm] at hia hib
  have hnz : ∀ z ∈ closedBall b r, F i z - F i a ≠ 0 := by
    intro z hz h
    exact (hball z (hsub hz)).2.2 (hi i (hcW hz) ha (sub_eq_zero.1 h))
  -- maximum principle for the inverse
  have hdc : DiffContOnCl ℂ (fun z => (F i z - F i a)⁻¹) (ball b r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball b hr.ne']
    exact (((hF i).mono hcW).sub_const _).inv hnz
  have hbd := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (C := (2 * δ)⁻¹)
    (by
      intro z hz
      rw [frontier_ball b hr.ne'] at hz
      rw [norm_inv]
      refine inv_anti₀ (by positivity) ?_
      have h1 : 4 * δ ≤ ‖f z - f a‖ := by
        have := hmin hz
        simp only [mem_ofPred_eq] at this
        rw [hδdef]; linarith
      have h2 := hi' z (mem_insert_of_mem _ (sphere_subset_closedBall hz))
      rw [dist_eq_norm] at h2
      have h3 : ‖f z - f a‖ ≤ ‖f z - F i z‖ + ‖F i z - F i a‖ + ‖f a - F i a‖ := by
        have e : f z - f a = (f z - F i z) + (F i z - F i a) - (f a - F i a) := by ring
        rw [e]
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      linarith) (subset_closure (mem_ball_self hr))
  have hpos : 0 < ‖F i b - F i a‖ := norm_pos_iff.2 (hnz b (mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_inv₀ hpos (by positivity)] at hbd
  have h3 : ‖F i b - F i a‖ ≤ ‖f a - F i a‖ + ‖f b - F i b‖ := by
    have e : F i b - F i a = (f a - F i a) - (f b - F i b) := by rw [hab]; ring
    rw [e]; exact norm_sub_le _ _
  linarith

/-- A sequence of holomorphic functions into the closed disk converges locally uniformly along a
suitable ultrafilter (Montel). -/
lemma exists_limit {F : ℕ → ℂ → ℂ} (hW : IsOpen W) (hF : ∀ i, DifferentiableOn ℂ (F i) W)
    (hm : ∀ i, ∀ z ∈ W, ‖F i z‖ ≤ 1) :
    ∃ f : ℂ → ℂ, TendstoLocallyUniformlyOn F f (hyperfilter ℕ : Filter ℕ) W := by
  have hpt : ∀ z, ∃ y, z ∈ W → Tendsto (fun i => F i z) (hyperfilter ℕ : Filter ℕ) (𝓝 y) := by
    intro z
    by_cases hz : z ∈ W
    · have hu : (((hyperfilter ℕ).map fun i => F i z : Ultrafilter ℂ) : Filter ℂ)
          ≤ 𝓟 (closedBall 0 1) := by
        rw [le_principal_iff]
        change ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), F i z ∈ closedBall (0 : ℂ) 1
        exact Eventually.of_forall fun i => by simpa using hm i z hz
      obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds _ hu
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose f hf using hpt
  refine ⟨f, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW z hz
  -- Lipschitz bound at `z`
  have hlip : ∀ i, ∀ w ∈ ball z R, ‖F i w - F i z‖ ≤ 2 / R * ‖w - z‖ := by
    intro i w hw
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2) ((hF i).mono hRW)
      (fun v hv => ?_) hw
    · simpa [dist_eq_norm] using h1
    · rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hm i v (hRW hv), hm i z hz])
  set ρ := min R (ε * R / 8) with hρ
  have hρ0 : 0 < ρ := lt_min hR (by positivity)
  refine ⟨ball z ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hρ0), ?_⟩
  have hsm : ∀ i, ∀ w ∈ ball z ρ, ‖F i w - F i z‖ ≤ ε / 4 := by
    intro i w hw
    have h1 : ‖w - z‖ < ρ := by simpa [dist_eq_norm] using hw
    refine (hlip i w (ball_subset_ball (min_le_left _ _) hw)).trans ?_
    have h2 : ‖w - z‖ ≤ ε * R / 8 := h1.le.trans (min_le_right _ _)
    calc 2 / R * ‖w - z‖ ≤ 2 / R * (ε * R / 8) := by gcongr
      _ = ε / 4 := by field_simp; norm_num
  have hsm' : ∀ w ∈ ball z ρ, ‖f w - f z‖ ≤ ε / 4 := by
    intro w hw
    have hwW := hRW (ball_subset_ball (min_le_left _ _) hw)
    exact le_of_tendsto ((hf w hwW).sub (hf z hz)).norm (Eventually.of_forall fun i => hsm i w hw)
  have h1 := Metric.tendsto_nhds.1 (hf z hz) (ε / 4) (by positivity)
  filter_upwards [h1] with i hi w hw
  rw [dist_eq_norm] at hi ⊢
  have e : f w - F i w = (f w - f z) - (F i z - f z) - (F i w - F i z) := by ring
  rw [e]
  have h2 := norm_sub_le ((f w - f z) - (F i z - f z)) (F i w - F i z)
  have h3 := norm_sub_le (f w - f z) (F i z - f z)
  linarith [hsm i w hw, hsm' w hw]

/-- **Statement of the Riemann mapping theorem**: every open connected `W ≠ ℂ` containing `0` on which
zero-free holomorphic functions have holomorphic square roots (for plane domains this is equivalent to
being simply connected) is mapped onto the unit disk by an injective holomorphic function with
`f 0 = 0` and `f' 0 ≠ 0`. -/
def RiemannMappingTheorem : Prop :=
  ∀ W : Set ℂ, IsOpen W → IsPreconnected W → 0 ∈ W → W ≠ univ → HasSqrts W →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f W ∧ InjOn f W ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧ f '' W = ball 0 1

/-- **Riemann mapping theorem.** -/
theorem riemann_mapping : RiemannMappingTheorem := by
  intro W hW hWc h0 hne hs
  obtain ⟨f₀, hf₀, hf₀'⟩ := exists_comp hW h0 hne hs
  let S : Set ℝ := {x | ∃ f, Comp W f ∧ ‖deriv f 0‖ = x}
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW 0 h0
  have hbdd : BddAbove S := by
    refine ⟨1 / R, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.diff.mono hRW) (fun z hz => ?_) hR
    rw [hf.zero]
    simpa using (hf.maps z (hRW hz)).le
  have hSne : S.Nonempty := ⟨_, f₀, hf₀, rfl⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hbdd
  choose F hF hFu using huS
  obtain ⟨f, hf⟩ := exists_limit hW (fun i => (hF i).diff) (fun i z hz => ((hF i).maps z hz).le)
  have hfd : DifferentiableOn ℂ f W :=
    hf.differentiableOn (Eventually.of_forall fun i => (hF i).diff) hW
  have hder : ‖deriv f 0‖ = sSup S := by
    have h1 := ((hf.deriv (Eventually.of_forall fun i => (hF i).diff) hW).tendsto_at h0).norm
    have h2 : Tendsto (fun i => ‖deriv (F i) 0‖) (hyperfilter ℕ : Filter ℕ) (𝓝 (sSup S)) := by
      simp only [hFu]
      exact hu.mono_left (Nat.hyperfilter_le_atTop)
    exact tendsto_nhds_unique h1 h2
  have hpos : 0 < ‖deriv f 0‖ := by
    rw [hder]
    exact (norm_pos_iff.2 hf₀').trans_le (le_csSup hbdd ⟨f₀, hf₀, rfl⟩)
  have hf' : deriv f 0 ≠ 0 := norm_pos_iff.1 hpos
  have hnc : ∀ c, ¬ EqOn f (fun _ => c) W := by
    intro c hc
    have : f =ᶠ[𝓝 0] fun _ => c := hc.eventuallyEq_of_mem (hW.mem_nhds h0)
    exact hf' (by rw [this.deriv_eq]; simp)
  have hinj : InjOn f W := injOn_of_tendsto hW hWc (fun i => (hF i).diff) (fun i => (hF i).inj) hf hnc
  have hle : ∀ z ∈ W, ‖f z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hf.tendsto_at hz).norm (Eventually.of_forall fun i => ((hF i).maps z hz).le)
  have hzero : f 0 = 0 := by
    have h1 := hf.tendsto_at h0
    simp only [(hF _).zero] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hlt : ∀ z ∈ W, ‖f z‖ < 1 := by
    intro z hz
    refine lt_of_le_of_ne (hle z hz) fun h1 => ?_
    have h2 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hWc hW hfd hz
      (fun w hw => by simp only [mem_ofPred_eq, Function.comp, h1]; exact hle w hw)
    exact hnc _ h2
  have hcomp : Comp W f := ⟨hfd, hlt, hinj, hzero⟩
  refine ⟨f, hfd, hinj, hzero, hf', Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hlt z hz
  · intro v hv
    by_contra hv'
    obtain ⟨g, hg, hgt⟩ := hcomp.improve hW h0 hs hf' (by simpa using hv)
      (fun z hz h => hv' ⟨z, hz, h⟩)
    rw [hder] at hgt
    exact absurd (le_csSup hbdd ⟨g, hg, rfl⟩) (not_le.2 hgt)

end Kneser

#print axioms Kneser.riemann_mapping
