import Mathlib

/-!
# The Schröder function of a hyperbolic fixed point

* an injective holomorphic function has no critical points;
* **Kœnigs' theorem**: `χ (F z) = Λ χ z` near a fixed point with multiplier `Λ`, `|Λ| ≠ 0, 1`;
* uniqueness of `χ` up to a factor;
* the inverse function.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace Shishikura

/-- An injective holomorphic function has no critical points. -/
lemma deriv_ne_zero_of_injOn {F : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀)
    (hU : U ∈ 𝓝 z₀) (hi : InjOn F U) : deriv F z₀ ≠ 0 := by
  intro hd
  set f : ℂ → ℂ := fun z => F z - F z₀ with hf
  have hfa : AnalyticAt ℂ f z₀ := hF.sub analyticAt_const
  have hnt : analyticOrderAt f z₀ ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hU)
    have h2 : z₀ + (r/2 : ℝ) ∈ ball z₀ r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]; linarith
    have h3 := hi (h1 _ h2).2 (mem_of_mem_nhds hU) (sub_eq_zero.1 (h1 _ h2).1)
    have : ((r/2:ℝ):ℂ) = 0 := by linear_combination h3
    rw [ofReal_eq_zero] at this; linarith
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hnt
  obtain ⟨g, hg, hg0, hfg⟩ := (hfa.analyticOrderAt_eq_natCast).1 hn.symm
  have hn2 : 2 ≤ n := by
    by_contra h
    have h1 : n = 0 ∨ n = 1 := by omega
    rcases h1 with rfl | rfl
    · have := hfg.self_of_nhds
      simp [hf] at this; exact hg0 this.symm
    · have h2 : HasDerivAt f (g z₀) z₀ := by
        have h3 := ((hasDerivAt_id z₀).sub_const z₀).mul hg.differentiableAt.hasDerivAt
        have h4 : HasDerivAt f (1 * g z₀ + (id z₀ - z₀) * deriv g z₀) z₀ := by
          refine h3.congr_of_eventuallyEq (hfg.mono fun z hz => ?_)
          rw [hz]; simp
        simpa using h4
      have h3 : deriv f z₀ = deriv F z₀ := by rw [hf]; exact deriv_sub_const (F z₀)
      rw [h2.deriv, hd] at h3
      exact hg0 h3
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  -- the `n`-th root
  set h : ℂ → ℂ := fun z => (z - z₀) * Complex.exp (Complex.log (g z / g z₀) / n) with hh
  have hrt : HasStrictDerivAt h 1 z₀ := by
    have h1 : AnalyticAt ℂ (fun z => Complex.exp (Complex.log (g z / g z₀) / n)) z₀ := by
      refine AnalyticAt.cexp ?_
      refine AnalyticAt.div_const ?_
      refine AnalyticAt.clog (hg.div_const) ?_
      rw [div_self hg0]; exact one_mem_slitPlane
    have h2 := HasStrictDerivAt.mul ((hasStrictDerivAt_id z₀).sub_const z₀) h1.hasStrictDerivAt
    refine HasStrictDerivAt.congr_deriv (f := h) h2 ?_
    simp [hg0]
  have hpow : ∀ᶠ z in 𝓝 z₀, f z = g z₀ * h z ^ n := by
    filter_upwards [hfg, hg.continuousAt.eventually_ne hg0] with z h1 h2
    rw [h1, hh]
    simp only
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hn0,
      Complex.exp_log (div_ne_zero h2 hg0), smul_eq_mul]
    field_simp
  have himg : h '' (U ∩ {z | f z = g z₀ * h z ^ n}) ∈ 𝓝 (0:ℂ) := by
    have h1 := hrt.map_nhds_eq one_ne_zero
    have h2 : h z₀ = 0 := by simp [hh]
    rw [h2] at h1
    rw [← h1]
    exact image_mem_map (inter_mem hU hpow)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 himg
  have hω := Complex.isPrimitiveRoot_exp n (by omega)
  set ω := Complex.exp (2 * π * I / n) with hωd
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hw : ((r/2:ℝ):ℂ) ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hw' : ((r/2:ℝ):ℂ) * ω ∈ ball (0:ℂ) r := by
    rw [mem_ball_zero_iff, norm_mul, hωn, mul_one]; exact mem_ball_zero_iff.1 hw
  obtain ⟨a, ⟨ha, ha'⟩, ha2⟩ := hb hw
  obtain ⟨b, ⟨hb1, hb'⟩, hb2⟩ := hb hw'
  have h1 : F a = F b := by
    have h2 : f a = f b := by
      rw [mem_ofPred_eq] at ha' hb'
      rw [ha', hb', ha2, hb2, mul_pow, hω.pow_eq_one, mul_one]
    exact sub_left_injective h2
  have h3 := hi ha hb1 h1
  rw [h3, hb2] at ha2
  have hr0 : ((r/2:ℝ):ℂ) ≠ 0 := by rw [ofReal_ne_zero]; linarith
  have h4 : ω = 1 := mul_left_cancel₀ hr0 (by rw [ha2, mul_one])
  exact hω.ne_one (by omega) h4

/-- **Kœnigs' theorem** for an attracting fixed point at `0`. -/
lemma koenigs_zero {F : ℂ → ℂ} {Λ : ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 = 0)
    (hd : deriv F 0 = Λ) (hΛ : Λ ≠ 0) (h1 : ‖Λ‖ < 1) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = 0 ∧ deriv χ 0 = 1 ∧ ∀ᶠ z in 𝓝 0, χ (F z) = Λ * χ z := by
  have hl : 0 < ‖Λ‖ := norm_pos_iff.2 hΛ
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ : ∃ ρ : ℝ, ‖Λ‖ < ρ ∧ ρ < 1 ∧ ρ ^ 2 < ‖Λ‖ := by
    have h2 : ‖Λ‖ < √‖Λ‖ := Real.lt_sqrt_of_sq_lt (by nlinarith)
    obtain ⟨ρ, h3, h4⟩ := exists_between h2
    refine ⟨ρ, h3, h4.trans_le (Real.sqrt_le_one.2 h1.le), ?_⟩
    exact (Real.lt_sqrt (hl.trans h3).le).1 h4
  have hρ0 : 0 < ρ := hl.trans hρ1
  -- the quadratic error
  have hq : (fun z => F z - Λ * z) =O[𝓝 0] fun z => z ^ 2 := by
    obtain ⟨P, hP⟩ := hF
    have h3 : DifferentiableAt ℂ (dslope F 0) 0 := hP.has_fpower_series_dslope_fslope.differentiableAt
    have h4 := h3.isBigO_sub
    rw [dslope_same, hd] at h4
    have h5 := (Asymptotics.isBigO_refl (fun z : ℂ => z) (𝓝 0)).mul h4
    refine (h5.congr_left fun z => ?_).congr_right fun z => ?_
    · have := sub_smul_dslope F 0 z
      rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
      rw [mul_sub, this]; ring
    · ring
  obtain ⟨C, hC0, hC⟩ := hq.exists_pos
  have hC' := hC.bound
  have hlin : ∀ᶠ z in 𝓝 (0:ℂ), ‖F z‖ ≤ ρ * ‖z‖ := by
    have h3 : ∀ᶠ z in 𝓝 (0:ℂ), C * ‖z‖ < ρ - ‖Λ‖ := by
      have : Tendsto (fun z : ℂ => C * ‖z‖) (𝓝 0) (𝓝 (C * ‖(0:ℂ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.eventually (gt_mem_nhds (sub_pos.2 hρ1))
    filter_upwards [hC', h3] with z h4 h5
    calc ‖F z‖ = ‖(F z - Λ * z) + Λ * z‖ := by ring_nf
      _ ≤ C * ‖z ^ 2‖ + ‖Λ‖ * ‖z‖ := (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
      _ = (C * ‖z‖ + ‖Λ‖) * ‖z‖ := by rw [norm_pow]; ring
      _ ≤ ρ * ‖z‖ := by gcongr; linarith
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((hlin.and hC').and hF.eventually_analyticAt)
  have hit : ∀ n : ℕ, ∀ z ∈ ball (0:ℂ) r, ‖F^[n] z‖ ≤ ρ ^ n * ‖z‖ ∧ F^[n] z ∈ ball (0:ℂ) r := by
    intro n z hz
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h3 := (hb _ ih.2).1.1
      have h4 : ‖F (F^[n] z)‖ ≤ ρ ^ (n+1) * ‖z‖ := by
        refine h3.trans ?_
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.1 hρ0.le
      refine ⟨h4, mem_ball_zero_iff.2 (h4.trans_lt ?_)⟩
      refine (mul_le_of_le_one_left (norm_nonneg z) (pow_le_one₀ hρ0.le hρ2.le)).trans_lt ?_
      exact mem_ball_zero_iff.1 hz
  have hda : ∀ n : ℕ, DifferentiableOn ℂ (F^[n]) (ball 0 r) := by
    intro n
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih =>
      rw [Function.iterate_succ']
      exact DifferentiableOn.comp (t := ball 0 r)
        (fun z hz => (hb z hz).2.differentiableAt.differentiableWithinAt) ih
        fun z hz => (hit n z hz).2
  set T : ℕ → ℂ → ℂ := fun n z => (F (F^[n] z) - Λ * F^[n] z) / Λ ^ (n+1) with hT
  have hTd : ∀ n, DifferentiableOn ℂ (T n) (ball 0 r) := by
    intro n
    have h3 := hda (n+1)
    rw [Function.iterate_succ'] at h3
    exact (h3.sub ((hda n).const_mul Λ)).div_const _
  set K := C / ‖Λ‖ with hK
  set θ := ρ ^ 2 / ‖Λ‖ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hl).2 hρ3
  have hTb : ∀ n, ∀ z ∈ ball (0:ℂ) r, ‖T n z‖ ≤ K * ‖z‖ ^ 2 * θ ^ n := by
    intro n z hz
    have h3 := (hb _ (hit n z hz).2).1.2
    rw [hT]; simp only
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hl _)]
    refine h3.trans ?_
    rw [norm_pow]
    calc C * ‖F^[n] z‖ ^ 2 ≤ C * (ρ ^ n * ‖z‖) ^ 2 := by
          gcongr; exact (hit n z hz).1
      _ = K * ‖z‖ ^ 2 * θ ^ n * ‖Λ‖ ^ (n+1) := by
          rw [hK, hθ, div_pow, pow_succ]; field_simp; ring
  have hsum : Summable fun n : ℕ => K * r ^ 2 * θ ^ n :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left _
  have hTb' : ∀ n, ∀ z ∈ ball (0:ℂ) r, ‖T n z‖ ≤ K * r ^ 2 * θ ^ n := by
    intro n z hz
    refine (hTb n z hz).trans ?_
    have := (mem_ball_zero_iff.1 hz).le
    gcongr
  have hS := differentiableOn_tsum_of_summable_norm hsum hTd isOpen_ball hTb'
  set S : ℂ → ℂ := fun z => ∑' n, T n z with hSd
  have hSs : ∀ z ∈ ball (0:ℂ) r, Summable fun n => T n z := fun z hz =>
    Summable.of_norm_bounded hsum fun n => hTb' n z hz
  have hSb : ∀ z ∈ ball (0:ℂ) r, ‖S z‖ ≤ K / (1 - θ) * ‖z‖ ^ 2 := by
    intro z hz
    have h3 := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hθ0 hθ1).mul_left (K * ‖z‖ ^ 2))
      fun n => hTb n z hz
    refine h3.trans (le_of_eq ?_)
    field_simp
  have h0r : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  have hS0 : S 0 = 0 := by
    have := hSb 0 h0r
    simpa using this
  have hSd0 : HasDerivAt S 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [hS0, sub_zero, smul_zero]
    have h3 : S =O[𝓝 0] fun z : ℂ => z ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (K / (1 - θ)) ?_
      filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
      rw [norm_pow]; exact hSb z hz
    refine h3.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) one_lt_two
  -- partial sums telescope
  have hpart : ∀ z, ∀ n, z + ∑ i ∈ Finset.range n, T i z = F^[n] z / Λ ^ n := by
    intro z n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, hT, Function.iterate_succ_apply']
      simp only; field_simp; ring
  have hlim : ∀ z ∈ ball (0:ℂ) r, Tendsto (fun n => F^[n] z / Λ ^ n) atTop (𝓝 (z + S z)) := by
    intro z hz
    simp_rw [← hpart z]
    exact ((hSs z hz).hasSum.tendsto_sum_nat).const_add z
  refine ⟨fun z => z + S z, ?_, by simp [hS0], ?_, ?_⟩
  · refine DifferentiableOn.analyticAt (s := ball 0 r) ?_ (ball_mem_nhds _ hr)
    exact differentiableOn_id.add hS
  · have : HasDerivAt (fun z => z + S z) (1 + 0) 0 := (hasDerivAt_id (0:ℂ)).add hSd0
    rw [this.deriv, add_zero]
  · filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    have h3 := hlim (F z) (by simpa using (hit 1 z hz).2)
    have h4 := ((hlim z hz).comp (tendsto_add_atTop_nat 1)).const_mul Λ
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    simp only [Function.comp_apply, Function.iterate_succ_apply]
    field_simp; ring

/-- **Kœnigs' theorem.** -/
theorem exists_schroeder {F : ℂ → ℂ} {p Λ : ℂ} (hF : AnalyticAt ℂ F p) (hp : F p = p)
    (hd : deriv F p = Λ) (hΛ : Λ ≠ 0) (h1 : ‖Λ‖ ≠ 1) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ p ∧ χ p = 0 ∧ deriv χ p = 1 ∧
      ∀ᶠ z in 𝓝 p, χ (F z) = Λ * χ z := by
  -- the attracting case
  have key : ∀ {F : ℂ → ℂ} {Λ : ℂ}, AnalyticAt ℂ F p → F p = p → deriv F p = Λ → Λ ≠ 0 →
      ‖Λ‖ < 1 → ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ p ∧ χ p = 0 ∧ deriv χ p = 1 ∧
        ∀ᶠ z in 𝓝 p, χ (F z) = Λ * χ z := by
    intro F Λ hF hp hd hΛ h1
    have ht : HasDerivAt (fun z : ℂ => z + p) 1 0 := (hasDerivAt_id 0).add_const p
    have hFd : HasDerivAt F Λ (0 + p) := by
      rw [zero_add, ← hd]; exact hF.differentiableAt.hasDerivAt
    obtain ⟨χ, h2, h3, h4, h5⟩ := koenigs_zero (F := fun z => F (z + p) - p) (Λ := Λ)
      (by
        refine AnalyticAt.sub ?_ analyticAt_const
        exact AnalyticAt.comp_of_eq hF (analyticAt_id.add analyticAt_const) (by simp))
      (by simp [hp]) (by
        have := (hFd.comp (0:ℂ) ht).sub_const p
        rw [mul_one] at this; exact this.deriv) hΛ h1
    refine ⟨fun z => χ (z - p), ?_, by simp [h3], ?_, ?_⟩
    · exact AnalyticAt.comp_of_eq h2 (analyticAt_id.sub analyticAt_const) (by simp)
    · have h6 : HasDerivAt χ 1 (p - p) := by
        rw [sub_self, ← h4]; exact h2.differentiableAt.hasDerivAt
      have := HasDerivAt.comp (h := fun z => z - p) p h6 ((hasDerivAt_id p).sub_const p)
      rw [mul_one] at this; exact this.deriv
    · have h6 : Tendsto (fun z : ℂ => z - p) (𝓝 p) (𝓝 0) := by
        have : ContinuousAt (fun z : ℂ => z - p) p := by fun_prop
        simpa [ContinuousAt] using this
      filter_upwards [h6.eventually h5] with z hz
      simpa using hz
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · exact key hF hp hd hΛ h2
  -- the repelling case: use the inverse function
  have hs : HasStrictDerivAt F Λ p := hd ▸ hF.hasStrictDerivAt
  set G := hs.localInverse F Λ p hΛ with hG
  have hGs : HasStrictDerivAt G Λ⁻¹ p := by
    have := hs.to_localInverse hΛ
    rwa [hp] at this
  have hGF : ∀ᶠ z in 𝓝 p, G (F z) = z :=
    (hs.hasStrictFDerivAt_equiv hΛ).eventually_left_inverse
  have hFG : ∀ᶠ z in 𝓝 p, F (G z) = z := by
    have := (hs.hasStrictFDerivAt_equiv hΛ).eventually_right_inverse
    rwa [hp] at this
  have hGp : G p = p := by have := hGF.self_of_nhds; rwa [hp] at this
  have hGa : AnalyticAt ℂ G p := by
    set e := (hs.hasStrictFDerivAt_equiv hΛ).toOpenPartialHomeomorph F with he
    have h3 : p ∈ e.target := by
      have := (hs.hasStrictFDerivAt_equiv hΛ).image_mem_toOpenPartialHomeomorph_target
      rwa [hp] at this
    have h4 : e.symm p = p := hGp
    refine e.analyticAt_symm (i := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 Λ hΛ)) h3 ?_ ?_
    · rw [h4]; exact hF
    · rw [h4]; exact (hs.hasStrictFDerivAt_equiv hΛ).hasFDerivAt.fderiv
  obtain ⟨χ, h3, h4, h5, h6⟩ := key hGa hGp hGs.hasDerivAt.deriv (inv_ne_zero hΛ)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h2)
  refine ⟨χ, h3, h4, h5, ?_⟩
  have h7 : Tendsto F (𝓝 p) (𝓝 p) := by
    have := hF.continuousAt; rwa [ContinuousAt, hp] at this
  filter_upwards [h7.eventually h6, hGF] with z h8 h9
  rw [h9] at h8; rw [h8, mul_inv_cancel_left₀ hΛ]

/-- The inverse of the Schröder function. -/
lemma exists_schroeder_inv {F χ : ℂ → ℂ} {p Λ : ℂ} (hF : AnalyticAt ℂ F p) (hp : F p = p)
    (hχ : AnalyticAt ℂ χ p) (h0 : χ p = 0) (h1 : deriv χ p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, χ (F z) = Λ * χ z) {W : Set ℂ} (hW : W ∈ 𝓝 p) :
    ∃ ρ > 0, ∃ ψ : ℂ → ℂ, ψ 0 = p ∧ (∀ w ∈ ball (0:ℂ) ρ, χ (ψ w) = w ∧ F (ψ w) = ψ (Λ * w) ∧
      ψ w ∈ W ∧ AnalyticAt ℂ χ (ψ w) ∧ AnalyticAt ℂ ψ w) ∧ ∀ᶠ z in 𝓝 p, ψ (χ z) = z := by
  have hs := hχ.hasStrictDerivAt.hasStrictFDerivAt_equiv h1
  set ψ := hχ.hasStrictDerivAt.localInverse χ (deriv χ p) p h1 with hψ
  have h2 : ∀ᶠ z in 𝓝 p, ψ (χ z) = z := hs.eventually_left_inverse
  have h3 : ∀ᶠ w in 𝓝 0, χ (ψ w) = w := by
    have := hs.eventually_right_inverse; rwa [h0] at this
  have h4 : AnalyticAt ℂ ψ 0 := by
    have := hχ.analyticAt_localInverse h1; rwa [h0] at this
  have h5 : ψ 0 = p := by have := h2.self_of_nhds; rwa [h0] at this
  have h6 : Tendsto ψ (𝓝 0) (𝓝 p) := by
    have := h4.continuousAt; rwa [ContinuousAt, h5] at this
  have h7 : Tendsto F (𝓝 p) (𝓝 p) := by
    have := hF.continuousAt; rwa [ContinuousAt, hp] at this
  have h8 : ∀ᶠ w in 𝓝 0, F (ψ w) = ψ (Λ * w) := by
    filter_upwards [h6.eventually (h7.eventually h2), h6.eventually he, h3] with w a b c
    rw [b, c] at a; exact a.symm
  obtain ⟨ρ, hρ, h9⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (h8.and ((h6.eventually hW).and
    ((h6.eventually hχ.eventually_analyticAt).and h4.eventually_analyticAt))))
  exact ⟨ρ, hρ, ψ, h5, h9, h2⟩

/-- The Schröder function is unique up to a factor. -/
lemma schroeder_unique {F χ₁ χ₂ : ℂ → ℂ} {p Λ : ℂ} (hF : AnalyticAt ℂ F p) (hp : F p = p)
    (hΛ : Λ ≠ 0) (hΛ1 : ‖Λ‖ ≠ 1)
    (a₁ : AnalyticAt ℂ χ₁ p) (b₁ : χ₁ p = 0) (c₁ : deriv χ₁ p ≠ 0)
    (d₁ : ∀ᶠ z in 𝓝 p, χ₁ (F z) = Λ * χ₁ z)
    (a₂ : AnalyticAt ℂ χ₂ p) (b₂ : χ₂ p = 0) (c₂ : deriv χ₂ p ≠ 0)
    (d₂ : ∀ᶠ z in 𝓝 p, χ₂ (F z) = Λ * χ₂ z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 p, χ₂ z = c * χ₁ z := by
  obtain ⟨ρ, hρ, ψ, h0, h1, h2⟩ := exists_schroeder_inv hF hp a₁ b₁ c₁ d₁ univ_mem
  have h3 : AnalyticAt ℂ ψ 0 := (h1 0 (mem_ball_self hρ)).2.2.2.2
  set h : ℂ → ℂ := fun w => χ₂ (ψ w) with hh
  have h4 : AnalyticAt ℂ h 0 := AnalyticAt.comp_of_eq a₂ h3 h0
  have h00 : h 0 = 0 := by rw [hh]; simp only; rw [h0, b₂]
  have hc : deriv h 0 ≠ 0 := by
    have e1 : HasDerivAt χ₂ (deriv χ₂ p) (ψ 0) := by rw [h0]; exact a₂.differentiableAt.hasDerivAt
    have e2 : HasDerivAt χ₁ (deriv χ₁ p) (ψ 0) := by rw [h0]; exact a₁.differentiableAt.hasDerivAt
    have e3 := h3.differentiableAt.hasDerivAt
    have e4 : HasDerivAt (fun w => χ₁ (ψ w)) 1 0 := by
      refine (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0:ℂ) hρ] with w hw using (h1 w hw).1
    have e5 := (e2.comp (0:ℂ) e3).unique e4
    rw [show deriv h 0 = _ from (e1.comp (0:ℂ) e3).deriv]
    refine mul_ne_zero c₂ fun e6 => ?_
    rw [e6, mul_zero] at e5; exact zero_ne_one e5
  have hψt : Tendsto ψ (𝓝 0) (𝓝 p) := by
    have := h3.continuousAt; rwa [ContinuousAt, h0] at this
  set k := dslope h 0 with hk
  have hkc : ContinuousAt k 0 := (h4.dslope 0).continuousAt
  have hkw : ∀ w, w ≠ 0 → k w = h w / w := by
    intro w hw
    rw [hk, dslope_of_ne _ hw, slope_def_field, h00, sub_zero, sub_zero]
  have hkΛ : ∀ᶠ w in 𝓝 (0:ℂ), k (Λ * w) = k w := by
    filter_upwards [hψt.eventually d₂, ball_mem_nhds (0:ℂ) hρ] with w e1 e2
    by_cases hw : w = 0
    · rw [hw, mul_zero]
    rw [hkw w hw, hkw _ (mul_ne_zero hΛ hw), hh]
    simp only
    rw [← (h1 w e2).2.1, e1]; field_simp
  obtain ⟨μ, hμ, hkμ⟩ : ∃ μ : ℂ, ‖μ‖ < 1 ∧ ∀ᶠ w in 𝓝 (0:ℂ), k (μ * w) = k w := by
    rcases lt_or_gt_of_ne hΛ1 with h5 | h5
    · exact ⟨Λ, h5, hkΛ⟩
    · refine ⟨Λ⁻¹, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h5, ?_⟩
      have h6 : Tendsto (fun w : ℂ => Λ⁻¹ * w) (𝓝 0) (𝓝 0) := by
        have : ContinuousAt (fun w : ℂ => Λ⁻¹ * w) 0 := by fun_prop
        simpa [ContinuousAt] using this
      filter_upwards [h6.eventually hkΛ] with w hw
      rw [← hw, mul_inv_cancel_left₀ hΛ]
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff_ball.1 hkμ
  have h6 : ∀ w ∈ ball (0:ℂ) r, k w = k 0 := by
    intro w hw
    have h7 : ∀ n : ℕ, μ ^ n * w ∈ ball (0:ℂ) r ∧ k (μ ^ n * w) = k w := by
      intro n
      induction n with
      | zero => simpa using hw
      | succ n ih =>
        have e : μ ^ (n+1) * w = μ * (μ ^ n * w) := by ring
        rw [e]
        refine ⟨?_, (h5 _ ih.1).trans ih.2⟩
        rw [mem_ball_zero_iff, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hμ.le).trans_lt (mem_ball_zero_iff.1 ih.1)
    have h8 : Tendsto (fun n : ℕ => μ ^ n * w) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hμ).mul_const w
    have h9 := hkc.tendsto.comp h8
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h7 n).2.symm) h9
  refine ⟨deriv h 0, hc, ?_⟩
  have h7 : Tendsto χ₁ (𝓝 p) (𝓝 0) := by
    have := a₁.continuousAt; rwa [ContinuousAt, b₁] at this
  filter_upwards [h2, h7.eventually (ball_mem_nhds (0:ℂ) hr)] with z e1 e2
  have e3 := h6 _ e2
  have e4 := sub_smul_dslope h 0 (χ₁ z)
  rw [← hk, e3, h00, sub_zero, sub_zero, hk, dslope_same, smul_eq_mul, hh] at e4
  simp only [e1] at e4
  rw [← e4]; ring

end Shishikura
