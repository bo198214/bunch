import ShishikuraLean.SurfWeyl

/-!
# The ends of the glued surface

Near `p` the surface is a half cylinder, with a holomorphic coordinate `α`. A holomorphic
differential that is square integrable there has a primitive that tends to `0` at `p`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real ENNReal

namespace Shishikura

/-- The part `E` of `H` near `p` is, after the gluing, a half cylinder with the coordinate `α`. -/
structure End (F : ℂ → ℂ) (p : ℂ) (H V E : Set ℂ) (α : ℂ → ℂ) (R : ℝ) (m : ℤ) : Prop where
  sub : E ⊆ H
  nhd : ∀ᶠ z in 𝓝[H] p, z ∈ E
  opn : ∀ z ∈ E, ∀ᶠ w in 𝓝 z, w ∈ H → w ∈ E
  glueE : ∀ g ∈ GG F H V, (g ∈ E ↔ F g ∈ E)
  an : ∀ z ∈ E, AnalyticAt ℂ α z
  ne : ∀ z ∈ E, deriv α z ≠ 0
  m_ne : m ≠ 0
  inv : ∀ g ∈ GG F H V, g ∈ E → ∀ᶠ w in 𝓝 g, α (F w) = α w + m
  im : ∀ z ∈ E, R < (α z).im
  surj : ∀ ζ : ℂ, R < ζ.im → ∃ z ∈ E, ∃ n : ℤ, α z = ζ + n
  uniq : ∀ z ∈ E, ∀ w ∈ E, ∀ n : ℤ, α z = α w + n →
    (n = 0 ∧ z = w) ∨ (z ∈ GG F H V ∧ w = F z) ∨ (w ∈ GG F H V ∧ z = F w)
  closed : ∀ r > R, IsClosed (insert p {z | z ∈ E ∧ r ≤ (α z).im})
  top : Tendsto (fun z => (α z).im) (𝓝[H] p) atTop

namespace End

variable {F : ℂ → ℂ} {p q : ℂ} {H V E : Set ℂ} {α : ℂ → ℂ} {R : ℝ} {m : ℤ}
  (S : Surf F p q H V) (N : End F p H V E α R m)
include S N

omit S in
lemma injOn : InjOn α E := by
  intro z hz w hw h
  have key : ∀ g ∈ GG F H V, g ∈ E → α (F g) ≠ α g := fun g hg hgE h => by
    rw [(N.inv g hg hgE).self_of_nhds, add_eq_left] at h
    exact N.m_ne (by exact_mod_cast h)
  rcases N.uniq z hz w hw 0 (by simp [h]) with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact h1.2
  · exact absurd h.symm (key z h1 hz)
  · exact absurd h (key w h1 hw)

lemma measE : MeasurableSet E := by
  have : E = H ∩ {z | ∀ᶠ w in 𝓝 z, w ∈ H → w ∈ E} := by
    ext z
    exact ⟨fun h => ⟨N.sub h, N.opn z h⟩, fun h => Eventually.self_of_nhds h.2 h.1⟩
  rw [this]
  exact S.measH.inter isOpen_setOfPred_eventually_nhds.measurableSet

omit N in
lemma deriv_F {f : ℂ → ℂ} {c : ℂ} {g : ℂ} (hg : g ∈ V) (h : ∀ᶠ w in 𝓝 g, f (F w) = f w + c)
    (hf : DifferentiableAt ℂ f (F g)) : deriv f (F g) * deriv F g = deriv f g := by
  have h1 := hf.hasDerivAt.comp g (S.hasDeriv hg)
  have h2 : (f ∘ F) =ᶠ[𝓝 g] fun w => f w + c := h
  have h3 := h1.congr_of_eventuallyEq h2.symm
  have h4 := h3.sub_const c
  simp only [add_sub_cancel_right] at h4
  exact h4.deriv.symm

/-- A differential on the end as a periodic function on a half plane. -/
lemma exists_kappa {k : ℂ → ℂ} (hk : ∀ z ∈ E, AnalyticAt ℂ k z)
    (hkF : ∀ z ∈ GG F H V, z ∈ E → ∀ᶠ w in 𝓝 z, k (F w) * deriv F w = k w) :
    ∃ κ : ℂ → ℂ, (∀ ζ, κ (ζ + 1) = κ ζ) ∧ (∀ z ∈ E, κ (α z) = k z / deriv α z) ∧
      ∀ ζ : ℂ, R < ζ.im → AnalyticAt ℂ κ ζ := by
  classical
  have hdF : ∀ g ∈ GG F H V, g ∈ E → k (F g) / deriv α (F g) = k g / deriv α g := by
    intro g hg hgE
    have h1 := (hkF g hg hgE).self_of_nhds
    have h2 := deriv_F S hg.1 (N.inv g hg hgE)
      (N.an _ ((N.glueE g hg).1 hgE)).differentiableAt
    rw [← h1, ← h2, mul_div_mul_right _ _ (S.ne g hg.1)]
  have hun : ∀ z ∈ E, ∀ w ∈ E, ∀ n : ℤ, α z = α w + n →
      k z / deriv α z = k w / deriv α w := by
    intro z hz w hw n h
    rcases N.uniq z hz w hw n h with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · rw [h1.2]
    · exact (hdF z h1 hz).symm
    · exact hdF w h1 hw
  let P : ℂ → ℂ → Prop := fun ζ z => z ∈ E ∧ ∃ n : ℤ, α z = ζ + n
  set κ : ℂ → ℂ := fun ζ => if h : ∃ z, P ζ z then k h.choose / deriv α h.choose else 0 with hκ
  have hκe : ∀ ζ z, z ∈ E → ∀ n : ℤ, α z = ζ + n → κ ζ = k z / deriv α z := by
    intro ζ z hz n h
    have hex : ∃ z, P ζ z := ⟨z, hz, n, h⟩
    obtain ⟨h1, n', h2⟩ := hex.choose_spec
    simp only [hκ, dif_pos hex]
    refine hun _ h1 z hz (n' - n) ?_
    rw [h2, h]; push_cast; ring
  have hper : ∀ ζ, κ (ζ + 1) = κ ζ := by
    intro ζ
    by_cases h : ∃ z, P ζ z
    · obtain ⟨z, hz, n, hn⟩ := h
      rw [hκe ζ z hz n hn, hκe (ζ + 1) z hz (n - 1) (by rw [hn]; push_cast; ring)]
    · have h' : ¬ ∃ z, P (ζ + 1) z := by
        rintro ⟨z, hz, n, hn⟩
        exact h ⟨z, hz, n + 1, by rw [hn]; push_cast; ring⟩
      simp only [hκ, dif_neg h, dif_neg h']
  refine ⟨κ, hper, fun z hz => hκe _ z hz 0 (by simp), fun ζ hζ => ?_⟩
  have key : ∀ x ∈ E, (H ∈ 𝓝 x ∨ x ∈ V) → AnalyticAt ℂ κ (α x) := by
    intro x hx hxV
    rw [← analyticAt_comp_iff_of_deriv_ne_zero (N.an x hx) (N.ne x hx)]
    have h1 : AnalyticAt ℂ (fun z => k z / deriv α z) x :=
      (hk x hx).div (N.an x hx).deriv (N.ne x hx)
    refine h1.congr ?_
    by_cases hH : H ∈ 𝓝 x
    · filter_upwards [hH, N.opn x hx] with w a b
      exact (hκe _ w (b a) 0 (by simp)).symm
    · have hxV := hxV.resolve_left hH
      have hG : x ∈ GG F H V := ⟨hxV, N.sub hx, by
        by_contra h; exact hH (S.nhds_of_left hxV h)⟩
      have h2 := (N.glueE x hG).1 hx
      filter_upwards [N.opn x hx, (S.contF hxV).eventually (N.opn _ h2), S.opn.mem_nhds hxV,
        (N.inv x hG hx).eventually_nhds, hkF x hG hx,
        (S.contF hxV).eventually (N.an _ h2).eventually_analyticAt] with w a b c d e f
      rcases S.side w c with h | h
      · exact (hκe _ w (a h) 0 (by simp)).symm
      · rw [Function.comp_apply, hκe _ (F w) (b h) m d.self_of_nhds, ← e,
          ← deriv_F S c d f.differentiableAt, mul_div_mul_right _ _ (S.ne w c)]
  obtain ⟨z, hz, n, hn⟩ := N.surj ζ hζ
  have h1 : AnalyticAt ℂ κ (α z) := by
    rcases S.bdry z (N.sub hz) with h | h | ⟨x, hx, rfl⟩
    · exact key z hz (Or.inl h)
    · exact key z hz (Or.inr h)
    · by_cases hxH : x ∈ H
      · have hG : x ∈ GG F H V := ⟨hx, hxH, N.sub hz⟩
        have hxE := (N.glueE x hG).2 hz
        have h2 := key x hxE (Or.inr hx)
        rw [(N.inv x hG hxE).self_of_nhds]
        have h3 : AnalyticAt ℂ (fun ζ : ℂ => κ (ζ + ((-m : ℤ) : ℂ))) (α x + m) := by
          have : AnalyticAt ℂ κ ((fun ζ : ℂ => ζ + ((-m : ℤ) : ℂ)) (α x + m)) := by
            simpa using h2
          exact this.comp (f := fun ζ : ℂ => ζ + ((-m : ℤ) : ℂ))
            (analyticAt_id.add analyticAt_const)
        exact h3.congr (Eventually.of_forall fun w => per_int hper w (-m))
      · exact key _ hz (Or.inl (S.nhds_of_right hx hxH))
  rw [hn] at h1
  have h3 : AnalyticAt ℂ (fun w : ℂ => κ (w + n)) ζ :=
    AnalyticAt.comp (f := fun w : ℂ => w + n) (by simpa using h1)
      (analyticAt_id.add analyticAt_const)
  exact h3.congr (Eventually.of_forall fun w => per_int hper w n)

/-- The part of the end above the height `r`. -/
lemma measEr (r : ℝ) : MeasurableSet {z | z ∈ E ∧ r ≤ (α z).im} := by
  have h1 : ContinuousOn (fun z => (α z).im) E := fun z hz =>
    (continuous_im.continuousAt.comp (N.an z hz).continuousAt).continuousWithinAt
  obtain ⟨t, ht, h⟩ := continuousOn_iff_isClosed.1 h1 (Ici r) isClosed_Ici
  have : {z | z ∈ E ∧ r ≤ (α z).im} = t ∩ E := by
    rw [← h]; ext z; simp [and_comm]
  rw [this]
  exact ht.measurableSet.inter (measE S N)

lemma lintegral_ball {κ : ℂ → ℂ} {k : ℂ → ℂ} (hper : ∀ ζ, κ (ζ + 1) = κ ζ)
    (hκ : ∀ z ∈ E, κ (α z) = k z / deriv α z) {r : ℝ} (hr : R < r) {ζ : ℂ}
    (hζ : r + 1 ≤ ζ.im) :
    ∫⁻ w in ball ζ (1/2), ‖κ w‖ₑ ^ 2 ≤ ∫⁻ z in {z | z ∈ E ∧ r ≤ (α z).im}, ‖k z‖ₑ ^ 2 := by
  set Er := {z | z ∈ E ∧ r ≤ (α z).im} with hEr
  have hErm := measEr S N r
  have hinj : InjOn α Er := (N.injOn).mono fun z hz => hz.1
  have hD : ∀ z ∈ Er, HasFDerivWithinAt α (lin (deriv α z) 0) Er z := fun z hz =>
    (N.an z hz.1).differentiableAt.hasDerivAt.lin.hasFDerivWithinAt
  have hTm : MeasurableSet (α '' Er) := measurable_image_of_fderivWithin hErm hD hinj
  have h1 : ∫⁻ w in α '' Er, ‖κ w‖ₑ ^ 2 = ∫⁻ z in Er, ‖k z‖ₑ ^ 2 := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hErm hD hinj]
    refine setLIntegral_congr_fun hErm fun z hz => ?_
    rw [hκ z hz.1, det_lin, norm_zero, zero_pow two_ne_zero, sub_zero,
      abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← mul_pow,
      ← eNorm_mul, mul_div_cancel₀ _ (N.ne z hz.1)]
  rw [← h1]
  set T : ℤ → Set ℂ := fun n => ball ζ (1/2) ∩ (fun w : ℂ => w + n) ⁻¹' (α '' Er) with hT
  have hcov : ball ζ (1/2) ⊆ ⋃ n, T n := by
    intro w hw
    have h2 : r ≤ w.im := by
      have := (abs_im_le_norm (w - ζ)).trans_lt (by simpa [dist_eq_norm] using hw)
      rw [sub_im, abs_lt] at this
      linarith [this.1]
    obtain ⟨z, hz, n, hn⟩ := N.surj w (hr.trans_le h2)
    refine mem_iUnion.2 ⟨n, hw, z, ⟨hz, ?_⟩, hn⟩
    rw [hn]; simpa using h2
  set T' : ℤ → Set ℂ := fun n => (fun w : ℂ => w + ((-n : ℤ) : ℂ)) ⁻¹' ball ζ (1/2) ∩ α '' Er
    with hT'
  have hTT : ∀ n, T n = (fun w : ℂ => w + n) ⁻¹' T' n := by
    intro n; ext w; simp [hT, hT']
  have hT'm : ∀ n, MeasurableSet (T' n) := fun n =>
    (measurableSet_ball.preimage (by fun_prop)).inter hTm
  have hdis : Pairwise (Function.onFun Disjoint T') := by
    intro n n' hn
    refine disjoint_left.2 fun w a b => hn ?_
    have a1 : ‖w + ((-n : ℤ) : ℂ) - ζ‖ < 1/2 := by
      have h := a.1
      rwa [mem_preimage, mem_ball, dist_eq_norm] at h
    have b1 : ‖w + ((-n' : ℤ) : ℂ) - ζ‖ < 1/2 := by
      have h := b.1
      rwa [mem_preimage, mem_ball, dist_eq_norm] at h
    have c : ‖((n' - n : ℤ) : ℂ)‖ < 1 := by
      have : ((n' - n : ℤ) : ℂ) = (w + ((-n : ℤ) : ℂ) - ζ) - (w + ((-n' : ℤ) : ℂ) - ζ) := by
        push_cast; ring
      rw [this]
      linarith [norm_sub_le (w + ((-n : ℤ) : ℂ) - ζ) (w + ((-n' : ℤ) : ℂ) - ζ)]
    rw [Complex.norm_intCast] at c
    have d : |n' - n| < 1 := by exact_mod_cast c
    have := Int.abs_lt_one_iff.1 d
    omega
  calc ∫⁻ w in ball ζ (1/2), ‖κ w‖ₑ ^ 2 ≤ ∫⁻ w in ⋃ n, T n, ‖κ w‖ₑ ^ 2 :=
        lintegral_mono_set hcov
    _ ≤ ∑' n, ∫⁻ w in T n, ‖κ w‖ₑ ^ 2 := lintegral_iUnion_le _ _
    _ = ∑' n, ∫⁻ w in T' n, ‖κ w‖ₑ ^ 2 := by
        congr 1; ext n
        have h := (measurePreserving_add_right volume (n : ℂ)).setLIntegral_comp_preimage_emb
          (measurableEmbedding_addRight _) (fun w => ‖κ w‖ₑ ^ 2) (T' n)
        rw [hTT, ← h]
        exact lintegral_congr fun w => by rw [per_int hper]
    _ = ∫⁻ w in ⋃ n, T' n, ‖κ w‖ₑ ^ 2 := (lintegral_iUnion hT'm hdis _).symm
    _ ≤ ∫⁻ w in α '' Er, ‖κ w‖ₑ ^ 2 :=
        lintegral_mono_set (iUnion_subset fun n => inter_subset_right)

omit S N in
/-- The absolute value of a holomorphic function is bounded by a square mean. -/
lemma sq_mean : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : ℂ → ℂ) (ζ : ℂ), DifferentiableOn ℂ f (ball ζ (1/2)) →
    ‖f ζ‖ₑ ^ 2 ≤ C * ∫⁻ w in ball ζ (1/2), ‖f w‖ₑ ^ 2 := by
  set ρ : ℝ → ℝ := fun r => max 0 (1 - 4 * r) with hρ
  have hρc : Continuous ρ := by fun_prop
  have hρ0 : ∀ r, 1/4 < r → ρ r = 0 := fun r hr => max_eq_left (by linarith)
  have hρn : ∀ r, 0 ≤ ρ r := fun r => le_max_left _ _
  have hc : Continuous fun t : ℂ => ρ ‖t‖ := hρc.comp continuous_norm
  have hs : HasCompactSupport fun t : ℂ => ρ ‖t‖ :=
    HasCompactSupport.intro (isCompact_closedBall 0 (1/4)) fun t ht => hρ0 _ (by simpa using ht)
  have hpos : 0 < ∫ t : ℂ, ρ ‖t‖ := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs (fun t => hρn _) (x := 0) ?_
    simp [hρ]
  refine ⟨(ENNReal.ofReal (∫ t : ℂ, ρ ‖t‖))⁻¹, by simpa using hpos, fun f ζ hf => ?_⟩
  have h1 := integral_radial hρc hρ0 (show (1/4 : ℝ) < 1/2 by norm_num) (hf.pow 2)
  have h2 : ‖∫ t, ρ ‖t‖ • (f ^ 2) (ζ - t)‖ₑ ≤ ∫⁻ w in ball ζ (1/2), ‖f w‖ₑ ^ 2 := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have h3 : ∫⁻ w in ball ζ (1/2), ‖f w‖ₑ ^ 2 =
        ∫⁻ t, (ball ζ (1/2)).indicator (fun w => ‖f w‖ₑ ^ 2) (ζ - t) := by
      rw [lintegral_sub_left_eq_self (fun w => (ball ζ (1/2)).indicator (fun w => ‖f w‖ₑ ^ 2) w) ζ,
        lintegral_indicator measurableSet_ball]
    rw [h3]
    refine lintegral_mono fun t => ?_
    by_cases ht : ζ - t ∈ ball ζ (1/2)
    · rw [indicator_of_mem ht, eNorm_smul, Pi.pow_apply, eNorm_pow]
      have : ‖ρ ‖t‖‖ₑ ≤ 1 := by
        rw [Real.eNorm_of_nonneg (hρn _)]
        refine ENNReal.ofReal_le_one.2 (max_le zero_le_one ?_)
        linarith [norm_nonneg t]
      exact mul_le_of_le_one_left zero_le this
    · have h4 : 1/2 ≤ ‖t‖ := by simpa [dist_eq_norm] using ht
      rw [hρ0 _ (by linarith)]; simp
  rw [h1, eNorm_smul, Pi.pow_apply, eNorm_pow, Real.eNorm_of_nonneg hpos.le] at h2
  have h5 : ENNReal.ofReal (∫ t : ℂ, ρ ‖t‖) ≠ 0 := by simpa using hpos
  calc ‖f ζ‖ₑ ^ 2 = (ENNReal.ofReal (∫ t : ℂ, ρ ‖t‖))⁻¹ *
        (ENNReal.ofReal (∫ t : ℂ, ρ ‖t‖) * ‖f ζ‖ₑ ^ 2) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h5 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr

lemma tendsto_L2 {k : ℂ → ℂ} (hk2 : ∫⁻ z in E, ‖k z‖ₑ ^ 2 ≠ ⊤) :
    Tendsto (fun r : ℝ => ∫⁻ z in {z | z ∈ E ∧ r ≤ (α z).im}, ‖k z‖ₑ ^ 2) atTop (𝓝 0) := by
  have hsub : ∀ r, {z | z ∈ E ∧ r ≤ (α z).im} ⊆ E := fun r z hz => hz.1
  have h1 : ∀ r, ∫⁻ z in {z | z ∈ E ∧ r ≤ (α z).im}, ‖k z‖ₑ ^ 2 =
      ∫⁻ z in {z | z ∈ E ∧ r ≤ (α z).im}, ‖k z‖ₑ ^ 2 ∂(volume.restrict E) := fun r => by
    rw [Measure.restrict_restrict (measEr S N r), inter_eq_self_of_subset_left (hsub r)]
  simp only [h1]
  refine tendsto_setLIntegral_zero hk2 ?_
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    simpa using (measure_mono N.sub).trans_lt S.vol_lt⟩
  have h2 := tendsto_measure_iInter_atTop (μ := volume.restrict E)
    (s := fun r : ℝ => {z | z ∈ E ∧ r ≤ (α z).im})
    (fun r => (measEr S N r).nullMeasurableSet)
    (fun r r' h z hz => ⟨hz.1, h.trans hz.2⟩) ⟨0, measure_ne_top _ _⟩
  have h3 : ⋂ r : ℝ, {z | z ∈ E ∧ r ≤ (α z).im} = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have := (mem_iInter.1 hz ((α z).im + 1)).2
    linarith
  rw [h3, measure_empty] at h2
  exact h2

/-- **Square integrable differentials at an end.** -/
theorem primitive {k : ℂ → ℂ} (hk : ∀ z ∈ E, AnalyticAt ℂ k z)
    (hkF : ∀ z ∈ GG F H V, z ∈ E → ∀ᶠ w in 𝓝 z, k (F w) * deriv F w = k w)
    (hk2 : ∫⁻ z in E, ‖k z‖ₑ ^ 2 ≠ ⊤) :
    ∃ R' ≥ R, ∃ G : ℂ → ℂ, (∀ ζ : ℂ, R' < ζ.im → AnalyticAt ℂ G ζ) ∧
      (∀ ζ, G (ζ + 1) = G ζ) ∧
      Tendsto G (comap Complex.im atTop) (𝓝 0) ∧ Tendsto (deriv G) (comap Complex.im atTop) (𝓝 0) ∧
      ∀ z ∈ E, R' < (α z).im → deriv G (α z) * deriv α z = k z := by
  obtain ⟨κ, hper, hκ, hκa⟩ := exists_kappa S N hk hkF
  have hperP : Function.Periodic κ ((1:ℝ) : ℂ) := fun ζ => by simpa using hper ζ
  have hκd : ∀ ζ : ℂ, R < ζ.im → DifferentiableAt ℂ κ ζ := fun ζ hζ => (hκa ζ hζ).differentiableAt
  -- `κ` tends to `0`
  have hκ0 : Tendsto κ (comap Complex.im atTop) (𝓝 0) := by
    obtain ⟨C, hC, hCb⟩ := sq_mean
    have h1 : Tendsto (fun ζ : ℂ => C * ∫⁻ z in {z | z ∈ E ∧ ζ.im - 1 ≤ (α z).im}, ‖k z‖ₑ ^ 2)
        (comap Complex.im atTop) (𝓝 0) := by
      have h2 : Tendsto (fun ζ : ℂ => ζ.im - 1) (comap Complex.im atTop) atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_comap
      have h3 := ENNReal.Tendsto.const_mul ((tendsto_L2 S N hk2).comp h2) (Or.inr hC)
      rwa [mul_zero] at h3
    have h2 : Tendsto (fun ζ => ‖κ ζ‖ₑ ^ 2) (comap Complex.im atTop) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (R + 1))] with ζ hζ
      refine (hCb κ ζ fun w hw => (hκd w ?_).differentiableWithinAt).trans ?_
      · have := (abs_im_le_norm (w - ζ)).trans_lt (by simpa [dist_eq_norm] using hw)
        rw [sub_im, abs_lt] at this
        linarith [this.1]
      · exact mul_le_mul' le_rfl
          (lintegral_ball S N hper hκ (r := ζ.im - 1) (by linarith) (by linarith))
    rw [tendsto_zero_iff_eNorm_tendsto_zero]
    have h3 := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp h2
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h3
    refine h3.congr fun ζ => ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; simp
  -- the function on the disk
  have hev : ∀ᶠ ζ in comap Complex.im atTop, DifferentiableAt ℂ κ ζ := by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop R)] with ζ hζ using hκd ζ hζ
  set K := Function.Periodic.cuspFunction 1 κ with hK
  have hK0 : K 0 = 0 := Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos hκ0
  have hKd0 : DifferentiableAt ℂ K 0 := Function.Periodic.differentiableAt_cuspFunction_zero
    one_pos hperP hev (ZeroAtFilter.boundedAtFilter hκ0)
  have hKd : ∀ᶠ y in 𝓝 (0:ℂ), DifferentiableAt ℂ K y := by
    have := Function.Periodic.eventually_differentiableAt_cuspFunction_nhds_ne_zero
      one_pos hperP hev
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with y hy
    by_cases h : y = 0
    · rw [h]; exact hKd0
    · exact hy h
  obtain ⟨ρ, hρ, hρK⟩ := Metric.eventually_nhds_iff_ball.1 hKd
  have hKon : DifferentiableOn ℂ K (ball 0 ρ) := fun y hy => (hρK y hy).differentiableWithinAt
  have hL : DifferentiableOn ℂ (fun y => dslope K 0 y / (2 * π * I)) (ball 0 ρ) :=
    ((differentiableOn_dslope (ball_mem_nhds 0 hρ)).2 hKon).div_const _
  obtain ⟨P₀, hP₀⟩ := hL.isExactOn_ball
  set P : ℂ → ℂ := fun y => P₀ y - P₀ 0 with hP
  have hPd : ∀ y ∈ ball (0:ℂ) ρ, HasDerivAt P (dslope K 0 y / (2 * π * I)) y := fun y hy =>
    (hP₀ y hy).sub_const _
  set Q : ℂ → ℂ := Function.Periodic.qParam 1 with hQ
  have hQt : Tendsto Q (comap Complex.im atTop) (𝓝 0) :=
    (Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ ζ : ℂ, R₁ < ζ.im → Q ζ ∈ ball (0:ℂ) ρ := by
    obtain ⟨t, ht, h⟩ := mem_comap.1 (hQt (ball_mem_nhds 0 hρ))
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht
    exact ⟨a, fun ζ hζ => h (ha _ hζ.le)⟩
  have hQd : ∀ ζ, HasDerivAt Q (Q ζ * (2 * π * I)) ζ := by
    intro ζ
    have := (((hasDerivAt_id ζ).const_mul (2 * π * I : ℂ)).div_const ((1:ℝ) : ℂ)).cexp
    have e : Q = fun x => cexp (2 * π * I * x / ((1:ℝ) : ℂ)) := rfl
    rw [e]; simpa using this
  have hG : ∀ ζ : ℂ, R₁ < ζ.im → HasDerivAt (fun ζ => P (Q ζ)) (κ ζ) ζ := by
    intro ζ hζ
    have h1 := (hPd _ (hR₁ ζ hζ)).comp ζ (hQd ζ)
    have hq : Q ζ ≠ 0 := Function.Periodic.qParam_ne_zero ζ
    have h2 : κ ζ = K (Q ζ) := (Function.Periodic.eq_cuspFunction one_ne_zero hperP ζ).symm
    refine h1.congr_deriv ?_
    rw [h2, dslope_of_ne _ hq, slope_def_field, hK0]
    have := two_pi_I_ne_zero
    field_simp
    simp
  have hop : ∀ ζ : ℂ, R₁ < ζ.im → {ζ : ℂ | R₁ < ζ.im} ∈ 𝓝 ζ := fun ζ hζ =>
    (isOpen_lt continuous_const continuous_im).mem_nhds hζ
  refine ⟨max R R₁, le_max_left _ _, fun ζ => P (Q ζ), fun ζ hζ => ?_, fun ζ => ?_, ?_, ?_, ?_⟩
  · have hζ := (le_max_right R R₁).trans_lt hζ
    exact DifferentiableOn.analyticAt (s := {ζ : ℂ | R₁ < ζ.im})
      (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt) (hop ζ hζ)
  · have : Q (ζ + 1) = Q ζ := by
      have e : ∀ x, Q x = cexp (2 * π * I * x) := fun x => by simp [hQ, Function.Periodic.qParam]
      rw [e, e, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [this]
  · have h1 : ContinuousAt P 0 := (hPd 0 (mem_ball_self hρ)).continuousAt
    have h2 : P 0 = 0 := by simp [hP]
    have := h1.tendsto.comp hQt
    rwa [h2] at this
  · refine hκ0.congr' ?_
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop R₁)] with ζ hζ
    exact (hG ζ hζ).deriv.symm
  · intro z hz hzR
    rw [(hG _ ((le_max_right R R₁).trans_lt hzR)).deriv, hκ z hz, div_mul_cancel₀ _ (N.ne z hz)]

omit S in
lemma restrict {r : ℝ} (hr : R ≤ r) : End F p H V {z | z ∈ E ∧ r < (α z).im} α r m where
  sub z hz := N.sub hz.1
  nhd := N.nhd.and (N.top.eventually_gt_atTop r)
  opn z hz := by
    have h1 := (continuous_im.continuousAt.comp (N.an z hz.1).continuousAt).eventually
      (lt_mem_nhds hz.2)
    filter_upwards [N.opn z hz.1, h1] with w a b h using ⟨a h, b⟩
  glueE g hg := by
    constructor
    · intro h
      refine ⟨(N.glueE g hg).1 h.1, ?_⟩
      rw [(N.inv g hg h.1).self_of_nhds]; simpa using h.2
    · intro h
      have h1 := (N.glueE g hg).2 h.1
      refine ⟨h1, ?_⟩
      have := h.2
      rw [(N.inv g hg h1).self_of_nhds] at this; simpa using this
  an z hz := N.an z hz.1
  ne z hz := N.ne z hz.1
  m_ne := N.m_ne
  inv g hg h := N.inv g hg h.1
  im z hz := hz.2
  surj ζ hζ := by
    obtain ⟨z, hz, n, hn⟩ := N.surj ζ (hr.trans_lt hζ)
    exact ⟨z, ⟨hz, by rw [hn]; simpa using hζ⟩, n, hn⟩
  uniq z hz w hw := N.uniq z hz.1 w hw.1
  closed s hs := by
    convert N.closed s (hr.trans_lt hs) using 2
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hs.trans_le h.2⟩, h.2⟩⟩
  top := N.top

end End

end Shishikura
