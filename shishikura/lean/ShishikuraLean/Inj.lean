import ShishikuraLean.Pole

/-!
# A solution with one simple pole is injective on the cylinder
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory Bornology
open scoped ContDiff

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

/-- The neighborhoods of the upper end of the cylinder. -/
def endTop : Filter ℂ := comap im atTop
/-- The neighborhoods of the lower end of the cylinder. -/
def endBot : Filter ℂ := comap im atBot

lemma eventually_endTop {p : ℂ → Prop} :
    (∀ᶠ w in endTop, p w) ↔ ∃ Y : ℝ, ∀ w : ℂ, Y ≤ w.im → p w := by
  rw [endTop, (atTop_basis.comap im).eventually_iff]; simp

lemma eventually_endBot {p : ℂ → Prop} :
    (∀ᶠ w in endBot, p w) ↔ ∃ Y : ℝ, ∀ w : ℂ, w.im ≤ Y → p w := by
  rw [endBot, (atBot_basis.comap im).eventually_iff]; simp

instance : NeBot endTop := by
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem ht
  exact ⟨y * I, by simpa using hy⟩

instance : NeBot endBot := by
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem ht
  exact ⟨y * I, by simpa using hy⟩

lemma IsPole.tendsto_top {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) :
    ∃ A, Tendsto P endTop (𝓝 A) := by
  obtain ⟨A, hA⟩ := h.top
  refine ⟨A, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  simp only [dist_eq_norm]
  exact eventually_endTop.2 (hA δ hδ)

lemma IsPole.tendsto_bot {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) :
    ∃ A, Tendsto P endBot (𝓝 A) := by
  obtain ⟨A, hA⟩ := h.bot
  refine ⟨A, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  simp only [dist_eq_norm]
  obtain ⟨Y, hY⟩ := hA δ hδ
  exact eventually_endBot.2 ⟨-Y, hY⟩

lemma eventually_Off (w₀ : ℂ) : ∀ᶠ w in 𝓝[≠] w₀, w ∈ Off w₀ := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds w₀ one_pos] with w hw hne n hn
  rw [mem_ball, dist_eq_norm, hn, add_sub_cancel_left, norm_intCast] at hw
  have h0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hw
    exact Int.abs_lt_one_iff.1 this
  exact hne (by rw [mem_singleton_iff, hn, h0]; simp)

lemma IsPole.tendsto_pole {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) :
    Tendsto P (𝓝[≠] w₀) (cobounded ℂ) := by
  obtain ⟨e, V, u, he, hV, hwV, hVe, hu, -, hP⟩ := h.pole
  have h1 : Tendsto (fun w => e w - e w₀) (𝓝[≠] w₀) (𝓝[≠] 0) := by
    have h2 : Tendsto (fun z => z - e w₀) (𝓝[≠] (e w₀)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z => z - e w₀) (𝓝 (e w₀)) (𝓝 (e w₀ - e w₀)) := by
          exact (continuous_id.sub continuous_const).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using sub_ne_zero.2 hz
    exact h2.comp (tendsto_chart (hVe hwV))
  have h3 := tendsto_inv₀_nhdsNE_zero.comp h1
  have h4 : Tendsto u (𝓝[≠] w₀) (𝓝 (u w₀)) :=
    ((hu.contDiffAt hV hwV).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [← tendsto_norm_atTop_iff_cobounded] at h3 ⊢
  have h5 := tendsto_atTop_add_const_right _ (-(‖u w₀‖ + 1)) h3
  refine tendsto_atTop_mono' _ ?_ h5
  filter_upwards [h4.norm.eventually (gt_mem_nhds (lt_add_one ‖u w₀‖)),
    nhdsWithin_le_nhds (hV.mem_nhds hwV)] with w hw hwV
  rw [hP w hwV]
  have := norm_sub_le_norm_add (e w - e w₀)⁻¹ (u w)
  simp only [Function.comp_apply]
  linarith

/-- The product with a solution that vanishes at the pole has a limit. -/
lemma IsPole.tendsto_mul {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) (B : Beltrami μ k)
    {v : ℂ → ℂ} {O : Set ℂ} (hv : IsSol μ v O) (hO : IsOpen O) (hw : w₀ ∈ O) (h0 : v w₀ = 0)
    (a : ℂ) : ∃ d, Tendsto (fun w => (P w - a) * v w) (𝓝[≠] w₀) (𝓝 d) := by
  obtain ⟨e, V, u, he, hV, hwV, hVe, hu, -, hP⟩ := h.pole
  have hs := hVe hwV
  have h1 : DifferentiableAt ℂ (v ∘ e.symm) (e w₀) := by
    refine (he.hol B hv hO).differentiableAt ?_
    exact (e.isOpen_inter_preimage_symm hO).mem_nhds ⟨e.map_source hs, by
      rw [mem_preimage, e.left_inv hs]; exact hw⟩
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1.hasDerivAt).comp (tendsto_chart hs)
  have h3 : Tendsto (fun w => (u w - a) * v w) (𝓝[≠] w₀) (𝓝 ((u w₀ - a) * v w₀)) :=
    (((hu.contDiffAt hV hwV).continuousAt.sub continuousAt_const).mul
      (hv.contDiffAt hO hw).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨_, (h2.add h3).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hwV)] with w hwV
  simp only [Function.comp_apply, slope_def_field, e.left_inv hs, e.left_inv (hVe hwV), h0, hP w hwV]
  ring

open Classical in
/-- Removal of singularities along `w₀ + ℤ`. -/
lemma Beltrami.fill (B : Beltrami μ k) {g : ℂ → ℂ} {O : Set ℂ} {w₀ d : ℂ} (hO : IsOpen O)
    (hOp : ∀ w, w + 1 ∈ O ↔ w ∈ O) (hw : w₀ ∈ O) (hg : ∀ w, g (w + 1) = g w)
    (hs : IsSol μ g (O ∩ Off w₀)) (hd : Tendsto g (𝓝[≠] w₀) (𝓝 d)) :
    (∀ w, (fun w => if w ∈ Off w₀ then g w else d) (w + 1) =
      (fun w => if w ∈ Off w₀ then g w else d) w) ∧
    IsSol μ (fun w => if w ∈ Off w₀ then g w else d) O := by
  set G : ℂ → ℂ := fun w => if w ∈ Off w₀ then g w else d with hG
  have hGp : ∀ w, G (w + 1) = G w := fun w => by simp only [hG, Off_add_one, hg]
  refine ⟨hGp, ?_⟩
  -- near `w₀`
  obtain ⟨O₁, hO₁, hw₁, hs₁⟩ : ∃ O₁, IsOpen O₁ ∧ w₀ ∈ O₁ ∧ IsSol μ G O₁ := by
    have h1 : ∀ᶠ w in 𝓝[≠] w₀, ‖g w‖ ≤ ‖d‖ + 1 :=
      (hd.norm.eventually (gt_mem_nhds (lt_add_one ‖d‖))).mono fun _ h => h.le
    have h2 := (h1.and (eventually_Off w₀)).and
      (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hw) : ∀ᶠ w in 𝓝[≠] w₀, w ∈ O)
    rw [eventually_nhdsWithin_iff] at h2
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have h3 : ball w₀ r \ {w₀} ⊆ O ∩ Off w₀ := fun w hw =>
      ⟨(hb w hw.1 hw.2).2, (hb w hw.1 hw.2).1.2⟩
    obtain ⟨c, O', hO', hwO', hsub, hsol⟩ := B.removable isOpen_ball (mem_ball_self hr)
      (hs.mono h3) (M := ‖d‖ + 1) fun w hw => (hb w hw.1 hw.2).1.1
    have hcd : c = d := by
      have h4 := (continuousAt_update_same.1 (hsol.contDiffAt hO' hwO').continuousAt)
      exact tendsto_nhds_unique h4 hd
    refine ⟨O', hO', hwO', hsol.congr hO' fun w hw => ?_⟩
    by_cases h : w = w₀
    · subst h
      have : w ∉ Off w := fun h => h 0 (by simp)
      simp only [hG, ite_eq_right this, Function.update_self, hcd]
    · simp only [hG, ite_eq_left (h3 ⟨hsub hw, h⟩).2, Function.update_of_ne h]
  refine isSol_of_local fun w hwO => ?_
  by_cases h : w ∈ Off w₀
  · exact ⟨O ∩ Off w₀, hO.inter (isOpen_Off w₀), ⟨hwO, h⟩,
      hs.congr (hO.inter (isOpen_Off w₀)) fun z hz => by simp only [hG, ite_eq_left hz.2]⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, w = w₀ + n := by simpa [Off] using h
    refine ⟨(fun w => w + ((-n : ℤ) : ℂ)) ⁻¹' O₁, hO₁.preimage (by fun_prop), ?_, ?_⟩
    · rw [mem_preimage, hn]; push_cast; simpa using hw₁
    · refine (hs₁.translate (a := ((-n : ℤ) : ℂ)) fun w => per_int B.per w _).congr
        (hO₁.preimage (by fun_prop)) fun z _ => ?_
      exact (per_int hGp z (-n)).symm

/-- A continuous function with period `1` and limits at both ends is bounded. -/
lemma bounded_of_ends {G : ℂ → ℂ} (hG : Continuous G) (hp : ∀ w, G (w + 1) = G w) {A A' : ℂ}
    (h1 : Tendsto G endTop (𝓝 A)) (h2 : Tendsto G endBot (𝓝 A')) : ∃ M, ∀ w, ‖G w‖ ≤ M := by
  obtain ⟨Y, hY⟩ := eventually_endTop.1 (h1.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖)))
  obtain ⟨Z, hZ⟩ := eventually_endBot.1 (h2.norm.eventually (gt_mem_nhds (lt_add_one ‖A'‖)))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := Z) (b := Y))).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max M (max (‖A‖ + 1) (‖A'‖ + 1)), fun w => ?_⟩
  by_cases a : Y ≤ w.im
  · exact (hY w a).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  by_cases b : w.im ≤ Z
  · exact (hZ w b).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [← per_fold hp w]
  refine (hM _ ?_).trans (le_max_left _ _)
  rw [mem_reProdIm, fold_im]
  exact ⟨⟨(fold_mem w).1, (fold_mem w).2.le⟩, (not_le.1 b).le, (not_le.1 a).le⟩

lemma endTop_Off (w₀ : ℂ) : ∀ᶠ w in endTop, w ∈ Off w₀ :=
  eventually_endTop.2 ⟨w₀.im + 1, fun w hw n hn => by
    rw [hn] at hw; simp at hw; linarith⟩

lemma endBot_Off (w₀ : ℂ) : ∀ᶠ w in endBot, w ∈ Off w₀ :=
  eventually_endBot.2 ⟨w₀.im - 1, fun w hw n hn => by
    rw [hn] at hw; simp at hw; linarith⟩

lemma IsPole.not_const {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) {c : ℂ} :
    ¬ ∀ w ∈ Off w₀, P w = c := by
  intro hc
  have h1 : ∀ᶠ w in 𝓝[≠] w₀, P w = c := (eventually_Off w₀).mono hc
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, P w ≠ c :=
    h.tendsto_pole.eventually (eventually_ne_cobounded c)
  obtain ⟨w, hw⟩ := (h1.and h2).exists
  exact hw.2 hw.1

/-- **Injectivity.** -/
theorem IsPole.ne {w₀ w₁ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) (B : Beltrami μ k)
    (h₁ : w₁ ∈ Off w₀) {w : ℂ} (hw₀ : w ∈ Off w₀) (hw₁ : w ∈ Off w₁) : P w ≠ P w₁ := by
  classical
  obtain ⟨P', h'⟩ := B.exists_pole w₁
  have h₀ : w₀ ∈ Off w₁ := Off_symm h₁
  set K : ℂ → ℂ := fun w => (P w - P w₁) * (P' w - P' w₀) with hK
  have hKp : ∀ w, K (w + 1) = K w := fun w => by simp only [hK, h.per, h'.per]
  have hKs : IsSol μ K (Off w₁ ∩ Off w₀) :=
    (((h.sol.sub_const (isOpen_Off _) _).mono inter_subset_right).mul
      ((h'.sol.sub_const (isOpen_Off _) _).mono inter_subset_left)
      ((isOpen_Off _).inter (isOpen_Off _)))
  obtain ⟨d, hd⟩ := h.tendsto_mul B (h'.sol.sub_const (isOpen_Off _) (P' w₀)) (isOpen_Off _) h₀
    (sub_self _) (P w₁)
  obtain ⟨d', hd'⟩ := h'.tendsto_mul B (h.sol.sub_const (isOpen_Off _) (P w₁)) (isOpen_Off _) h₁
    (sub_self _) (P' w₀)
  obtain ⟨p1, s1⟩ := B.fill (isOpen_Off w₁) (fun w => Off_add_one) h₀ hKp hKs hd
  set K₁ : ℂ → ℂ := fun w => if w ∈ Off w₀ then K w else d with hK₁
  have e1 : ∀ w ∈ Off w₀, K₁ w = K w := fun w hw => by simp only [hK₁, ite_eq_left hw]
  have hd₁ : Tendsto K₁ (𝓝[≠] w₁) (𝓝 d') := by
    refine hd'.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Off w₀).mem_nhds h₁)] with w hw
    rw [e1 w hw]; simp only [hK]; ring
  obtain ⟨p2, s2⟩ := B.fill isOpen_univ (fun w => by simp) (mem_univ w₁) p1
    (by rw [univ_inter]; exact s1) hd₁
  set K₂ : ℂ → ℂ := fun w => if w ∈ Off w₁ then K₁ w else d' with hK₂
  have e2 : ∀ w ∈ Off w₀, w ∈ Off w₁ → K₂ w = K w := fun w hw hw' => by
    simp only [hK₂, ite_eq_left hw', e1 w hw]
  obtain ⟨A, hA⟩ := h.tendsto_top
  obtain ⟨A', hA'⟩ := h'.tendsto_top
  obtain ⟨C, hC⟩ := h.tendsto_bot
  obtain ⟨C', hC'⟩ := h'.tendsto_bot
  have t1 : Tendsto K₂ endTop (𝓝 ((A - P w₁) * (A' - P' w₀))) := by
    refine ((hA.sub_const _).mul (hA'.sub_const _)).congr' ?_
    filter_upwards [endTop_Off w₀, endTop_Off w₁] with w a b using (e2 w a b).symm
  have t2 : Tendsto K₂ endBot (𝓝 ((C - P w₁) * (C' - P' w₀))) := by
    refine ((hC.sub_const _).mul (hC'.sub_const _)).congr' ?_
    filter_upwards [endBot_Off w₀, endBot_Off w₁] with w a b using (e2 w a b).symm
  have hcont : Continuous K₂ := (contDiffOn_univ.1 s2.smooth).continuous
  obtain ⟨M, hM⟩ := bounded_of_ends hcont p2 t1 t2
  have hc := B.liouville s2 p2 hM
  intro heq
  have hz : ∀ z ∈ Off w₀, z ∈ Off w₁ → K z = 0 := by
    intro z a b
    rw [← e2 z a b, hc z, ← hc w, e2 w hw₀ hw₁]
    simp only [hK, heq, sub_self, zero_mul]
  refine h.not_const (B.identity h.sol (isOpen_Off _) (isPreconnected_Off _) h₁ (c := P w₁) ?_)
  have h2 : ∀ᶠ z in 𝓝[≠] w₁, P z = P w₁ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Off w₀).mem_nhds h₁),
      eventually_Off w₁, h'.tendsto_pole.eventually (eventually_ne_cobounded (P' w₀))] with z a b c
    have := hz z a b
    simp only [hK, mul_eq_zero, sub_eq_zero] at this
    exact this.resolve_right c
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with z hz
  by_cases h3 : z = w₁
  · rw [h3]
  · exact hz h3

end Shishikura
