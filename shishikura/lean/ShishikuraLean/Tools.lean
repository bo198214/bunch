import ShishikuraLean.Density
import ShishikuraLean.Chart

/-!
# Function theory for solutions of the Beltrami equation

Identity theorem, open mapping, maximum principle on the cylinder, removable singularities and
Liouville's theorem: a bounded solution with period `1` is constant.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

/-- A solution near `z` as an analytic function in a chart. -/
lemma Beltrami.analytic_chart (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ e, IsChart μ e ∧ z ∈ e.source ∧ e.source ⊆ O ∧ AnalyticAt ℂ (v ∘ e.symm) (e z) ∧
      (v ∘ e.symm) ∘ e =ᶠ[𝓝 z] v := by
  obtain ⟨e, he, hze, hes⟩ := B.exists_chart z (hO.mem_nhds hz)
  refine ⟨e, he, hze, hes, ?_, ?_⟩
  · refine (he.hol B h hO).analyticAt ((e.isOpen_inter_preimage_symm hO).mem_nhds
      ⟨e.map_source hze, ?_⟩)
    rw [mem_preimage, e.left_inv hze]; exact hz
  · filter_upwards [e.open_source.mem_nhds hze] with w hw
    simp [e.left_inv hw]

lemma tendsto_chart {e : OpenPartialHomeomorph ℂ ℂ} {z : ℂ} (hz : z ∈ e.source) :
    Tendsto e (𝓝[≠] z) (𝓝[≠] (e z)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hz).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_source.mem_nhds hz)] with w h1 h2
  exact fun h => h1 (e.injOn h2 hz h)

/-- Isolated values or local constancy. -/
lemma Beltrami.eventually_const_or (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) (c : ℂ) :
    (∀ᶠ w in 𝓝 z, v w = c) ∨ ∀ᶠ w in 𝓝[≠] z, v w ≠ c := by
  obtain ⟨e, he, hze, hes, ha, hev⟩ := B.analytic_chart h hO hz
  rcases (ha.sub (analyticAt_const (v := c))).eventually_eq_zero_or_eventually_ne_zero
    with h1 | h1
  · left
    filter_upwards [(e.continuousAt hze).eventually h1, hev] with w h2 h3
    rw [← h3]; exact sub_eq_zero.1 h2
  · right
    filter_upwards [(tendsto_chart hze).eventually h1, nhdsWithin_le_nhds hev] with w h2 h3
    rw [← h3]; exact sub_ne_zero.1 h2

/-- Open mapping theorem. -/
lemma Beltrami.open_or_const (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    (∀ᶠ w in 𝓝 z, v w = v z) ∨ 𝓝 (v z) ≤ map v (𝓝 z) := by
  obtain ⟨e, he, hze, hes, ha, hev⟩ := B.analytic_chart h hO hz
  have hvz : (v ∘ e.symm) (e z) = v z := by simp [e.left_inv hze]
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h1 | h1
  · left
    filter_upwards [(e.continuousAt hze).eventually h1, hev] with w h2 h3
    rw [← h3, ← hvz]; exact h2
  · right
    rw [hvz, ← e.map_nhds_eq hze, map_map] at h1
    rwa [← map_congr hev]

/-- Local maxima of the absolute value. -/
lemma Beltrami.const_of_max (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) (hm : IsLocalMax (norm ∘ v) z) :
    ∀ᶠ w in 𝓝 z, v w = v z := by
  rcases B.open_or_const h hO hz with h1 | h1
  · exact h1
  · exfalso
    -- the image of a neighborhood lies in a closed ball around 0, with `v z` on its boundary
    have h2 : closedBall 0 ‖v z‖ ∈ 𝓝 (v z) := by
      apply h1
      rw [mem_map]
      filter_upwards [show ∀ᶠ w in 𝓝 z, (norm ∘ v) w ≤ (norm ∘ v) z from hm] with w hw
      simpa using hw
    have h3 : v z ∈ interior (closedBall (0:ℂ) ‖v z‖) := mem_interior_iff_mem_nhds.2 h2
    by_cases h0 : v z = 0
    · rw [h0, norm_zero, closedBall_zero, interior_singleton] at h3; exact h3
    · rw [interior_closedBall _ (norm_ne_zero_iff.2 h0)] at h3
      simp at h3

/-- **Identity theorem**: a solution on a connected open set that is locally constant at one point
is constant. -/
lemma Beltrami.identity (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) (hc : IsPreconnected O) {z : ℂ} (hz : z ∈ O) {c : ℂ}
    (h0 : ∀ᶠ w in 𝓝 z, v w = c) : ∀ w ∈ O, v w = c := by
  set U := {w | ∀ᶠ w' in 𝓝 w, v w' = c} with hU
  set V := {w | w ∈ O ∧ v w ≠ c} ∪ {w | w ∈ O ∧ ∀ᶠ w' in 𝓝[≠] w, v w' ≠ c} with hV
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hcov : O ⊆ U ∪ {w | w ∈ O ∧ ∀ᶠ w' in 𝓝[≠] w, v w' ≠ c} := by
    intro w hw
    rcases B.eventually_const_or h hO hw c with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨hw, h1⟩
  have hVo : IsOpen {w | w ∈ O ∧ ∀ᶠ w' in 𝓝[≠] w, v w' ≠ c} := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, h1⟩
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [hO.mem_nhds hw, eventually_eventually_nhds.2 h1] with t ht ht2
    refine ⟨ht, ?_⟩
    by_cases htw : t = w
    · rw [htw, eventually_nhdsWithin_iff]; exact h1
    · have : {w}ᶜ ∈ 𝓝 t := isOpen_compl_singleton.mem_nhds htw
      filter_upwards [nhdsWithin_le_nhds ht2, nhdsWithin_le_nhds this] with s hs hs2
      exact hs hs2
  have hdisj : Disjoint U {w | w ∈ O ∧ ∀ᶠ w' in 𝓝[≠] w, v w' ≠ c} := by
    rw [disjoint_left]
    rintro w h1 ⟨_, h2⟩
    have h3 : ∀ᶠ w' in 𝓝[≠] w, v w' = c := nhdsWithin_le_nhds h1
    obtain ⟨t, a, b⟩ := (h3.and h2).exists
    exact b a
  have := hc.subset_left_of_subset_union hUo hVo hdisj hcov ⟨z, hz, h0⟩
  exact fun w hw => (this hw).self_of_nhds

/-- **Maximum principle** on a horizontal strip, for functions with period `1`. -/
lemma Beltrami.max_principle (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (h : IsSol μ v O)
    (hO : IsOpen O) (hp : ∀ w, v (w + 1) = v w) {a b : ℝ} (hab : a < b)
    (hR : ∀ w : ℂ, a ≤ w.im → w.im ≤ b → w ∈ O) {M : ℝ}
    (hM : ∀ w : ℂ, w.im = a ∨ w.im = b → ‖v w‖ ≤ M) (w : ℂ) (h1 : a ≤ w.im) (h2 : w.im ≤ b) :
    ‖v w‖ ≤ M := by
  set K := Icc (0:ℝ) 1 ×ℂ Icc a b with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKO : K ⊆ O := fun w hw => hR w hw.2.1 hw.2.2
  have hvc : ContinuousOn v O := h.smooth.continuousOn
  have hfK : ∀ w : ℂ, a ≤ w.im → w.im ≤ b → fold w ∈ K := fun w h1 h2 =>
    ⟨⟨(fold_mem w).1, (fold_mem w).2.le⟩, by simpa using ⟨h1, h2⟩⟩
  obtain ⟨z, hz, hmax⟩ := hKc.exists_isMaxOn ⟨_, hfK w h1 h2⟩ (hvc.mono hKO).norm
  have hmax' : ∀ w : ℂ, a ≤ w.im → w.im ≤ b → ‖v w‖ ≤ ‖v z‖ := fun w h1 h2 => by
    rw [← per_fold hp w]; exact hmax (hfK w h1 h2)
  refine (hmax' w h1 h2).trans ?_
  by_contra hlt
  rw [not_le] at hlt
  have hza : a < z.im := lt_of_le_of_ne hz.2.1 fun h => (hM z (Or.inl h.symm)).not_gt hlt
  have hzb : z.im < b := lt_of_le_of_ne hz.2.2 fun h => (hM z (Or.inr h)).not_gt hlt
  set T := {w : ℂ | a < w.im ∧ w.im < b} with hT
  have hTo : IsOpen T := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hTc : IsPreconnected T :=
    ((convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)).isPreconnected
  have hTO : T ⊆ O := fun w hw => hR w hw.1.le hw.2.le
  have hloc : ∀ᶠ w in 𝓝 z, v w = v z := by
    refine B.const_of_max (h.mono hTO) hTo ⟨hza, hzb⟩ ?_
    filter_upwards [hTo.mem_nhds (show z ∈ T from ⟨hza, hzb⟩)] with w hw
    exact hmax' w hw.1.le hw.2.le
  have hconst := B.identity (h.mono hTO) hTo hTc ⟨hza, hzb⟩ hloc
  -- the boundary value at height `a`
  have hcl : (z.re + a * I : ℂ) ∈ closure T := by
    have ht : Tendsto (fun n : ℕ => (z.re + (a + (b - a) / (n + 2) : ℝ) * I : ℂ)) atTop
        (𝓝 (z.re + ((a + 0 : ℝ) : ℂ) * I)) := by
      have h3 : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      exact tendsto_const_nhds.add
        (((continuous_ofReal.tendsto _).comp h3).mul tendsto_const_nhds)
    rw [add_zero] at ht
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have hba : 0 < b - a := by linarith
    have hn : (0:ℝ) < n + 2 := by positivity
    have h4 : (b - a) / ((n:ℝ) + 2) < b - a := by
      rw [div_lt_iff₀ hn]
      have : (0:ℝ) ≤ n := n.cast_nonneg
      nlinarith
    have h5 : 0 < (b - a) / ((n:ℝ) + 2) := by positivity
    have h6 : (z.re + ((a + (b - a) / (n + 2) : ℝ) : ℂ) * I : ℂ).im = a + (b - a) / (n + 2) := by
      rw [add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
    change a < Complex.im _ ∧ Complex.im _ < b
    rw [h6]
    constructor <;> linarith
  have hin : (z.re + a * I : ℂ) ∈ O := hR _ (by simp) (by simpa using hab.le)
  have h6 : v (z.re + a * I) = v z := by
    have h7 : ContinuousWithinAt v T (z.re + a * I) := (hvc _ hin).mono hTO
    have h8 : (𝓝[T] (z.re + a * I : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique h7 ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hconst w hw).symm
  exact (hM _ (Or.inl (by simp))).not_gt (h6 ▸ hlt)

/-- Removable singularities: a bounded solution on a punctured neighborhood extends. -/
lemma Beltrami.removable (B : Beltrami μ k) {v : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) {z : ℂ}
    (hz : z ∈ O) (h : IsSol μ v (O \ {z})) {M : ℝ} (hM : ∀ w ∈ O \ {z}, ‖v w‖ ≤ M) :
    ∃ c, ∃ O', IsOpen O' ∧ z ∈ O' ∧ O' ⊆ O ∧ IsSol μ (Function.update v z c) O' := by
  obtain ⟨e, he, hze, hes⟩ := B.exists_chart z (hO.mem_nhds hz)
  have hO' : IsOpen (O \ {z}) := hO.sdiff isClosed_singleton
  have h1 := he.hol B h hO'
  have h2 : DifferentiableOn ℂ (v ∘ e.symm) (e.target \ {e z}) := by
    refine h1.mono fun y hy => ⟨hy.1, hes (e.map_target hy.1), fun h' => hy.2 ?_⟩
    rw [mem_singleton_iff] at h'
    rw [← h', e.right_inv hy.1]; rfl
  have h3 := differentiableOn_update_limUnder_of_bddAbove (e.open_target.mem_nhds
    (e.map_source hze)) h2 ⟨M, by
      rintro _ ⟨y, hy, rfl⟩
      refine hM _ ⟨hes (e.map_target hy.1), fun h' => hy.2 ?_⟩
      rw [mem_singleton_iff] at h'
      rw [← h', e.right_inv hy.1]; rfl⟩
  set c := limUnder (𝓝[≠] (e z)) (v ∘ e.symm)
  refine ⟨c, e.source, e.open_source, hze, hes, ?_⟩
  have h4 : EqOn (Function.update v z c ∘ e.symm) (Function.update (v ∘ e.symm) (e z) c)
      e.target := by
    intro y hy
    by_cases hyz : y = e z
    · subst hyz; simp [e.left_inv hze]
    · have : e.symm y ≠ z := fun h' => hyz (by rw [← h', e.right_inv hy])
      simp [hyz, this]
  have h5 := he.sol_of_hol (v := Function.update v z c) isOpen_univ
    (by simpa using h3.congr h4)
  simpa using h5

end Shishikura
