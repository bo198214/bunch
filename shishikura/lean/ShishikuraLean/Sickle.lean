import Mathlib

/-!
# Abel functions on a sickle

A sickle is a region `H` between a curve `G` and its image `F G`. Both curves join the points `p`
and `q`, which do not belong to `H`. We prove that an Abel function on `H` is determined up to a
constant by its behavior at `p` and `q`, and that its values cover `ℂ / ℤ`.

The proof does not need a theorem about curves in the plane. The properties of `H` that are used
are the fields of `Sickle`.
-/

open Complex Metric Set Filter Topology
open scoped Pointwise

namespace Shishikura

/-- The region `H` between the curve `G` and its image under `F`, with ends at `p` and `q`. -/
structure Sickle (F : ℂ → ℂ) (p q : ℂ) (H G : Set ℂ) : Prop where
  conn : IsPreconnected H
  compact : IsCompact (insert p (insert q H))
  p_notMem : p ∉ H
  q_notMem : q ∉ H
  p_end : NeBot (𝓝[H] p)
  q_end : NeBot (𝓝[H] q)
  sub : G ⊆ H
  /-- the other points are interior points or belong to one of the two curves -/
  bdry : ∀ z ∈ H, H ∈ 𝓝 z ∨ z ∈ G ∨ ∃ g ∈ G, F g = z
  maps : ∀ g ∈ G, F g ∈ H
  /-- near `G` a point belongs to `H` or its image does -/
  glue : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, z ∈ H ∨ F z ∈ H

variable {F : ℂ → ℂ} {p q : ℂ} {H G : Set ℂ}

lemma Sickle.symm (S : Sickle F p q H G) : Sickle F q p H G where
  conn := S.conn
  compact := by rw [insert_comm]; exact S.compact
  p_notMem := S.q_notMem
  q_notMem := S.p_notMem
  p_end := S.q_end
  q_end := S.p_end
  sub := S.sub
  bdry := S.bdry
  maps := S.maps
  glue := S.glue

/-- A closed part of `H` that stays away from `p` and `q` is compact. -/
lemma Sickle.isCompact (S : Sickle F p q H G) {g : ℂ → ℝ} (hg : ContinuousOn g H) {T : Set ℝ}
    (hT : IsClosed T) (hp : ∀ᶠ z in 𝓝[H] p, g z ∉ T) (hq : ∀ᶠ z in 𝓝[H] q, g z ∉ T) :
    IsCompact {z ∈ H | g z ∈ T} := by
  refine S.compact.of_isClosed_subset ?_ fun z hz => by simp [hz.1]
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hend : ∀ {r}, (∀ᶠ z in 𝓝[H] r, g z ∉ T) → {z ∈ H | g z ∈ T}ᶜ ∈ 𝓝 r := fun h => by
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z h1 h2 using h1 h2.1 h2.2
  by_cases h : z ∈ insert p (insert q H)
  · rcases h with rfl | rfl | h
    · exact hend hp
    · exact hend hq
    · have h1 : g z ∉ T := fun h1 => hz ⟨h, h1⟩
      exact hend ((hg z h).eventually (hT.isOpen_compl.mem_nhds h1))
  · filter_upwards [S.compact.isClosed.isOpen_compl.mem_nhds h] with w hw h1
    exact hw (by simp [h1.1])

/-- **Maximum principle on the glued surface.** `f` is analytic near `H`, its absolute value is
compatible with the gluing, and it has a maximum over a part of `H` that is a neighborhood. -/
lemma Sickle.const_of_max (S : Sickle F p q H G) {f : ℂ → ℂ} {v : ℂ → ℝ}
    (hf : AnalyticOnNhd ℂ f H) (hv : ∀ z ∈ H, ContinuousAt v z)
    (hF : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, ‖f (F z)‖ = ‖f z‖ ∧ v (F z) = v z) {z : ℂ} (hz : z ∈ H)
    (hz0 : 0 < v z) (hm : ∀ w ∈ H, 0 < v w → ‖f w‖ ≤ ‖f z‖) : ∀ w ∈ H, ‖f w‖ = ‖f z‖ := by
  -- a point with the same values and a full neighborhood
  obtain ⟨x, hx, hxz, hx0, hmax⟩ : ∃ x ∈ H, ‖f x‖ = ‖f z‖ ∧ 0 < v x ∧
      ∀ᶠ w in 𝓝 x, ‖f w‖ ≤ ‖f x‖ := by
    have key : ∀ g ∈ G, 0 < v g → ‖f g‖ = ‖f z‖ → ∀ᶠ w in 𝓝 g, ‖f w‖ ≤ ‖f g‖ := by
      intro g hg h0 h1
      filter_upwards [S.glue g hg, hF g hg,
        (hv g (S.sub hg)).eventually (lt_mem_nhds h0)] with w a b c
      rw [h1]
      rcases a with a | a
      · exact hm w a c
      · rw [← b.1]; exact hm _ a (by rw [b.2]; exact c)
    rcases S.bdry z hz with h | h | ⟨g, hg, rfl⟩
    · refine ⟨z, hz, rfl, hz0, ?_⟩
      filter_upwards [h, (hv z hz).eventually (lt_mem_nhds hz0)] with w a b using hm w a b
    · exact ⟨z, hz, rfl, hz0, key z h hz0 rfl⟩
    · have h1 := (hF g hg).self_of_nhds
      exact ⟨g, S.sub hg, h1.1.symm, h1.2 ▸ hz0, key g hg (h1.2 ▸ hz0) h1.1.symm⟩
  have h1 : ∀ᶠ w in 𝓝 x, f w = f x :=
    Complex.eventually_eq_of_isLocalMax_norm
      ((hf x hx).eventually_analyticAt.mono fun w hw => hw.differentiableAt) hmax
  have h2 := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const S.conn hx h1
  intro w hw
  rw [h2 hw, hxz]

/-- Phragmén–Lindelöf at the end `p`. -/
lemma Sickle.bound (S : Sickle F p q H G) {δ β : ℂ → ℂ} (hδ : AnalyticOnNhd ℂ δ H)
    (hβ : AnalyticOnNhd ℂ β H)
    (hF : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, δ (F z) = δ z ∧ (β (F z)).im = (β z).im)
    (hp : Tendsto (fun z => (β z).im) (𝓝[H] p) atTop)
    (hq : Tendsto (fun z => (β z).im) (𝓝[H] q) atBot) {C : ℝ} (hC : ∀ᶠ z in 𝓝[H] p, ‖δ z‖ ≤ C)
    {M : ℝ} (hM : ∀ z ∈ H, (β z).im = 0 → ‖δ z‖ ≤ M) {z : ℂ} (hz : z ∈ H) (hz0 : 0 ≤ (β z).im) :
    ‖δ z‖ ≤ M := by
  have := S.p_end
  have := S.q_end
  have hvc : ContinuousOn (fun z => (β z).im) H := continuous_im.comp_continuousOn hβ.continuousOn
  -- the level set is not empty
  obtain ⟨z₀, hz₀, hz₀0⟩ : ∃ z ∈ H, (β z).im = 0 := by
    obtain ⟨a, ha, ha'⟩ := ((hp.eventually_ge_atTop 0).and self_mem_nhdsWithin).exists
    obtain ⟨b, hb, hb'⟩ := ((hq.eventually_le_atBot 0).and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, h⟩ := S.conn.intermediate_value hb' ha' hvc ⟨hb, ha⟩
    exact ⟨z, hz, h⟩
  -- the bound with a factor
  have key : ∀ ε > 0, ‖δ z‖ * Real.exp (-(ε * (β z).im)) ≤ M := by
    intro ε hε
    by_contra hcon
    rw [not_le] at hcon
    set f : ℂ → ℂ := fun z => δ z * cexp (I * ε * β z) with hf
    have hfn : ∀ z, ‖f z‖ = ‖δ z‖ * Real.exp (-(ε * (β z).im)) := by
      intro z
      rw [hf, norm_mul, norm_exp]; congr 2; simp
    have hfa : AnalyticOnNhd ℂ f H := hδ.mul fun z hz => (analyticAt_const.mul (hβ z hz)).cexp
    rw [← hfn] at hcon
    -- the maximum over the upper part
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₀ hz₀ hz₀0)
    have hsmall : ∀ᶠ w in 𝓝[H] p, ‖f w‖ < ‖f z‖ := by
      have h1 : Tendsto (fun w => C * Real.exp (-(ε * (β w).im))) (𝓝[H] p) (𝓝 (C * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hp.const_mul_atTop hε)).const_mul C
      rw [mul_zero] at h1
      filter_upwards [hC, h1.eventually (gt_mem_nhds (hM0.trans_lt hcon))] with w a b
      rw [hfn]
      exact (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_lt b
    have hc1 : IsCompact {w ∈ H | min (β w).im (‖f w‖ - ‖f z‖) ∈ Ici (0:ℝ)} := by
      refine S.isCompact (g := fun w => min (β w).im (‖f w‖ - ‖f z‖))
        (ContinuousOn.inf hvc (hfa.continuousOn.norm.sub continuousOn_const)) isClosed_Ici ?_ ?_
      · filter_upwards [hsmall] with w hw h
        have := (le_min_iff.1 (mem_Ici.1 h)).2; linarith
      · filter_upwards [hq.eventually_lt_atBot 0] with w hw h
        have := (le_min_iff.1 (mem_Ici.1 h)).1; linarith
    obtain ⟨x, hx, hmax⟩ := hc1.exists_isMaxOn (f := fun w => ‖f w‖)
      ⟨z, hz, le_min hz0 (by simp)⟩ (hfa.continuousOn.norm.mono fun w hw => hw.1)
    have hx1 := le_min_iff.1 (mem_Ici.1 hx.2)
    have hfx : M < ‖f x‖ := by linarith [hx1.2]
    have hx0 : 0 < (β x).im := by
      refine lt_of_le_of_ne hx1.1 fun h => ?_
      have := hM x hx.1 h.symm
      rw [hfn, ← h] at hfx; simp at hfx; linarith
    have hconst := S.const_of_max (v := fun z => (β z).im) hfa
      (fun w hw => continuous_im.continuousAt.comp (hβ w hw).continuousAt)
      (fun g hg => by
        filter_upwards [hF g hg] with w hw
        exact ⟨by rw [hfn, hfn, hw.1, hw.2], hw.2⟩) hx.1 hx0 (fun w hw hw0 => by
        by_cases h : ‖f z‖ ≤ ‖f w‖
        · exact hmax ⟨hw, le_min hw0.le (by linarith)⟩
        · linarith [hx1.2]) z₀ hz₀
    have h2 := hM z₀ hz₀ hz₀0
    rw [hfn, hz₀0] at hconst; simp at hconst; linarith
  have h1 : Tendsto (fun ε : ℝ => ‖δ z‖ * Real.exp (-(ε * (β z).im))) (𝓝[>] 0)
      (𝓝 (‖δ z‖ * Real.exp (-(0 * (β z).im)))) := by
    have : Continuous fun ε : ℝ => ‖δ z‖ * Real.exp (-(ε * (β z).im)) := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h1
  exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- An Abel function on a sickle whose imaginary part tends to `±∞` at the ends. -/
structure IsAbel (F : ℂ → ℂ) (p q : ℂ) (H G : Set ℂ) (β : ℂ → ℂ) : Prop where
  an : AnalyticOnNhd ℂ β H
  abel : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, β (F z) = β z + 1
  top : Tendsto (fun z => (β z).im) (𝓝[H] p) atTop
  bot : Tendsto (fun z => (β z).im) (𝓝[H] q) atBot

/-- **Uniqueness.** Two Abel functions on a sickle whose difference is bounded near both ends
differ by a constant. -/
theorem Sickle.unique (S : Sickle F p q H G) {α β : ℂ → ℂ} (hβ : IsAbel F p q H G β)
    (hα : AnalyticOnNhd ℂ α H) (hαF : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, α (F z) = α z + 1) {C : ℝ}
    (hp : ∀ᶠ z in 𝓝[H] p, ‖α z - β z‖ ≤ C) (hq : ∀ᶠ z in 𝓝[H] q, ‖α z - β z‖ ≤ C) :
    ∃ c, ∀ z ∈ H, α z = β z + c := by
  have := S.p_end
  have := S.q_end
  set δ : ℂ → ℂ := fun z => α z - β z with hδ
  have hδa : AnalyticOnNhd ℂ δ H := hα.sub hβ.an
  have hδF : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, δ (F z) = δ z := fun g hg => by
    filter_upwards [hαF g hg, hβ.abel g hg] with z a b
    simp only [hδ, a, b]; ring
  have hvc : ContinuousOn (fun z => (β z).im) H :=
    continuous_im.comp_continuousOn hβ.an.continuousOn
  have hc : IsCompact {z ∈ H | (β z).im ∈ ({0} : Set ℝ)} := by
    refine S.isCompact hvc isClosed_singleton ?_ ?_
    · filter_upwards [hβ.top.eventually_gt_atTop 0] with z hz h
      exact absurd h (by simpa using hz.ne')
    · filter_upwards [hβ.bot.eventually_lt_atBot 0] with z hz h
      exact absurd h (by simpa using hz.ne)
  obtain ⟨z₀, hz₀, hz₀0⟩ : ∃ z ∈ H, (β z).im = 0 := by
    obtain ⟨a, ha, ha'⟩ := ((hβ.top.eventually_ge_atTop 0).and self_mem_nhdsWithin).exists
    obtain ⟨b, hb, hb'⟩ := ((hβ.bot.eventually_le_atBot 0).and self_mem_nhdsWithin).exists
    obtain ⟨z, hz, h⟩ := S.conn.intermediate_value hb' ha' hvc ⟨hb, ha⟩
    exact ⟨z, hz, h⟩
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn (f := fun w => ‖δ w‖) ⟨z₀, hz₀, hz₀0⟩
    (hδa.continuousOn.norm.mono fun w hw => hw.1)
  have hM : ∀ z ∈ H, (β z).im = 0 → ‖δ z‖ ≤ ‖δ x‖ := fun z hz h => hmax ⟨hz, h⟩
  have hall : ∀ z ∈ H, ‖δ z‖ ≤ ‖δ x‖ := by
    intro z hz
    rcases le_total 0 (β z).im with h | h
    · refine S.bound hδa hβ.an (fun g hg => ?_) hβ.top hβ.bot hp hM hz h
      filter_upwards [hδF g hg, hβ.abel g hg] with w a b
      exact ⟨a, by rw [b]; simp⟩
    · refine S.symm.bound (β := fun z => -β z) hδa hβ.an.neg (fun g hg => ?_) ?_ ?_ hq
        (fun z hz h => hM z hz (by simpa using h)) hz (by simpa using h)
      · filter_upwards [hδF g hg, hβ.abel g hg] with w a b
        exact ⟨a, by rw [b]; simp⟩
      · simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp hβ.bot
      · simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp hβ.top
  -- `δ` has a maximum, thus is constant; `δ + δ x` attains the maximum only at `δ x`
  have h1 := S.const_of_max (f := fun z => δ z + δ x) (v := fun _ => 1)
    (hδa.add analyticOnNhd_const) (fun _ _ => continuousAt_const)
    (fun g hg => by filter_upwards [hδF g hg] with w hw; exact ⟨by rw [hw], rfl⟩) hx.1 one_pos
    fun w hw _ => by
      have h2 : ‖δ x + δ x‖ = 2 * ‖δ x‖ := by rw [← two_mul, norm_mul]; norm_num
      rw [h2]; linarith [norm_add_le (δ w) (δ x), hall w hw]
  refine ⟨δ x, fun z hz => ?_⟩
  have h2 : ‖δ x + δ x‖ = 2 * ‖δ x‖ := by rw [← two_mul, norm_mul]; norm_num
  have h3 := h1 z hz
  rw [h2] at h3
  have h4 : δ z = δ x := by
    have h5 := parallelogram_law_with_norm ℝ (δ z) (δ x)
    rw [h3] at h5
    have h6 := hall z hz
    have h7 : ‖δ z - δ x‖ = 0 := by
      nlinarith [norm_nonneg (δ z), norm_nonneg (δ z - δ x), norm_nonneg (δ x)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h7)
  rw [← h4]; simp only [hδ]; ring

/-- **Covering.** The values of an Abel function on a sickle and their translates by integers
cover the plane. -/
theorem Sickle.cover (S : Sickle F p q H G) {β : ℂ → ℂ} (hβ : IsAbel F p q H G β) (ζ : ℂ) :
    ∃ z ∈ H, ∃ n : ℤ, β z = ζ + n := by
  have := S.p_end
  have := S.q_end
  set V : Set ℂ := {ζ | ∃ z ∈ H, ∃ n : ℤ, β z = ζ + n} with hV
  have hvc : ContinuousOn (fun z => (β z).im) H :=
    continuous_im.comp_continuousOn hβ.an.continuousOn
  have hshift : ∀ {ζ : ℂ} (m : ℤ), ζ + m ∈ V → ζ ∈ V := by
    rintro ζ m ⟨z, hz, n, hn⟩
    exact ⟨z, hz, n + m, by rw [hn]; push_cast; ring⟩
  -- `β` is open
  have hopen : ∀ z ∈ H, 𝓝 (β z) ≤ map β (𝓝 z) := by
    intro z hz
    refine (hβ.an z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
    have h1 := hβ.an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const S.conn hz h
    obtain ⟨a, ha, ha'⟩ := ((hβ.top.eventually_gt_atTop (β z).im).and self_mem_nhdsWithin).exists
    rw [h1 ha'] at ha
    exact lt_irrefl _ ha
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    have key : ∀ z ∈ H, V ∈ 𝓝 (β z) := by
      have h1 : ∀ g ∈ G, V ∈ 𝓝 (β g) := by
        intro g hg
        refine hopen g (S.sub hg) ?_
        rw [mem_map]
        filter_upwards [S.glue g hg, hβ.abel g hg] with w a b
        rcases a with a | a
        · exact ⟨w, a, 0, by simp⟩
        · exact ⟨F w, a, 1, by rw [b]; simp⟩
      intro z hz
      rcases S.bdry z hz with h | h | ⟨g, hg, rfl⟩
      · refine hopen z hz ?_
        rw [mem_map]
        filter_upwards [h] with w hw using ⟨w, hw, 0, by simp⟩
      · exact h1 z h
      · rw [(hβ.abel g hg).self_of_nhds]
        have h2 : Tendsto (fun ζ : ℂ => ζ - 1) (𝓝 (β g + 1)) (𝓝 (β g)) := by
          have : Continuous fun ζ : ℂ => ζ - 1 := by fun_prop
          simpa using this.tendsto (β g + 1)
        filter_upwards [h2.eventually (h1 g hg)] with ζ hζ
        exact hshift (-1) (by push_cast; rwa [← sub_eq_add_neg])
    rintro ζ ⟨z, hz, n, hn⟩
    have h2 : Tendsto (fun ζ : ℂ => ζ + n) (𝓝 ζ) (𝓝 (β z)) := by
      rw [hn]
      have : Continuous fun ζ : ℂ => ζ + n := by fun_prop
      exact this.tendsto ζ
    filter_upwards [h2.eventually (key z hz)] with ζ hζ using hshift n hζ
  have hVc : IsClosed V := by
    refine isClosed_of_closure_subset fun ζ hζ => ?_
    set R := |ζ.im| + 1 with hR
    have hK : IsCompact {z ∈ H | (β z).im ∈ Icc (-R) R} := by
      refine S.isCompact hvc isClosed_Icc ?_ ?_
      · filter_upwards [hβ.top.eventually_gt_atTop R] with z hz h
        exact absurd h.2 (not_le.2 hz)
      · filter_upwards [hβ.bot.eventually_lt_atBot (-R)] with z hz h
        exact absurd h.1 (not_le.2 hz)
    have hT : IsClosed (β '' {z ∈ H | (β z).im ∈ Icc (-R) R} + range ((↑) : ℤ → ℂ)) :=
      isClosed_range_intCast.add_left_of_isCompact
        (hK.image_of_continuousOn (hβ.an.continuousOn.mono fun z hz => hz.1))
    have h1 : ζ ∈ β '' {z ∈ H | (β z).im ∈ Icc (-R) R} + range ((↑) : ℤ → ℂ) := by
      rw [← hT.closure_eq]
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      have hN : {w : ℂ | |w.im| < R} ∈ 𝓝 ζ :=
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [hR])
      obtain ⟨w, ⟨hwU, hwN⟩, z, hz, n, hn⟩ := mem_closure_iff_nhds.1 hζ _ (inter_mem hU hN)
      refine ⟨w, hwU, β z, ⟨z, ⟨hz, ?_⟩, rfl⟩, ((-n : ℤ) : ℂ), ⟨-n, rfl⟩, by
        simp only [hn]; push_cast; ring⟩
      have h2 : (β z).im = w.im := by rw [hn]; simp
      rw [h2]
      exact ⟨(abs_lt.1 hwN).1.le, (abs_lt.1 hwN).2.le⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, _, ⟨n, rfl⟩, h2⟩ := h1
    exact ⟨z, hz.1, -n, by rw [← h2]; push_cast; ring⟩
  have hne : V.Nonempty := by
    obtain ⟨a, ha⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin (a := p) (s := H))
    exact ⟨β a, a, ha, 0, by simp⟩
  have h : ζ ∈ V := by rw [IsClopen.eq_univ ⟨hVc, hVo⟩ hne]; exact mem_univ ζ
  exact h

end Shishikura
