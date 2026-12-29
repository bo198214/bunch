import ShishikuraLean.SurfForms

/-!
# Existence of the Abel function on the glued surface

There is no square integrable holomorphic differential on the surface except `0`. Hence the
differentials `∂̄φ` are dense in `L²`, and we can correct a smooth Abel function to a
holomorphic one.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ}

/-- A property that is compatible with the gluing holds in a full neighborhood. -/
lemma Surf.spread (S : Surf F p q H V) {P : ℂ → Prop} {X : Set ℂ}
    (opn : ∀ z ∈ X, ∀ᶠ w in 𝓝 z, w ∈ H → w ∈ X) (hX : X ⊆ H)
    (gl : ∀ g ∈ GG F H V, (g ∈ X ↔ F g ∈ X)) (hP : ∀ z ∈ X, P z)
    (inv : ∀ g ∈ GG F H V, g ∈ X → ∀ᶠ w in 𝓝 g, (P (F w) ↔ P w)) :
    ∀ z ∈ X, ∀ᶠ w in 𝓝 z, P w := by
  have hG : ∀ g ∈ GG F H V, g ∈ X → ∀ᶠ w in 𝓝 g, P w ∧ P (F w) := by
    intro g hg hgX
    filter_upwards [opn g hgX, (S.contF hg.1).eventually (opn _ ((gl g hg).1 hgX)),
      inv g hg hgX, S.opn.mem_nhds hg.1] with w a b c d
    rcases S.side w d with h | h
    · have := hP w (a h); exact ⟨this, c.2 this⟩
    · have := hP _ (b h); exact ⟨c.1 this, this⟩
  intro z hz
  rcases S.bdry z (hX hz) with h1 | h1 | ⟨x, hx, rfl⟩
  · filter_upwards [h1, opn z hz] with w a b using hP w (b a)
  · by_cases hF : F z ∈ H
    · exact (hG z ⟨h1, hX hz, hF⟩ hz).mono fun _ h => h.1
    · filter_upwards [S.nhds_of_left h1 hF, opn z hz] with w a b using hP w (b a)
  · by_cases hF : x ∈ H
    · have hg : x ∈ GG F H V := ⟨hx, hF, hX hz⟩
      rw [← (S.an hx).hasStrictDerivAt.map_nhds_eq (S.ne x hx)]
      exact (hG x hg ((gl x hg).2 hz)).mono fun _ h => h.2
    · filter_upwards [S.nhds_of_right hx hF, opn _ hz] with w a b using hP w (b a)

namespace End

variable {E : Set ℂ} {α : ℂ → ℂ} {R : ℝ} {m : ℤ} (S : Surf F p q H V) (N : End F p H V E α R m)
include S N

lemma small {U : Set ℂ} (hU : U ∈ 𝓝 p) : ∃ r, ∀ z ∈ E, r < (α z).im → z ∈ U := by
  have h1 : IsCompact (insert p {z | z ∈ E ∧ R + 1 ≤ (α z).im} \ interior U) := by
    refine (S.compact.of_isClosed_subset (N.closed (R + 1) (by linarith)) ?_).diff isOpen_interior
    rintro z (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (N.sub h.1))
  have h2 : ContinuousOn (fun z => (α z).im)
      (insert p {z | z ∈ E ∧ R + 1 ≤ (α z).im} \ interior U) := by
    rintro z ⟨rfl | h, hz⟩
    · exact absurd (mem_interior_iff_mem_nhds.2 hU) hz
    · exact (continuous_im.continuousAt.comp (N.an z h.1).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := h1.bddAbove_image h2
  refine ⟨max C (R + 1), fun z hz hr => ?_⟩
  by_contra h
  have := hC ⟨z, ⟨Or.inr ⟨hz, ((le_max_right _ _).trans_lt hr).le⟩, fun h' => h (interior_subset h')⟩, rfl⟩
  exact absurd ((le_max_left _ _).trans_lt hr) (not_lt.2 this)

/-- A periodic function of the coordinate as a function on the surface. -/
lemma lift {R' : ℝ} (hR : R ≤ R') {G : ℂ → ℂ} (hG : ∀ ζ : ℂ, R' < ζ.im → AnalyticAt ℂ G ζ)
    (hper : ∀ ζ, G (ζ + 1) = G ζ) : ∃ M : ℂ → ℂ, CS F H V M 0 ∧
      (∀ z ∈ E, R' + 2 < (α z).im → M =ᶠ[𝓝 z] fun w => G (α w)) ∧
      ∀ z ∈ H, z ∉ E → M =ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨c, h0, h1, h2, -, -⟩ := N.cut S (r := R' + 1) (by linarith)
  have him : ∀ z ∈ E, ContinuousAt (fun z => (α z).im) z := fun z hz =>
    continuous_im.continuousAt.comp (N.an z hz).continuousAt
  refine ⟨fun w => c w * G (α w), ⟨fun z hz => ?_, fun g hg => ?_⟩, fun z hz hr => ?_,
    fun z hz hzE => ?_⟩
  · by_cases hzE : z ∈ E
    · rcases lt_or_ge R' (α z).im with h | h
      · have : AnalyticAt ℂ (fun w => G (α w)) z := (hG _ h).comp (N.an z hzE)
        exact (h0.smooth z hz).mul ((this.contDiffAt (n := ∞)).restrict_scalars ℝ)
      · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [h1 z hzE, (him z hzE).eventually
          (gt_mem_nhds (show (α z).im < R' + 1 by linarith))] with w a b
        rw [a, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h2 z hz hzE] with w a; rw [a, zero_mul]
  · by_cases hgE : g ∈ E
    · filter_upwards [h0.inv g hg, N.inv g hg hgE] with w a b
      rw [a, b, per_int hper]; ring
    · filter_upwards [h0.inv g hg, h2 g hg.2.1 hgE] with w a b
      rw [a, b]; ring
  · filter_upwards [h1 z hz, (him z hz).eventually (lt_mem_nhds hr)] with w a b
    rw [a, Real.smoothTransition.one_of_one_le (by linarith)]; simp
  · filter_upwards [h2 z hz hzE] with w a; rw [a, zero_mul]

/-- The derivative of a periodic function of the coordinate, in a full neighborhood. -/
lemma near_deriv {k : ℂ → ℂ} {R' : ℝ} (hR : R ≤ R') {G : ℂ → ℂ}
    (hG : ∀ ζ : ℂ, R' < ζ.im → AnalyticAt ℂ G ζ) (hper : ∀ ζ, G (ζ + 1) = G ζ)
    (hkF : ∀ z ∈ GG F H V, z ∈ E → ∀ᶠ w in 𝓝 z, k (F w) * deriv F w = k w)
    (h : ∀ z ∈ E, R' < (α z).im → deriv G (α z) * deriv α z = k z) :
    ∀ z ∈ E, R' < (α z).im → ∀ᶠ w in 𝓝 z, HasDerivAt (fun w => G (α w)) (k w) w := by
  have N' := N.restrict hR
  have ha : ∀ z ∈ {z | z ∈ E ∧ R' < (α z).im}, AnalyticAt ℂ (fun w => G (α w)) z := fun z hz =>
    (hG _ hz.2).comp (N.an z hz.1)
  have h1 := S.spread (P := fun w => deriv (fun w => G (α w)) w = k w) N'.opn N'.sub N'.glueE
    (fun z hz => by
      rw [← h z hz.1 hz.2]
      exact ((hG _ hz.2).differentiableAt.hasDerivAt.comp z
        (N.an z hz.1).differentiableAt.hasDerivAt).deriv)
    (fun g hg hgE => by
      have hFg := (N'.glueE g hg).1 hgE
      filter_upwards [hkF g hg hgE.1, (N'.inv g hg hgE).eventually_nhds, S.opn.mem_nhds hg.1,
        (S.contF hg.1).eventually (ha _ hFg).eventually_analyticAt] with w a b c d
      have h2 := deriv_F S (f := fun w => G (α w)) (c := 0) c
        (b.mono fun y hy => by simp only [hy, per_int hper, add_zero]) d.differentiableAt
      rw [← a, ← h2]
      exact (mul_left_inj' (S.ne w c)).symm)
  intro z hz hr
  filter_upwards [h1 z ⟨hz, hr⟩, (ha z ⟨hz, hr⟩).eventually_analyticAt] with w a b
  rw [← a]; exact b.differentiableAt.hasDerivAt

end End

namespace Cyl

variable {E₁ E₂ : Set ℂ} {α₁ α₂ : ℂ → ℂ} {R₁ R₂ : ℝ} {m₁ m₂ : ℤ}
  (C : Cyl F p q H V E₁ E₂ α₁ α₂ R₁ R₂ m₁ m₂)
include C

/-- **Liouville's theorem for differentials.** -/
theorem liouville {k : ℂ → ℂ} (hk : ∀ z ∈ H, AnalyticAt ℂ k z)
    (hkF : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, k (F w) * deriv F w = k w)
    (hk2 : ∫⁻ z in H, ‖k z‖ₑ ^ 2 ≠ ⊤) : ∀ z ∈ H, k z = 0 := by
  have := C.p_end
  have fin : ∀ {E : Set ℂ}, E ⊆ H → ∫⁻ z in E, ‖k z‖ₑ ^ 2 ≠ ⊤ := fun h =>
    ((lintegral_mono_set h).trans_lt hk2.lt_top).ne
  obtain ⟨r₁, hr₁, G₁, a1, a2, a3, -, a5⟩ := C.N₁.primitive C.S
    (fun z hz => hk z (C.N₁.sub hz)) (fun z hz _ => hkF z hz) (fin C.N₁.sub)
  obtain ⟨r₂, hr₂, G₂, b1, b2, b3, -, b5⟩ := C.N₂.primitive C.S.symm
    (fun z hz => hk z (C.N₂.sub hz)) (fun z hz _ => hkF z hz) (fin C.N₂.sub)
  obtain ⟨M₁, c1, c2, c3⟩ := C.N₁.lift C.S hr₁ a1 a2
  obtain ⟨M₂, d1, d2, d3⟩ := C.N₂.lift C.S.symm hr₂ b1 b2
  have e1 : ∀ z ∈ E₁, r₁ + 2 < (α₁ z).im → (fun w => M₁ w + M₂ w) =ᶠ[𝓝 z] fun w => G₁ (α₁ w) := by
    intro z hz hr
    filter_upwards [c2 z hz hr, d3 z (C.N₁.sub hz) (disjoint_left.1 C.dis hz)] with w u v
    rw [u, v, add_zero]
  have e2 : ∀ z ∈ E₂, r₂ + 2 < (α₂ z).im → (fun w => M₁ w + M₂ w) =ᶠ[𝓝 z] fun w => G₂ (α₂ w) := by
    intro z hz hr
    filter_upwards [d2 z hz hr, c3 z (C.N₂.sub hz) (disjoint_right.1 C.dis hz)] with w u v
    rw [u, v, zero_add]
  have n1 := C.N₁.near_deriv C.S hr₁ a1 a2 (fun z hz _ => hkF z hz) a5
  have n2 := C.N₂.near_deriv C.S.symm hr₂ b1 b2 (fun z hz _ => hkF z hz) b5
  obtain ⟨φ, h1, h2, h3⟩ := C.primC hk hkF (c1.add d1) (r₁ := r₁ + 2) (r₂ := r₂ + 2)
    (fun z hz hr => by
      filter_upwards [n1 z hz (by linarith), (e1 z hz hr).eventually_nhds] with w u v
      exact u.congr_of_eventuallyEq v)
    (fun z hz hr => by
      filter_upwards [n2 z hz (by linarith), (e2 z hz hr).eventually_nhds] with w u v
      exact u.congr_of_eventuallyEq v)
  set g : ℂ → ℂ := fun w => M₁ w + M₂ w + φ w with hg
  have hgS : CS F H V g (0 + 0 + 0) := (c1.add d1).add h1.toCS
  obtain ⟨cp, hcp⟩ := h1.cp
  obtain ⟨cq, hcq⟩ := h1.cq
  have lp : Tendsto g (𝓝[H] p) (𝓝 cp) := by
    have h4 : Tendsto (fun z => G₁ (α₁ z) + cp) (𝓝[H] p) (𝓝 (0 + cp)) :=
      (a3.comp (tendsto_comap_iff.2 C.N₁.top)).add_const cp
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [C.N₁.nhd, C.N₁.top.eventually_gt_atTop (r₁ + 2), nhdsWithin_le_nhds hcp]
      with z u v w
    rw [hg]; simp only
    rw [w]; exact congrArg (· + _) (e1 z u v).self_of_nhds.symm
  have lq : Tendsto g (𝓝[H] q) (𝓝 cq) := by
    have h4 : Tendsto (fun z => G₂ (α₂ z) + cq) (𝓝[H] q) (𝓝 (0 + cq)) :=
      (b3.comp (tendsto_comap_iff.2 C.N₂.top)).add_const cq
    rw [zero_add] at h4
    refine h4.congr' ?_
    filter_upwards [C.N₂.nhd, C.N₂.top.eventually_gt_atTop (r₂ + 2), nhdsWithin_le_nhds hcq]
      with z u v w
    rw [hg]; simp only
    rw [w]; exact congrArg (· + _) (e2 z u v).self_of_nhds.symm
  set h : ℂ → ℂ := fun z => (g z - cp) * (g z - cq) with hh
  have hha : ∀ z ∈ H, AnalyticAt ℂ h z := fun z hz =>
    ((h2 z hz).sub analyticAt_const).mul ((h2 z hz).sub analyticAt_const)
  have lhp : Tendsto (fun z => ‖h z‖) (𝓝[H] p) (𝓝 0) := by
    have := ((lp.sub_const cp).mul (lp.sub_const cq)).norm
    simpa [hh] using this
  have lhq : Tendsto (fun z => ‖h z‖) (𝓝[H] q) (𝓝 0) := by
    have := ((lq.sub_const cp).mul (lq.sub_const cq)).norm
    simpa [hh] using this
  have hinv : ∀ g₀ ∈ GG F H V, ∀ᶠ w in 𝓝 g₀, h (F w) = h w := fun g₀ hg₀ => by
    filter_upwards [hgS.inv g₀ hg₀] with w hw
    simp only [hh, hw]; ring
  have h0 : ∀ z ∈ H, h z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < ‖h z‖ := norm_pos_iff.2 hne
    have hhc : ContinuousOn (fun z => ‖h z‖) H := fun z hz =>
      (hha z hz).continuousAt.norm.continuousWithinAt
    have hK := C.sickle.isCompact hhc (isClosed_Ici (a := ‖h z‖))
      ((lhp.eventually (gt_mem_nhds hpos)).mono fun w hw => not_le.2 hw)
      ((lhq.eventually (gt_mem_nhds hpos)).mono fun w hw => not_le.2 hw)
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn ⟨z, hz, mem_Ici.2 le_rfl⟩
      (hhc.mono fun w hw => hw.1)
    have h4 := C.sickle.const_of_max (f := h) (v := fun _ => 1) hha
      (fun _ _ => continuousAt_const)
      (fun g hg => (hinv g hg).mono fun w hw => ⟨by rw [hw], rfl⟩) hx.1 one_pos
      fun w hw _ => by
        by_cases hc : ‖h z‖ ≤ ‖h w‖
        · exact hmax ⟨hw, hc⟩
        · exact (not_le.1 hc).le.trans hx.2
    obtain ⟨w, hw, hwH⟩ := ((lhp.eventually (gt_mem_nhds hpos)).and self_mem_nhdsWithin).exists
    have := hx.2
    rw [← h4 w hwH] at this
    exact absurd hw (not_lt.2 this)
  have h0' := C.S.spread (P := fun w => h w = 0) (X := H) (fun z _ => by simp) subset_rfl
    (fun g hg => ⟨fun _ => hg.2.2, fun _ => hg.2.1⟩) h0
    (fun g hg _ => (hinv g hg).mono fun w hw => by simp only [hw])
  intro z hz
  by_contra hne
  have h5 : ∀ᶠ w in 𝓝 z, 2 * g w = cp + cq := by
    have hk' := (hk z hz).continuousAt.eventually_ne hne
    have hgd : ∀ᶠ w in 𝓝 z, HasDerivAt g (k w) w := by
      have h6 := C.S.spread (P := fun w => deriv g w = k w) (X := H) (fun z _ => by simp)
        subset_rfl (fun g hg => ⟨fun _ => hg.2.2, fun _ => hg.2.1⟩) (fun z hz => (h3 z hz).deriv)
        (fun g₀ hg₀ _ => by
          filter_upwards [hkF g₀ hg₀, (hgS.inv g₀ hg₀).eventually_nhds, C.S.opn.mem_nhds hg₀.1,
            (C.S.contF hg₀.1).eventually (h2 _ hg₀.2.2).eventually_analyticAt] with w a b c d
          rw [← a, ← End.deriv_F C.S c b d.differentiableAt]
          exact (mul_left_inj' (C.S.ne w c)).symm)
      filter_upwards [h6 z hz, (h2 z hz).eventually_analyticAt] with w a b
      rw [← a]; exact b.differentiableAt.hasDerivAt
    filter_upwards [hk', hgd, (h0' z hz).eventually_nhds] with w a b c
    have h6 : HasDerivAt h (k w * (g w - cq) + (g w - cp) * k w) w :=
      (b.sub_const cp).mul (b.sub_const cq)
    have h7 : h =ᶠ[𝓝 w] fun _ => 0 := c
    have h8 := (h6.congr_of_eventuallyEq h7.symm).unique (hasDerivAt_const w (0:ℂ))
    have h9 : k w * (2 * g w - (cp + cq)) = 0 := by linear_combination h8
    exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_left a)
  have h6 : HasDerivAt (fun w => 2 * g w) (2 * k z) z := (h3 z hz).const_mul 2
  have h7 := (h6.congr_of_eventuallyEq (EventuallyEq.symm h5)).unique (hasDerivAt_const z (cp + cq))
  exact hne (by simpa using h7)

end Cyl

end Shishikura
