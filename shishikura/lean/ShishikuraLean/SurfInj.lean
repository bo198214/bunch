import ShishikuraLean.SurfMain
import ShishikuraLean.Pole

/-!
# Injectivity of the Abel function on the glued surface
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ}

/-- Two points of `H` that are equal on the glued surface. -/
def SRel (F : ℂ → ℂ) (H V : Set ℂ) (z w : ℂ) : Prop :=
  z = w ∨ (z ∈ GG F H V ∧ w = F z) ∨ (w ∈ GG F H V ∧ z = F w)

lemma SRel.symm {z w : ℂ} (h : SRel F H V z w) : SRel F H V w z := by
  rcases h with h | h | h
  exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]

namespace Surf
variable (S : Surf F p q H V)
include S

lemma rel_iff : ∃ r : ℂ → ℂ, ∀ z ∈ H, ∀ w ∈ H, SRel F H V z w ↔ r z = r w := by
  classical
  refine ⟨fun z => if z ∈ F '' V then JJ F V z else z, fun z hz w hw => ?_⟩
  have h1 : ∀ x ∈ V, x ∉ F '' V := by
    rintro _ hx ⟨y, hy, rfl⟩; exact S.disj y hy hx
  have key : ∀ g ∈ GG F H V, (if F g ∈ F '' V then JJ F V (F g) else F g) =
      if g ∈ F '' V then JJ F V g else g := by
    intro g hg
    simp only [mem_image_of_mem F hg.1, h1 g hg.1, ite_true, ite_false, S.J_F hg.1]
  constructor
  · rintro (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · rfl
    · exact (key z h).symm
    · exact key w h
  · intro h
    simp only at h
    split_ifs at h with a b b
    · obtain ⟨x, hx, rfl⟩ := a; obtain ⟨y, hy, rfl⟩ := b
      rw [S.J_F hx, S.J_F hy] at h; exact Or.inl (by rw [h])
    · obtain ⟨x, hx, rfl⟩ := a
      rw [S.J_F hx] at h; subst h; exact Or.inr (Or.inr ⟨⟨hx, hw, hz⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := b
      rw [S.J_F hx] at h; subst h; exact Or.inr (Or.inl ⟨⟨hx, hz, hw⟩, rfl⟩)
    · exact Or.inl h

lemma notGG_near {z : ℂ} (hz : z ∈ H) (h : z ∉ V) : ∀ᶠ w in 𝓝 z, w ∉ GG F H V := by
  have h1 : z ∉ closure (GG F H V) := fun h2 => by
    rcases S.cl h2 with rfl | rfl | h3
    exacts [S.p_notMem hz, S.q_notMem hz, h h3]
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with w hw h2 using hw (subset_closure h2)

/-- The relation is closed. -/
lemma sep {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H) (h : ¬ SRel F H V a b) :
    ∃ U ∈ 𝓝 a, ∃ W ∈ 𝓝 b, ∀ z ∈ U, ∀ w ∈ W, ¬ SRel F H V z w := by
  have key : ∀ a b, a ∈ H → b ∈ H → ¬ SRel F H V a b →
      ∃ U ∈ 𝓝 a, ∃ W ∈ 𝓝 b, ∀ z ∈ U, ∀ w ∈ W, ¬ (z ∈ GG F H V ∧ w = F z) := by
    intro a b ha hb h
    by_cases haV : a ∈ V
    · have hne : F a ≠ b := fun h1 => h (Or.inr (Or.inl ⟨⟨haV, ha, h1 ▸ hb⟩, h1.symm⟩))
      obtain ⟨A, B, hA, hB, haA, hbB, hd⟩ := t2_separation hne
      refine ⟨_, (S.contF haV).preimage_mem_nhds (hA.mem_nhds haA), B, hB.mem_nhds hbB, ?_⟩
      rintro z hz w hw ⟨-, rfl⟩
      exact disjoint_left.1 hd hz hw
    · exact ⟨_, S.notGG_near ha haV, univ, univ_mem, fun z hz w _ h => hz h.1⟩
  obtain ⟨U₁, hU₁, W₁, hW₁, h1⟩ := key a b ha hb h
  obtain ⟨W₂, hW₂, U₂, hU₂, h2⟩ := key b a hb ha fun h' => h h'.symm
  obtain ⟨A, B, hA, hB, haA, hbB, hd⟩ := t2_separation (show a ≠ b from fun h' => h (Or.inl h'))
  refine ⟨U₁ ∩ U₂ ∩ A, inter_mem (inter_mem hU₁ hU₂) (hA.mem_nhds haA), W₁ ∩ W₂ ∩ B,
    inter_mem (inter_mem hW₁ hW₂) (hB.mem_nhds hbB), ?_⟩
  rintro z ⟨⟨a1, a2⟩, a3⟩ w ⟨⟨b1, b2⟩, b3⟩ (rfl | h' | h')
  · exact disjoint_left.1 hd a3 b3
  · exact h1 z a1 w b1 h'
  · exact h2 w b2 z a2 h'

lemma cls_finite (z : ℂ) : {a | a ∈ H ∧ SRel F H V z a}.Finite := by
  refine (Set.toFinite {z, F z, JJ F V z}).subset ?_
  rintro a ⟨-, rfl | ⟨-, rfl⟩ | ⟨h, rfl⟩⟩
  · simp
  · simp
  · simp [S.J_F h.1]

/-- Separation of two points of the surface by neighborhoods of all their representatives. -/
lemma sep_cls {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) (h : ¬ SRel F H V z w) :
    ∃ U W : Set ℂ, (∀ a ∈ H, SRel F H V z a → U ∈ 𝓝 a) ∧ (∀ b ∈ H, SRel F H V w b → W ∈ 𝓝 b) ∧
      ∀ z' ∈ U, ∀ w' ∈ W, ¬ SRel F H V z' w' := by
  obtain ⟨r, hr⟩ := S.rel_iff
  have h1 : ∀ a b, a ∈ H ∧ SRel F H V z a → b ∈ H ∧ SRel F H V w b →
      ∃ U ∈ 𝓝 a, ∃ W ∈ 𝓝 b, ∀ z ∈ U, ∀ w ∈ W, ¬ SRel F H V z w := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine S.sep ha hb fun h2 => h ?_
    rw [hr z hz a ha] at ha'
    rw [hr w hw b hb] at hb'
    rw [hr a ha b hb] at h2
    rw [hr z hz w hw, ha', h2, hb']
  choose! U hU W hW hUW using h1
  refine ⟨⋃ a ∈ {a | a ∈ H ∧ SRel F H V z a}, ⋂ b ∈ {b | b ∈ H ∧ SRel F H V w b}, U a b,
    ⋃ b ∈ {b | b ∈ H ∧ SRel F H V w b}, ⋂ a ∈ {a | a ∈ H ∧ SRel F H V z a}, W a b, ?_, ?_, ?_⟩
  · intro a ha ha'
    refine mem_of_superset ((biInter_mem (S.cls_finite w)).2 fun b hb => hU a b ⟨ha, ha'⟩ hb) ?_
    exact subset_biUnion_of_mem (u := fun a => ⋂ b ∈ {b | b ∈ H ∧ SRel F H V w b}, U a b)
      (show a ∈ {a | a ∈ H ∧ SRel F H V z a} from ⟨ha, ha'⟩)
  · intro b hb hb'
    refine mem_of_superset ((biInter_mem (S.cls_finite z)).2 fun a ha => hW a b ha ⟨hb, hb'⟩) ?_
    exact subset_biUnion_of_mem (u := fun b => ⋂ a ∈ {a | a ∈ H ∧ SRel F H V z a}, W a b)
      (show b ∈ {b | b ∈ H ∧ SRel F H V w b} from ⟨hb, hb'⟩)
  · intro z' hz' w' hw'
    obtain ⟨a, ha, h2⟩ := mem_iUnion₂.1 hz'
    obtain ⟨b, hb, h3⟩ := mem_iUnion₂.1 hw'
    exact hUW a b ha hb z' (mem_iInter₂.1 h2 b hb) w' (mem_iInter₂.1 h3 a ha)

/-- A local version of injectivity at points where the derivative does not vanish. -/
lemma local_inj {Φ : ℂ → ℂ} (ha : ∀ z ∈ H, AnalyticAt ℂ Φ z)
    (hF : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, Φ (F w) = Φ w + 1) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H)
    (hr : SRel F H V z w) (hd : deriv Φ z ≠ 0) : ∃ U ∈ 𝓝 z, ∃ W ∈ 𝓝 w,
      ∀ z' ∈ U ∩ H, ∀ w' ∈ W ∩ H, ∀ n : ℤ, Φ z' = Φ w' + n → SRel F H V z' w' := by
  have key : ∀ z ∈ H, deriv Φ z ≠ 0 → ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ b ∈ U, ∀ n : ℤ,
      Φ a = Φ b + n → a = b := by
    intro z hz hd
    obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 z, InjOn Φ U := by
      let e := (ha z hz).hasStrictDerivAt.hasStrictFDerivAt_equiv hd
      refine ⟨_, (e.toOpenPartialHomeomorph Φ).open_source.mem_nhds
        e.mem_toOpenPartialHomeomorph_source, ?_⟩
      have := (e.toOpenPartialHomeomorph Φ).injOn
      rwa [e.toOpenPartialHomeomorph_coe] at this
    have h1 := (ha z hz).continuousAt.preimage_mem_nhds (ball_mem_nhds (Φ z) (show (0:ℝ) < 1/2 by norm_num))
    refine ⟨U ∩ Φ ⁻¹' ball (Φ z) (1/2), inter_mem hU h1, fun a ha b hb n h => hUi ha.1 hb.1 ?_⟩
    have h2 : dist (Φ a) (Φ b) < 1 := by
      have := dist_triangle_right (Φ a) (Φ b) (Φ z)
      have h3 : dist (Φ a) (Φ z) < 1/2 := ha.2
      have h4 : dist (Φ b) (Φ z) < 1/2 := hb.2
      linarith
    rw [h, dist_eq_norm, add_sub_cancel_left, Complex.norm_intCast] at h2
    have h3 : |n| < 1 := by exact_mod_cast h2
    rw [h, Int.abs_lt_one_iff.1 h3]; simp
  have key2 : ∀ z ∈ GG F H V, deriv Φ z ≠ 0 → ∃ U ∈ 𝓝 z, ∃ W ∈ 𝓝 (F z),
      ∀ z' ∈ U ∩ H, ∀ w' ∈ W ∩ H, ∀ n : ℤ, Φ z' = Φ w' + n → SRel F H V z' w' := by
    intro z hz hd
    obtain ⟨U, hU, h1⟩ := key z hz.2.1 hd
    have hU' := inter_mem (inter_mem hU (S.opn.mem_nhds hz.1)) (hF z hz)
    refine ⟨U ∩ V, inter_mem hU (S.opn.mem_nhds hz.1),
      F '' (U ∩ V ∩ {w | Φ (F w) = Φ w + 1}), ?_, ?_⟩
    · rw [← (S.an hz.1).hasStrictDerivAt.map_nhds_eq (S.ne z hz.1)]
      exact image_mem_map hU'
    · rintro a ⟨⟨a1, a2⟩, a3⟩ _ ⟨⟨v, ⟨⟨b1, b2⟩, b3⟩, rfl⟩, b4⟩ n h
      have h2 : a = v := by
        refine h1 a a1 v b1 (n + 1) ?_
        rw [h, b3]; push_cast; ring
      subst h2
      exact Or.inr (Or.inl ⟨⟨a2, a3, b4⟩, rfl⟩)
  rcases hr with rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨U, hU, h1⟩ := key z hz hd
    exact ⟨U, hU, U, hU, fun a ha b hb n h => Or.inl (h1 a ha.1 b hb.1 n h)⟩
  · exact key2 z h hd
  · have hd' : deriv Φ w ≠ 0 := by
      rw [← End.deriv_F S h.1 (hF w h) (ha _ hz).differentiableAt]
      exact mul_ne_zero hd (S.ne w h.1)
    obtain ⟨U, hU, W, hW, h1⟩ := key2 w h hd'
    refine ⟨W, hW, U, hU, fun a ha b hb n h => (h1 b hb a ha (-n) ?_).symm⟩
    rw [h]; push_cast; ring

end Surf

namespace Cyl

variable {E₁ E₂ : Set ℂ} {α₁ α₂ : ℂ → ℂ} {R₁ R₂ : ℝ} {m₁ m₂ : ℤ}
  (C : Cyl F p q H V E₁ E₂ α₁ α₂ R₁ R₂ m₁ m₂)
include C

/-- **Injectivity.** -/
theorem injective {Φ : ℂ → ℂ} (hΦ : IsAbel F p q H (GG F H V) Φ) {r₁ : ℝ} {G₁ : ℂ → ℂ} {c₁ : ℂ}
    (a1 : ∀ ζ : ℂ, r₁ < ζ.im → AnalyticAt ℂ G₁ ζ) (a2 : ∀ ζ, G₁ (ζ + 1) = G₁ ζ)
    (a4 : Tendsto (deriv G₁) (comap Complex.im atTop) (𝓝 0))
    (a5 : ∀ z ∈ E₁, r₁ < (α₁ z).im → Φ z = α₁ z + G₁ (α₁ z) + c₁)
    {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) {n : ℤ} (h : Φ z = Φ w + n) : SRel F H V z w := by
  have := C.p_end
  have hc : ContinuousOn (fun z => (Φ z).im) H :=
    continuous_im.comp_continuousOn hΦ.an.continuousOn
  set B : Set ℂ := {ζ | ∃ z ∈ H, ∃ w ∈ H, ¬ SRel F H V z w ∧ ∃ n m : ℤ, Φ z = ζ + n ∧ Φ w = ζ + m}
    with hB
  set Z : Set ℂ := {z | z ∈ H ∧ deriv Φ z = 0} with hZ
  set T : Set ℂ := {ζ | ∃ z ∈ Z, ∃ n : ℤ, Φ z = ζ + n} with hT
  -- `Φ` is open
  have hnc : ∀ z ∈ H, ¬ ∀ᶠ w in 𝓝 z, Φ w = Φ z := by
    intro z hz h
    have h1 := hΦ.an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const C.conn hz h
    obtain ⟨a, ha, ha'⟩ := ((hΦ.top.eventually_gt_atTop (Φ z).im).and self_mem_nhdsWithin).exists
    rw [h1 ha'] at ha
    exact lt_irrefl _ ha
  have hopen : ∀ z ∈ H, 𝓝 (Φ z) ≤ map Φ (𝓝 z) := fun z hz =>
    (hΦ.an z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (hnc z hz)
  -- the critical values are countable
  have hZc : Z.Countable := by
    have h1 : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, U ∩ Z ⊆ {z} := by
      intro z hz
      have hda := (hΦ.an z hz.1).deriv
      rcases hda.eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1
          (h.and (hΦ.an z hz.1).eventually_analyticAt)
        refine hnc z hz.1 ?_
        filter_upwards [ball_mem_nhds z hρ] with w hw
        exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ρ).isPreconnected
          (fun y hy => (h2 y hy).2.differentiableAt.differentiableWithinAt)
          (fun y hy => (h2 y hy).1) hw (mem_ball_self hρ)
      · refine ⟨_, eventually_nhdsWithin_iff.1 h, ?_⟩
        rintro w ⟨h2, h3⟩
        by_contra hne
        exact h2 hne h3.2
    choose! U hU hUZ using h1
    obtain ⟨T', hT', hTc, hT2⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := Z) (f := U)
      fun z hz => mem_nhdsWithin_of_mem_nhds (hU z hz)
    refine hTc.mono fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hT2 hz)
    rwa [hUZ y (hT' hy) ⟨hzy, hz⟩]
  have hTc : T.Countable := by
    have : T ⊆ ⋃ n : ℤ, (fun z => Φ z - n) '' Z := by
      rintro ζ ⟨z, hz, n, hn⟩
      exact mem_iUnion.2 ⟨n, z, hz, by simp only [hn]; ring⟩
    exact (countable_iUnion fun n => hZc.image _).mono this
  -- values near a value are attained near the point
  have hcov : ∀ z ∈ H, ∀ U : Set ℂ, (∀ a ∈ H, SRel F H V z a → U ∈ 𝓝 a) → ∀ (ζ : ℂ) (n : ℤ),
      Φ z = ζ + n → ∀ᶠ ζ' in 𝓝 ζ, ∃ z' ∈ H, z' ∈ U ∧ ∃ m : ℤ, Φ z' = ζ' + m := by
    have shift : ∀ (z ζ : ℂ) (n : ℤ), Φ z = ζ + n → ∀ X : Set ℂ, X ∈ 𝓝 (Φ z) →
        ∀ᶠ ζ' : ℂ in 𝓝 ζ, ζ' + n ∈ X := by
      intro z ζ n h X hX
      have : ContinuousAt (fun ζ' : ℂ => ζ' + n) ζ := by fun_prop
      rw [h] at hX
      exact this.preimage_mem_nhds hX
    have hg : ∀ z ∈ GG F H V, ∀ U : Set ℂ, U ∈ 𝓝 z → U ∈ 𝓝 (F z) → ∀ (ζ : ℂ) (n : ℤ),
        Φ z = ζ + n → ∀ᶠ ζ' in 𝓝 ζ, ∃ z' ∈ H, z' ∈ U ∧ ∃ m : ℤ, Φ z' = ζ' + m := by
      intro z hz U h1 h2 ζ n h
      have h3 : Φ '' (U ∩ V ∩ F ⁻¹' U ∩ {w | Φ (F w) = Φ w + 1}) ∈ 𝓝 (Φ z) :=
        hopen z hz.2.1 (image_mem_map (inter_mem (inter_mem (inter_mem h1 (C.S.opn.mem_nhds hz.1))
          ((C.S.contF hz.1).preimage_mem_nhds h2)) (hΦ.abel z hz)))
      filter_upwards [shift z ζ n h _ h3]
      rintro ζ' ⟨x, ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, hx⟩
      rcases C.S.side x x2 with h4 | h4
      · exact ⟨x, h4, x1, n, hx⟩
      · refine ⟨F x, h4, x3, n + 1, ?_⟩
        rw [x4, hx]; push_cast; ring
    intro z hz U hU ζ n h
    have hint : H ∈ 𝓝 z → ∀ᶠ ζ' in 𝓝 ζ, ∃ z' ∈ H, z' ∈ U ∧ ∃ m : ℤ, Φ z' = ζ' + m := by
      intro hH
      have h3 : Φ '' (U ∩ H) ∈ 𝓝 (Φ z) :=
        hopen z hz (image_mem_map (inter_mem (hU z hz (Or.inl rfl)) hH))
      filter_upwards [shift z ζ n h _ h3]
      rintro ζ' ⟨x, ⟨x1, x2⟩, hx⟩
      exact ⟨x, x2, x1, n, hx⟩
    rcases C.S.bdry z hz with h1 | h1 | ⟨x, hx, rfl⟩
    · exact hint h1
    · by_cases hF : F z ∈ H
      · have hg' : z ∈ GG F H V := ⟨h1, hz, hF⟩
        exact hg z hg' U (hU z hz (Or.inl rfl)) (hU _ hF (Or.inr (Or.inl ⟨hg', rfl⟩))) ζ n h
      · exact hint (C.S.nhds_of_left h1 hF)
    · by_cases hF : x ∈ H
      · have hg' : x ∈ GG F H V := ⟨hx, hF, hz⟩
        refine hg x hg' U (hU x hF (Or.inr (Or.inr ⟨hg', rfl⟩))) (hU _ hz (Or.inl rfl)) ζ (n - 1) ?_
        have := (hΦ.abel x hg').self_of_nhds
        rw [h] at this; push_cast; linear_combination -this
      · exact hint (C.S.nhds_of_right hx hF)
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro ζ ⟨z, hz, w, hw, hr, n, m, h1, h2⟩
    obtain ⟨U, W, hU, hW, hUW⟩ := C.S.sep_cls hz hw hr
    filter_upwards [hcov z hz U hU ζ n h1, hcov w hw W hW ζ m h2]
    rintro ζ' ⟨z', a1, a2, n', a3⟩ ⟨w', b1, b2, m', b3⟩
    exact ⟨z', a1, w', b1, hUW z' a2 w' b2, n', m', a3, b3⟩
  -- limits of values
  have hlim : ∀ (ζ : ℂ) (𝒰 : Ultrafilter ℂ), ↑𝒰 ≤ 𝓝 ζ → ∀ f : ℂ → ℂ,
      (∀ᶠ ζ' in (𝒰 : Filter ℂ), f ζ' ∈ H ∧ ∃ n : ℤ, Φ (f ζ') = ζ' + n) →
      ∃ z ∈ H, Tendsto f 𝒰 (𝓝[H] z) ∧ ∃ n : ℤ, Φ z = ζ + n := by
    intro ζ 𝒰 h𝒰 f hf
    set ρ := |ζ.im| + 1 with hρ
    have hK : IsCompact {z ∈ H | (Φ z).im ∈ Icc (-ρ) ρ} := by
      refine C.sickle.isCompact hc isClosed_Icc ?_ ?_
      · filter_upwards [hΦ.top.eventually_gt_atTop ρ] with z hz h
        exact absurd h.2 (not_le.2 hz)
      · filter_upwards [hΦ.bot.eventually_lt_atBot (-ρ)] with z hz h
        exact absurd h.1 (not_le.2 hz)
    have hN : ∀ᶠ ζ' in (𝒰 : Filter ℂ), |ζ'.im| < ρ :=
      h𝒰 ((isOpen_lt (f := fun w : ℂ => |w.im|) (by fun_prop) (by fun_prop)).mem_nhds
        (by simp [hρ]))
    have h1 : ∀ᶠ ζ' in (𝒰 : Filter ℂ), f ζ' ∈ {z ∈ H | (Φ z).im ∈ Icc (-ρ) ρ} := by
      filter_upwards [hf, hN] with ζ' h2 h3
      obtain ⟨h4, n, hn⟩ := h2
      refine ⟨h4, ?_⟩
      have : (Φ (f ζ')).im = ζ'.im := by rw [hn]; simp
      rw [this]; exact ⟨(abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
    obtain ⟨z, hz, h2⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (𝒰.map f)
      (le_principal_iff.2 h1)
    have h3 : Tendsto f 𝒰 (𝓝 z) := h2
    refine ⟨z, hz.1, tendsto_nhdsWithin_iff.2 ⟨h3, h1.mono fun _ h => h.1⟩, ?_⟩
    have h4 : Tendsto (fun ζ' => Φ (f ζ') - ζ') 𝒰 (𝓝 (Φ z - ζ)) :=
      ((hΦ.an z hz.1).continuousAt.tendsto.comp h3).sub h𝒰
    have h5 := isClosed_range_intCast.mem_of_tendsto h4 (b := (𝒰 : Filter ℂ)) (by
      filter_upwards [hf] with ζ' h6
      obtain ⟨-, n, hn⟩ := h6
      exact ⟨n, by rw [hn]; ring⟩)
    obtain ⟨n, hn⟩ := h5
    exact ⟨n, by rw [hn]; ring⟩
  have hTcl : IsClosed T := by
    rw [isClosed_iff_ultrafilter]
    intro ζ 𝒰 h𝒰 hT𝒰
    have h1 : ∀ ζ' : ℂ, ∃ z, ζ' ∈ T → z ∈ Z ∧ ∃ n : ℤ, Φ z = ζ' + n := by
      intro ζ'
      by_cases h : ζ' ∈ T
      · obtain ⟨z, hz, h2⟩ := h; exact ⟨z, fun _ => ⟨hz, h2⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using h1
    obtain ⟨z, hz, h2, n, hn⟩ := hlim ζ 𝒰 h𝒰 f
      (mem_of_superset hT𝒰 fun ζ' h => ⟨(hf ζ' h).1.1, (hf ζ' h).2⟩)
    refine ⟨z, ⟨hz, ?_⟩, n, hn⟩
    have h3 : Tendsto (fun ζ' => deriv Φ (f ζ')) 𝒰 (𝓝 (deriv Φ z)) :=
      (hΦ.an z hz).deriv.continuousAt.tendsto.comp (h2.mono_right nhdsWithin_le_nhds)
    refine tendsto_nhds_unique h3 ((tendsto_const_nhds (x := (0:ℂ))).congr' ?_)
    filter_upwards [hT𝒰] with ζ' h using (hf ζ' h).1.2.symm
  have hBT : IsClosed (B ∪ T) := by
    refine isClosed_of_closure_subset ?_
    rw [closure_union, hTcl.closure_eq]
    refine union_subset (fun ζ hζ => ?_) subset_union_right
    obtain ⟨𝒰, hB𝒰, h𝒰⟩ := mem_closure_iff_ultrafilter.1 hζ
    have h1 : ∀ ζ' : ℂ, ∃ z w, ζ' ∈ B → z ∈ H ∧ w ∈ H ∧ ¬ SRel F H V z w ∧
        (∃ n : ℤ, Φ z = ζ' + n) ∧ ∃ n : ℤ, Φ w = ζ' + n := by
      intro ζ'
      by_cases h : ζ' ∈ B
      · obtain ⟨z, hz, w, hw, hr, n, m, h2, h3⟩ := h
        exact ⟨z, w, fun _ => ⟨hz, hw, hr, ⟨n, h2⟩, ⟨m, h3⟩⟩⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose f g hfg using h1
    obtain ⟨z, hz, h2, n, hn⟩ := hlim ζ 𝒰 h𝒰 f
      (mem_of_superset hB𝒰 fun ζ' h => ⟨(hfg ζ' h).1, (hfg ζ' h).2.2.2.1⟩)
    obtain ⟨w, hw, h3, m, hm⟩ := hlim ζ 𝒰 h𝒰 g
      (mem_of_superset hB𝒰 fun ζ' h => ⟨(hfg ζ' h).2.1, (hfg ζ' h).2.2.2.2⟩)
    by_cases hr : SRel F H V z w
    · by_cases hd : deriv Φ z = 0
      · exact Or.inr ⟨z, ⟨hz, hd⟩, n, hn⟩
      exfalso
      obtain ⟨U, hU, W, hW, h4⟩ := C.S.local_inj hΦ.an hΦ.abel hz hw hr hd
      have h5 := h2 (inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin)
      have h6 := h3 (inter_mem (mem_nhdsWithin_of_mem_nhds hW) self_mem_nhdsWithin)
      obtain ⟨ζ', ⟨h7, h8⟩, h9⟩ := 𝒰.nonempty_of_mem (inter_mem (inter_mem h5 h6) hB𝒰)
      obtain ⟨-, -, h10, ⟨n', h11⟩, m', h12⟩ := hfg ζ' h9
      exact h10 (h4 _ h7 _ h8 (n' - m') (by rw [h11, h12]; push_cast; ring))
    · exact Or.inl ⟨z, hz, w, hw, hr, n, m, hn, hm⟩
  -- high values have only one point
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ ζ : ℂ, r < ζ.im → r₁ < ζ.im ∧ ‖deriv G₁ ζ‖ ≤ 1/2 := by
    have h1 : ∀ᶠ ζ in comap Complex.im atTop, ‖deriv G₁ ζ‖ ≤ 1/2 := by
      have := a4.norm; rw [norm_zero] at this
      exact this.eventually_le_const (by norm_num)
    obtain ⟨t, ht, h⟩ := mem_comap.1 h1
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht
    exact ⟨max a r₁, fun ζ hζ => ⟨(le_max_right _ _).trans_lt hζ,
      h (ha _ ((le_max_left _ _).trans_lt hζ).le)⟩⟩
  have hhigh : ∃ Y : ℝ, ∀ z ∈ insert p (insert q H), z ∈ H → Y < (Φ z).im →
      z ∈ E₁ ∧ r < (α₁ z).im := by
    refine C.S.compact.induction_on (p := fun s => ∃ Y : ℝ, ∀ z ∈ s, z ∈ H → Y < (Φ z).im →
      z ∈ E₁ ∧ r < (α₁ z).im) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨Y, hY⟩; exact ⟨Y, fun z hz => hY z (hst hz)⟩
    · rintro s t ⟨Y, hY⟩ ⟨Y', hY'⟩
      refine ⟨max Y Y', ?_⟩
      rintro z (hz | hz) hzH h
      · exact hY z hz hzH ((le_max_left _ _).trans_lt h)
      · exact hY' z hz hzH ((le_max_right _ _).trans_lt h)
    · rintro x (rfl | rfl | hx)
      · refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1
          (C.N₁.nhd.and (C.N₁.top.eventually_gt_atTop r))), 0, fun z hz hzH _ => hz hzH⟩
      · refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1
          (hΦ.bot.eventually_lt_atBot 0)), 0, fun z hz hzH h => ?_⟩
        exact absurd h (not_lt.2 (le_of_lt (hz hzH)))
      · have h1 := (continuous_im.continuousAt.comp (hΦ.an x hx).continuousAt).eventually
          (gt_mem_nhds (lt_add_one (Φ x).im))
        exact ⟨_, mem_nhdsWithin_of_mem_nhds h1, (Φ x).im + 1,
          fun z hz _ h => absurd h (not_lt.2 (le_of_lt hz))⟩
  obtain ⟨Y, hY⟩ := hhigh
  have hBY : ∀ ζ : ℂ, Y < ζ.im → ζ ∉ B := by
    rintro ζ hζ ⟨z, hz, w, hw, hr', n, m, h1, h2⟩
    obtain ⟨z1, z2⟩ := hY z (Or.inr (Or.inr hz)) hz (by rw [h1]; simpa using hζ)
    obtain ⟨w1, w2⟩ := hY w (Or.inr (Or.inr hw)) hw (by rw [h2]; simpa using hζ)
    have e1 := a5 z z1 (hr _ z2).1
    have e2 := a5 w w1 (hr _ w2).1
    set k : ℤ := n - m
    have h3 : G₁ (α₁ w + k) = G₁ (α₁ w) := per_int a2 _ _
    have hconv : Convex ℝ {ζ : ℂ | r < ζ.im} := convex_halfSpace_im_gt r
    have h4 := hconv.norm_image_sub_le_of_norm_deriv_le (f := G₁) (C := 1/2)
      (fun ζ hζ => (a1 ζ (hr ζ hζ).1).differentiableAt) (fun ζ hζ => (hr ζ hζ).2)
      (x := α₁ w + k) (y := α₁ z) (by simpa using w2) z2
    have h5 : α₁ z - (α₁ w + k) = -(G₁ (α₁ z) - G₁ (α₁ w + k)) := by
      rw [h3]; simp only [k]; push_cast
      linear_combination h1 - h2 - e1 + e2
    have h6 : ‖α₁ z - (α₁ w + k)‖ = 0 := by
      have h7 := norm_nonneg (α₁ z - (α₁ w + k))
      have h8 : ‖α₁ z - (α₁ w + k)‖ = ‖G₁ (α₁ z) - G₁ (α₁ w + k)‖ := by
        conv_lhs => rw [h5]
        rw [norm_neg]
      rw [← h8] at h4; linarith
    have h7 : α₁ z = α₁ w + k := sub_eq_zero.1 (norm_eq_zero.1 h6)
    refine hr' ?_
    rcases C.N₁.uniq z z1 w w1 k h7 with h8 | h8 | h8
    exacts [Or.inl h8.2, Or.inr (Or.inl h8), Or.inr (Or.inr h8)]
  -- conclusion
  have hBe : B = ∅ := by
    by_contra hne
    have hd := hTc.dense_compl ℝ
    obtain ⟨ζ₁, h1, h2⟩ := hd.inter_open_nonempty B hBo (ne_empty_iff_nonempty.1 hne)
    obtain ⟨ζ₂, h3, h4⟩ := hd.inter_open_nonempty {ζ : ℂ | Y < ζ.im}
      (isOpen_lt continuous_const continuous_im) ⟨((Y + 1 : ℝ) : ℂ) * I, by simp⟩
    have hpc : IsPreconnected (Tᶜ : Set ℂ) := isPreconnected_compl_countable hTc
    obtain ⟨ζ, h5, h6, h7⟩ := hpc B (B ∪ T)ᶜ hBo hBT.isOpen_compl
      (fun ζ hζ => by
        by_cases h : ζ ∈ B
        · exact Or.inl h
        · exact Or.inr fun h' => h'.elim h hζ) ⟨ζ₁, h2, h1⟩
      ⟨ζ₂, h4, fun h' => h'.elim (hBY ζ₂ h3) h4⟩
    exact h7 (Or.inl h6)
  by_contra hcon
  have : Φ w ∈ B := ⟨z, hz, w, hw, hcon, n, 0, h, by simp⟩
  rw [hBe] at this; exact this

end Cyl

end Shishikura
