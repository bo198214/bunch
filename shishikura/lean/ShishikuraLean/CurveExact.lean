import ShishikuraLean.SurfForms

/-!
# Admissible curves, and exact differentials

`γ` is an injective `C¹` curve from the fixed point `q` to the fixed point `p` of `F`, and has only
these points in common with its image. `D` is a region bounded by the two curves. We show that
closed differentials on the glued surface are exact. This does not need the Jordan curve theorem,
only that the union of the two curves is connected.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- An admissible curve `γ` with derivative `γ'`. `O` is a neighborhood of the curve. -/
structure Adm (F : ℂ → ℂ) (p q : ℂ) (γ γ' : ℝ → ℂ) (O : Set ℂ) : Prop where
  deriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t
  cont' : ContinuousOn γ' (Icc 0 1)
  ne' : ∀ t ∈ Icc (0:ℝ) 1, γ' t ≠ 0
  inj : InjOn γ (Icc 0 1)
  at0 : γ 0 = q
  at1 : γ 1 = p
  opn : IsOpen O
  sub : MapsTo γ (Icc 0 1) O
  hol : DifferentiableOn ℂ F O
  injF : InjOn F O
  fp : F p = p
  fq : F q = q
  meet : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, γ s = F (γ t) → γ s = p ∨ γ s = q

/-- The union of the curve and its image. -/
def JC (F : ℂ → ℂ) (γ : ℝ → ℂ) : Set ℂ := γ '' Icc 0 1 ∪ (F ∘ γ) '' Icc 0 1

/-- A region bounded by the two curves. -/
structure Rgn (F : ℂ → ℂ) (γ : ℝ → ℂ) (D : Set ℂ) : Prop where
  opn : IsOpen D
  conn : IsPreconnected D
  ne : D.Nonempty
  bdd : Bornology.IsBounded D
  disj : Disjoint D (JC F γ)
  cl : closure D ⊆ D ∪ JC F γ

/-! ### Primitives near a compact set -/

lemma prim_unique {P Q : ℂ → ℂ} {σ : ℂ → ℂ →L[ℝ] ℂ} {s : Set ℂ} (hs : IsOpen s) (hc : Convex ℝ s)
    (hP : ∀ z ∈ s, HasFDerivAt P (σ z) z) (hQ : ∀ z ∈ s, HasFDerivAt Q (σ z) z) {x : ℂ}
    (hx : x ∈ s) (h : P x = Q x) : EqOn P Q s := by
  refine hs.eqOn_of_fderiv_eq hc.isPreconnected
    (fun z hz => (hP z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hQ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(hP z hz).fderiv, (hQ z hz).fderiv]) hx h

/-- Local primitives with prescribed values on a compact set fit together. -/
lemma glue_prim {X : Set ℂ} (hX : IsCompact X) {σ : ℂ → ℂ →L[ℝ] ℂ} {j : ℂ → ℂ}
    (h : ∀ x ∈ X, ∃ r > 0, ∃ P : ℂ → ℂ, (∀ z ∈ ball x r, HasFDerivAt P (σ z) z) ∧
      ∀ y ∈ X, y ∈ ball x r → P y = j y) :
    ∃ U, IsOpen U ∧ X ⊆ U ∧ ∃ ψ : ℂ → ℂ, (∀ z ∈ U, HasFDerivAt ψ (σ z) z) ∧
      ∀ x ∈ X, ψ x = j x := by
  choose! r hr P hP hPj using h
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (c := fun x : X => ball (x:ℂ) (r x)) hX
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
  have h1 : ∀ x ∈ X, ∃ Q : ℂ → ℂ, (∀ z ∈ ball x δ, HasFDerivAt Q (σ z) z) ∧
      ∀ y ∈ X, y ∈ ball x δ → Q y = j y := by
    intro x hx
    obtain ⟨⟨y, hy⟩, h2⟩ := hL x hx
    exact ⟨P y, fun z hz => hP y hy z (h2 hz), fun z hz hz' => hPj y hy z hz (h2 hz')⟩
  choose! Q hQ hQj using h1
  have hcons : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ ball x (δ/2), z ∈ ball y (δ/2) → Q x z = Q y z := by
    intro x hx y hy z hzx hzy
    have hyx : y ∈ ball x δ := by
      have := dist_triangle_left y x z
      rw [mem_ball] at hzx hzy ⊢; linarith
    have hs : ball x (δ/2) ⊆ ball x δ := ball_subset_ball (by linarith)
    have hs' : ball y (δ/2) ⊆ ball y δ := ball_subset_ball (by linarith)
    exact prim_unique (s := ball x δ ∩ ball y δ) (isOpen_ball.inter isOpen_ball)
      ((convex_ball x δ).inter (convex_ball y δ)) (fun z hz => hQ x hx z hz.1)
      (fun z hz => hQ y hy z hz.2) ⟨hyx, mem_ball_self hδ⟩
      ((hQj x hx y hy hyx).trans (hQj y hy y hy (mem_ball_self hδ)).symm) ⟨hs hzx, hs' hzy⟩
  set U := ⋃ x ∈ X, ball x (δ/2) with hU
  have h2 : ∀ z, ∃ x, z ∈ U → x ∈ X ∧ z ∈ ball x (δ/2) := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz; exact ⟨x, fun _ => ⟨hx, hzx⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose x₀ hπ using h2
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => isOpen_ball
  have hXU : X ⊆ U := fun x hx => mem_iUnion₂.2 ⟨x, hx, mem_ball_self (by linarith)⟩
  refine ⟨U, hUo, hXU, fun z => Q (x₀ z) z, fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨h3, h4⟩ := hπ z hz
    refine (hQ _ h3 z (ball_subset_ball (by linarith) h4)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h4, hUo.mem_nhds hz] with w a b
    exact hcons _ (hπ w b).1 _ h3 w (hπ w b).2 a
  · obtain ⟨h3, h4⟩ := hπ x (hXU hx)
    exact hQj _ h3 x hx (ball_subset_ball (by linarith) h4)

/-- A closed differential `a dz + b dz̄` has primitives on convex open sets. -/
lemma prim_convex {a b : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hc : Convex ℝ s)
    (ha : ∀ z ∈ s, DifferentiableAt ℝ a z) (hb : ∀ z ∈ s, DifferentiableAt ℝ b z)
    (hcl : ∀ z ∈ s, Db a z = Dw b z) : ∃ P : ℂ → ℂ, ∀ z ∈ s, HasFDerivAt P (lin (a z) (b z)) z := by
  have hd : ∀ z ∈ s, HasFDerivAt (fun z => lin (a z) (b z))
      ((lin (Dw a z) (Db a z)).smulRight (ContinuousLinearMap.id ℝ ℂ) +
        (lin (Dw b z) (Db b z)).smulRight (conjCLE : ℂ →L[ℝ] ℂ)) z := by
    intro z hz
    exact ((hasFDerivAt_lin (ha z hz)).smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      ((hasFDerivAt_lin (hb z hz)).smul_const (conjCLE : ℂ →L[ℝ] ℂ))
  refine hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hs
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) fun z hz x y => ?_
  rw [(hd z hz).fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, lin_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    hcl z hz]
  ring

/-- A primitive of a smooth differential is smooth. -/
lemma prim_smooth {a b P : ℂ → ℂ} {z : ℂ} (ha : ContDiffAt ℝ ∞ a z) (hb : ContDiffAt ℝ ∞ b z)
    (hP : ∀ᶠ w in 𝓝 z, HasFDerivAt P (lin (a w) (b w)) w) : ContDiffAt ℝ ∞ P z := by
  have hl : ContDiffAt ℝ ∞ (fun w => lin (a w) (b w)) z :=
    (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)
  rw [contDiffAt_infty]
  intro n
  refine ContDiffAt.of_le (n := (n:WithTop ℕ∞) + 1) ?_ (by exact_mod_cast Nat.le_succ n)
  rw [contDiffAt_succ_iff_hasFDerivAt]
  exact ⟨_, ⟨_, hP, fun w hw => hw⟩, hl.of_le (by exact_mod_cast le_top)⟩

namespace Adm

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O : Set ℂ} (A : Adm F p q γ γ' O)
include A

lemma contγ : ContinuousOn γ (Icc 0 1) := fun t ht => (A.deriv t ht).continuousWithinAt

lemma contFγ : ContinuousOn (F ∘ γ) (Icc 0 1) := A.hol.continuousOn.comp A.contγ A.sub

omit A in
lemma mem01 : (0:ℝ) ∈ Icc (0:ℝ) 1 ∧ (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩

lemma pO : p ∈ O := A.at1 ▸ A.sub mem01.2
lemma qO : q ∈ O := A.at0 ▸ A.sub mem01.1

lemma injFγ : InjOn (F ∘ γ) (Icc 0 1) := A.injF.comp A.inj A.sub

lemma Fat0 : (F ∘ γ) 0 = q := by rw [Function.comp_apply, A.at0, A.fq]
lemma Fat1 : (F ∘ γ) 1 = p := by rw [Function.comp_apply, A.at1, A.fp]

lemma pq : p ≠ q := by
  rw [← A.at0, ← A.at1]
  exact fun h => one_ne_zero (A.inj mem01.2 mem01.1 h)

lemma compact : IsCompact (JC F γ) :=
  (isCompact_Icc.image_of_continuousOn A.contγ).union (isCompact_Icc.image_of_continuousOn A.contFγ)

lemma pJ : p ∈ JC F γ := Or.inl ⟨1, mem01.2, A.at1⟩
lemma qJ : q ∈ JC F γ := Or.inl ⟨0, mem01.1, A.at0⟩

lemma preconn : IsPreconnected (JC F γ) := by
  refine IsPreconnected.union p ⟨1, mem01.2, A.at1⟩ ⟨1, mem01.2, A.Fat1⟩
    (isPreconnected_Icc.image _ A.contγ) (isPreconnected_Icc.image _ A.contFγ)

/-- The two curves meet only at the ends. -/
lemma meet' {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : γ s = F (γ t)) :
    s = t ∧ (s = 0 ∨ s = 1) := by
  rcases A.meet s hs t ht h with h1 | h1
  · have h2 : s = 1 := A.inj hs mem01.2 (h1.trans A.at1.symm)
    have h3 : t = 1 := A.injFγ ht mem01.2 ((h.symm.trans h1).trans A.Fat1.symm)
    exact ⟨h2.trans h3.symm, Or.inr h2⟩
  · have h2 : s = 0 := A.inj hs mem01.1 (h1.trans A.at0.symm)
    have h3 : t = 0 := A.injFγ ht mem01.1 ((h.symm.trans h1).trans A.Fat0.symm)
    exact ⟨h2.trans h3.symm, Or.inl h2⟩

lemma hasDeriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt γ (γ' t) t :=
  (A.deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma hasDerivF {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (_root_.deriv F (γ t)) (γ t) :=
  (A.hol.differentiableAt (A.opn.mem_nhds (A.sub ht))).hasDerivAt

lemma hasDeriv2 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (F ∘ γ) (_root_.deriv F (γ t) * γ' t) t :=
  (A.hasDerivF (Ioo_subset_Icc_self ht)).comp_of_eq t (A.hasDeriv ht) rfl

omit A in
/-- Points of a compact arc near `c t₀` have parameters near `t₀`. -/
lemma near_param {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1)) (hi : InjOn c (Icc 0 1)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0:ℝ) 1) {I : Set ℝ} (hI : I ∈ 𝓝 t₀) :
    ∀ᶠ z in 𝓝 (c t₀), ∀ t ∈ Icc (0:ℝ) 1, c t = z → t ∈ I := by
  have h1 : IsClosed (c '' (Icc 0 1 \ interior I)) :=
    ((isCompact_Icc.diff isOpen_interior).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  have h2 : c t₀ ∉ c '' (Icc 0 1 \ interior I) := by
    rintro ⟨t, ht, h⟩
    exact ht.2 (hi ht.1 ht₀ h ▸ mem_interior_iff_mem_nhds.2 hI)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with z hz t ht h
  by_contra h3
  exact hz ⟨t, ⟨ht, fun h4 => h3 (interior_subset h4)⟩, h⟩

/-- **Closed differentials on the glued surface are exact.** -/
theorem exact {D H V : Set ℂ} (R : Rgn F γ D) (S : Surf F p q H V)
    (hH : H = (D ∪ JC F γ) \ {p, q}) (hG : GG F H V = γ '' Ioo 0 1) :
    Exact F p q H V := by
  intro a b hs hcl hF hp0 hq0
  set σ : ℂ → ℂ →L[ℝ] ℂ := fun z => lin (a z) (b z) with hσ
  -- the differential is smooth and closed at all points of the closure
  have hs' : ∀ z ∈ D ∪ JC F γ, ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z ∧
      ∀ᶠ w in 𝓝 z, Db a w = Dw b w := by
    have hz0 : ∀ x, (∀ᶠ z in 𝓝 x, a z = 0 ∧ b z = 0) → ContDiffAt ℝ ∞ a x ∧ ContDiffAt ℝ ∞ b x ∧
        ∀ᶠ w in 𝓝 x, Db a w = Dw b w := by
      intro x hx
      refine ⟨contDiffAt_const.congr_of_eventuallyEq (hx.mono fun _ h => h.1),
        contDiffAt_const.congr_of_eventuallyEq (hx.mono fun _ h => h.2), ?_⟩
      filter_upwards [hx.eventually_nhds] with w hw
      rw [Db_congr (g := fun _ => 0) (hw.mono fun _ h => h.1),
        Dw_congr (g := fun _ => 0) (hw.mono fun _ h => h.2), (wirtinger_const 0 w).1,
        (wirtinger_const 0 w).2]
    intro z hz
    by_cases h1 : z = p
    · rw [h1]; exact hz0 p hp0
    by_cases h2 : z = q
    · rw [h2]; exact hz0 q hq0
    have h3 : z ∈ H := by rw [hH]; exact ⟨hz, by simp [h1, h2]⟩
    exact ⟨(hs z h3).1, (hs z h3).2, hcl z h3⟩
  have hd : ∀ {f : ℂ → ℂ} {z}, ContDiffAt ℝ ∞ f z → ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    fun h => ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun w hw => hw.differentiableAt (by simp)
  have hloc : ∀ z ∈ D ∪ JC F γ, ∃ r > 0, ∃ P : ℂ → ℂ, ∀ w ∈ ball z r, HasFDerivAt P (σ w) w := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hs' z hz
    obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 ((hd h1).and ((hd h2).and h3))
    obtain ⟨P, hP⟩ := prim_convex isOpen_ball (convex_ball z r) (fun w hw => (h4 w hw).1)
      (fun w hw => (h4 w hw).2.1) (fun w hw => (h4 w hw).2.2)
    exact ⟨r, hr, P, hP⟩
  -- the integral along the curve
  set g : ℝ → ℂ := fun t => σ (γ t) (γ' t) with hg
  have hJ1 : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ JC F γ := fun t ht => Or.inl ⟨t, ht, rfl⟩
  have hJ2 : ∀ t ∈ Icc (0:ℝ) 1, F (γ t) ∈ JC F γ := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have hgc : ContinuousOn g (Icc 0 1) := by
    have ha' : ContinuousOn (fun t => a (γ t)) (Icc 0 1) := fun t ht =>
      (hs' _ (Or.inr (hJ1 t ht))).1.continuousAt.comp_continuousWithinAt (A.contγ t ht)
    have hb' : ContinuousOn (fun t => b (γ t)) (Icc 0 1) := fun t ht =>
      (hs' _ (Or.inr (hJ1 t ht))).2.1.continuousAt.comp_continuousWithinAt (A.contγ t ht)
    simp only [hg, hσ, lin_apply]
    exact (ha'.mul A.cont').add (hb'.mul (continuous_conj.comp_continuousOn A.cont'))
  obtain ⟨I₀, hI₀⟩ : ∃ I₀ : ℝ → ℂ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt I₀ (g t) (Icc 0 1) t := by
    refine ⟨fun t => ∫ s in (0:ℝ)..t, IccExtend zero_le_one (fun x : Icc (0:ℝ) 1 => g x) s,
      fun t ht => ?_⟩
    have hc : Continuous (IccExtend zero_le_one (fun x : Icc (0:ℝ) 1 => g x)) :=
      (continuousOn_iff_continuous_domRestrict.1 hgc).Icc_extend'
    have := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)
    rwa [IccExtend_of_mem zero_le_one _ ht] at this
  have hIc : ContinuousOn I₀ (Icc 0 1) := fun t ht => (hI₀ t ht).continuousWithinAt
  -- the values on the curves
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℂ → ℂ, (∀ t ∈ Icc (0:ℝ) 1, j (γ t) = I₀ t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, j (F (γ t)) = I₀ t := by
    classical
    refine ⟨fun z => if z ∈ γ '' Icc 0 1 then I₀ (Function.invFunOn γ (Icc 0 1) z) else
      I₀ (Function.invFunOn (F ∘ γ) (Icc 0 1) z), fun t ht => ?_, fun t ht => ?_⟩
    · simp only [mem_image_of_mem γ ht, ite_true]
      rw [A.inj.leftInvOn_invFunOn ht]
    · by_cases h : F (γ t) ∈ γ '' Icc 0 1
      · obtain ⟨s, hs, h1⟩ := h
        have h2 := (A.meet' hs ht h1).1
        subst h2
        simp only [← h1, mem_image_of_mem γ hs, ite_true]
        rw [A.inj.leftInvOn_invFunOn hs]
      · simp only [h, ite_false]
        have := A.injFγ.leftInvOn_invFunOn ht
        rw [Function.comp_apply] at this
        rw [this]
  -- a local primitive along a curve
  have hcurve : ∀ (c c' : ℝ → ℂ) (t₀ : ℝ), t₀ ∈ Ioo (0:ℝ) 1 →
      (∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt c (c' t) t) → (∀ t ∈ Ioo (0:ℝ) 1, σ (c t) (c' t) = g t) →
      c t₀ ∈ JC F γ → (∀ I ∈ 𝓝 t₀, ∀ᶠ z in 𝓝 (c t₀), z ∈ JC F γ → ∃ t ∈ I, c t = z) →
      (∀ t ∈ Ioo (0:ℝ) 1, j (c t) = I₀ t) →
      ∃ r > 0, ∃ P : ℂ → ℂ, (∀ z ∈ ball (c t₀) r, HasFDerivAt P (σ z) z) ∧
        ∀ y ∈ JC F γ, y ∈ ball (c t₀) r → P y = j y := by
    intro c c' t₀ ht₀ hc hcσ hcJ hnear hjc
    obtain ⟨r, hr, P, hP⟩ := hloc (c t₀) (Or.inr hcJ)
    have h1 : c ⁻¹' ball (c t₀) r ∩ Ioo 0 1 ∈ 𝓝 t₀ :=
      inter_mem ((hc t₀ ht₀).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
        (Ioo_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 (hnear _ (ball_mem_nhds t₀ hη))
    refine ⟨min r r', lt_min hr hr', fun z => P z + (I₀ t₀ - P (c t₀)), fun z hz =>
      (hP z (ball_subset_ball (min_le_left _ _) hz)).add_const _, fun y hy hyb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := h3 y (ball_subset_ball (min_le_right _ _) hyb) hy
    rw [hjc t (h2 ht).2]
    have h4 : ∀ s ∈ ball t₀ η, HasDerivAt (fun s => P (c s) - I₀ s) 0 s := by
      intro s hs
      have e1 := (hP _ (h2 hs).1).comp_hasDerivAt s (hc s (h2 hs).2)
      have e2 := (hI₀ s (Ioo_subset_Icc_self (h2 hs).2)).hasDerivAt
        (Icc_mem_nhds (h2 hs).2.1 (h2 hs).2.2)
      have := e1.sub e2
      rwa [hcσ s (h2 hs).2, sub_self] at this
    have h5 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ η).isPreconnected
      (fun s hs => (h4 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (h4 s hs).deriv) ht (mem_ball_self hη)
    linear_combination h5
  -- near the ends
  have hend : ∀ t₀ ∈ Icc (0:ℝ) 1, F (γ t₀) = γ t₀ → (∀ᶠ z in 𝓝 (γ t₀), a z = 0 ∧ b z = 0) →
      ∃ r > 0, ∃ P : ℂ → ℂ, (∀ z ∈ ball (γ t₀) r, HasFDerivAt P (σ z) z) ∧
        ∀ y ∈ JC F γ, y ∈ ball (γ t₀) r → P y = j y := by
    intro t₀ ht₀ hfix h0
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h0
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1
      ((A.contγ t₀ ht₀).preimage_mem_nhdsWithin (ball_mem_nhds _ hr))
    have h3 := near_param A.contγ A.inj ht₀ (ball_mem_nhds t₀ hη)
    have h4 := near_param A.contFγ A.injFγ ht₀ (ball_mem_nhds t₀ hη)
    rw [Function.comp_apply, hfix] at h4
    obtain ⟨r', hr', h5⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
    have h6 : ∀ t ∈ ball t₀ η ∩ Icc (0:ℝ) 1, I₀ t = I₀ t₀ := by
      intro t ht
      have hcv : Convex ℝ (ball t₀ η ∩ Icc (0:ℝ) 1) := (convex_ball t₀ η).inter (convex_Icc 0 1)
      refine hcv.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ ht ⟨mem_ball_self hη, ht₀⟩
      · exact fun s hs => ((hI₀ s hs.2).mono inter_subset_right).differentiableWithinAt
      · intro s hs
        by_cases hu : UniqueDiffWithinAt ℝ (ball t₀ η ∩ Icc (0:ℝ) 1) s
        · have h7 := (hI₀ s hs.2).mono (s := ball t₀ η ∩ Icc (0:ℝ) 1) inter_subset_right
          have h8 : g s = 0 := by
            have := h1 (γ s) (h2 hs)
            simp [hg, hσ, this.1, this.2]
          rw [h8] at h7
          rw [h7.hasFDerivWithinAt.fderivWithin hu]; ext; simp
        · exact fderivWithin_zero_of_not_uniqueDiffWithinAt hu
    refine ⟨min r r', lt_min hr hr', fun _ => I₀ t₀, fun z hz => ?_, ?_⟩
    · have := h1 z (ball_subset_ball (min_le_left _ _) hz)
      have e : σ z = 0 := by rw [hσ]; simp only [this.1, this.2]; ext; simp
      rw [e]; exact hasFDerivAt_const _ _
    · rintro y (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hyb
      · have := (h5 _ (ball_subset_ball (min_le_right _ _) hyb)).1 t ht rfl
        rw [hj1 t ht]; exact (h6 t ⟨this, ht⟩).symm
      · have := (h5 _ (ball_subset_ball (min_le_right _ _) hyb)).2 t ht rfl
        rw [Function.comp_apply, hj2 t ht]; exact (h6 t ⟨this, ht⟩).symm
  -- compatibility of the differential
  have hσF : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ w in 𝓝 (γ t), ∀ v, σ (F w) (_root_.deriv F w * v) = σ w v := by
    intro t ht
    filter_upwards [hF _ (hG ▸ mem_image_of_mem γ ht)] with w hw v
    simp only [hσ, lin_apply, map_mul]
    rw [← hw.1, ← hw.2]; ring
  obtain ⟨U, hU, hJU, ψ, hψ, hψj⟩ := glue_prim A.compact (σ := σ) (j := j) (by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases ht.1.eq_or_lt with h0 | h0
      · refine hend t ht ?_ ?_
        · rw [← h0, A.at0, A.fq]
        · rw [← h0, A.at0]; exact hq0
      rcases ht.2.eq_or_lt with h1 | h1
      · refine hend t ht ?_ ?_
        · rw [h1, A.at1, A.fp]
        · rw [h1, A.at1]; exact hp0
      refine hcurve γ γ' t ⟨h0, h1⟩ (fun s hs => A.hasDeriv hs) (fun s _ => rfl) (hJ1 t ht) ?_
        fun s hs => hj1 s (Ioo_subset_Icc_self hs)
      intro I hI
      have h2 : γ t ∉ (F ∘ γ) '' Icc 0 1 := by
        rintro ⟨s, hs, h3⟩
        rcases (A.meet' ht hs h3.symm).2 with h4 | h4 <;> linarith
      filter_upwards [near_param A.contγ A.inj ht hI,
        (isCompact_Icc.image_of_continuousOn A.contFγ).isClosed.isOpen_compl.mem_nhds h2]
        with z h3 h4 h5
      rcases h5 with ⟨s, hs, h6⟩ | h5
      · exact ⟨s, h3 s hs h6, h6⟩
      · exact absurd h5 h4
    · rcases ht.1.eq_or_lt with h0 | h0
      · have := hend t ht (by rw [← h0, A.at0, A.fq]) (by rw [← h0, A.at0]; exact hq0)
        rw [Function.comp_apply]
        rwa [show F (γ t) = γ t by rw [← h0, A.at0, A.fq]]
      rcases ht.2.eq_or_lt with h1 | h1
      · have := hend t ht (by rw [h1, A.at1, A.fp]) (by rw [h1, A.at1]; exact hp0)
        rw [Function.comp_apply]
        rwa [show F (γ t) = γ t by rw [h1, A.at1, A.fp]]
      refine hcurve (F ∘ γ) (fun s => _root_.deriv F (γ s) * γ' s) t ⟨h0, h1⟩ (fun s hs => A.hasDeriv2 hs)
        (fun s hs => (hσF s hs).self_of_nhds _) (hJ2 t ht) ?_
        fun s hs => hj2 s (Ioo_subset_Icc_self hs)
      intro I hI
      have h2 : (F ∘ γ) t ∉ γ '' Icc 0 1 := by
        rintro ⟨s, hs, h3⟩
        obtain ⟨h4, h5⟩ := A.meet' hs ht h3
        rcases h5 with h5 | h5 <;> linarith
      filter_upwards [near_param A.contFγ A.injFγ ht hI,
        (isCompact_Icc.image_of_continuousOn A.contγ).isClosed.isOpen_compl.mem_nhds h2]
        with z h3 h4 h5
      rcases h5 with h5 | ⟨s, hs, h6⟩
      · exact absurd h5 h4
      · exact ⟨s, h3 s hs h6, h6⟩)
  obtain ⟨ρ, hρ, -, hρU, hρ1⟩ := exists_cutoff_near A.compact hU hJU
  have hψs : ∀ z ∈ D ∪ JC F γ, z ∈ U → ContDiffAt ℝ ∞ ψ z := fun z hz hzU =>
    prim_smooth (hs' z hz).1 (hs' z hz).2.1 (by
      filter_upwards [hU.mem_nhds hzU] with w hw using hψ w hw)
  have hρψ : ∀ z ∈ D ∪ JC F γ, ContDiffAt ℝ ∞ (fun w => ρ w * ψ w) z := by
    intro z hz
    by_cases h : z ∈ U
    · exact hρ.contDiffAt.mul (hψs z hz h)
    · have h1 : (fun w => ρ w * ψ w) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h2 => h (hρU h2)] with w hw
        rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h1
  have hJn : ∀ x ∈ JC F γ, ∀ᶠ w in 𝓝 x, HasFDerivAt (fun w => ρ w * ψ w) (σ w) w ∧
      ρ w * ψ w = ψ w := by
    intro x hx
    filter_upwards [(hρ1 x hx).eventually_nhds, hU.mem_nhds (hJU hx)] with w h1 h2
    refine ⟨(hψ w h2).congr_of_eventuallyEq (h1.mono fun y hy => ?_), ?_⟩
    · show ρ y * ψ y = ψ y
      rw [hy, one_mul]
    · rw [h1.self_of_nhds, one_mul]
  -- the remaining part is supported in the region
  classical
  set a' : ℂ → ℂ := fun z => if z ∈ D then a z - Dw (fun w => ρ w * ψ w) z else 0 with ha'
  set b' : ℂ → ℂ := fun z => if z ∈ D then b z - Db (fun w => ρ w * ψ w) z else 0 with hb'
  have hJ0 : ∀ x ∈ JC F γ, ∀ᶠ w in 𝓝 x, a' w = 0 ∧ b' w = 0 := by
    intro x hx
    filter_upwards [hJn x hx] with w hw
    obtain ⟨h1, h2⟩ := hw.1.wirtinger
    simp only [ha', hb', h1, h2, sub_self, ite_self, and_self]
  have hout : ∀ x, x ∉ D → ∀ᶠ w in 𝓝 x, a' w = 0 ∧ b' w = 0 := by
    intro x hx
    by_cases h : x ∈ JC F γ
    · exact hJ0 x h
    have h1 : x ∉ closure D := fun h2 => (R.cl h2).elim hx h
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with w hw
    have h2 : w ∉ D := fun h3 => hw (subset_closure h3)
    simp only [ha', hb', h2, ite_false, and_self]
  have hin : ∀ x ∈ D, a' =ᶠ[𝓝 x] (fun z => a z - Dw (fun w => ρ w * ψ w) z) ∧
      b' =ᶠ[𝓝 x] fun z => b z - Db (fun w => ρ w * ψ w) z := by
    intro x hx
    constructor <;> filter_upwards [R.opn.mem_nhds hx] with w hw
    · simp only [ha', hw, ite_true]
    · simp only [hb', hw, ite_true]
  have hsm : ∀ x, ContDiffAt ℝ ∞ a' x ∧ ContDiffAt ℝ ∞ b' x := by
    intro x
    by_cases hx : x ∈ D
    · have h1 := contDiffAt_D (hρψ x (Or.inl hx))
      exact ⟨((hs' x (Or.inl hx)).1.sub h1.1).congr_of_eventuallyEq (hin x hx).1,
        ((hs' x (Or.inl hx)).2.1.sub h1.2).congr_of_eventuallyEq (hin x hx).2⟩
    · exact ⟨contDiffAt_const.congr_of_eventuallyEq ((hout x hx).mono fun _ h => h.1),
        contDiffAt_const.congr_of_eventuallyEq ((hout x hx).mono fun _ h => h.2)⟩
  have hdf : ∀ {f : ℂ → ℂ} {z}, ContDiffAt ℝ ∞ f z → DifferentiableAt ℝ f z :=
    fun h => h.differentiableAt (by simp)
  obtain ⟨χ, hχ⟩ := prim_convex isOpen_univ convex_univ (fun z _ => hdf (hsm z).1)
    (fun z _ => hdf (hsm z).2) (fun x _ => by
      by_cases hx : x ∈ D
      · have h0 := hρψ x (Or.inl hx)
        have h1 := contDiffAt_D h0
        rw [Db_congr (hin x hx).1, Dw_congr (hin x hx).2,
          (wirtinger_sub (hdf (hs' x (Or.inl hx)).1) (hdf h1.1)).2,
          (wirtinger_sub (hdf (hs' x (Or.inl hx)).2.1) (hdf h1.2)).1,
          (hs' x (Or.inl hx)).2.2.self_of_nhds, D_comm (h0.of_le two_le_inf)]
      · rw [Db_congr (g := fun _ => 0) ((hout x hx).mono fun _ h => h.1),
          Dw_congr (g := fun _ => 0) ((hout x hx).mono fun _ h => h.2), (wirtinger_const 0 x).1,
          (wirtinger_const 0 x).2])
  have hχs : ∀ x, ContDiffAt ℝ ∞ χ x := fun x => prim_smooth (hsm x).1 (hsm x).2
    (Eventually.of_forall fun w => hχ w (mem_univ w))
  -- it is constant near the two curves
  have hχl : ∀ x ∈ JC F γ, ∀ᶠ w in 𝓝 x, χ w = χ x := by
    intro x hx
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hJ0 x hx)
    refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun w hw => ?_⟩
    refine prim_unique isOpen_ball (convex_ball x r) (fun z _ => hχ z (mem_univ z))
      (Q := fun _ => χ x) (fun z hz => ?_) (mem_ball_self hr) rfl hw
    have e : lin (a' z) (b' z) = 0 := by rw [(h1 z hz).1, (h1 z hz).2]; ext; simp
    rw [e]; exact hasFDerivAt_const _ _
  have hχJ : ∀ x ∈ JC F γ, ∀ y ∈ JC F γ, χ x = χ y := by
    intro x hx y hy
    have : PreconnectedSpace (JC F γ) := isPreconnected_iff_preconnectedSpace.1 A.preconn
    have : IsLocallyConstant fun z : JC F γ => χ z := by
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun z => continuous_subtypeVal.continuousAt.eventually (hχl z z.2)
    exact this.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  have hHsub : ∀ z ∈ H, z ∈ D ∪ JC F γ := fun z hz => by rw [hH] at hz; exact hz.1
  -- near the two curves `ψ` and `ψ ∘ F` agree
  have hψF : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ w in 𝓝 (γ t), ψ (F w) = ψ w := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hFc : ContinuousAt F (γ t) := (A.hasDerivF ht').continuousAt
    have h1 : ∀ᶠ w in 𝓝 (γ t), w ∈ U ∧ F w ∈ U ∧ w ∈ O ∧
        ∀ v, σ (F w) (_root_.deriv F w * v) = σ w v := by
      filter_upwards [hU.mem_nhds (hJU (hJ1 t ht')), hFc.preimage_mem_nhds
        (hU.mem_nhds (hJU (hJ2 t ht'))), A.opn.mem_nhds (A.sub ht'), hσF t ht] with w a b c d
      exact ⟨a, b, c, d⟩
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun w hw => ?_⟩
    refine prim_unique (σ := σ) (P := fun w => ψ (F w)) isOpen_ball (convex_ball (γ t) r)
      (fun z hz => ?_) (fun z hz => hψ z (h2 z hz).1) (mem_ball_self hr) ?_ hw
    · obtain ⟨-, h3, h4, h5⟩ := h2 z hz
      have h6 := (hψ (F z) h3).comp z
        ((A.hol.differentiableAt (A.opn.mem_nhds h4)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      have h7 : σ z = (σ (F z)).comp ((ContinuousLinearMap.toSpanSingleton ℂ
          (_root_.deriv F z)).restrictScalars ℝ) := by
        refine ContinuousLinearMap.ext fun v => ?_
        rw [← h5 v]; simp [mul_comm]
      rw [h7]; exact h6
    · show ψ (F (γ t)) = ψ (γ t)
      rw [hψj _ (hJ1 t ht'), hψj _ (hJ2 t ht'), hj1 t ht', hj2 t ht']
  have hends : ∀ x ∈ JC F γ, (∀ᶠ z in 𝓝 x, a z = 0 ∧ b z = 0) →
      ∃ c, ∀ᶠ z in 𝓝 x, ρ z * ψ z + χ z = c := by
    intro x hx h0
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hU.mem_nhds (hJU hx)))
    refine ⟨ψ x + χ x, ?_⟩
    filter_upwards [hχl x hx, hJn x hx, ball_mem_nhds x hr] with w h2 h3 h4
    rw [h2, h3.2]
    congr 1
    refine prim_unique (σ := σ) (Q := fun _ => ψ x) isOpen_ball (convex_ball x r)
      (fun z hz => hψ z (h1 z hz).2) (fun z hz => ?_) (mem_ball_self hr) rfl h4
    have e : σ z = 0 := by rw [hσ]; simp only [(h1 z hz).1.1, (h1 z hz).1.2]; ext; simp
    rw [e]; exact hasFDerivAt_const _ _
  refine ⟨fun z => ρ z * ψ z + χ z, ⟨⟨fun z hz => (hρψ z (hHsub z hz)).add (hχs z), ?_⟩,
    hends p A.pJ hp0, hends q A.qJ hq0⟩, fun z hz => ?_⟩
  · intro z hz
    rw [hG] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have ht' := Ioo_subset_Icc_self ht
    have hFc : ContinuousAt F (γ t) := (A.hasDerivF ht').continuousAt
    filter_upwards [hψF t ht, hJn _ (hJ1 t ht'), hFc.eventually (hJn _ (hJ2 t ht')),
      hχl _ (hJ1 t ht'), hFc.eventually (hχl _ (hJ2 t ht'))] with w h1 h2 h3 h4 h5
    rw [h2.2, h3.2, h1, h4, h5, hχJ _ (hJ1 t ht') _ (hJ2 t ht')]
    ring
  · have h1 := (hχ z (mem_univ z)).wirtinger
    have h2 := wirtinger_add (hdf (hρψ z (hHsub z hz))) (hdf (hχs z))
    rw [h2.1, h2.2, h1.1, h1.2]
    rcases hHsub z hz with h3 | h3
    · simp only [ha', hb', h3, ite_true]; constructor <;> ring
    · have h4 := (hJn z h3).self_of_nhds.1.wirtinger
      rw [h4.1, h4.2, (hJ0 z h3).self_of_nhds.1, (hJ0 z h3).self_of_nhds.2]; simp

end Adm

end Shishikura
