import ShishikuraLean.Sickle
import ShishikuraLean.Local

/-!
# The glued surface

`H` is a closed region without the points `p` and `q`, and `F` maps a part `GG F H V` of its
boundary to another part. `V` is a neighborhood of `GG F H V` on which `F` is injective. If we
identify `z ∈ GG F H V` with `F z`, then `H` becomes a surface. We study functions on `H` that are
smooth on this surface, integrals over it, and Weyl's lemma.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- The glued curve. -/
def GG (F : ℂ → ℂ) (H V : Set ℂ) : Set ℂ := {z | z ∈ V ∧ z ∈ H ∧ F z ∈ H}

/-- The region `H` with the gluing map `F`, which is defined on `V`. -/
structure Surf (F : ℂ → ℂ) (p q : ℂ) (H V : Set ℂ) : Prop where
  pq : p ≠ q
  compact : IsCompact (insert p (insert q H))
  p_notMem : p ∉ H
  q_notMem : q ∉ H
  opn : IsOpen V
  hol : DifferentiableOn ℂ F V
  ne : ∀ z ∈ V, deriv F z ≠ 0
  inj : InjOn F V
  disj : ∀ z ∈ V, F z ∉ V
  side : ∀ z ∈ V, z ∈ H ∨ F z ∈ H
  bdry : ∀ z ∈ H, H ∈ 𝓝 z ∨ z ∈ V ∨ z ∈ F '' V
  null : volume (GG F H V) = 0
  pV : p ∉ V
  qV : q ∉ V
  pFV : p ∉ F '' V
  qFV : q ∉ F '' V
  cl : closure (GG F H V) ⊆ insert p (insert q V)
  clF : closure (F '' GG F H V) ⊆ insert p (insert q (F '' V))

/-- Functions that are smooth on the surface, up to an additive period `c`. -/
structure CS (F : ℂ → ℂ) (H V : Set ℂ) (φ : ℂ → ℂ) (c : ℂ) : Prop where
  smooth : ∀ z ∈ H, ContDiffAt ℝ ∞ φ z
  inv : ∀ z ∈ GG F H V, ∀ᶠ w in 𝓝 z, φ (F w) = φ w + c

/-- Smooth functions on the surface that are constant near `p` and near `q`. -/
structure TS (F : ℂ → ℂ) (p q : ℂ) (H V : Set ℂ) (φ : ℂ → ℂ) : Prop extends CS F H V φ 0 where
  cp : ∃ c, ∀ᶠ z in 𝓝 p, φ z = c
  cq : ∃ c, ∀ᶠ z in 𝓝 q, φ z = c

/-- The inverse of the gluing map. -/
noncomputable def JJ (F : ℂ → ℂ) (V : Set ℂ) : ℂ → ℂ := Function.invFunOn F V

open Classical in
/-- A function supported in `V` as a function on the surface. -/
noncomputable def push' (F : ℂ → ℂ) (V : Set ℂ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ V then φ z else if z ∈ F '' V then φ (JJ F V z) else 0

open Classical in
/-- A function on the surface in the chart `V`. -/
noncomputable def hat (F : ℂ → ℂ) (H : Set ℂ) (φ : ℂ → ℂ) (c : ℂ) (z : ℂ) : ℂ :=
  if z ∈ H then φ z else φ (F z) - c

namespace Surf

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ} (S : Surf F p q H V)
include S

lemma an {z : ℂ} (hz : z ∈ V) : AnalyticAt ℂ F z := S.hol.analyticAt (S.opn.mem_nhds hz)

lemma hasDeriv {z : ℂ} (hz : z ∈ V) : HasDerivAt F (deriv F z) z := (S.an hz).differentiableAt.hasDerivAt

lemma J_F {z : ℂ} (hz : z ∈ V) : JJ F V (F z) = z := S.inj.leftInvOn_invFunOn hz

lemma open_image {U : Set ℂ} (hU : IsOpen U) (hUV : U ⊆ V) : IsOpen (F '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (S.an (hUV hz)).hasStrictDerivAt.map_nhds_eq (S.ne z (hUV hz))
  rw [← h1]
  exact image_mem_map (hU.mem_nhds hz)

lemma FV_open : IsOpen (F '' V) := S.open_image S.opn subset_rfl

lemma smoothF {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ F z :=
  ((S.an hz).contDiffAt (n := ∞)).restrict_scalars ℝ

lemma J_an {z : ℂ} (hz : z ∈ V) : AnalyticAt ℂ (JJ F V) (F z) := by
  have h1 := (S.an hz).hasStrictDerivAt
  have hs : ∀ w ∈ V, ContinuousAt (JJ F V) (F w) := by
    intro w hw
    rw [ContinuousAt, S.J_F hw, tendsto_def]
    intro U hU
    obtain ⟨U', hU', hUo, hwU⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (S.opn.mem_nhds hw))
    refine mem_of_superset ((S.open_image hUo fun x hx => (hU' hx).2).mem_nhds
      (mem_image_of_mem F hwU)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, S.J_F (hU' hx).2]
    exact (hU' hx).1
  have hd : DifferentiableOn ℂ (JJ F V) (F '' V) := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : HasDerivAt (JJ F V) (deriv F w)⁻¹ (F w) := by
      refine HasDerivAt.of_local_left_inverse (f := F) (hs w hw) ?_ (S.ne w hw) ?_
      · rw [S.J_F hw]; exact S.hasDeriv hw
      · filter_upwards [S.FV_open.mem_nhds (mem_image_of_mem F hw)]
        rintro _ ⟨x, hx, rfl⟩
        rw [S.J_F hx]
    exact h2.differentiableAt.differentiableWithinAt
  exact hd.analyticAt (S.FV_open.mem_nhds (mem_image_of_mem F hz))

lemma smoothJ {z : ℂ} (hz : z ∈ V) : ContDiffAt ℝ ∞ (JJ F V) (F z) :=
  ((S.J_an hz).contDiffAt (n := ∞)).restrict_scalars ℝ

lemma contF {z : ℂ} (hz : z ∈ V) : ContinuousAt F z := (S.an hz).continuousAt

lemma ne_p {z : ℂ} (hz : z ∈ V) : z ≠ p := fun h => S.pV (h ▸ hz)
lemma ne_q {z : ℂ} (hz : z ∈ V) : z ≠ q := fun h => S.qV (h ▸ hz)
lemma Fne_p {z : ℂ} (hz : z ∈ V) : F z ≠ p := fun h => S.pFV ⟨z, hz, h⟩
lemma Fne_q {z : ℂ} (hz : z ∈ V) : F z ≠ q := fun h => S.qFV ⟨z, hz, h⟩

lemma measH : MeasurableSet H := by
  have h1 : H = insert p (insert q H) \ {p, q} := by
    ext z
    have a := S.p_notMem
    have b := S.q_notMem
    constructor
    · intro h; refine ⟨Or.inr (Or.inr h), ?_⟩
      rintro (rfl | h2)
      · exact a h
      · rw [mem_singleton_iff] at h2; subst h2; exact b h
    · rintro ⟨h | h | h, h2⟩
      · exact absurd (by simp [h]) h2
      · exact absurd (by simp [h]) h2
      · exact h
  rw [h1]
  exact S.compact.isClosed.measurableSet.diff (Set.toFinite _).measurableSet

lemma notMem_near {z : ℂ} (hz : z ∉ H) (hp : z ≠ p) (hq : z ≠ q) : ∀ᶠ w in 𝓝 z, w ∉ H := by
  have h : z ∉ insert p (insert q H) := by
    rintro (h | h | h)
    exacts [hp h, hq h, hz h]
  filter_upwards [S.compact.isClosed.isOpen_compl.mem_nhds h] with w hw h1
  exact hw (Or.inr (Or.inr h1))

lemma nhds_of_left {z : ℂ} (hz : z ∈ V) (h : F z ∉ H) : H ∈ 𝓝 z := by
  filter_upwards [(S.contF hz).eventually (S.notMem_near h (S.Fne_p hz) (S.Fne_q hz)),
    S.opn.mem_nhds hz] with w h1 h2 using (S.side w h2).resolve_right h1

lemma nhds_of_right {z : ℂ} (hz : z ∈ V) (h : z ∉ H) : H ∈ 𝓝 (F z) := by
  have h1 := S.notMem_near h (S.ne_p hz) (S.ne_q hz)
  rw [← (S.an hz).hasStrictDerivAt.map_nhds_eq (S.ne z hz), mem_map]
  filter_upwards [h1, S.opn.mem_nhds hz] with w h1 h2 using (S.side w h2).resolve_left h1

/-- The chart version of a function on the surface. -/
lemma hat_eq {φ : ℂ → ℂ} {c : ℂ} (h : ∀ z ∈ GG F H V, ∀ᶠ w in 𝓝 z, φ (F w) = φ w + c) {z : ℂ}
    (hz : z ∈ V) :
    (z ∈ H → hat F H φ c =ᶠ[𝓝 z] φ) ∧ (F z ∈ H → hat F H φ c =ᶠ[𝓝 z] fun w => φ (F w) - c) := by
  have hG : z ∈ H → F z ∈ H → hat F H φ c =ᶠ[𝓝 z] φ ∧
      hat F H φ c =ᶠ[𝓝 z] fun w => φ (F w) - c := by
    intro h1 h2
    have h3 := h z ⟨hz, h1, h2⟩
    constructor
    · filter_upwards [h3] with w hw
      rw [hat]; split_ifs
      · rfl
      · rw [hw]; ring
    · filter_upwards [h3] with w hw
      rw [hat]; split_ifs
      · rw [hw]; ring
      · rfl
  constructor
  · intro h1
    by_cases h2 : F z ∈ H
    · exact (hG h1 h2).1
    · filter_upwards [S.nhds_of_left hz h2] with w hw
      rw [hat, ite_eq_left hw]
  · intro h2
    by_cases h1 : z ∈ H
    · exact (hG h1 h2).2
    · filter_upwards [S.notMem_near h1 (S.ne_p hz) (S.ne_q hz)] with w hw
      rw [hat, ite_eq_right hw]

lemma hat_smooth {φ : ℂ → ℂ} {c : ℂ} (h : CS F H V φ c) {z : ℂ} (hz : z ∈ V) :
    ContDiffAt ℝ ∞ (hat F H φ c) z := by
  rcases S.side z hz with h1 | h1
  · exact (h.smooth z h1).congr_of_eventuallyEq ((S.hat_eq h.inv hz).1 h1)
  · exact (((h.smooth _ h1).comp z (S.smoothF hz)).sub contDiffAt_const).congr_of_eventuallyEq
      ((S.hat_eq h.inv hz).2 h1)

/-! ### Functions with support in the chart -/

lemma push_V {φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) : push' F V φ =ᶠ[𝓝 z] φ := by
  filter_upwards [S.opn.mem_nhds hz] with w hw
  rw [push', ite_eq_left hw]

lemma push_F {φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) : push' F V φ (F z) = φ z := by
  rw [push', ite_eq_right (S.disj z hz), ite_eq_left (mem_image_of_mem F hz), S.J_F hz]

lemma push_FV {φ : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) : push' F V φ =ᶠ[𝓝 (F z)] φ ∘ JJ F V := by
  filter_upwards [S.FV_open.mem_nhds (mem_image_of_mem F hz)]
  rintro _ ⟨w, hw, rfl⟩
  rw [S.push_F hw, Function.comp_apply, S.J_F hw]

lemma push_zero {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) {z : ℂ}
    (h1 : z ∉ tsupport φ) (h2 : z ∉ F '' tsupport φ) : push' F V φ =ᶠ[𝓝 z] fun _ => 0 := by
  have h3 : IsClosed (F '' tsupport φ) :=
    (hc.isCompact.image_of_continuousOn (S.hol.continuousOn.mono hs)).isClosed
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h1, h3.isOpen_compl.mem_nhds h2]
    with w a b
  rw [push']
  split_ifs with h4 h5
  · exact image_eq_zero_of_notMem_tsupport a
  · obtain ⟨x, hx, rfl⟩ := h5
    rw [S.J_F hx]
    exact image_eq_zero_of_notMem_tsupport fun h => b ⟨x, h, rfl⟩
  · rfl

lemma push_smooth {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) (z : ℂ) : ContDiffAt ℝ ∞ (push' F V φ) z := by
  by_cases h1 : z ∈ tsupport φ
  · exact h.contDiffAt.congr_of_eventuallyEq (S.push_V (hs h1))
  by_cases h2 : z ∈ F '' tsupport φ
  · obtain ⟨w, hw, rfl⟩ := h2
    exact (h.contDiffAt.comp _ (S.smoothJ (hs hw))).congr_of_eventuallyEq (S.push_FV (hs hw))
  · exact contDiffAt_const.congr_of_eventuallyEq (S.push_zero hc hs h1 h2)

lemma push_TS {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) : TS F p q H V (push' F V φ) where
  smooth z _ := S.push_smooth h hc hs z
  inv z hz := by
    filter_upwards [S.opn.mem_nhds hz.1] with w hw
    rw [S.push_F hw, (S.push_V hw).self_of_nhds, add_zero]
  cp := ⟨0, S.push_zero hc hs (fun h => S.pV (hs h)) fun h => S.pFV (image_mono hs h)⟩
  cq := ⟨0, S.push_zero hc hs (fun h => S.qV (hs h)) fun h => S.qFV (image_mono hs h)⟩

lemma Db_F {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) (hf : DifferentiableAt ℝ f (F z)) :
    Dw (fun w => f (F w)) z = Dw f (F z) * deriv F z ∧
    Db (fun w => f (F w)) z = Db f (F z) * conj (deriv F z) := by
  have h1 := (S.hasDeriv hz).lin
  have h2 := wirtinger_comp (f := f) (g := F) hf h1.differentiableAt
  rw [h1.wirtinger.1, h1.wirtinger.2] at h2
  simpa [Function.comp_def] using h2

/-- An integral over `H` in the chart `V`. -/
lemma integral_V {f : ℂ → ℂ} (hf : IntegrableOn f H) {g : ℂ → ℂ}
    (h0 : ∀ z ∈ H, z ∉ V → z ∉ F '' V → f z = 0) (h1 : ∀ z ∈ V, z ∈ H → g z = f z)
    (h2 : ∀ z ∈ V, z ∉ H → g z = ((‖deriv F z‖ ^ 2 : ℝ) : ℂ) * f (F z)) :
    IntegrableOn g V ∧ ∫ z in H, f z = ∫ z in V, g z := by
  set A := V ∩ H with hA
  set B := V \ H with hB
  have hAm : MeasurableSet A := S.opn.measurableSet.inter S.measH
  have hBm : MeasurableSet B := S.opn.measurableSet.diff S.measH
  have hAB : V = A ∪ B := (inter_union_sdiff V H).symm
  have hdAB : Disjoint A B := disjoint_left.2 fun z a b => b.2 a.2
  have hinj : InjOn F B := S.inj.mono sdiff_subset
  have hD : ∀ z ∈ B, HasFDerivWithinAt F (lin (deriv F z) 0) B z := fun z hz =>
    (S.hasDeriv hz.1).lin.hasFDerivWithinAt
  have hdet : ∀ z, |(lin (deriv F z) 0).det| = ‖deriv F z‖ ^ 2 := fun z => by
    rw [det_lin]; simp
  have hFB : F '' B ⊆ H := by
    rintro _ ⟨z, hz, rfl⟩; exact (S.side z hz.1).resolve_left hz.2
  have hFBm : MeasurableSet (F '' B) :=
    measurable_image_of_fderivWithin hBm hD hinj
  have e2 : ∀ z ∈ B, |(lin (deriv F z) 0).det| • f (F z) = g z := fun z hz => by
    rw [hdet, h2 z hz.1 hz.2, real_smul]
  have i1 : IntegrableOn g A :=
    (hf.mono_set inter_subset_right).congr_fun (fun z hz => (h1 z hz.1 hz.2).symm) hAm
  have i2 : IntegrableOn g B :=
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hBm hD hinj f).1
      (hf.mono_set hFB)).congr_fun e2 hBm
  refine ⟨by rw [hAB]; exact i1.union i2, ?_⟩
  have hd : Disjoint A (F '' B) := by
    refine disjoint_left.2 ?_
    rintro _ ha ⟨z, hz, rfl⟩
    exact S.disj z hz.1 ha.1
  have h3 : ∫ z in H, f z = ∫ z in A ∪ F '' B, f z := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero S.measH.nullMeasurableSet
      (union_subset inter_subset_right hFB) ?_
    have hn : volume (F '' GG F H V) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((S.hol.restrictScalars ℝ).mono fun z hz => hz.1) S.null
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz hzH
    refine h0 z hzH.1 (fun h => hzH.2 (Or.inl ⟨h, hzH.1⟩)) ?_
    rintro ⟨w, hw, rfl⟩
    by_cases hwH : w ∈ H
    · exact hz ⟨w, ⟨hw, hwH, hzH.1⟩, rfl⟩
    · exact hzH.2 (Or.inr ⟨w, ⟨hw, hwH⟩, rfl⟩)
  rw [h3, setIntegral_union hd hFBm (hf.mono_set inter_subset_right) (hf.mono_set hFB),
    integral_image_eq_integral_abs_det_fderiv_smul volume hBm hD hinj]
  conv_rhs => rw [hAB]
  rw [setIntegral_union hdAB hBm i1 i2, setIntegral_congr_fun hBm e2,
    setIntegral_congr_fun hAm fun z hz => (h1 z hz.1 hz.2).symm]

end Surf

end Shishikura
