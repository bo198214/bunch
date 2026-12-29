import ShishikuraLean.CurveExact
import ShishikuraLean.Chart

/-!
# The two sides of an arc

Locally a `C¹` arc has two sides. A region whose boundary lies on the arc contains a side completely
or not at all, and the answer is the same along the whole arc.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- An injective arc, continuously differentiable in the interior. -/
structure Arc (c c' : ℝ → ℂ) : Prop where
  cont : ContinuousOn c (Icc 0 1)
  inj : InjOn c (Icc 0 1)
  d : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt c (c' t) t
  cd : ContinuousOn c' (Ioo 0 1)
  ne : ∀ t ∈ Ioo (0:ℝ) 1, c' t ≠ 0

lemma pos_right {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) (h0 : f x = 0) (hd : 0 < d) :
    ∀ᶠ y in 𝓝[>] x, 0 < f y := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x fun y (hy : y ∈ Ioi x) => ne_of_gt hy)
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y a b
  rw [slope_def_field, h0, sub_zero] at a
  exact (div_pos_iff_of_pos_right (sub_pos.2 b)).1 a

lemma linEquiv_apply (a b : ℂ) (h : ‖b‖ ^ 2 ≠ ‖a‖ ^ 2) (v : ℂ) :
    linEquiv a b h v = a * v + b * conj v := by
  show lin a b v = _
  exact lin_apply a b v

namespace Arc

variable {c c' : ℝ → ℂ} (A : Arc c c')
include A

/-- Neighborhoods adapted to an arc. -/
lemma box {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0:ℝ) 1) {W : Set ℂ} (hW : W ∈ 𝓝 (c t₀)) :
    ∃ N : ℝ → Set ℂ, (∀ σ, IsPreconnected (N σ)) ∧ (∀ σ, N σ ⊆ W) ∧
      (∀ σ, σ ≠ 0 → Disjoint (N σ) (c '' Icc 0 1)) ∧
      (c '' Ioo 0 1 ∪ N 1 ∪ N (-1)) ∈ 𝓝 (c t₀) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ (σ : ℝ) (v : ℂ) (e : ℝ → ℂ), HasDerivAt e v 0 → e 0 = c t →
        0 < σ * (v / c' t).im → ∀ᶠ ε in 𝓝[>] (0:ℝ), e ε ∈ N σ := by
  set n := c' t₀ with hn
  have hn0 : n ≠ 0 := A.ne t₀ ht₀
  set Ψ : ℂ → ℂ := fun w => c w.re + I * w.im * n with hΨ
  have hΨr : ∀ s : ℝ, Ψ s = c s := fun s => by simp [hΨ]
  -- the derivatives
  have hab : ∀ m : ℂ, 0 < (n / m).re → ‖(m - n) / 2‖ ^ 2 ≠ ‖(m + n) / 2‖ ^ 2 := by
    intro m hm h
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have h1 : 0 < n.re * m.re + n.im * m.im := by
      have h2 : (n / m).re = (n.re * m.re + n.im * m.im) / normSq m := by rw [div_re]; ring
      rw [h2] at hm
      exact (div_pos_iff_of_pos_right (normSq_pos.2 hm0)).1 hm
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply] at h
    simp at h
    nlinarith
  have hlin : ∀ (m v : ℂ), (m + n) / 2 * v + (m - n) / 2 * conj v = v.re * m + I * v.im * n := by
    intro m v
    have h1 := Complex.add_conj v
    have h2 := Complex.sub_conj v
    push_cast at h1 h2
    linear_combination (m/2) * h1 + (n/2) * h2
  have hdΨ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ h, HasFDerivAt Ψ
      ((linEquiv ((c' t + n) / 2) ((c' t - n) / 2) h : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (t:ℂ) := by
    intro t ht h
    have h1 : HasFDerivAt (fun w : ℂ => c w.re) (reCLM.smulRight (c' t)) (t:ℂ) := by
      have := HasFDerivAt.comp (t:ℂ) (g := c) (f := fun w : ℂ => w.re) (A.d t ht).hasFDerivAt
        reCLM.hasFDerivAt
      refine HasFDerivAt.congr_fderiv this (ContinuousLinearMap.ext fun v => ?_)
      simp
    have h2 : HasFDerivAt (fun w : ℂ => I * w.im * n) (imCLM.smulRight (I * n)) (t:ℂ) := by
      have := (imCLM.smulRight (I * n)).hasFDerivAt (x := (t:ℂ))
      convert this using 1
      ext w; simp; ring
    convert h1.add h2 using 1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearEquiv.coe_coe, linEquiv_apply, hlin]
    simp; ring
  have hq : ContinuousAt (fun t => (n / c' t).re) t₀ :=
    (continuous_re.continuousAt).comp (continuousAt_const.div
      (A.cd.continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2)) hn0)
  have hq0 : 0 < (n / c' t₀).re := by rw [← hn, div_self hn0]; simp
  have hs : HasStrictFDerivAt Ψ
      ((linEquiv ((c' t₀ + n) / 2) ((c' t₀ - n) / 2) (hab _ hq0) : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (t₀:ℂ) := by
    have h1 : HasStrictFDerivAt (fun w : ℂ => c w.re) (reCLM.smulRight n) (t₀:ℂ) := by
      have h0 : HasStrictDerivAt c n t₀ := by
        refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := c') ?_
          (A.cd.continuousAt (Ioo_mem_nhds ht₀.1 ht₀.2))
        filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht using A.d t ht
      have := HasStrictFDerivAt.comp (t₀:ℂ) (g := c) (f := fun w : ℂ => w.re)
        h0.hasStrictFDerivAt reCLM.hasStrictFDerivAt
      refine HasStrictFDerivAt.congr_fderiv this (ContinuousLinearMap.ext fun v => ?_)
      simp
    have h2 : HasStrictFDerivAt (fun w : ℂ => I * w.im * n) (imCLM.smulRight (I * n)) (t₀:ℂ) := by
      have := (imCLM.smulRight (I * n)).hasStrictFDerivAt (x := (t₀:ℂ))
      convert this using 1
      ext w; simp; ring
    convert h1.add h2 using 1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearEquiv.coe_coe, linEquiv_apply, hlin]
    simp [← hn]; ring
  set Θ := hs.toOpenPartialHomeomorph Ψ with hΘ
  have hΘc : ∀ w, Θ w = Ψ w := fun w => rfl
  have hsrc : (t₀:ℂ) ∈ Θ.source := hs.mem_toOpenPartialHomeomorph_source
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 (Θ.open_source.mem_nhds hsrc)
  have hIoo := A.cont
  have hW' := Adm.near_param A.cont A.inj (Ioo_subset_Icc_self ht₀) (ball_mem_nhds t₀ hr₁)
  have hcΨ : Ψ ⁻¹' (W ∩ {z | ∀ t ∈ Icc (0:ℝ) 1, c t = z → t ∈ ball t₀ r₁}) ∈ 𝓝 (t₀:ℂ) := by
    refine hs.hasFDerivAt.continuousAt.preimage_mem_nhds ?_
    rw [hΨr]; exact inter_mem hW hW'
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhds_iff.1 hcΨ
  obtain ⟨r₃, hr₃, h₃⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds ht₀.1 ht₀.2)
  set r := min r₁ (min r₂ r₃) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hb1 : ball (t₀:ℂ) r ⊆ Θ.source := (ball_subset_ball (min_le_left _ _)).trans h₁
  have hb2 : ball (t₀:ℂ) r ⊆ ball (t₀:ℂ) r₂ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hb3 : ball t₀ r ⊆ Ioo 0 1 :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans h₃
  have hcs : ∀ s : ℝ, ∀ ρ, (s:ℂ) ∈ ball (t₀:ℂ) ρ ↔ s ∈ ball t₀ ρ := by
    intro s ρ
    rw [mem_ball, mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.dist_eq,
      Real.norm_eq_abs]
  refine ⟨fun σ => Ψ '' (ball (t₀:ℂ) r ∩ {w | 0 < σ * w.im}), fun σ => ?_, fun σ => ?_,
    fun σ hσ => ?_, ?_, ?_⟩
  · refine IsPreconnected.image ?_ _ fun w hw =>
      (Θ.continuousAt (hb1 hw.1)).continuousWithinAt
    refine ((convex_ball _ _).inter ?_).isPreconnected
    exact convex_halfSpace_gt (f := fun w : ℂ => σ * w.im) (σ • imLm).isLinear 0
  · rintro _ ⟨w, hw, rfl⟩
    exact (h₂ (hb2 hw.1)).1
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨s, hs', h4⟩
    have h5 := (h₂ (hb2 hw.1)).2 s hs' h4
    have h6 : (s:ℂ) = w := Θ.injOn (h₁ ((hcs s r₁).2 h5)) (hb1 hw.1) ((hΨr s).trans h4)
    have h7 := hw.2
    rw [← h6] at h7; simp at h7
  · have h4 : Θ '' ball (t₀:ℂ) r ∈ 𝓝 (c t₀) := by
      rw [← hΨr]
      exact (Θ.isOpen_image_of_subset_source isOpen_ball hb1).mem_nhds
        (mem_image_of_mem _ (mem_ball_self hr0))
    refine mem_of_superset h4 ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact Or.inr ⟨w, ⟨hw, by simpa using h⟩, rfl⟩
    · have h5 : w = (w.re:ℂ) := Complex.ext (by simp) (by simp [h])
      refine Or.inl (Or.inl ⟨w.re, hb3 ((hcs _ _).1 (h5 ▸ hw)), ?_⟩)
      rw [← hΨr, ← h5]; rfl
    · exact Or.inl (Or.inr ⟨w, ⟨hw, by simpa using h⟩, rfl⟩)
  · filter_upwards [ball_mem_nhds t₀ hr0, hq.eventually (lt_mem_nhds hq0)] with t ht hqt
    intro σ v e he he0 hv
    have h4 : (t:ℂ) ∈ Θ.source := hb1 ((hcs t r).2 ht)
    have h5 : Θ.symm (c t) = t := by rw [← hΨr]; exact Θ.left_inv h4
    have htg : c t ∈ Θ.target := by rw [← hΨr]; exact Θ.map_source h4
    have h6 := Θ.hasFDerivAt_symm htg (f' := linEquiv ((c' t + n) / 2) ((c' t - n) / 2)
      (hab _ hqt)) (by rw [h5]; exact hdΨ t (hb3 ht) _)
    rw [← he0] at h6
    have h7 := h6.comp_hasDerivAt (0:ℝ) he
    set u := (linEquiv ((c' t + n) / 2) ((c' t - n) / 2) (hab _ hqt)).symm v with hu
    have h8 : u.re * c' t + I * u.im * n = v := by
      rw [← hlin, ← linEquiv_apply _ _ (hab _ hqt), hu, ContinuousLinearEquiv.apply_symm_apply]
    have h9 : (v / c' t).im = u.im * (n / c' t).re := by
      have h10 : v / c' t = u.re + I * u.im * (n / c' t) := by
        rw [← h8, add_div, mul_div_cancel_right₀ _ (A.ne t (hb3 ht)), mul_div_assoc]
      rw [h10]; simp [mul_assoc]
    rw [h9, ← mul_assoc, mul_pos_iff_of_pos_right hqt] at hv
    have h11 : HasDerivAt (fun ε => σ * (Θ.symm (e ε)).im) (σ * u.im) 0 := by
      have := (imCLM.hasFDerivAt (x := Θ.symm (e 0))).comp_hasDerivAt (0:ℝ) h7
      exact this.const_mul σ
    have h12 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < σ * (Θ.symm (e ε)).im := by
      refine pos_right h11 ?_ hv
      show σ * (Θ.symm (e 0)).im = 0
      rw [he0, h5]; simp
    have hce : ContinuousAt e 0 := he.continuousAt
    have h14 : ∀ᶠ ε in 𝓝 (0:ℝ), e ε ∈ Θ.target :=
      hce.preimage_mem_nhds (by rw [he0]; exact Θ.open_target.mem_nhds htg)
    have h15 : ∀ᶠ ε in 𝓝 (0:ℝ), Θ.symm (e ε) ∈ ball (t₀:ℂ) r := by
      have h16 := h7.continuousAt
      refine h16.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      show Θ.symm (e 0) ∈ _
      rw [he0, h5]; exact (hcs t r).2 ht
    filter_upwards [h12, h14.filter_mono nhdsWithin_le_nhds, h15.filter_mono nhdsWithin_le_nhds]
      with ε a b d
    exact ⟨Θ.symm (e ε), ⟨d, a⟩, Θ.right_inv b⟩

/-- The region `D` lies on the side `σ` of the arc at the parameter `t`. -/
def _root_.Shishikura.OnSide (c c' : ℝ → ℂ) (D : Set ℂ) (σ t : ℝ) : Prop :=
  ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), c t + ε * (σ * I * c' t) ∈ D

omit A in
lemma line_deriv (z v : ℂ) : HasDerivAt (fun ε : ℝ => z + ε * v) v 0 := by
  have := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const v).const_add z
  simpa using this

variable {D J : Set ℂ} (hD : IsOpen D) (hcl : closure D ⊆ D ∪ J)
  (hJ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (c t), z ∈ J → z ∈ c '' Icc 0 1)
include hD hcl hJ

lemma box' {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0:ℝ) 1) {W : Set ℂ} (hW : W ∈ 𝓝 (c t₀)) :
    ∃ N : ℝ → Set ℂ, (∀ σ, IsPreconnected (N σ)) ∧ (∀ σ, N σ ⊆ W) ∧
      (∀ σ, σ ≠ 0 → Disjoint (N σ) (c '' Icc 0 1)) ∧
      (c '' Ioo 0 1 ∪ N 1 ∪ N (-1)) ∈ 𝓝 (c t₀) ∧
      (∀ᶠ t in 𝓝 t₀, ∀ (σ : ℝ) (v : ℂ) (e : ℝ → ℂ), HasDerivAt e v 0 → e 0 = c t →
        0 < σ * (v / c' t).im → ∀ᶠ ε in 𝓝[>] (0:ℝ), e ε ∈ N σ) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ σ, σ ≠ 0 → (OnSide c c' D σ t → N σ ⊆ D) ∧
        (¬ OnSide c c' D σ t → Disjoint (N σ) D) := by
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := A.box ht₀ (inter_mem hW (hJ t₀ ht₀))
  refine ⟨N, h1, fun σ => (h2 σ).trans inter_subset_left, h3, h4, h5, ?_⟩
  filter_upwards [h5, Ioo_mem_nhds ht₀.1 ht₀.2] with t ht hti σ hσ
  have h6 : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), c t + ε * (σ * I * c' t) ∈ N σ := by
    refine ht σ _ _ (line_deriv (c t) ((σ:ℂ) * I * c' t)) (by simp) ?_
    rw [mul_div_cancel_right₀ _ (A.ne t hti)]
    simpa using mul_self_pos.2 hσ
  have h7 : (N σ ∩ D).Nonempty → N σ ⊆ D := by
    intro h
    refine (h1 σ).subset_of_closure_inter_subset hD h ?_
    rintro z ⟨hz, hzN⟩
    rcases hcl hz with h8 | h8
    · exact h8
    · exact absurd ((h2 σ hzN).2 h8) (disjoint_left.1 (h3 σ hσ) hzN)
  constructor
  · intro h
    obtain ⟨ε, h8, h9⟩ := (h6.and h).exists
    exact h7 ⟨_, h8, h9⟩
  · intro h
    rw [disjoint_iff_inter_eq_empty]
    by_contra h8
    have h9 := h7 (Set.ne_empty_iff_nonempty.1 h8)
    exact h (h6.mono fun ε h => h9 h)

/-- The side is the same along the whole arc. -/
lemma side_iff {σ : ℝ} (hσ : σ ≠ 0) {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    OnSide c c' D σ s ↔ OnSide c c' D σ t := by
  have hloc : ∀ x ∈ Ioo (0:ℝ) 1, ∀ᶠ y in 𝓝[Ioo 0 1] x,
      (OnSide c c' D σ x ↔ OnSide c c' D σ y) := by
    intro x hx
    obtain ⟨N, -, -, -, -, h5, h6⟩ := A.box' hD hcl hJ hx univ_mem
    have h5x := h5.self_of_nhds
    have h7 : (N σ).Nonempty := by
      have h6 : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), c x + ε * (σ * I * c' x) ∈ N σ := by
        refine h5x σ _ _ (line_deriv (c x) ((σ:ℂ) * I * c' x)) (by simp) ?_
        rw [mul_div_cancel_right₀ _ (A.ne x hx)]
        simpa using mul_self_pos.2 hσ
      obtain ⟨ε, h⟩ := h6.exists
      exact ⟨_, h⟩
    have h8 := h6.self_of_nhds σ hσ
    obtain ⟨z, hz⟩ := h7
    filter_upwards [h6.filter_mono nhdsWithin_le_nhds] with y hy
    have h9 := hy σ hσ
    have h10 : OnSide c c' D σ x ↔ OnSide c c' D σ y := by
      constructor
      · intro h; by_contra h'
        exact disjoint_left.1 (h9.2 h') hz (h8.1 h hz)
      · intro h; by_contra h'
        exact disjoint_left.1 (h8.2 h') hz (h9.1 h hz)
    exact h10
  exact isPreconnected_Ioo.induction₂ (fun x y => OnSide c c' D σ x ↔ OnSide c c' D σ y) hloc
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm) hs ht

lemma robust {σ t : ℝ} (hσ : σ ≠ 0) (ht : t ∈ Ioo (0:ℝ) 1) {v : ℂ} {e : ℝ → ℂ}
    (he : HasDerivAt e v 0) (h0 : e 0 = c t) (hv : 0 < σ * (v / c' t).im) :
    (OnSide c c' D σ t → ∀ᶠ ε in 𝓝[>] (0:ℝ), e ε ∈ D) ∧
    (¬ OnSide c c' D σ t → ∀ᶠ ε in 𝓝[>] (0:ℝ), e ε ∉ D) := by
  obtain ⟨N, -, -, -, -, h5, h6⟩ := A.box' hD hcl hJ ht univ_mem
  have h7 := h5.self_of_nhds σ v e he h0 hv
  have h8 := h6.self_of_nhds σ hσ
  exact ⟨fun h => h7.mono fun ε h' => h8.1 h h',
    fun h => h7.mono fun ε h' => disjoint_left.1 (h8.2 h) h'⟩

end Arc

namespace Adm

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O : Set ℂ} (A : Adm F p q γ γ' O)
include A

lemma arc₁ (hne : ∀ z ∈ O, _root_.deriv F z ≠ 0) : Arc γ γ' ∧
    Arc (F ∘ γ) (fun t => _root_.deriv F (γ t) * γ' t) := by
  refine ⟨⟨A.contγ, A.inj, fun t ht => A.hasDeriv ht, A.cont'.mono Ioo_subset_Icc_self,
    fun t ht => A.ne' t (Ioo_subset_Icc_self ht)⟩, ⟨A.contFγ, A.injFγ, fun t ht => A.hasDeriv2 ht,
    ?_, fun t ht => mul_ne_zero (hne _ (A.sub (Ioo_subset_Icc_self ht)))
      (A.ne' t (Ioo_subset_Icc_self ht))⟩⟩
  exact ((A.hol.deriv A.opn).continuousOn.comp (A.contγ.mono Ioo_subset_Icc_self)
    fun t ht => A.sub (Ioo_subset_Icc_self ht)).mul (A.cont'.mono Ioo_subset_Icc_self)

lemma locJ : (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (γ t), z ∉ (F ∘ γ) '' Icc 0 1) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 ((F ∘ γ) t), z ∉ γ '' Icc 0 1) := by
  constructor <;> intro t ht
  · refine (isCompact_Icc.image_of_continuousOn A.contFγ).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨s, hs, h3⟩
    rcases (A.meet' (Ioo_subset_Icc_self ht) hs h3.symm).2 with h4 | h4 <;> linarith [ht.1, ht.2]
  · refine (isCompact_Icc.image_of_continuousOn A.contγ).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨s, hs, h3⟩
    obtain ⟨h4, h5⟩ := A.meet' hs (Ioo_subset_Icc_self ht) h3
    rcases h5 with h5 | h5 <;> linarith [ht.1, ht.2]

lemma locJ' : (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (γ t), z ∈ JC F γ → z ∈ γ '' Icc 0 1) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 ((F ∘ γ) t), z ∈ JC F γ → z ∈ (F ∘ γ) '' Icc 0 1) :=
  ⟨fun t ht => (A.locJ.1 t ht).mono fun _ h h' => h'.resolve_right h,
    fun t ht => (A.locJ.2 t ht).mono fun _ h h' => h'.resolve_left h⟩

end Adm

end Shishikura
