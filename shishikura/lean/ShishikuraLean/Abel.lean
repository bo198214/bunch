import ShishikuraLean.Glue

/-!
# Shishikura's existence theorem

The existence part of Proposition 2.5.2 in M. Shishikura, *Bifurcation of parabolic fixed points*:
a function that is close to the translation by `1` on the region `Q b₁ b₂` has an injective
holomorphic Abel function there.
-/

open Complex Metric Set Filter Topology ComplexConjugate
open scoped ContDiff

namespace Shishikura

/-- The dilatation of `h` on the strip, continued with period `1`. -/
noncomputable def mu (F : ℂ → ℂ) (a : ℝ) (χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  Db (hh F a χ) (fold w) / Dw (hh F a χ) (fold w)

/-- The continuation of `h` along the orbits of `F`, as a relation between `z` and `w`. -/
inductive Rel (F : ℂ → ℂ) (b₁ b₂ : ℂ) (a : ℝ) (χ : ℝ → ℝ) : ℂ → ℂ → Prop
  | base (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re < 1) : Rel F b₁ b₂ a χ (hh F a χ w) w
  | left (z w : ℂ) (hz : z ∈ Q b₁ b₂) (ha : z.re < a) (h : Rel F b₁ b₂ a χ (F z) w) :
      Rel F b₁ b₂ a χ z (w - 1)
  | right (y w : ℂ) (hy : y ∈ Q b₁ b₂) (ha : a ≤ y.re) (hF : F y ∈ Q b₁ b₂)
      (h : Rel F b₁ b₂ a χ y w) : Rel F b₁ b₂ a χ (F y) (w + 1)

namespace Setup

variable {F : ℂ → ℂ} {b₁ b₂ : ℂ} {a : ℝ} {χ : ℝ → ℝ} (D : Setup F b₁ b₂ a χ)
include D

lemma mu_eq {w : ℂ} (hw : w ∈ U₀) : mu F a χ w = Db (hh F a χ) w / Dw (hh F a χ) w := by
  obtain ⟨h1, h2⟩ := hw
  rcases lt_or_ge w.re 0 with h | h
  · have hf : ⌊w.re⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have e : fold w = w + 1 := by simp [fold, hf]
    rw [mu, e, (D.hh_deriv (w := w + 1) ⟨by simp; linarith, by simp; linarith⟩).2.2.2
      (Or.inr (by simp; linarith)), (D.hh_deriv (w := w) ⟨h1, h2⟩).2.2.2 (Or.inl (by linarith))]
    simp
  rcases lt_or_ge w.re 1 with h' | h'
  · rw [mu, fold_of_mem ⟨h, h'⟩]
  · have hf : ⌊w.re⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have e : fold w = w - 1 := by simp [fold, hf]
    rw [mu, e, (D.hh_deriv (w := w - 1) ⟨by simp; linarith, by simp; linarith⟩).2.2.2
      (Or.inl (by simp; linarith)), (D.hh_deriv (w := w) ⟨h1, h2⟩).2.2.2 (Or.inr (by linarith))]
    simp

lemma mu_per (w : ℂ) : mu F a χ (w + 1) = mu F a χ w := by simp only [mu, fold_add_one]

omit D in
lemma fold_U₀ (w : ℂ) : fold w ∈ U₀ :=
  ⟨by linarith [(fold_mem w).1], by linarith [(fold_mem w).2]⟩

lemma smoothOn : ContDiffOn ℝ ∞ (hh F a χ) U₀ := fun _ hw =>
  (D.hh_deriv hw).1.contDiffWithinAt

omit D in
lemma continuousAt_shift {r : ℂ → ℂ} {c z : ℂ} (h : ContinuousAt r (z + c)) :
    ContinuousAt (fun w => r (w + c)) z :=
  ContinuousAt.comp (f := fun w : ℂ => w + c) h (continuous_add_const c).continuousAt

lemma mu_continuousOn : ContinuousOn (mu F a χ) U₀ := by
  obtain ⟨c1, c2⟩ := continuousOn_wirtinger isOpen_U₀ D.smoothOn
  exact (c2.div₀ c1 fun w hw => (D.hh_deriv hw).2.1).congr fun w hw => D.mu_eq hw

/-- `μ` is a Beltrami coefficient on the cylinder. -/
theorem beltrami : Beltrami (mu F a χ) (5 / 7) := by
  have hmem : ∀ z : ℂ, z ∈ (fun w : ℂ => w + ((-⌊z.re⌋ : ℤ) : ℂ)) ⁻¹' U₀ := fun z => by
    have := fold_U₀ z
    rw [mem_preimage]; push_cast; rwa [fold, sub_eq_add_neg] at this
  have hop : ∀ z : ℂ, IsOpen ((fun w : ℂ => w + ((-⌊z.re⌋ : ℤ) : ℂ)) ⁻¹' U₀) := fun z =>
    isOpen_U₀.preimage (by fun_prop)
  refine ⟨D.mu_per, ?_, by norm_num, by norm_num, fun w => ?_, fun z => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    have h2 := continuousAt_shift (D.mu_continuousOn.continuousAt (isOpen_U₀.mem_nhds (hmem z)))
    exact h2.congr (Eventually.of_forall fun w => per_int D.mu_per w (-⌊z.re⌋))
  · obtain ⟨-, h1, h2, -⟩ := D.hh_deriv (fold_U₀ w)
    rw [mu, norm_div, div_le_iff₀ (norm_pos_iff.2 h1)]
    exact h2
  · refine ⟨_, hop z, hmem z, fun w => hh F a χ (w + ((-⌊z.re⌋ : ℤ) : ℂ)), ?_, fun w hw => ?_⟩
    · exact D.smoothOn.comp (contDiff_id.add contDiff_const).contDiffOn fun w hw => hw
    · obtain ⟨-, h1, -, -⟩ := D.hh_deriv hw
      rw [Dw_translate, Db_translate]
      refine ⟨h1, ?_⟩
      rw [← per_int D.mu_per w (-⌊z.re⌋), D.mu_eq hw, div_mul_cancel₀ _ h1]

/-- **The Abel function near the fundamental region**: `Ψ ∘ h⁻¹` is holomorphic. -/
theorem hol_strip (H : ℂ ≃ₜ ℂ) (hH : ⇑H = hh F a χ) {Ψ : ℂ → ℂ}
    (hΨ : IsSol (mu F a χ) Ψ univ) {w : ℂ} (hw : w ∈ U₀) :
    DifferentiableAt ℂ (Ψ ∘ H.symm) (H w) := by
  have B := D.beltrami
  let e := H.toOpenPartialHomeomorph.restr U₀
  have he : ⇑e = hh F a χ := by simp [e, hH]
  have hs : e.source = U₀ := by simp [e, isOpen_U₀.interior_eq]
  have heq : ∀ w ∈ U₀, Db (hh F a χ) w = mu F a χ w * Dw (hh F a χ) w := fun w hw => by
    rw [D.mu_eq hw, div_mul_cancel₀ _ (D.hh_deriv hw).2.1]
  have hc : IsChart (mu F a χ) e := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [he, hs]; exact D.smoothOn
    · intro y hy
      have hw : e.symm y ∈ U₀ := hs ▸ e.map_target hy
      have hne := B.sq_ne (D.hh_deriv hw).2.1 (heq _ hw)
      refine (e.contDiffAt_symm hy (f₀' := linEquiv _ _ hne) ?_ ?_).contDiffWithinAt
      · rw [he, linEquiv_coe]
        exact hasFDerivAt_lin ((D.hh_deriv hw).1.differentiableAt (by simp))
      · rw [he]; exact (D.hh_deriv hw).1
    · rw [he, hs]; exact fun w hw => (D.hh_deriv hw).2.1
    · rw [he, hs]; exact heq
  have h1 := hc.hol B hΨ isOpen_univ
  rw [preimage_univ, inter_univ] at h1
  have h2 : H w ∈ e.target := by
    have : e w ∈ e.target := e.map_source (by rw [hs]; exact hw)
    rwa [he, ← hH] at this
  exact h1.differentiableAt (e.open_target.mem_nhds h2)

/-! ### The relation is the graph of an injective function on `Q` -/

lemma rel_cases {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) :
    (z.re < a ∧ w.re < 0) ∨ (0 ≤ w.re ∧ w.re < 1 ∧ z = hh F a χ w) ∨
    (1 ≤ w.re ∧ ∃ v, 1 ≤ v.re ∧ z = hh F a χ v) := by
  obtain ⟨H, hH⟩ := D.exists_homeo
  induction h with
  | base w h0 h1 => exact Or.inr (Or.inl ⟨h0, h1, rfl⟩)
  | left z w hz ha h ih =>
    left
    refine ⟨ha, ?_⟩
    have hv : F z = hh F a χ (H.symm (F z)) := by rw [← hH, H.apply_symm_apply]
    have hlt := D.forward_lt hz ha hv
    rw [sub_re, one_re]
    rcases ih with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, v, h, h'⟩
    · linarith
    · linarith
    · have : H.symm (F z) = v := by rw [H.symm_apply_eq, hH, h']
      rw [this] at hlt; linarith
  | right y w hy ha hF h ih =>
    right; right
    refine ⟨?_, H.symm (F y), D.forward_ge hy ha (by rw [← hH, H.apply_symm_apply]), by
      rw [← hH, H.apply_symm_apply]⟩
    rw [add_re, one_re]
    rcases ih with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> linarith

lemma hh_inj {w w' : ℂ} (h : hh F a χ w = hh F a χ w') : w = w' := by
  obtain ⟨H, hH⟩ := D.exists_homeo
  rw [← hH] at h; exact H.injective h

/-- The possible last steps at a point left of `ℓ`. -/
lemma rel_left {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) (hz : z.re < a) :
    Rel F b₁ b₂ a χ (F z) (w + 1) := by
  cases h with
  | base w h0 h1 => exact absurd ((D.re_lt_iff w).1 hz) (not_lt.2 h0)
  | left z w hz ha h => rwa [sub_add_cancel]
  | right y w hy ha hF h =>
    exfalso
    have := abs_lt.1 (D.re_im hy).1
    linarith [this.1]

lemma rel_right {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) (hw : 1 ≤ w.re) :
    ∃ y ∈ Q b₁ b₂, a ≤ y.re ∧ F y = z ∧ Rel F b₁ b₂ a χ y (w - 1) := by
  have hc := D.rel_cases h
  cases h with
  | base w h0 h1 => linarith
  | left z w hz ha h =>
    rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, v, h, h'⟩
    · linarith
    · linarith
    · exact absurd ((D.re_lt_iff v).1 (h' ▸ ha)) (by linarith)
  | right y w hy ha hF h => exact ⟨y, hy, ha, rfl, by rwa [add_sub_cancel_right]⟩

lemma rel_mid {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) (h0 : 0 ≤ w.re) (h1 : w.re < 1) :
    z = hh F a χ w := by
  rcases D.rel_cases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
  · linarith
  · exact h
  · linarith

lemma rel_fun {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) :
    ∀ {w'}, Rel F b₁ b₂ a χ z w' → w = w' := by
  induction h with
  | base w h0 h1 =>
    intro w' h'
    rcases D.rel_cases h' with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, v, h, h''⟩
    · exact absurd ((D.re_lt_iff w).1 h) (not_lt.2 h0)
    · exact D.hh_inj h
    · rw [D.hh_inj h''] at h1; linarith
  | left z w hz ha h ih =>
    intro w' h'
    rw [ih (D.rel_left h' ha)]; ring
  | right y w hy ha hF h ih =>
    intro w' h'
    have h1 := D.rel_cases (Rel.right y w hy ha hF h)
    have hw' : 1 ≤ w'.re := by
      obtain ⟨H, hH⟩ := D.exists_homeo
      have hv : F y = hh F a χ (H.symm (F y)) := by rw [← hH, H.apply_symm_apply]
      have hge := D.forward_ge hy ha hv
      rcases D.rel_cases h' with ⟨h, -⟩ | ⟨-, h, h'⟩ | ⟨h, -⟩
      · have := abs_lt.1 (D.re_im hy).1
        linarith [this.1]
      · rw [h', ← hH, H.symm_apply_apply] at hge; linarith
      · exact h
    obtain ⟨y', hy', -, hyy, hr⟩ := D.rel_right h' hw'
    have := D.injOn hy' hy hyy
    subst this
    rw [ih hr]; ring

lemma rel_inj {z w : ℂ} (h : Rel F b₁ b₂ a χ z w) :
    ∀ {z'}, z' ∈ Q b₁ b₂ → Rel F b₁ b₂ a χ z' w → z = z' := by
  induction h with
  | base w h0 h1 => exact fun _ h' => (D.rel_mid h' h0 h1).symm
  | left z w hz ha h ih =>
    intro z' hz' h'
    have h1 : (w - 1).re < 0 := by
      rcases D.rel_cases (Rel.left z w hz ha h) with ⟨-, h⟩ | ⟨h, -, h'⟩ | ⟨h, v, h', h''⟩
      · exact h
      · exact absurd ((D.re_lt_iff _).1 (h' ▸ ha)) (not_lt.2 h)
      · exact absurd ((D.re_lt_iff v).1 (h'' ▸ ha)) (by linarith)
    have h2 : z'.re < a := by
      rcases D.rel_cases h' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · linarith
      · linarith
    have h3 := D.rel_left h' h2
    rw [sub_add_cancel] at h3
    have h4 : F z' ∈ Q b₁ b₂ := D.forward hz' (by
      have := abs_lt.1 (D.re_im hz').1
      linarith [this.2, D.right])
    exact D.injOn hz hz' (ih h4 h3)
  | right y w hy ha hF h ih =>
    intro z' hz' h'
    have h1 : 1 ≤ (w + 1).re := by
      rw [add_re, one_re]
      rcases D.rel_cases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
    obtain ⟨y', hy', -, hyy, hr⟩ := D.rel_right h' h1
    rw [add_sub_cancel_right] at hr
    rw [← hyy, ih hy' hr]

/-- Each point of `Q` is reached. -/
lemma rel_exists {z : ℂ} (hz : z ∈ Q b₁ b₂) : ∃ w, Rel F b₁ b₂ a χ z w := by
  obtain ⟨H, hH⟩ := D.exists_homeo
  have hH' : ∀ z, z = hh F a χ (H.symm z) := fun z => by rw [← hH, H.apply_symm_apply]
  -- points right of `ℓ`
  have hr : ∀ n : ℕ, ∀ z ∈ Q b₁ b₂, a ≤ z.re → z.re < a + n * (3 / 4) →
      ∃ w, Rel F b₁ b₂ a χ z w := by
    intro n
    induction n with
    | zero => intro z _ h1 h2; simp at h2; linarith
    | succ n ih =>
      intro z hz h1 h2
      have h0 : 0 ≤ (H.symm z).re := by
        by_contra h
        have := (D.re_lt_iff (H.symm z)).2 (not_le.1 h)
        rw [← hH' z] at this; linarith
      rcases lt_or_ge (H.symm z).re 1 with h | h
      · refine ⟨H.symm z, ?_⟩
        have := Rel.base (F := F) (b₁ := b₁) (b₂ := b₂) (a := a) (χ := χ) _ h0 h
        rwa [← hH' z] at this
      · obtain ⟨y, hy, hay, hyz⟩ := D.backward h (by rwa [← hH' z])
        rw [← hH' z] at hyz
        have := abs_lt.1 (D.re_im hy).1
        rw [hyz] at this
        push_cast at h2
        obtain ⟨w, hw⟩ := ih y hy hay (by linarith [this.1])
        exact ⟨w + 1, hyz ▸ Rel.right y w hy hay (hyz.symm ▸ hz) hw⟩
  have hr' : ∀ z ∈ Q b₁ b₂, a ≤ z.re → ∃ w, Rel F b₁ b₂ a χ z w := by
    intro z hz h
    obtain ⟨n, hn⟩ := exists_nat_gt ((z.re - a) / (3 / 4))
    rw [div_lt_iff₀ (by norm_num)] at hn
    exact hr n z hz h (by linarith)
  -- points left of `ℓ`
  have hl : ∀ n : ℕ, ∀ z ∈ Q b₁ b₂, a - n * (3 / 4) ≤ z.re → ∃ w, Rel F b₁ b₂ a χ z w := by
    intro n
    induction n with
    | zero => intro z hz h; exact hr' z hz (by simpa using h)
    | succ n ih =>
      intro z hz h
      rcases le_or_gt a z.re with h1 | h1
      · exact hr' z hz h1
      · have h2 := abs_lt.1 (D.re_im hz).1
        push_cast at h
        obtain ⟨w, hw⟩ := ih (F z) (D.forward hz (by linarith [h2.2, D.right])) (by
          linarith [h2.1])
        exact ⟨w - 1, Rel.left z w hz h1 hw⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - z.re) / (3 / 4))
  rw [div_lt_iff₀ (by norm_num)] at hn
  exact hl n z hz (by linarith)

/-- The relation extends `h` on a neighborhood of the fundamental region. -/
lemma rel_near {w : ℂ} (hw : w ∈ U₀) (hQ : hh F a χ w ∈ Q b₁ b₂) :
    Rel F b₁ b₂ a χ (hh F a χ w) w := by
  rcases lt_or_ge w.re 0 with h | h
  · have h1 := Rel.base (F := F) (b₁ := b₁) (b₂ := b₂) (a := a) (χ := χ) (w + 1)
      (by simp; linarith [hw.1]) (by simp; linarith)
    rw [D.hh_add_one hw.1.le (by linarith)] at h1
    have h2 := Rel.left _ _ hQ ((D.re_lt_iff w).2 h) h1
    rwa [add_sub_cancel_right] at h2
  rcases lt_or_ge w.re 1 with h' | h'
  · exact Rel.base w h h'
  · have h0 : 0 ≤ (w - 1).re := by simp; linarith
    have h1 := Rel.base (F := F) (b₁ := b₁) (b₂ := b₂) (a := a) (χ := χ) (w - 1) h0
      (by simp; linarith [hw.2])
    have e := D.hh_add_one (w := w - 1) (by linarith) (by simp; linarith [hw.2])
    rw [sub_add_cancel] at e
    have h2 : a ≤ (hh F a χ (w - 1)).re := by
      by_contra h3
      exact absurd ((D.re_lt_iff _).1 (not_le.1 h3)) (not_lt.2 h0)
    have h3 := abs_le.1 (D.hh_re (w - 1))
    rw [e] at hQ ⊢
    have h4 := Rel.right _ _ (D.mem_Q (by linarith) (by
      have := hw.2
      simp only [sub_re, one_re] at h3
      linarith [h3.2])) h2 hQ h1
    rwa [sub_add_cancel] at h4

end Setup

/-- **Shishikura's existence theorem** (Proposition 2.5.2, existence). Let `Re b₂ > Re b₁ + 2` and
let `F` be holomorphic on `Q b₁ b₂` with `|F w - (w + 1)| < 1/4` and `|F' w - 1| < 1/4`. Then there
is an injective holomorphic function `Φ` on `Q b₁ b₂` with `Φ (F w) = Φ w + 1` whenever both sides
are defined. -/
theorem Near.exists_abel {F : ℂ → ℂ} {b₁ b₂ : ℂ} (N : Near F b₁ b₂) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (Q b₁ b₂) ∧ InjOn Φ (Q b₁ b₂) ∧
      ∀ w ∈ Q b₁ b₂, F w ∈ Q b₁ b₂ → Φ (F w) = Φ w + 1 := by
  classical
  obtain ⟨a, χ, D⟩ := N.exists_setup
  obtain ⟨H, hH⟩ := D.exists_homeo
  obtain ⟨Ψ, hΨ, hΨb, -, hΨ1⟩ := D.beltrami.exists_solution
  have hex : ∀ z, ∃ w, z ∈ Q b₁ b₂ → Rel F b₁ b₂ a χ z w := fun z => by
    by_cases h : z ∈ Q b₁ b₂
    · obtain ⟨w, hw⟩ := D.rel_exists h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose om hom using hex
  have home : ∀ {z w}, z ∈ Q b₁ b₂ → Rel F b₁ b₂ a χ z w → om z = w := fun hz h =>
    D.rel_fun (hom _ hz) h
  set Φ : ℂ → ℂ := fun z => Ψ (om z) with hΦ
  have hfw : ∀ z ∈ Q b₁ b₂, z.re < a → F z ∈ Q b₁ b₂ := fun z hz h => D.forward hz (by
    have := abs_lt.1 (D.re_im hz).1
    linarith [this.2, D.right])
  have habel : ∀ z ∈ Q b₁ b₂, F z ∈ Q b₁ b₂ → Φ (F z) = Φ z + 1 := by
    intro z hz hFz
    have h1 : om (F z) = om z + 1 := by
      refine home hFz ?_
      rcases lt_or_ge z.re a with h | h
      · exact D.rel_left (hom z hz) h
      · exact Rel.right z _ hz h hFz (hom z hz)
    simp only [hΦ, h1, hΨ1]
  have hd : ∀ {z w}, Rel F b₁ b₂ a χ z w → z ∈ Q b₁ b₂ → DifferentiableAt ℂ Φ z := by
    intro z w h
    induction h with
    | base w h0 h1 =>
      intro hQ
      have hw : w ∈ Setup.U₀ := ⟨by linarith, by linarith⟩
      have h2 := D.hol_strip H hH hΨ hw
      rw [← hH] at hQ ⊢
      refine h2.congr_of_eventuallyEq ?_
      have h3 : H.symm ⁻¹' Setup.U₀ ∈ 𝓝 (H w) :=
        (Setup.isOpen_U₀.preimage H.symm.continuous).mem_nhds (by
          rw [mem_preimage, H.symm_apply_apply]; exact hw)
      filter_upwards [h3, isOpen_Q.mem_nhds hQ] with z hz hzQ
      have h4 : z = hh F a χ (H.symm z) := by rw [← hH, H.apply_symm_apply]
      have h5 := D.rel_near hz (h4 ▸ hzQ)
      rw [← h4] at h5
      simp only [hΦ, home hzQ h5, Function.comp_apply]
    | left z w hz ha h ih =>
      intro _
      have h1 := (ih (hfw z hz ha)).comp z (D.diffAt hz)
      refine (h1.sub_const 1).congr_of_eventuallyEq ?_
      have h2 : IsOpen {z : ℂ | z.re < a} := isOpen_lt continuous_re continuous_const
      filter_upwards [h2.mem_nhds ha, isOpen_Q.mem_nhds hz] with y hy hyQ
      rw [Function.comp_apply, habel y hyQ (hfw y hyQ hy)]; ring
    | right y w hy ha hF h ih =>
      intro _
      have h1 : HasStrictDerivAt F (deriv F y) y :=
        ((D.hol.analyticAt (isOpen_Q.mem_nhds hy)).hasStrictDerivAt)
      have h0 := D.deriv_ne hy
      have h2 := h1.to_localInverse h0
      set L := h1.localInverse F (deriv F y) y h0 with hL
      have h3 : L (F y) = y := (h1.hasStrictFDerivAt_equiv h0).localInverse_apply_image
      have h4 : ∀ᶠ z in 𝓝 (F y), F (L z) = z :=
        (h1.hasStrictFDerivAt_equiv h0).eventually_right_inverse
      have h5 : ∀ᶠ z in 𝓝 (F y), L z ∈ Q b₁ b₂ :=
        h2.hasDerivAt.continuousAt.eventually (by rw [h3]; exact isOpen_Q.mem_nhds hy)
      have h6 : DifferentiableAt ℂ (Φ ∘ L) (F y) :=
        DifferentiableAt.comp (F y) (by rw [h3]; exact ih hy) h2.hasDerivAt.differentiableAt
      refine (h6.add_const 1).congr_of_eventuallyEq ?_
      filter_upwards [h4, h5, isOpen_Q.mem_nhds hF] with z e1 e2 e3
      have := habel (L z) e2 (by rwa [e1])
      rw [e1] at this
      exact this
  refine ⟨Φ, fun z hz => (hd (hom z hz) hz).differentiableWithinAt, fun z hz z' hz' h => ?_, habel⟩
  have h1 : om z = om z' := hΨb.1 h
  exact D.rel_inj (hom z hz) hz' (h1 ▸ hom z' hz')

end Shishikura
