import ShishikuraLean.EndSide
import ShishikuraLean.SurfForms

/-!
# The end of the glued surface at a fixed point

The part between the curves near `p` is a half cylinder with the coordinate `log χ / log Λ`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

namespace EC

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O D H V : Set ℂ} {χ : ℂ → ℂ} {κ θ a₀ η M : ℝ}
  {ψ : ℂ → ℂ} {g T : ℝ → ℝ} (E : EC F p γ γ' χ κ θ a₀ η M ψ g T) (A : Adm F p q γ γ' O)

/-- The imaginary part of `ζ / (κ + θ i)`. -/
lemma im_div (κ θ : ℝ) (ζ : ℂ) : (ζ / (κ + θ * I)).im = (ζ.im * κ - ζ.re * θ) / (κ ^ 2 + θ ^ 2) := by
  rw [div_im]; simp [normSq_apply]; ring

include E

lemma L_ne : (κ + θ * I : ℂ) ≠ 0 := fun h => by
  have := congrArg im h; simp at this; exact E.θ0.ne' this

/-- The strip between the graphs. -/
def _root_.Shishikura.Strip (g : ℝ → ℝ) (κ θ : ℝ) (ζ : ℂ) : Prop :=
  g ζ.re ≤ ζ.im ∧ ζ.im ≤ g (ζ.re - κ) + θ

lemma strip_im {ζ : ℂ} (h : Strip g κ θ ζ) : a₀ - η < ζ.im ∧ ζ.im < a₀ + θ + η := by
  have h1 := abs_lt.1 (E.gb ζ.re)
  have h2 := abs_lt.1 (E.gb (ζ.re - κ))
  constructor <;> linarith [h.1, h.2]

/-- In the strip, a large imaginary part of the coordinate means a very negative real part. -/
lemma re_lt (N : ℝ) : ∃ R, ∀ ζ : ℂ, Strip g κ θ ζ → R < (ζ / (κ + θ * I)).im → ζ.re < N := by
  have hq : 0 < κ ^ 2 + θ ^ 2 := by nlinarith [E.θ0, sq_nonneg κ]
  refine ⟨(-(N * θ) + (|a₀| + θ + η) * |κ|) / (κ ^ 2 + θ ^ 2), fun ζ h1 h2 => ?_⟩
  rw [im_div, div_lt_div_iff_of_pos_right hq] at h2
  obtain ⟨h3, h4⟩ := E.strip_im h1
  have h5 : |ζ.im| ≤ |a₀| + θ + η := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le a₀, le_abs_self a₀, E.θ0, E.η0]
  have h6 : ζ.im * κ ≤ (|a₀| + θ + η) * |κ| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; gcongr
  have h7 : ζ.re * θ < N * θ := by linarith
  exact lt_of_mul_lt_mul_right h7 E.θ0.le

lemma lt_im (C : ℝ) : ∃ N, ∀ ζ : ℂ, Strip g κ θ ζ → ζ.re < N → C < (ζ / (κ + θ * I)).im := by
  have hq : 0 < κ ^ 2 + θ ^ 2 := by nlinarith [E.θ0, sq_nonneg κ]
  refine ⟨-(C * (κ ^ 2 + θ ^ 2) + (|a₀| + θ + η) * |κ|) / θ, fun ζ h1 h2 => ?_⟩
  rw [im_div, lt_div_iff₀ hq]
  rw [lt_div_iff₀ E.θ0] at h2
  obtain ⟨h3, h4⟩ := E.strip_im h1
  have h5 : |ζ.im| ≤ |a₀| + θ + η := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le a₀, le_abs_self a₀, E.θ0, E.η0]
  have h6 : -((|a₀| + θ + η) * |κ|) ≤ ζ.im * κ := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]; gcongr
  linarith

lemma branch {ζ : ℂ} (h : ζ.re < M) (h' : |ζ.im - (a₀ + θ / 2)| < π) :
    χ (ψ (exp ζ)) * exp (-((a₀ + θ / 2 : ℝ) * I)) ∈ slitPlane ∧
    log (χ (ψ (exp ζ)) * exp (-((a₀ + θ / 2 : ℝ) * I))) + (a₀ + θ / 2 : ℝ) * I = ζ := by
  rw [(E.zχ ζ h).1, ← Complex.exp_add]
  have h1 := abs_lt.1 h'
  have e : (ζ + -((a₀ + θ / 2 : ℝ) * I)).im = ζ.im - (a₀ + θ / 2) := by simp; ring
  constructor
  · rw [Complex.exp_mem_slitPlane, e, (toIocMod_eq_self _).2 ⟨h1.1, by linarith [h1.2]⟩]
    exact h1.2.ne
  · rw [Complex.log_exp (by rw [e]; exact h1.1) (by rw [e]; exact h1.2.le)]; ring

lemma strip_br {ζ : ℂ} (h : a₀ - 2 * η < ζ.im ∧ ζ.im < a₀ + θ + 2 * η) :
    |ζ.im - (a₀ + θ / 2)| < π := by
  rw [abs_lt]; constructor <;> linarith [E.η2, E.η1, E.η0]

omit E in
lemma Btw_preconn' {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : ∀ x, f₁ x < f₂ x)
    (N : ℝ) : IsPreconnected {ζ : ℂ | ζ.re < N ∧ f₁ ζ.re ≤ ζ.im ∧ ζ.im ≤ f₂ ζ.re} := by
  have h3 : IsPreconnected (Iio N ×ˢ Icc (0:ℝ) 1) := isPreconnected_Iio.prod isPreconnected_Icc
  have h4 : Continuous fun w : ℝ × ℝ =>
      ((w.1:ℂ) + ((f₁ w.1 + w.2 * (f₂ w.1 - f₁ w.1) : ℝ) : ℂ) * I) := by fun_prop
  convert h3.image _ h4.continuousOn using 1
  ext ζ
  constructor
  · rintro ⟨a, b, c⟩
    have hp := sub_pos.2 (h ζ.re)
    refine ⟨(ζ.re, (ζ.im - f₁ ζ.re) / (f₂ ζ.re - f₁ ζ.re)), ⟨a, div_nonneg (sub_nonneg.2 b) hp.le,
      (div_le_one hp).2 (by linarith)⟩, ?_⟩
    simp only [div_mul_cancel₀ _ hp.ne', add_sub_cancel]
    exact re_add_im ζ
  · rintro ⟨⟨x, s⟩, ⟨a, b, c⟩, rfl⟩
    have hp := sub_pos.2 (h x)
    simp only at a b c
    refine ⟨by simpa using a, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The coordinate on the end. -/
lemma exists_coord : ∃ l : ℂ → ℂ, (∀ w, χ w ≠ 0 → exp (l w) = χ w) ∧ (∀ ζ : ℂ, ζ.re < M → a₀ - 2 * η < ζ.im → ζ.im < a₀ + θ + 2 * η →
      l (ψ (exp ζ)) = ζ ∧ AnalyticAt ℂ l (ψ (exp ζ)) ∧ deriv l (ψ (exp ζ)) ≠ 0) := by
  refine ⟨fun z => log (χ z * exp (-((a₀ + θ / 2 : ℝ) * I))) + (a₀ + θ / 2 : ℝ) * I,
    fun w hw => ?_, fun ζ h1 h2 h3 => ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (mul_ne_zero hw (exp_ne_zero _)), mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hb := E.branch h1 (E.strip_br ⟨h2, h3⟩)
  have han : AnalyticAt ℂ (fun z => log (χ z * exp (-((a₀ + θ / 2 : ℝ) * I))) +
      (a₀ + θ / 2 : ℝ) * I) (ψ (exp ζ)) :=
    (((E.zχ ζ h1).2.2.1.mul analyticAt_const).clog hb.1).add analyticAt_const
  refine ⟨hb.2, han, fun h0 => ?_⟩
  have e1 := han.differentiableAt.hasDerivAt
  rw [h0] at e1
  have e2 : HasDerivAt (fun ζ => ψ (exp ζ)) (deriv ψ (exp ζ) * exp ζ) ζ :=
    (E.zχ ζ h1).2.2.2.differentiableAt.hasDerivAt.comp ζ (Complex.hasDerivAt_exp ζ)
  have e3 := e1.comp ζ e2
  have h4 : ∀ᶠ ξ : ℂ in 𝓝 ζ, ξ.re < M ∧ a₀ - 2 * η < ξ.im ∧ ξ.im < a₀ + θ + 2 * η :=
    ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im continuous_const))).mem_nhds ⟨h1, h2, h3⟩
  have e4 := (hasDerivAt_id ζ).congr_of_eventuallyEq
    (h4.mono fun ξ h => (E.branch h.1 (E.strip_br h.2)).2 : _ =ᶠ[𝓝 ζ] fun ξ => ξ)
  have := e3.unique e4
  rw [zero_mul] at this; exact zero_ne_one this

include A

/-- Points of the curves in the strip. -/
lemma strip_curve : ∃ N, N ≤ M ∧ ∀ ζ : ℂ, ζ.re < N → Strip g κ θ ζ →
    (ψ (exp ζ) ∈ γ '' Ioo 0 1 ↔ ζ.im = g ζ.re) ∧
    (ψ (exp ζ) ∈ (F ∘ γ) '' Ioo 0 1 ↔ ζ.im = g (ζ.re - κ) + θ) := by
  obtain ⟨N', h⟩ := E.onJ A (M - |κ|)
  refine ⟨min (min N' M) (M - |κ|), (min_le_left _ _).trans (min_le_right _ _), fun ζ hζ hs => ?_⟩
  have hM := hζ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hN := hζ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ : ζ.re - κ < M := by linarith [hζ.trans_le (min_le_right _ _), neg_abs_le κ]
  have hp := Real.two_pi_pos
  have hgap := E.gap ζ.re (ζ.re - κ)
  have hη := E.η0
  have hz : ∀ {n : ℤ}, (-1:ℝ) < n → (n:ℝ) < 1 → n = 0 := by
    intro n h1 h2
    have h3 : -1 < n := by exact_mod_cast h1
    have h4 : n < 1 := by exact_mod_cast h2
    omega
  have c1 : ∀ X, X < M → ψ (exp ζ) = γ (T X) → ζ.im = g ζ.re := by
    intro X hX he
    rw [(E.cur X hX).2.1] at he
    obtain ⟨h1, n, h2⟩ := E.eq_iff hM (by simpa using hX) he
    simp at h1 h2
    rw [← h1] at h2
    have : n = 0 := hz (by by_contra h5; rw [not_lt] at h5; nlinarith [hs.1, hs.2])
      (by by_contra h5; rw [not_lt] at h5; nlinarith [hs.1, hs.2])
    rw [h2, this]; simp
  have c2 : ∀ X, X < M - |κ| → X < M → ψ (exp ζ) = F (γ (T X)) → ζ.im = g (ζ.re - κ) + θ := by
    intro X hX' hX he
    rw [E.curF hX] at he
    obtain ⟨h1, n, h2⟩ := E.eq_iff hM (by simp; linarith [le_abs_self κ]) he
    simp at h1 h2
    have h3 : X = ζ.re - κ := by linarith
    rw [h3] at h2
    have : n = 0 := hz (by by_contra h5; rw [not_lt] at h5; nlinarith [hs.1, hs.2])
      (by by_contra h5; rw [not_lt] at h5; nlinarith [hs.1, hs.2])
    rw [h2, this]; simp
  refine ⟨⟨?_, fun h1 => ?_⟩, ⟨?_, fun h1 => ?_⟩⟩
  · rintro ⟨t, ht, h1⟩
    rcases h ζ hN (Or.inl ⟨t, Ioo_subset_Icc_self ht, h1⟩) with ⟨X, -, a, b⟩ | ⟨X, -, a, b⟩
    · exact c1 X a b
    · exfalso
      have := (A.meet' (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self (E.cur X a).1)
        (h1.trans b)).2
      rcases this with h2 | h2 <;> linarith [ht.1, ht.2]
  · refine ⟨T ζ.re, (E.cur _ hM).1, ?_⟩
    rw [(E.cur _ hM).2.1, ← h1, re_add_im]
  · rintro ⟨t, ht, h1⟩
    rcases h ζ hN (Or.inr ⟨t, Ioo_subset_Icc_self ht, h1⟩) with ⟨X, -, a, b⟩ | ⟨X, a', a, b⟩
    · exfalso
      have h3 := A.meet' (Ioo_subset_Icc_self (E.cur X a).1) (Ioo_subset_Icc_self ht)
        (b.symm.trans h1.symm)
      rcases h3.2 with h2 | h2 <;> linarith [(E.cur X a).1.1, (E.cur X a).1.2]
    · exact c2 X a' a b
  · refine ⟨T (ζ.re - κ), (E.cur _ hκ).1, ?_⟩
    rw [Function.comp_apply, E.curF hκ, ← h1, sub_add_cancel, re_add_im]

/-- **The end of the glued surface at `p`.** -/
theorem exists_end (R : Rgn F γ D) {N₀ : ℝ} (hN₀ : N₀ ≤ M)
    (hS : ∀ ζ : ℂ, ζ.re < N₀ → g ζ.re ≤ ζ.im → ζ.im < g ζ.re + 2 * π →
      (ψ (exp ζ) ∈ D ∪ JC F γ ↔ ζ.im ≤ g (ζ.re - κ) + θ))
    (hH : H = (D ∪ JC F γ) \ {p, q}) (hG : GG F H V = γ '' Ioo 0 1) {W : Set ℂ} (hW : W ∈ 𝓝 p) :
    ∃ (E' : Set ℂ) (α : ℂ → ℂ) (r : ℝ), End F p H V E' α r 1 ∧ E' ⊆ W ∧
      (∀ z ∈ E', exp ((κ + θ * I) * α z) = χ z) ∧
      ∀ U ∈ 𝓝 p, ∃ P, P ⊆ U ∧ P ⊆ E' ∧ IsPreconnected P ∧ ∀ᶠ z in 𝓝[H] p, z ∈ P := by
  have hL := E.L_ne
  set L : ℂ := κ + θ * I with hLd
  have hLre : L.re = κ := by simp [hLd]
  have hLim : L.im = θ := by simp [hLd]
  obtain ⟨l, hle, hl⟩ := E.exists_coord
  obtain ⟨N₁, hN₁M, hcv⟩ := E.strip_curve A
  have hW' : ∀ᶠ z in 𝓝 p, z ∈ W ∧ z ≠ q ∧ z ∈ O ∧ ∀ᶠ w in 𝓝 z, ψ (χ w) = w := by
    filter_upwards [hW, isOpen_ne.mem_nhds A.pq, A.opn.mem_nhds A.pO, E.inv.eventually_nhds]
      with z a b c d using ⟨a, b, c, d⟩
  obtain ⟨N₂, hN₂⟩ := E.near hW'
  set N := min N₀ (min N₁ N₂) - |κ| with hN
  have hN0 : N ≤ N₀ := by linarith [min_le_left N₀ (min N₁ N₂), abs_nonneg κ]
  have hN1 : N ≤ N₁ := by
    linarith [(min_le_right N₀ (min N₁ N₂)).trans (min_le_left _ _), abs_nonneg κ]
  have hN2 : N ≤ N₂ - |κ| := by linarith [(min_le_right N₀ (min N₁ N₂)).trans (min_le_right _ _)]
  have hNM : N ≤ M - |κ| := by linarith [min_le_left N₀ (min N₁ N₂)]
  have hκ0 := abs_nonneg κ
  have hκ1 := le_abs_self κ
  have hκ2 := neg_abs_le κ
  have hη := E.η0
  have hp := Real.two_pi_pos
  obtain ⟨r, hr⟩ := E.re_lt N
  -- facts about the points of the strip
  have hpt : ∀ ζ : ℂ, Strip g κ θ ζ → r < (ζ / L).im → ζ.re < N := hr
  have hlz : ∀ ζ : ℂ, Strip g κ θ ζ → r < (ζ / L).im → l (ψ (exp ζ)) = ζ ∧
      AnalyticAt ℂ l (ψ (exp ζ)) ∧ deriv l (ψ (exp ζ)) ≠ 0 := by
    intro ζ h1 h2
    obtain ⟨h3, h4⟩ := E.strip_im h1
    exact hl ζ (by linarith [hpt ζ h1 h2]) (by linarith) (by linarith)
  set E' : Set ℂ := {z | ∃ ζ : ℂ, Strip g κ θ ζ ∧ r < (ζ / L).im ∧ z = ψ (exp ζ)} with hE'
  have hsub : E' ⊆ H := by
    rintro _ ⟨ζ, h1, h2, rfl⟩
    have h3 := hpt ζ h1 h2
    have hgap := E.gap ζ.re (ζ.re - κ)
    rw [hH]
    refine ⟨(hS ζ (h3.trans_le hN0) h1.1 (by linarith [h1.2])).2 h1.2, ?_⟩
    rintro (h4 | h4)
    · exact E.ne_p (by linarith) h4
    · exact (hN₂ ζ (by linarith)).2.1 h4
  -- all points of the region near `p`
  have hall : ∀ C, ∀ᶠ z in 𝓝[H] p, ∃ ζ : ℂ, Strip g κ θ ζ ∧ C < (ζ / L).im ∧ z = ψ (exp ζ) := by
    intro C
    obtain ⟨N₃, hN₃⟩ := E.lt_im C
    filter_upwards [(E.surj g (min N₃ N₀)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z h1 h2
    rw [hH] at h2
    rcases h1 with h1 | ⟨ζ, h3, h4, h5, rfl⟩
    · exact absurd (Or.inl h1) h2.2
    · have h6 : Strip g κ θ ζ := ⟨h4, (hS ζ (h3.trans_le (min_le_right _ _)) h4 h5).1 h2.1⟩
      exact ⟨ζ, h6, hN₃ ζ h6 (h3.trans_le (min_le_left _ _)), rfl⟩
  have hstep : ∀ ζ : ℂ, ((ζ + L) / L).im = (ζ / L).im := by
    intro ζ; rw [add_div, div_self hL]; simp
  -- the curve and its image in the coordinate
  have hup : ∀ ζ : ℂ, ζ.im = g ζ.re → Strip g κ θ ζ ∧ Strip g κ θ (ζ + L) := by
    intro ζ h
    have h1 := E.gap ζ.re (ζ.re - κ)
    have h2 := E.gap (ζ.re + κ) ζ.re
    refine ⟨⟨h.ge, by linarith⟩, ⟨?_, ?_⟩⟩
    · rw [add_re, add_im, hLre, hLim, h]; linarith
    · rw [add_re, add_im, hLre, hLim, h, add_sub_cancel_right]
  have hFz : ∀ ζ : ℂ, ζ.re < M → F (ψ (exp ζ)) = ψ (exp (ζ + L)) := fun ζ h => (E.zχ ζ h).2.1
  -- the coordinate near a point of the end
  have hloc : ∀ ζ : ℂ, Strip g κ θ ζ → r < (ζ / L).im →
      (∀ᶠ w in 𝓝 (ψ (exp ζ)), w = ψ (exp (l w))) ∧ Tendsto l (𝓝 (ψ (exp ζ))) (𝓝 ζ) := by
    intro ζ h1 h2
    have h3 := hlz ζ h1 h2
    have h4 := h3.2.1.continuousAt
    rw [ContinuousAt, h3.1] at h4
    refine ⟨?_, h4⟩
    have h5 := (hN₂ ζ (by linarith [hpt ζ h1 h2])).2.2.2
    have h6 := hpt ζ h1 h2
    obtain ⟨h7, h8⟩ := E.strip_im h1
    have hχc := (E.zχ ζ (by linarith)).2.2.1.continuousAt
    have h9 : ∀ᶠ w in 𝓝 (ψ (exp ζ)), exp (l w) = χ w := by
      refine (hχc.eventually_ne ?_).mono fun w hw => hle w hw
      rw [(E.zχ ζ (by linarith)).1]; exact exp_ne_zero _
    filter_upwards [h5, h9] with w a b
    rw [b, a]
  have hHim : ∀ (ζ : ℂ) (C : ℝ), C < (ζ / L).im → ∀ᶠ ξ in 𝓝 ζ, C < (ξ / L).im := by
    intro ζ C h
    have : ContinuousAt (fun ξ : ℂ => (ξ / L).im) ζ :=
      continuous_im.continuousAt.comp (continuousAt_id.div_const L)
    exact this.eventually (lt_mem_nhds h)
  have hreo : ∀ (ζ : ℂ) (C : ℝ), ζ.re < C → ∀ᶠ ξ in 𝓝 ζ, ξ.re < C := fun ζ C h =>
    (isOpen_lt continuous_re continuous_const).mem_nhds h
  have hE'l : ∀ z ∈ E', ∃ ζ : ℂ, Strip g κ θ ζ ∧ r < (ζ / L).im ∧ z = ψ (exp ζ) ∧ l z = ζ ∧
      ζ.re < N := by
    rintro z ⟨ζ, h1, h2, rfl⟩
    exact ⟨ζ, h1, h2, rfl, (hlz ζ h1 h2).1, hr ζ h1 h2⟩
  refine ⟨E', fun z => l z / L, r, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rintro _ ⟨ζ, h1, h2, rfl⟩
    exact (hN₂ ζ (by linarith [hpt ζ h1 h2])).1
  · rintro _ ⟨ζ, h1, h2, rfl⟩
    simp only
    rw [mul_div_cancel₀ _ hL, (hlz ζ h1 h2).1, (E.zχ ζ (by linarith [hpt ζ h1 h2])).1]
  · intro U hU
    obtain ⟨N₃, hN₃⟩ := E.near hU
    obtain ⟨N₄, hN₄⟩ := E.lt_im r
    set N₅ := min N (min N₃ N₄) with hN₅
    have g1 : N₅ ≤ N := min_le_left _ _
    have g2 : N₅ ≤ N₃ := (min_le_right _ _).trans (min_le_left _ _)
    have g3 : N₅ ≤ N₄ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨(fun ζ => ψ (exp ζ)) '' {ζ | ζ.re < N₅ ∧ Strip g κ θ ζ}, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
      exact hN₃ ζ (by linarith)
    · rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
      exact ⟨ζ, h2, hN₄ ζ h2 (by linarith), rfl⟩
    · refine (Btw_preconn' E.gc ((E.gc.comp (continuous_sub_right κ)).add continuous_const)
        (fun x => ?_) N₅).image _ fun ζ hζ => ?_
      · show g x < g (x - κ) + θ
        linarith [E.gap x (x - κ)]
      · have h1 : ζ.re < N₅ := hζ.1
        exact ((E.zχ ζ (by linarith)).2.2.2.continuousAt.comp
          Complex.continuous_exp.continuousAt).continuousWithinAt
    · obtain ⟨r', hr'⟩ := E.re_lt N₅
      filter_upwards [hall r'] with z ⟨ζ, a, b, c⟩
      exact ⟨ζ, ⟨hr' ζ a b, a⟩, c.symm⟩
  -- gluing
  have hgl : ∀ x ∈ GG F H V, x ∈ E' → ∃ ζ : ℂ, Strip g κ θ ζ ∧ r < (ζ / L).im ∧ ζ.re < N ∧
      x = ψ (exp ζ) ∧ ζ.im = g ζ.re := by
    rintro _ hx ⟨ζ, h1, h2, rfl⟩
    have h3 := hpt ζ h1 h2
    exact ⟨ζ, h1, h2, h3, rfl, (hcv ζ (by linarith) h1).1.1 (hG ▸ hx)⟩
  have hgl' : ∀ ζ : ℂ, ζ.re < N + |κ| → ζ.im = g ζ.re → ψ (exp ζ) ∈ GG F H V := by
    intro ζ h1 h2
    rw [hG]
    refine ⟨T ζ.re, (E.cur _ (by linarith)).1, ?_⟩
    rw [(E.cur _ (by linarith)).2.1, ← h2, re_add_im]
  refine ⟨hsub, ?_, ?_, ?_, ?_, ?_, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hall r] with z ⟨ζ, a, b, c⟩ using ⟨ζ, a, b, c⟩
  · rintro _ ⟨ζ, h1, h2, rfl⟩
    obtain ⟨h3, h4⟩ := hloc ζ h1 h2
    have h5 := hpt ζ h1 h2
    have h6 := E.gap ζ.re (ζ.re - κ)
    have hc1 : ∀ᶠ ξ : ℂ in 𝓝 ζ, g ξ.re - η < ξ.im :=
      (isOpen_lt ((E.gc.comp continuous_re).sub continuous_const) continuous_im).mem_nhds
        (show g ζ.re - η < ζ.im by linarith [h1.1])
    have hc2 : ∀ᶠ ξ : ℂ in 𝓝 ζ, ξ.im < g (ξ.re - κ) + θ + η :=
      (isOpen_lt continuous_im (((E.gc.comp (continuous_re.sub continuous_const)).add
        continuous_const).add continuous_const)).mem_nhds
        (show ζ.im < g (ζ.re - κ) + θ + η by linarith [h1.2])
    filter_upwards [h3, h4.eventually (((hHim ζ r h2).and (hreo ζ N h5)).and (hc1.and hc2))]
      with w a b hw
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := b
    have h7 := E.gap (l w).re ((l w).re - κ)
    rw [hH] at hw
    refine ⟨l w, ?_, b1, a⟩
    by_cases h8 : g (l w).re ≤ (l w).im
    · refine ⟨h8, (hS _ (by linarith) h8 (by linarith)).1 ?_⟩
      rw [← a]; exact hw.1
    · exfalso
      rw [not_le] at h8
      have e1 : (l w + 2 * π * I).re = (l w).re := by simp
      have e2 : (l w + 2 * π * I).im = (l w).im + 2 * π := by simp
      have h9 := (hS (l w + 2 * π * I) (by rw [e1]; linarith) (by rw [e1, e2]; linarith)
        (by rw [e1, e2]; linarith)).1 (by
          rw [Complex.exp_periodic, ← a]; exact hw.1)
      rw [e1, e2] at h9; linarith
  · intro x hx
    constructor
    · intro h
      obtain ⟨ζ, h1, h2, h3, rfl, h4⟩ := hgl x hx h
      exact ⟨ζ + L, (hup ζ h4).2, by rw [hstep]; exact h2, hFz ζ (by linarith)⟩
    · rintro ⟨ζ, h1, h2, h3⟩
      have h4 := hpt ζ h1 h2
      have h5 : ζ.im = g (ζ.re - κ) + θ := by
        refine (hcv ζ (by linarith) h1).2.1 ?_
        rw [hG] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact ⟨t, ht, h3⟩
      have e1 : (ζ - L).re = ζ.re - κ := by rw [sub_re, hLre]
      have e2 : (ζ - L).im = g (ζ - L).re := by rw [e1, sub_im, hLim, h5]; ring
      have h6 := hFz (ζ - L) (by rw [e1]; linarith)
      rw [sub_add_cancel, ← h3] at h6
      have h7 : x ∈ O := by
        rw [hG] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        exact A.sub (Ioo_subset_Icc_self ht)
      have h8 := A.injF (hN₂ (ζ - L) (by rw [e1]; linarith)).2.2.1 h7 h6
      refine ⟨ζ - L, (hup _ e2).1, ?_, h8.symm⟩
      rw [← hstep, sub_add_cancel]; exact h2
  · rintro _ ⟨ζ, h1, h2, rfl⟩
    exact (hlz ζ h1 h2).2.1.div_const
  · rintro _ ⟨ζ, h1, h2, rfl⟩
    rw [deriv_div_const]
    exact div_ne_zero (hlz ζ h1 h2).2.2 hL
  · intro x hx h
    obtain ⟨ζ, h1, h2, h3, rfl, h4⟩ := hgl x hx h
    obtain ⟨h5, h6⟩ := hloc ζ h1 h2
    have h7 := abs_lt.1 (E.gb ζ.re)
    have hc1 : ∀ᶠ ξ : ℂ in 𝓝 ζ, a₀ - η < ξ.im ∧ ξ.im < a₀ + η :=
      ((isOpen_lt continuous_const continuous_im).inter
        (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨show a₀ - η < ζ.im by rw [h4]; linarith, show ζ.im < a₀ + η by rw [h4]; linarith⟩
    filter_upwards [h5, h6.eventually (hc1.and (hreo ζ N h3))] with w a b
    have h8 := (hl (l w + L) (by rw [add_re, hLre]; linarith [b.2])
      (by rw [add_im, hLim]; linarith [b.1.1, E.θ0]) (by rw [add_im, hLim]; linarith [b.1.2])).1
    rw [← hFz _ (by linarith [b.2]), ← a] at h8
    rw [h8, add_div, div_self hL]; simp
  · rintro z hz
    obtain ⟨ζ, h1, h2, h3, h4, -⟩ := hE'l z hz
    rw [h4]; exact h2
  · intro ζ' hζ'
    set ζ₀ := ζ' * L with hζ₀
    have h1 : ∃ n : ℤ, 0 ≤ ζ₀.im + n * θ - g (ζ₀.re + n * κ) ∧
        ∀ m : ℤ, 0 ≤ ζ₀.im + m * θ - g (ζ₀.re + m * κ) → n ≤ m := by
      refine Int.exists_least_of_bdd ⟨⌊(a₀ - η - ζ₀.im) / θ⌋, fun m hm => ?_⟩
        ⟨⌈(a₀ + η - ζ₀.im) / θ⌉, ?_⟩
      · have h2 := abs_lt.1 (E.gb (ζ₀.re + m * κ))
        have h3 : (a₀ - η - ζ₀.im) / θ ≤ m := by
          rw [div_le_iff₀ E.θ0]; linarith
        have h4 := (Int.floor_le _).trans h3
        exact_mod_cast h4
      · have h2 := abs_lt.1 (E.gb (ζ₀.re + (⌈(a₀ + η - ζ₀.im) / θ⌉ : ℤ) * κ))
        have h3 := Int.le_ceil ((a₀ + η - ζ₀.im) / θ)
        rw [div_le_iff₀ E.θ0] at h3
        linarith
    obtain ⟨n, h2, h3⟩ := h1
    have h4 : ζ₀.im + (n - 1) * θ - g (ζ₀.re + (n - 1) * κ) < 0 := by
      by_contra h5
      have := h3 (n - 1) (by push_cast; linarith)
      omega
    have e1 : (ζ₀ + n * L).re = ζ₀.re + n * κ := by simp [hLd]
    have e2 : (ζ₀ + n * L).im = ζ₀.im + n * θ := by simp [hLd]
    have e3 : (ζ₀ + n * L) / L = ζ' + n := by rw [hζ₀]; field_simp
    have h5 : Strip g κ θ (ζ₀ + n * L) := by
      constructor
      · rw [e1, e2]; linarith
      · rw [e1, e2, show ζ₀.re + n * κ - κ = ζ₀.re + (n - 1) * κ by ring]; linarith
    have h6 : r < ((ζ₀ + n * L) / L).im := by rw [e3]; simpa using hζ'
    refine ⟨_, ⟨_, h5, h6, rfl⟩, n, ?_⟩
    rw [(hlz _ h5 h6).1, e3]
  · intro z hz w hw n h
    obtain ⟨ζ, a1, a2, a3, a4, a5⟩ := hE'l z hz
    obtain ⟨ξ, b1, b2, b3, b4, b5⟩ := hE'l w hw
    rw [a4, b4] at h
    have h1 : ζ = ξ + n * L := by
      rwa [div_eq_iff hL, add_mul, div_mul_cancel₀ _ hL] at h
    have hkey : ∀ {ζ ξ : ℂ} {n : ℤ}, Strip g κ θ ζ → Strip g κ θ ξ → ζ = ξ + n * L → 0 < n →
        n = 1 ∧ ξ.im = g ξ.re := by
      intro ζ ξ n h1 h2 h3 h4
      have e1 : ζ.re = ξ.re + n * κ := by rw [h3]; simp [hLd]
      have e2 : ζ.im = ξ.im + n * θ := by rw [h3]; simp [hLd]
      have h5 := abs_lt.1 (E.gb (ζ.re - κ))
      have h6 := abs_lt.1 (E.gb ξ.re)
      have h7 := h1.2
      have h8 := h2.1
      have h9 : n = 1 := by
        by_contra h9
        have h10 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        nlinarith [E.η1, E.θ0]
      refine ⟨h9, le_antisymm ?_ h8⟩
      rw [e1, e2, h9] at h7
      simp at h7
      exact h7
    rcases lt_trichotomy n 0 with h2 | h2 | h2
    · right; left
      obtain ⟨h3, h4⟩ := hkey (n := -n) b1 a1 (by rw [h1]; push_cast; ring) (by omega)
      refine ⟨a3 ▸ hgl' ζ (by linarith) h4, ?_⟩
      have h5 : n = -1 := by omega
      rw [a3, b3, hFz ζ (by linarith), h1, h5]; simp
    · left
      refine ⟨h2, ?_⟩
      rw [a3, b3, h1, h2]; simp
    · right; right
      obtain ⟨h3, h4⟩ := hkey a1 b1 h1 h2
      refine ⟨b3 ▸ hgl' ξ (by linarith) h4, ?_⟩
      rw [a3, b3, hFz ξ (by linarith), h1, h3]; simp
  · intro r' hr'
    set S : Set ℂ := {ζ : ℂ | Strip g κ θ ζ ∧ r' ≤ (ζ / L).im} with hSd
    have hSc : IsClosed S := by
      have c1 : Continuous fun ζ : ℂ => g ζ.re := E.gc.comp continuous_re
      have c2 : Continuous fun ζ : ℂ => g (ζ.re - κ) + θ :=
        (E.gc.comp (continuous_re.sub continuous_const)).add continuous_const
      have c3 : Continuous fun ζ : ℂ => (ζ / L).im := continuous_im.comp (continuous_id.div_const L)
      exact ((isClosed_le c1 continuous_im).inter (isClosed_le continuous_im c2)).inter
        (isClosed_le continuous_const c3)
    have he : {z | z ∈ E' ∧ r' ≤ (l z / L).im} = (fun ζ => ψ (exp ζ)) '' S := by
      ext z
      constructor
      · rintro ⟨hz, h1⟩
        obtain ⟨ζ, a1, a2, a3, a4, a5⟩ := hE'l z hz
        rw [a4] at h1
        exact ⟨ζ, ⟨a1, h1⟩, a3.symm⟩
      · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
        have h3 : r < (ζ / L).im := hr'.trans_le h2
        refine ⟨⟨ζ, h1, h3, rfl⟩, ?_⟩
        simp only
        rw [(hlz ζ h1 h3).1]; exact h2
    rw [he, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    rw [mem_compl_iff, mem_insert_iff, not_or] at hz
    have hd : 0 < dist z p := dist_pos.2 hz.1
    obtain ⟨N₃, hN₃⟩ := E.near (ball_mem_nhds p (half_pos hd))
    have hK : IsCompact (S ∩ {ζ : ℂ | N₃ ≤ ζ.re}) := by
      refine Metric.isCompact_of_isClosed_isBounded
        (hSc.inter (isClosed_le continuous_const continuous_re)) ?_
      refine (isBounded_iff_forall_norm_le.2 ⟨(|N₃| + |N|) + (|a₀| + θ + η), fun ζ hζ => ?_⟩)
      obtain ⟨⟨h1, h2⟩, h3⟩ := hζ
      have h4 := hpt ζ h1 (hr'.trans_le h2)
      obtain ⟨h5, h6⟩ := E.strip_im h1
      refine (Complex.norm_le_abs_re_add_abs_im ζ).trans (add_le_add ?_ ?_)
      · have h3' : N₃ ≤ ζ.re := h3
        rw [abs_le]; constructor <;> linarith [neg_abs_le N₃, le_abs_self N, abs_nonneg N₃,
          abs_nonneg N]
      · rw [abs_le]; constructor <;> linarith [neg_abs_le a₀, le_abs_self a₀, E.θ0, E.η0]
    have hKi : IsCompact ((fun ζ => ψ (exp ζ)) '' (S ∩ {ζ : ℂ | N₃ ≤ ζ.re})) := by
      refine hK.image_of_continuousOn fun ζ hζ => ?_
      have h4 := hpt ζ hζ.1.1 (hr'.trans_le hζ.1.2)
      exact ((E.zχ ζ (by linarith)).2.2.2.continuousAt.comp
        Complex.continuous_exp.continuousAt).continuousWithinAt
    filter_upwards [hKi.isClosed.isOpen_compl.mem_nhds fun h =>
      hz.2 (image_mono inter_subset_left h), ball_mem_nhds z (half_pos hd)] with w h1 h2
    have h2' := mem_ball.1 h2
    rw [mem_compl_iff, mem_insert_iff, not_or]
    constructor
    · rintro rfl; rw [dist_comm] at h2'; linarith
    · rintro ⟨ζ, h3, h4⟩
      by_cases h5 : N₃ ≤ ζ.re
      · exact h1 ⟨ζ, ⟨h3, h5⟩, h4⟩
      · have h6 := hN₃ ζ (not_le.1 h5)
        have h4' : ψ (exp ζ) = w := h4
        rw [h4', mem_ball] at h6
        linarith [dist_triangle z w p, dist_comm z w]
  · rw [Filter.tendsto_atTop]
    intro C
    filter_upwards [hall (max C r)] with z ⟨ζ, h1, h2, h3⟩
    rw [h3, (hlz ζ h1 ((le_max_right _ _).trans_lt h2)).1]
    exact ((le_max_left _ _).trans_lt h2).le

end EC

end Shishikura
