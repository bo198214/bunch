import ShishikuraLean.CurveConj
import ShishikuraLean.SurfInj

/-!
# The Abel function between two fixed points (Theorem 4 of `shishikura/text/shishikura.tex`)

`F` has two different fixed points `p` and `q`, joined by an admissible curve `γ` from `q` to `p`.
The curve and its image bound a region on the right side of `γ`. There is an Abel function on the
region that behaves like `log χ / log Λ` at both fixed points, with the Schröder functions `χ`. It
is injective, its values cover `ℂ / ℤ`, and it is unique up to a constant.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-! ### The notions of the statement -/

/-- An admissible curve: an injective `C¹` curve from `q` to `p` with nonzero derivative, the ends
included. `F` is holomorphic and injective in a neighborhood of the curve, and the curve and its
image have only the fixed points `p` and `q` in common. -/
structure AdmissibleCurve (F : ℂ → ℂ) (p q : ℂ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 1 γ (Icc 0 1)
  deriv_ne : ∀ t ∈ Icc (0:ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0
  inj : InjOn γ (Icc 0 1)
  start : γ 0 = q
  stop : γ 1 = p
  fix_p : F p = p
  fix_q : F q = q
  hol : ∃ O, IsOpen O ∧ γ '' Icc 0 1 ⊆ O ∧ DifferentiableOn ℂ F O ∧ InjOn F O
  meet : γ '' Icc 0 1 ∩ F '' (γ '' Icc 0 1) ⊆ {p, q}

/-- `D` is a bounded component of the complement of the two curves, and it lies on the right side of
`γ` (at one point, hence everywhere). -/
structure RightRegion (F : ℂ → ℂ) (γ : ℝ → ℂ) (D : Set ℂ) : Prop where
  comp : ∃ x ∈ (γ '' Icc 0 1 ∪ F '' (γ '' Icc 0 1))ᶜ,
    D = connectedComponentIn (γ '' Icc 0 1 ∪ F '' (γ '' Icc 0 1))ᶜ x
  bdd : Bornology.IsBounded D
  right : ∃ t ∈ Ioo (0:ℝ) 1, ∀ᶠ ε : ℝ in 𝓝[>] 0, γ t - ε * I * deriv γ t ∈ D

/-- `χ` is a Schröder function of `F` at the fixed point `p` with multiplier `Λ`. -/
structure IsSchroeder (F : ℂ → ℂ) (p Λ : ℂ) (χ : ℂ → ℂ) : Prop where
  an : AnalyticAt ℂ χ p
  zero : χ p = 0
  deriv_ne : deriv χ p ≠ 0
  eq : ∀ᶠ z in 𝓝 p, χ (F z) = Λ * χ z

/-- `α = log χ / L` near `p`, with a Schröder function `χ` and a continuous branch of `log χ` on the
part of `H` near `p`. `L` is a logarithm of the multiplier. -/
def IsRegularAt (F : ℂ → ℂ) (p : ℂ) (H : Set ℂ) (L : ℂ) (α : ℂ → ℂ) : Prop :=
  ∃ χ, IsSchroeder F p (exp L) χ ∧ ∃ U ∈ 𝓝 p, ContinuousOn α (H ∩ U) ∧
    ∀ z ∈ H ∩ U, exp (L * α z) = χ z

/-- The logarithm with imaginary part in `(0, 2π)`. -/
noncomputable def logUp (Λ : ℂ) : ℂ := log (-Λ) + π * I

/-- The logarithm with imaginary part in `(-2π, 0)`. -/
noncomputable def logDown (Λ : ℂ) : ℂ := log (-Λ) - π * I

lemma logUp_spec {Λ : ℂ} (h0 : Λ ≠ 0) (h : ¬ ∃ x : ℝ, 0 < x ∧ Λ = x) :
    exp (logUp Λ) = Λ ∧ (logUp Λ).re = Real.log ‖Λ‖ ∧ 0 < (logUp Λ).im ∧ (logUp Λ).im < 2 * π ∧
    exp (logDown Λ) = Λ ∧ (logDown Λ).re = Real.log ‖Λ‖ ∧ -(2 * π) < (logDown Λ).im ∧
    (logDown Λ).im < 0 := by
  have h1 : arg (-Λ) ≠ π := by
    intro h2
    rw [Complex.arg_eq_pi_iff] at h2
    simp at h2
    exact h ⟨Λ.re, h2.1, Complex.ext (by simp) (by simp [h2.2])⟩
  have h2 : arg (-Λ) < π := lt_of_le_of_ne (Complex.arg_le_pi _) h1
  have h3 := Complex.neg_pi_lt_arg (-Λ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [logUp, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 h0), Complex.exp_pi_mul_I]; ring
  · simp [logUp, Complex.log_re]
  · simp [logUp, Complex.log_im]; linarith
  · simp [logUp, Complex.log_im]; linarith
  · rw [logDown, Complex.exp_sub, Complex.exp_log (neg_ne_zero.2 h0), Complex.exp_pi_mul_I]; ring
  · simp [logDown, Complex.log_re]
  · simp [logDown, Complex.log_im]; linarith
  · simp [logDown, Complex.log_im]; linarith

/-! ### Regular functions at a fixed point differ by a constant -/

lemma const_of_exp {δ : ℂ → ℂ} {P : Set ℂ} (hP : IsPreconnected P) (hδ : ContinuousOn δ P) {L c : ℂ}
    (hL : L ≠ 0) (h : ∀ z ∈ P, exp (L * δ z) = c) : ∀ z ∈ P, ∀ w ∈ P, δ z = δ w := by
  intro z hz w hw
  set f : ℂ → ℝ := fun x => ((L * δ x - L * δ w) / (2 * π * I)).re with hf
  have hfc : ContinuousOn f P := continuous_re.comp_continuousOn
    (((continuousOn_const.mul hδ).sub continuousOn_const).div_const _)
  have hn : ∀ x ∈ P, ∃ n : ℤ, L * δ x = L * δ w + n * (2 * π * I) := fun x hx =>
    Complex.exp_eq_exp_iff_exists_int.1 ((h x hx).trans (h w hw).symm)
  have hfn : ∀ x ∈ P, ∀ n : ℤ, L * δ x = L * δ w + n * (2 * π * I) → f x = n := by
    intro x hx n h1
    rw [hf]; simp only
    rw [h1, add_sub_cancel_left, mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero]; simp
  have hfw : f w = 0 := by simp [hf]
  obtain ⟨n, h1⟩ := hn z hz
  have h2 := hfn z hz n h1
  have hhalf : ∀ x ∈ P, ∀ m : ℤ, f x ≠ m + 1/2 := by
    intro x hx m h3
    obtain ⟨k, h4⟩ := hn x hx
    rw [hfn x hx k h4] at h3
    have h5 : (2 * k : ℤ) = 2 * m + 1 := by
      have : (2 * k : ℝ) = 2 * m + 1 := by linarith
      exact_mod_cast this
    omega
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h3 | h3 | h3
    · exfalso
      have h4 : (n:ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      obtain ⟨x, hx, h5⟩ := hP.intermediate_value hz hw hfc
        (show (((-1:ℤ):ℝ) + 1/2) ∈ Icc (f z) (f w) by
          rw [h2, hfw]; push_cast; constructor <;> linarith)
      exact hhalf x hx (-1) h5
    · exact h3
    · exfalso
      have h4 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      obtain ⟨x, hx, h5⟩ := hP.intermediate_value hw hz hfc
        (show (((0:ℤ):ℝ) + 1/2) ∈ Icc (f w) (f z) by
          rw [h2, hfw]; push_cast; constructor <;> linarith)
      exact hhalf x hx 0 h5
  rw [hn0] at h1
  exact mul_left_cancel₀ hL (by simpa using h1)

lemma regular_diff {F : ℂ → ℂ} {p L : ℂ} {H E : Set ℂ} {α α₁ χ₁ : ℂ → ℂ} (hF : AnalyticAt ℂ F p)
    (hp : F p = p) (hL : L ≠ 0) (hL1 : ‖exp L‖ ≠ 1) (hEH : E ⊆ H) (hc : ContinuousOn α₁ E)
    (h1 : ∀ z ∈ E, exp (L * α₁ z) = χ₁ z) (hχ₁ : IsSchroeder F p (exp L) χ₁)
    (hP : ∀ U ∈ 𝓝 p, ∃ P, P ⊆ U ∧ P ⊆ E ∧ IsPreconnected P ∧ ∀ᶠ z in 𝓝[H] p, z ∈ P)
    (hα : IsRegularAt F p H L α) : ∃ c, ∀ᶠ z in 𝓝[H] p, α z = α₁ z + c := by
  obtain ⟨χ, hχ, U, hU, h2, h3⟩ := hα
  obtain ⟨c, hc0, hcχ⟩ := schroeder_unique hF hp (exp_ne_zero L) hL1 hχ₁.an hχ₁.zero hχ₁.deriv_ne
    hχ₁.eq hχ.an hχ.zero hχ.deriv_ne hχ.eq
  obtain ⟨P, b1, b2, b3, b4⟩ := hP _ (inter_mem hU hcχ)
  have hPU : P ⊆ H ∩ U := fun z hz => ⟨hEH (b2 hz), (b1 hz).1⟩
  by_cases hne : P.Nonempty
  · obtain ⟨w, hw⟩ := hne
    refine ⟨α w - α₁ w, b4.mono fun z hz => ?_⟩
    have := const_of_exp (δ := fun z => α z - α₁ z) b3 ((h2.mono hPU).sub (hc.mono b2)) hL (c := c)
      (fun x hx => by
        have e : χ x = c * χ₁ x := (b1 hx).2
        rw [mul_sub, Complex.exp_sub, h3 x (hPU hx), h1 x (b2 hx), e, mul_div_assoc, div_self,
          mul_one]
        rw [← h1 x (b2 hx)]; exact exp_ne_zero _) z hz w hw
    linear_combination this
  · exact ⟨0, b4.mono fun z hz => absurd ⟨z, hz⟩ hne⟩

/-! ### The glued surface of an admissible curve -/

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O D H V : Set ℂ}

lemma Adm.exists_end' (A : Adm F p q γ γ' O) (R : Rgn F γ D) (hne : ∀ z ∈ O, _root_.deriv F z ≠ 0)
    (hr : ∃ t ∈ Ioo (0:ℝ) 1, OnSide γ γ' D (-1) t) {L : ℂ} (h0 : 0 < L.im) (h1 : L.im < 2 * π)
    {χ : ℂ → ℂ} (hχ : IsSchroeder F p (exp L) χ) :
    Sides F γ γ' D ∧ ∀ H V : Set ℂ, H = (D ∪ JC F γ) \ {p, q} → GG F H V = γ '' Ioo 0 1 →
      ∀ W ∈ 𝓝 p, ∃ (E : Set ℂ) (α : ℂ → ℂ) (r : ℝ), End F p H V E α r 1 ∧ E ⊆ W ∧
        (∀ z ∈ E, exp (L * α z) = χ z) ∧
        ∀ U ∈ 𝓝 p, ∃ P, P ⊆ U ∧ P ⊆ E ∧ IsPreconnected P ∧ ∀ᶠ z in 𝓝[H] p, z ∈ P := by
  have e : (L.re + L.im * I : ℂ) = L := re_add_im L
  obtain ⟨a₀, η, M, ψ, g, T, E⟩ := A.exists_EC (κ := L.re) h0 h1 hχ.an hχ.zero hχ.deriv_ne
    (by rw [e]; exact hχ.eq)
  obtain ⟨s, N₀, h2, h3⟩ := E.sides A R hne hr
  refine ⟨s, fun H V hH hG W hW => ?_⟩
  have := E.exists_end A R h2 h3 hH hG hW
  rwa [e] at this

lemma IsSchroeder.conj {L : ℂ} {χ : ℂ → ℂ} (h : IsSchroeder F q (exp L) χ) :
    IsSchroeder (cj F) (conj q) (exp (conj L)) (cj χ) := by
  refine ⟨analyticAt_cj h.an, by simp [cj, h.zero], ?_, ?_⟩
  · rw [deriv_cj, Ne, map_eq_zero]; exact h.deriv_ne
  · have := tendsto_conj (conj q)
    rw [conj_conj] at this
    filter_upwards [this.eventually h.eq] with z hz
    simp only [cj, conj_conj]
    rw [hz, map_mul, Complex.exp_conj]

/-- The data of the glued surface. -/
theorem Adm.exists_cyl (A : Adm F p q γ γ' O) (R : Rgn F γ D) (hr : ∃ t ∈ Ioo (0:ℝ) 1,
    OnSide γ γ' D (-1) t) (hH : H = (D ∪ JC F γ) \ {p, q}) {Lp Lq : ℂ} (hp0 : 0 < Lp.im)
    (hp1 : Lp.im < 2 * π) (hq0 : -(2 * π) < Lq.im) (hq1 : Lq.im < 0) {χp χq : ℂ → ℂ}
    (hχp : IsSchroeder F p (exp Lp) χp) (hχq : IsSchroeder F q (exp Lq) χq) :
    ∃ (V E₁ E₂ : Set ℂ) (α₁ α₂ : ℂ → ℂ) (R₁ R₂ : ℝ), Cyl F p q H V E₁ E₂ α₁ α₂ R₁ R₂ 1 (-1) ∧
      GG F H V = γ '' Ioo 0 1 ∧ D ⊆ H ∧ H ⊆ closure D ∧ JC F γ ⊆ closure D ∧
      (∀ z ∈ E₁, exp (Lp * α₁ z) = χp z) ∧ (∀ z ∈ E₂, exp (Lq * -α₂ z) = χq z) ∧
      (∀ U ∈ 𝓝 p, ∃ P, P ⊆ U ∧ P ⊆ E₁ ∧ IsPreconnected P ∧ ∀ᶠ z in 𝓝[H] p, z ∈ P) ∧
      (∀ U ∈ 𝓝 q, ∃ P, P ⊆ U ∧ P ⊆ E₂ ∧ IsPreconnected P ∧ ∀ᶠ z in 𝓝[H] q, z ∈ P) := by
  have hne : ∀ z ∈ O, _root_.deriv F z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn (A.hol.analyticAt (A.opn.mem_nhds hz)) (A.opn.mem_nhds hz) A.injF
  obtain ⟨a1, a2⟩ := A.arc₁ hne
  obtain ⟨s, hE⟩ := A.exists_end' R hne hr hp0 hp1 hχp
  obtain ⟨V, hVO, S, hG⟩ := A.exists_surf R hne s hH
  obtain ⟨Wp, Wq, wp, wq, hWp, hWq, hWd⟩ := t2_separation A.pq
  obtain ⟨E₁, α₁, R₁, N₁, b1, b2, b3⟩ := hE H V hH hG Wp (wp.mem_nhds hWp)
  -- the other end
  have A' := A.conj
  have hne' : ∀ z ∈ cS O, _root_.deriv (cj F) z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn (A'.hol.analyticAt (A'.opn.mem_nhds hz)) (A'.opn.mem_nhds hz) A'.injF
  obtain ⟨-, hE'⟩ := A'.exists_end' R.conj hne' (by
    obtain ⟨t, ht, h⟩ := hr
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, h.conj⟩)
    (L := conj Lq) (by simpa using hq1) (by simp; linarith) hχq.conj
  obtain ⟨E₂, α₂, R₂, N₂, c1, c2, c3⟩ := hE' (cS H) (cS V)
    (by
      rw [JC_conj, hH]
      ext z
      simp only [cS, mem_ofPred_eq, Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff]
      have e : ∀ x : ℂ, conj z = x ↔ z = conj x := fun x =>
        ⟨fun h => by rw [← h, conj_conj], fun h => by rw [h, conj_conj]⟩
      rw [e, e, or_comm (a := z = conj p)])
    (by
      rw [GG_cj, hG]
      ext z
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [h]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩)
    (cS Wq) (cS_nhds (wq.mem_nhds hWq))
  have h01 : ∀ t ∈ Icc (0:ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0:ℝ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hDH : D ⊆ H := by
    intro z hz
    rw [hH]
    refine ⟨Or.inl hz, ?_⟩
    rintro (rfl | h)
    · exact disjoint_left.1 R.disj hz A.pJ
    · rw [mem_singleton_iff] at h
      exact disjoint_left.1 R.disj hz (h ▸ A.qJ)
  -- the curves belong to the closure
  have hcl : ∀ {c c' : ℝ → ℂ} {σ t : ℝ}, OnSide c c' D σ t → c t ∈ closure D := by
    intro c c' σ t h
    have h1 := (Arc.line_deriv (c t) (σ * I * c' t)).continuousAt.tendsto
    simp only [ofReal_zero, zero_mul, add_zero] at h1
    exact mem_closure_of_tendsto (h1.mono_left nhdsWithin_le_nhds) h
  have hIt : ∀ {c : ℝ → ℂ}, ContinuousOn c (Icc 0 1) → ∀ t₀ ∈ Icc (0:ℝ) 1, ∀ {X : Set ℂ},
      (∀ t ∈ Ioo (0:ℝ) 1, c t ∈ X) → c t₀ ∈ closure X := by
    intro c hc t₀ ht₀ X h
    have h1 : t₀ ∈ closure (Ioo (0:ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
    have h2 := (hc t₀ ht₀).mono (Ioo_subset_Icc_self)
    exact h2.mem_closure h1 h
  have hJcl : JC F γ ⊆ closure D := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have := hIt A.contγ t ht fun t ht => hcl (s.r t ht)
      rwa [closure_closure] at this
    · have := hIt A.contFγ t ht fun t ht => hcl (s.lF t ht)
      rwa [closure_closure] at this
  have hHcl : H ⊆ closure D := by
    intro z hz
    rw [hH] at hz
    exact hz.1.elim (fun h => subset_closure h) (fun h => hJcl h)
  have hbot : ∀ x ∈ JC F γ, NeBot (𝓝[H] x) := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.1 (closure_mono hDH (hJcl hx))
  refine ⟨V, E₁, cS E₂, α₁, fun z => - cj α₂ z, R₁, R₂, ⟨S, R.conn.subset_closure hDH hHcl,
    A.exact R S hH hG, N₁, N₂.conj, ?_, hbot p A.pJ, hbot q A.qJ⟩, hG, hDH, hHcl, hJcl, b2, ?_, b3,
    ?_⟩
  · refine hWd.mono b1 fun z hz => ?_
    have := c1 hz
    rwa [mem_cS, conj_conj] at this
  · intro z hz
    have h1 := congrArg conj (c2 _ hz)
    simp only [cj, conj_conj, ← Complex.exp_conj, map_mul] at h1
    rw [neg_neg]; exact h1
  · intro U hU
    obtain ⟨P, d1, d2, d3, d4⟩ := c3 (cS U) (cS_nhds hU)
    refine ⟨cS P, fun z hz => ?_, fun z hz => d2 hz, ?_, (tendsto_conj_within q H).eventually d4⟩
    · have := d1 hz
      rwa [mem_cS, conj_conj] at this
    · rw [cS_eq_image]; exact d3.image _ Complex.continuous_conj.continuousOn

/-! ### The theorem -/

/-- **Theorem 4 of `shishikura/text/shishikura.tex`.** Existence, behavior at the fixed points, and uniqueness.

`F` has the fixed points `p ≠ q`, joined by an admissible curve `γ` from `q` to `p`. `D` is the
region bounded by `γ` and its image on the right side of `γ`, and `H` is its closure without `p` and
`q`. The multipliers do not lie on the unit circle and are not positive real numbers. -/
theorem prop14 (A : AdmissibleCurve F p q γ) (R : RightRegion F γ D)
    (hp : ‖deriv F p‖ ≠ 1) (hp' : ¬ ∃ x : ℝ, 0 < x ∧ deriv F p = x)
    (hq : ‖deriv F q‖ ≠ 1) (hq' : ¬ ∃ x : ℝ, 0 < x ∧ deriv F q = x)
    (hH : H = closure D \ {p, q}) :
    -- regular Abel functions exist at both fixed points
    (∃ α, IsRegularAt F p H (logUp (deriv F p)) α) ∧
    (∃ α, IsRegularAt F q H (logDown (deriv F q)) α) ∧
    ∃ Φ : ℂ → ℂ,
      -- (i) `Φ` is an injective Abel function on `H` whose values cover `ℂ / ℤ`
      AnalyticOnNhd ℂ Φ H ∧ InjOn Φ H ∧
      (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (γ t), Φ (F z) = Φ z + 1) ∧
      (∀ ζ : ℂ, ∃ z ∈ H, ∃ n : ℤ, Φ z = ζ + n) ∧
      -- (ii) `Φ - α` even converges at the fixed points, for all regular Abel functions `α`
      (∀ α, IsRegularAt F p H (logUp (deriv F p)) α →
        ∃ c, Tendsto (fun z => Φ z - α z) (𝓝[H] p) (𝓝 c)) ∧
      (∀ α, IsRegularAt F q H (logDown (deriv F q)) α →
        ∃ c, Tendsto (fun z => Φ z - α z) (𝓝[H] q) (𝓝 c)) ∧
      -- (iii) every Abel function that is bounded relative to regular ones is `Φ` up to a constant
      ∀ Ψ : ℂ → ℂ, AnalyticOnNhd ℂ Ψ H →
        (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (γ t), Ψ (F z) = Ψ z + 1) →
        (∃ α, IsRegularAt F p H (logUp (deriv F p)) α ∧
          ∃ C, ∀ᶠ z in 𝓝[H] p, ‖Ψ z - α z‖ ≤ C) →
        (∃ α, IsRegularAt F q H (logDown (deriv F q)) α ∧
          ∃ C, ∀ᶠ z in 𝓝[H] q, ‖Ψ z - α z‖ ≤ C) →
        ∃ c, ∀ z ∈ H, Ψ z = Φ z + c := by
  obtain ⟨O, hO, hγO, hFO, hFi⟩ := A.hol
  have B : Adm F p q γ (derivWithin γ (Icc 0 1)) O := by
    refine ⟨fun t ht => ((A.smooth.differentiableOn (by simp)) t ht).hasDerivWithinAt,
      A.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp), A.deriv_ne, A.inj,
      A.start, A.stop, hO, fun t ht => hγO (mem_image_of_mem γ ht), hFO, hFi, A.fix_p, A.fix_q, ?_⟩
    intro s hs t ht h
    have := A.meet ⟨mem_image_of_mem γ hs, γ t, mem_image_of_mem γ ht, h.symm⟩
    simpa using this
  have hJ : JC F γ = γ '' Icc 0 1 ∪ F '' (γ '' Icc 0 1) := by rw [JC, image_comp]
  have hJo : IsOpen (JC F γ)ᶜ := B.compact.isClosed.isOpen_compl
  have R' : Rgn F γ D := by
    obtain ⟨x, hx, hD⟩ := R.comp
    rw [← hJ] at hx hD
    have hDJ : D ⊆ (JC F γ)ᶜ := hD ▸ connectedComponentIn_subset _ _
    refine ⟨hD ▸ hJo.connectedComponentIn, hD ▸ isPreconnected_connectedComponentIn,
      hD ▸ ⟨x, mem_connectedComponentIn hx⟩, R.bdd, disjoint_left.2 fun z h1 h2 => hDJ h1 h2, ?_⟩
    intro z hz
    by_contra h
    rw [mem_union, not_or] at h
    have h1 : IsPreconnected (D ∪ {z}) := by
      refine (hD ▸ isPreconnected_connectedComponentIn : IsPreconnected D).subset_closure
        subset_union_left ?_
      exact union_subset subset_closure (singleton_subset_iff.2 hz)
    have h2 : D ∪ {z} ⊆ D := by
      have hxD : x ∈ D := hD ▸ mem_connectedComponentIn hx
      have := h1.subset_connectedComponentIn (Or.inl hxD)
        (union_subset hDJ (singleton_subset_iff.2 h.2))
      rwa [← hD] at this
    exact h.1 (h2 (Or.inr rfl))
  have hr : ∃ t ∈ Ioo (0:ℝ) 1, OnSide γ (derivWithin γ (Icc 0 1)) D (-1) t := by
    obtain ⟨t, ht, h⟩ := R.right
    refine ⟨t, ht, h.mono fun ε hε => ?_⟩
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    convert hε using 1
    push_cast; ring
  -- the multipliers
  have hFp : AnalyticAt ℂ F p := hFO.analyticAt (hO.mem_nhds B.pO)
  have hFq : AnalyticAt ℂ F q := hFO.analyticAt (hO.mem_nhds B.qO)
  have hp0 := deriv_ne_zero_of_injOn hFp (hO.mem_nhds B.pO) hFi
  have hq0 := deriv_ne_zero_of_injOn hFq (hO.mem_nhds B.qO) hFi
  obtain ⟨u1, -, u3, u4, -⟩ := logUp_spec hp0 hp'
  obtain ⟨-, -, -, -, v1, -, v3, v4⟩ := logUp_spec hq0 hq'
  set Lp := logUp (deriv F p) with hLp
  set Lq := logDown (deriv F q) with hLq
  obtain ⟨χp, x1, x2, x3, x4⟩ := exists_schroeder hFp A.fix_p rfl hp0 hp
  obtain ⟨χq, y1, y2, y3, y4⟩ := exists_schroeder hFq A.fix_q rfl hq0 hq
  have hχp : IsSchroeder F p (exp Lp) χp := ⟨x1, x2, by rw [x3]; exact one_ne_zero, by rwa [u1]⟩
  have hχq : IsSchroeder F q (exp Lq) χq := ⟨y1, y2, by rw [y3]; exact one_ne_zero, by rwa [v1]⟩
  have hLp0 : Lp ≠ 0 := fun h => by rw [h] at u3; simp at u3
  have hLq0 : Lq ≠ 0 := fun h => by rw [h] at v4; simp at v4
  -- the surface
  have hH' : H = (D ∪ JC F γ) \ {p, q} := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h5, -⟩ := B.exists_cyl R' hr rfl u3 u4 v3 v4 hχp hχq
    rw [hH]
    congr 1
    exact Subset.antisymm R'.cl (union_subset subset_closure h5)
  obtain ⟨V, E₁, E₂, α₁, α₂, R₁, R₂, C, hG, hDH, hHcl, -, e1, e2, P1, P2⟩ :=
    B.exists_cyl R' hr hH' u3 u4 v3 v4 hχp hχq
  have c1 : ContinuousOn α₁ E₁ := fun z hz => (C.N₁.an z hz).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun z => -α₂ z) E₂ := fun z hz =>
    (C.N₂.an z hz).continuousAt.neg.continuousWithinAt
  -- the coordinates of the ends are regular
  have hU : ∀ {x : ℂ} {E : Set ℂ}, (∀ᶠ z in 𝓝[H] x, z ∈ E) → ∃ U ∈ 𝓝 x, H ∩ U ⊆ E := by
    intro x E h
    obtain ⟨U, h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
    exact ⟨U, h1, by rwa [inter_comm]⟩
  have r1 : IsRegularAt F p H Lp α₁ := by
    obtain ⟨U, h1, h2⟩ := hU C.N₁.nhd
    exact ⟨χp, hχp, U, h1, c1.mono h2, fun z hz => e1 z (h2 hz)⟩
  have r2 : IsRegularAt F q H Lq (fun z => -α₂ z) := by
    obtain ⟨U, h1, h2⟩ := hU C.N₂.nhd
    exact ⟨χq, hχq, U, h1, c2.mono h2, fun z hz => e2 z (h2 hz)⟩
  refine ⟨⟨α₁, r1⟩, ⟨_, r2⟩, ?_⟩
  have d1 : ∀ α, IsRegularAt F p H Lp α → ∃ c, ∀ᶠ z in 𝓝[H] p, α z = α₁ z + c := fun α hα =>
    regular_diff hFp A.fix_p hLp0 (by rwa [u1]) C.N₁.sub c1 e1 hχp P1 hα
  have d2 : ∀ α, IsRegularAt F q H Lq α → ∃ c, ∀ᶠ z in 𝓝[H] q, α z = -α₂ z + c := fun α hα =>
    regular_diff hFq A.fix_q hLq0 (by rwa [v1]) C.N₂.sub c2 e2 hχq P2 hα
  obtain ⟨Φ, f1, f2, ⟨r₁, -, G₁, k₁, g1, g2, g3, g4, g5⟩, r₂, -, G₂, k₂, h1, h2, h3, h4, h5⟩ :=
    C.exists_abel rfl rfl
  have t1 : Tendsto (fun z => Φ z - α₁ z) (𝓝[H] p) (𝓝 k₁) := by
    have h6 := (g3.comp (tendsto_comap_iff.2 C.N₁.top)).add_const k₁
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [C.N₁.nhd, C.N₁.top.eventually (eventually_gt_atTop r₁)] with z a b
    rw [g5 z a b]; simp only [Function.comp_apply]; ring
  have t2 : Tendsto (fun z => Φ z - -α₂ z) (𝓝[H] q) (𝓝 k₂) := by
    have h6 := (h3.comp (tendsto_comap_iff.2 C.N₂.top)).add_const k₂
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [C.N₂.nhd, C.N₂.top.eventually (eventually_gt_atTop r₂)] with z a b
    rw [h5 z a b]; simp only [Function.comp_apply]; ring
  have hΦ : IsAbel F p q H (GG F H V) Φ := by
    refine ⟨f1, f2, ?_, ?_⟩
    · refine (C.N₁.top.atTop_add ((continuous_im.tendsto k₁).comp t1)).congr fun z => ?_
      simp
    · refine ((tendsto_neg_atTop_atBot.comp C.N₂.top).atBot_add
        ((continuous_im.tendsto k₂).comp t2)).congr fun z => ?_
      simp
  have hb : ∀ {α : ℂ → ℂ} {x k : ℂ}, Tendsto (fun z => Φ z - α z) (𝓝[H] x) (𝓝 k) → ∀ α' : ℂ → ℂ,
      (∃ c, ∀ᶠ z in 𝓝[H] x, α' z = α z + c) →
        ∃ c, Tendsto (fun z => Φ z - α' z) (𝓝[H] x) (𝓝 c) := by
    rintro α x k h α' ⟨c, hc⟩
    refine ⟨k - c, (h.sub_const c).congr' ?_⟩
    filter_upwards [hc] with z hz
    rw [hz]; ring
  have b1 : ∀ α, IsRegularAt F p H Lp α → ∃ c, Tendsto (fun z => Φ z - α z) (𝓝[H] p) (𝓝 c) :=
    fun α hα => hb t1 α (d1 α hα)
  have b2 : ∀ α, IsRegularAt F q H Lq α → ∃ c, Tendsto (fun z => Φ z - α z) (𝓝[H] q) (𝓝 c) :=
    fun α hα => hb t2 α (d2 α hα)
  refine ⟨Φ, f1, ?_, ?_, C.sickle.cover hΦ, b1, b2, ?_⟩
  · intro z hz w hw h
    have hne : ∀ x ∈ GG F H V, Φ x ≠ Φ (F x) := fun x hx h => by
      rw [(f2 x hx).self_of_nhds] at h; simp at h
    rcases C.injective hΦ g1 g2 g4 g5 hz hw (n := 0) (by simpa using h) with h6 | ⟨h6, rfl⟩ | ⟨h6, rfl⟩
    · exact h6
    · exact absurd h (hne z h6)
    · exact absurd h.symm (hne w h6)
  · intro t ht
    exact f2 _ (hG ▸ mem_image_of_mem γ ht)
  · rintro Ψ hΨ hΨF ⟨α, hα, C₁, hC₁⟩ ⟨β, hβ, C₂, hC₂⟩
    have hbd : ∀ {x : ℂ} {α : ℂ → ℂ} {C' : ℝ}, (∀ᶠ z in 𝓝[H] x, ‖Ψ z - α z‖ ≤ C') →
        (∃ c, Tendsto (fun z => Φ z - α z) (𝓝[H] x) (𝓝 c)) →
        ∃ K, ∀ᶠ z in 𝓝[H] x, ‖Ψ z - Φ z‖ ≤ K := by
      rintro x α C' h ⟨c, hc⟩
      refine ⟨C' + (‖c‖ + 1), ?_⟩
      filter_upwards [h, hc.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with z a b
      calc ‖Ψ z - Φ z‖ = ‖(Ψ z - α z) - (Φ z - α z)‖ := by congr 1; ring
        _ ≤ C' + (‖c‖ + 1) := (norm_sub_le _ _).trans (add_le_add a b.le)
    obtain ⟨K₁, hK₁⟩ := hbd hC₁ (b1 α hα)
    obtain ⟨K₂, hK₂⟩ := hbd hC₂ (b2 β hβ)
    refine C.sickle.unique hΦ hΨ ?_ (C := max K₁ K₂)
      (hK₁.mono fun z h => h.trans (le_max_left _ _))
      (hK₂.mono fun z h => h.trans (le_max_right _ _))
    intro g hg
    rw [hG] at hg
    obtain ⟨t, ht, rfl⟩ := hg
    exact hΨF t ht

end Shishikura
