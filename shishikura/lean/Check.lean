import ShishikuraLean

/-!
# What is proved: Abel functions between a curve and its image

Every statement below uses only notions of Mathlib and no definition of this project, so to know what
is proved it is enough to read this file. The part after `:=` is the proof and can be skipped.
Run with `lake env lean Check.lean`. The text is `../text/shishikura.tex`.

Notation: `‖z‖` is the absolute value, `conj z` the complex conjugate, `Set.InjOn Φ H` means that `Φ`
is injective on `H`, and `∀ᶠ z in 𝓝[H] p` means "for all `z ∈ H` near `p`".
-/

open Complex Filter Topology
open scoped ComplexConjugate

/-- **Shishikura's existence theorem** (Theorem 1 of the text; Proposition 2.5.2 of his paper,
existence only). Let `Re b₂ > Re b₁ + 2` and

  `Q = {w : Re (w - b₁) > -|Im (w - b₁)|, Re (w - b₂) < |Im (w - b₂)|}`.

Let `F` be holomorphic on `Q` with `|F(w) - (w + 1)| < 1/4` and `|F'(w) - 1| < 1/4`. Then there is an
injective holomorphic `Φ` on `Q` with `Φ(F(w)) = Φ(w) + 1` whenever `w, F(w) ∈ Q`.

Not stated: the uniqueness of `Φ` up to a constant. -/
theorem check_shishikura (F : ℂ → ℂ) (b₁ b₂ : ℂ) (Q : Set ℂ)
    (hQ : Q = {w | -|(w - b₁).im| < (w - b₁).re ∧ (w - b₂).re < |(w - b₂).im|})
    (hb : b₁.re + 2 < b₂.re) (hF : DifferentiableOn ℂ F Q)
    (h1 : ∀ w ∈ Q, ‖F w - (w + 1)‖ < 1 / 4) (h2 : ∀ w ∈ Q, ‖deriv F w - 1‖ < 1 / 4) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ Q ∧ Set.InjOn Φ Q ∧
      ∀ w ∈ Q, F w ∈ Q → Φ (F w) = Φ w + 1 := by
  subst hQ
  exact Shishikura.Near.exists_abel ⟨hb, hF, h1, h2⟩

/-- **The Beltrami equation on the cylinder** (Theorem 2 of the text). Let `μ` be continuous on `ℂ`
with `μ(w + 1) = μ(w)` and `|μ| ≤ k < 1`. Near every point let `∂̄h = μ ∂h` have a smooth solution `h`
with `∂h ≠ 0` (hypothesis `hloc`). Then there is a smooth homeomorphism `Ψ` of the plane with
`∂̄Ψ = μ ∂Ψ` and `Ψ(w + 1) = Ψ(w) + 1`.

Here `∂h = (h_x - i h_y) / 2` and `∂̄h = (h_x + i h_y) / 2`; `fderiv ℝ h w 1` is `h_x(w)` and
`fderiv ℝ h w I` is `h_y(w)`. The general measurable Riemann mapping theorem is not stated. -/
theorem check_beltrami (μ : ℂ → ℂ) (k : ℝ) (hk0 : 0 ≤ k) (hk : k < 1) (hc : Continuous μ)
    (hper : ∀ w, μ (w + 1) = μ w) (hμ : ∀ w, ‖μ w‖ ≤ k)
    (hloc : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ h : ℂ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) h O ∧ ∀ w ∈ O,
      (fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2 ≠ 0 ∧
      (fderiv ℝ h w 1 + I * fderiv ℝ h w I) / 2 =
        μ w * ((fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2)) :
    ∃ Ψ : ℂ ≃ₜ ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ (∀ w, Ψ (w + 1) = Ψ w + 1) ∧ ∀ w,
      (fderiv ℝ Ψ w 1 + I * fderiv ℝ Ψ w I) / 2 =
        μ w * ((fderiv ℝ Ψ w 1 - I * fderiv ℝ Ψ w I) / 2) := by
  have B : Shishikura.Beltrami μ k := ⟨hper, hc, hk0, hk, hμ, hloc⟩
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := B.exists_solution
  have hs := contDiffOn_univ.1 h1.smooth
  exact ⟨(Equiv.ofBijective Ψ h2).toHomeomorphOfContinuousOpen hs.continuous h3, hs, h4,
    fun w => h1.eq w (Set.mem_univ w)⟩

/-- **The Abel function of `b^z` between its fixed points** (Theorem 3 of the text), for every
`b > e^{1/e}`. Let `p` be the fixed point with `0 < Im p < π / ln b` and `λ = p ln b`. Let
`H = {Re z ≥ Re p, |z| ≤ |p|} \ {p, p̄}`, the region between the straight line from `p̄` to `p` and its
image under `b^z`, an arc of the circle `|z| = |p|`. Then there is a `Φ`, holomorphic in a
neighborhood of `H`, with
1. `Φ(b^z) = Φ(z) + 1` on the line,
2. `Φ` is injective on `H`, and every complex number is a value of `Φ` on `H` plus an integer,
3. `Φ(z̄)` is the conjugate of `Φ(z)`,
4. `Φ(z) - log(z - p) / log λ` is bounded near `p`, and `Φ(z) - log(z - p̄) / conj (log λ)` near `p̄`,
   i.e. up to a bounded function `Φ` behaves like the regular Abel functions there,
5. every other function `α` with 1 and 4 is `Φ + c` on `H`.

The text also says that `Φ` is Kneser's Abel function on the strip `|Im z| < Im p`. That is part of
`Shishikura.exists_unique_abel`, but not of this statement, because it needs the definition
`Levenstein.Kneser` in `kneser/lean/KneserLean/Defs.lean`. -/
theorem check_abel_exp (b : ℝ) (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ p : ℂ, (b : ℂ) ^ p = p ∧ 0 < p.im ∧ p.im * Real.log b < Real.pi ∧
      ∀ H : Set ℂ, H = {z | p.re ≤ z.re ∧ ‖z‖ ≤ ‖p‖ ∧ z ≠ p ∧ z ≠ conj p} →
      ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ H ∧
        (∀ z : ℂ, z.re = p.re → |z.im| < p.im → Φ ((b : ℂ) ^ z) = Φ z + 1) ∧
        Set.InjOn Φ H ∧ (∀ ζ, ∃ z ∈ H, ∃ n : ℤ, Φ z = ζ + n) ∧
        (∀ z ∈ H, Φ (conj z) = conj (Φ z)) ∧
        (∃ C, ∀ᶠ z in 𝓝[H] p, ‖Φ z - log (z - p) / log (p * Real.log b)‖ ≤ C) ∧
        (∃ C, ∀ᶠ z in 𝓝[H] (conj p),
          ‖Φ z - log (z - conj p) / conj (log (p * Real.log b))‖ ≤ C) ∧
        ∀ α : ℂ → ℂ, AnalyticOnNhd ℂ α H →
          (∀ z : ℂ, z.re = p.re → |z.im| < p.im → α ((b : ℂ) ^ z) = α z + 1) →
          (∃ C, ∀ᶠ z in 𝓝[H] p, ‖α z - log (z - p) / log (p * Real.log b)‖ ≤ C) →
          (∃ C, ∀ᶠ z in 𝓝[H] (conj p),
            ‖α z - log (z - conj p) / conj (log (p * Real.log b))‖ ≤ C) →
          ∃ c, ∀ z ∈ H, α z = Φ z + c := by
  obtain ⟨p, B⟩ := Levenstein.exists_base hb
  have hb0 : (0:ℝ) < b := one_pos.trans B.one_lt
  have he : ∀ z : ℂ, (b : ℂ) ^ z = Levenstein.ex b z := fun z => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hb0.ne'), ← ofReal_log hb0.le, mul_comm]; rfl
  refine ⟨p, by rw [he]; exact B.ex_p, B.im_pos, B.im_lt, ?_⟩
  rintro H rfl
  obtain ⟨Φ, -, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Shishikura.exists_unique_abel B
  refine ⟨Φ, h1, fun z a c => by rw [he]; exact h2 z ⟨a, c⟩, h3, h4, h5, h6, h7, ?_⟩
  intro α a1 a2 a3 a4
  exact h8 α a1 (fun z hz => by rw [← he]; exact a2 z hz.1 hz.2) a3 a4

/-- **Uniqueness and covering for a general region.** `H` is a region between a curve `G` and its
image `F(G)`, with the ends `p`, `q ∉ H`. The curve is not required to be parametrized; what is used of
the geometry are the hypotheses `hconn` to `hglue`:
* `H` is connected, `H ∪ {p, q}` is compact, and `p`, `q` are limit points of `H`,
* `G` and `F(G)` lie in `H`, and every other point of `H` is an interior point,
* near a point `g ∈ G` every `z` satisfies `z ∈ H` or `F(z) ∈ H`.

Let `β` be holomorphic in a neighborhood of `H` with `β(F(z)) = β(z) + 1` near `G`, and let `Im β → ∞`
at `p` and `Im β → -∞` at `q`. Then every complex number is a value of `β` on `H` plus an integer, and
every other such `α` for which `α - β` is bounded near `p` and `q` is `β + c`.

That the region of a given curve satisfies the hypotheses is not part of the statement. -/
theorem check_unique_cover (F : ℂ → ℂ) (p q : ℂ) (H G : Set ℂ)
    (hconn : IsPreconnected H) (hcomp : IsCompact (insert p (insert q H)))
    (hp : p ∉ H) (hq : q ∉ H) (hp' : p ∈ closure H) (hq' : q ∈ closure H)
    (hG : G ⊆ H) (hFG : ∀ g ∈ G, F g ∈ H) (hbd : ∀ z ∈ H, H ∈ 𝓝 z ∨ z ∈ G ∨ ∃ g ∈ G, F g = z)
    (hglue : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, z ∈ H ∨ F z ∈ H)
    (β : ℂ → ℂ) (hβ : AnalyticOnNhd ℂ β H) (hβF : ∀ g ∈ G, ∀ᶠ z in 𝓝 g, β (F z) = β z + 1)
    (hβp : Tendsto (fun z => (β z).im) (𝓝[H] p) atTop)
    (hβq : Tendsto (fun z => (β z).im) (𝓝[H] q) atBot) :
    (∀ ζ, ∃ z ∈ H, ∃ n : ℤ, β z = ζ + n) ∧
    ∀ α : ℂ → ℂ, AnalyticOnNhd ℂ α H → (∀ g ∈ G, ∀ᶠ z in 𝓝 g, α (F z) = α z + 1) →
      (∃ C, ∀ᶠ z in 𝓝[H] p, ‖α z - β z‖ ≤ C) → (∃ C, ∀ᶠ z in 𝓝[H] q, ‖α z - β z‖ ≤ C) →
      ∃ c, ∀ z ∈ H, α z = β z + c := by
  have S : Shishikura.Sickle F p q H G := ⟨hconn, hcomp, hp, hq,
    mem_closure_iff_nhdsWithin_neBot.1 hp', mem_closure_iff_nhdsWithin_neBot.1 hq', hG, hbd, hFG, hglue⟩
  have B : Shishikura.IsAbel F p q H G β := ⟨hβ, hβF, hβp, hβq⟩
  refine ⟨S.cover B, ?_⟩
  rintro α h1 h2 ⟨C, h3⟩ ⟨C', h4⟩
  exact S.unique B h1 h2 (C := max C C') (h3.mono fun z h => h.trans (le_max_left _ _))
    (h4.mono fun z h => h.trans (le_max_right _ _))

/-- **Existence from a quasiconformal parametrization.** Let `U = {-δ < Re w < 1 + δ}`, `0 < δ ≤ 1`,
and let `h` be smooth and injective on `U` with `∂h ≠ 0` and `|∂̄h| ≤ k |∂h|`, `k < 1`. For
`|Re w| < δ` let `F` be complex differentiable at `h(w)` and `h(w + 1) = F(h(w))`. So `h` maps the
strip `0 ≤ Re w ≤ 1` to the region between the curve `h(iℝ)` and its image under `F`. Then there is an
injective holomorphic `Φ` on `h(U)` with `Φ(F(z)) = Φ(z) + 1` for `z = h(w)`, `|Re w| < δ`, and every
complex number is a value of `Φ` on `h({0 ≤ Re w < 1})` plus an integer.

That a given curve has such a parametrization is not part of the statement. -/
theorem check_exists_param (F h : ℂ → ℂ) (k δ : ℝ) (U : Set ℂ)
    (hU : U = {w | -δ < w.re ∧ w.re < 1 + δ}) (hk0 : 0 ≤ k) (hk : k < 1) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) h U) (hinj : Set.InjOn h U)
    (hne : ∀ w ∈ U, (fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2 ≠ 0)
    (hqc : ∀ w ∈ U, ‖(fderiv ℝ h w 1 + I * fderiv ℝ h w I) / 2‖ ≤
      k * ‖(fderiv ℝ h w 1 - I * fderiv ℝ h w I) / 2‖)
    (hF : ∀ w : ℂ, |w.re| < δ → DifferentiableAt ℂ F (h w))
    (hglue : ∀ w : ℂ, |w.re| < δ → h (w + 1) = F (h w)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (h '' U) ∧ Set.InjOn Φ (h '' U) ∧
      (∀ w : ℂ, |w.re| < δ → Φ (F (h w)) = Φ (h w) + 1) ∧
      ∀ ζ : ℂ, ∃ w : ℂ, 0 ≤ w.re ∧ w.re < 1 ∧ ∃ n : ℤ, Φ (h w) = ζ + n := by
  subst hU
  exact Shishikura.Param.exists_abel (F := F) (h := h) (k := k) (δ := δ)
    ⟨hk0, hk, hδ0, hδ, hs, hinj, hne, hqc, hF, hglue⟩

#print axioms check_shishikura
#print axioms check_beltrami
#print axioms check_abel_exp
#print axioms check_unique_cover
#print axioms check_exists_param
