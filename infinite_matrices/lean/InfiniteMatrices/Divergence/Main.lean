import InfiniteMatrices.Divergence.Oscillation
import InfiniteMatrices.Divergence.Superattracting

/-!
# The intuitive method diverges

Main results, for an arbitrary expansion point `x₀`:

* `intuitive_diverges`: `f` maps a closed disc around `x₀` analytically into its interior, is not
  constant there and has a fixed point `p ≠ x₀` in the disc. Then there is no nonempty open subset
  of the disc on which the solutions `P_N` of the `N × N` systems converge pointwise.
* `intuitive_diverges_repelling`: the same if the inverse function has this property at `f(x₀)`.
-/

open Metric Set Filter Topology Complex Polynomial Asymptotics

namespace IntuitiveDivergence

variable {f : ℂ → ℂ} {x₀ p : ℂ} {R : ℝ}

/-- `f` maps the closed disc of radius `R` around `x₀` analytically into the open disc, is not
constant there, and has the fixed point `p ≠ x₀` in the disc. -/
structure SelfMapOfDisc (f : ℂ → ℂ) (x₀ : ℂ) (R : ℝ) (p : ℂ) : Prop where
  ana : AnalyticOnNhd ℂ f (closedBall x₀ R)
  maps : MapsTo f (closedBall x₀ R) (ball x₀ R)
  p_mem : p ∈ closedBall x₀ R
  fix : f p = p
  p_ne : p ≠ x₀
  not_const : ¬ ∃ c, ∀ z ∈ ball x₀ R, f z = c

/-- The function with the expansion point moved to `0`. -/
def shift (f : ℂ → ℂ) (x₀ : ℂ) : ℂ → ℂ := fun x => f (x + x₀) - x₀

theorem IsIntuitive.shift {N : ℕ} {P : ℂ[X]} (hP : IsIntuitive f x₀ N P) :
    IsIntuitive (shift f x₀) 0 N (P.comp (X + C x₀)) := by
  refine ⟨?_, by simp [hP.zero], ?_⟩
  · rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hP.deg
  · have ht : Tendsto (fun x : ℂ => x + x₀) (𝓝 0) (𝓝 x₀) := by
      have : Continuous fun x : ℂ => x + x₀ := by fun_prop
      simpa using this.tendsto 0
    have := hP.abel.comp_tendsto ht
    simpa [Function.comp_def, IntuitiveDivergence.shift] using this

theorem IsIntuitive.unshift {N : ℕ} {P : ℂ[X]}
    (hP : IsIntuitive (IntuitiveDivergence.shift f x₀) 0 N P) :
    IsIntuitive f x₀ N (P.comp (X - C x₀)) := by
  refine ⟨?_, by simp [hP.zero], ?_⟩
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]; exact hP.deg
  · have ht : Tendsto (fun x : ℂ => x - x₀) (𝓝 x₀) (𝓝 0) := by
      have : Continuous fun x : ℂ => x - x₀ := by fun_prop
      simpa using this.tendsto x₀
    have := hP.abel.comp_tendsto ht
    simpa [Function.comp_def, IntuitiveDivergence.shift] using this

theorem SelfMapOfDisc.R_pos (h : SelfMapOfDisc f x₀ R p) : 0 < R :=
  dist_nonneg.trans_lt (mem_ball.1 (h.maps h.p_mem))

/-- The normal form at `0`, with an inner radius as close to `R` as one likes. -/
theorem SelfMapOfDisc.discMap (h : SelfMapOfDisc f x₀ R p) {r₀ : ℝ} (hr₀ : r₀ < R) :
    ∃ r, r₀ < r ∧ DiscMap (shift f x₀) r R (p - x₀) := by
  have hcont : ContinuousOn (fun x => ‖f x - x₀‖) (closedBall x₀ R) :=
    (h.ana.continuousOn.sub continuousOn_const).norm
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨p, h.p_mem⟩ hcont
  have hzR : ‖f z - x₀‖ < R := by simpa [dist_eq_norm] using h.maps hz
  have hmaxp : ‖p - x₀‖ ≤ ‖f z - x₀‖ := by simpa [h.fix] using hmax h.p_mem
  obtain ⟨r, hr1, hr2⟩ := exists_between (max_lt hr₀ hzR)
  have hmem : ∀ x ∈ closedBall (0 : ℂ) R, x + x₀ ∈ closedBall x₀ R := by
    intro x hx; simpa [dist_eq_norm] using hx
  refine ⟨r, (le_max_left _ _).trans_lt hr1, hr2, ?_, ?_, ?_, sub_ne_zero.2 h.p_ne, ?_⟩
  · have h1 : AnalyticOnNhd ℂ (fun x : ℂ => x + x₀) (closedBall 0 R) := fun x _ => by fun_prop
    exact (h.ana.comp h1 hmem).sub analyticOnNhd_const
  · intro x hx
    rw [mem_closedBall_zero_iff]
    exact (hmax (hmem x hx)).trans ((le_max_right _ _).trans hr1.le)
  · exact hmaxp.trans_lt ((le_max_right _ _).trans_lt hr1)
  · simp [shift, h.fix]

theorem SelfMapOfDisc.shift_not_const (h : SelfMapOfDisc f x₀ R p) :
    ¬ ∃ c, ∀ z ∈ ball (0 : ℂ) R, shift f x₀ z = c := by
  rintro ⟨c, hc⟩
  refine h.not_const ⟨c + x₀, fun z hz => ?_⟩
  have := hc (z - x₀) (by simpa [dist_eq_norm] using hz)
  rw [← this]; simp [shift]

/-- **The intuitive method diverges.** `P N` is a solution of the `N × N` system (for all large
`N`). There is no nonempty open set in the disc on which `P N` converges pointwise. -/
theorem intuitive_diverges (h : SelfMapOfDisc f x₀ R p) {P : ℕ → ℂ[X]}
    (hP : ∀ᶠ N in atTop, IsIntuitive f x₀ N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hUR : U ⊆ ball x₀ R) (hne : U.Nonempty) :
    ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) := by
  intro hall
  obtain ⟨x, hx⟩ := hne
  have hxR : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hUR hx
  obtain ⟨r, hr, hD⟩ := h.discMap hxR
  have hf := h.shift_not_const
  set V : Set ℂ := (fun z => z + x₀) ⁻¹' U ∩ ball 0 r with hV
  have hVo : IsOpen V := (hU.preimage (by fun_prop)).inter isOpen_ball
  have hVr : V ⊆ ball 0 r := inter_subset_right
  have hVne : V.Nonempty := ⟨x - x₀, by simpa using hx, by simpa using hr⟩
  have hQ : ∀ᶠ N in atTop, IsIntuitive (shift f x₀) 0 N ((P N).comp (X + C x₀)) :=
    hP.mono fun N hN => hN.shift
  have hall' : ∀ y ∈ V, ∃ l, Tendsto (fun N => ((P N).comp (X + C x₀)).eval y) atTop (𝓝 l) := by
    intro y hy
    obtain ⟨l, hl⟩ := hall _ hy.1
    exact ⟨l, by simpa using hl⟩
  have hVc := hVr.trans ball_subset_closedBall
  by_cases hesc : ∃ y ∈ V, ∃ j, ‖p - x₀‖ < ‖(shift f x₀)^[j] y‖
  · obtain ⟨y, hy, j, hj⟩ := hesc
    exact hD.not_tendsto_of_escape hf hQ hVo hVc hy hj hall'
  · by_cases hd : deriv (shift f x₀) (p - x₀) = 0
    · exact hesc (hD.exists_escape hf hd hVo hVc hVne)
    · push Not at hesc
      exact hD.not_tendsto_of_stay hd hf hQ hVo hVr hVne hesc hall'

/-- The solutions for `f` at `x₀` are, up to the sign and a constant, the solutions for the inverse
function `g` at `c = f(x₀)`. -/
theorem IsIntuitive.inverse {g : ℂ → ℂ} {c : ℂ} {N : ℕ} {P : ℂ[X]} (hP : IsIntuitive f x₀ N P)
    (hgc : g c = x₀) (hg : DifferentiableAt ℂ g c) (hfg : ∀ᶠ y in 𝓝 c, f (g y) = y) :
    IsIntuitive g c N (C (P.eval c) - P) := by
  refine ⟨?_, by simp, ?_⟩
  · exact (natDegree_sub_le _ _).trans (by simpa using hP.deg)
  · have ht : Tendsto g (𝓝 c) (𝓝 x₀) := hgc ▸ hg.continuousAt.tendsto
    have h1 := hP.abel.comp_tendsto ht
    have h2 : (fun y => (g y - x₀) ^ N) =O[𝓝 c] fun y => (y - c) ^ N := by
      have := hg.isBigO_sub
      rw [hgc] at this
      exact this.pow N
    refine (h1.trans h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hfg] with y hy
    simp [Function.comp, hy]

/-- **The repelling case.** If the inverse function `g` of `f` maps a closed disc around `f(x₀)`
analytically into its interior, then the intuitive method for `f` at `x₀` diverges as well. -/
theorem intuitive_diverges_repelling {g : ℂ → ℂ} {c : ℂ} (h : SelfMapOfDisc g c R p)
    (hgc : g c = x₀) (hfg : ∀ᶠ y in 𝓝 c, f (g y) = y) {P : ℕ → ℂ[X]}
    (hP : ∀ᶠ N in atTop, IsIntuitive f x₀ N (P N)) {U : Set ℂ} (hU : IsOpen U)
    (hUR : U ⊆ ball c R) (hne : U.Nonempty) :
    ¬ ∀ x ∈ U, ∃ l, Tendsto (fun N => (P N).eval x) atTop (𝓝 l) := by
  intro hall
  have hc : c ∈ closedBall c R := mem_closedBall_self h.R_pos.le
  have hgd : DifferentiableAt ℂ g c := (h.ana c hc).differentiableAt
  have hfc : f x₀ = c := by rw [← hgc]; exact hfg.self_of_nhds
  -- `P N c = 1`, because the constant coefficient of the equation is exact
  have hone : ∀ᶠ N in atTop, (P N).eval c = 1 := by
    filter_upwards [hP, eventually_ge_atTop 1] with N hN hN1
    obtain ⟨C, hC⟩ := hN.abel.bound
    have h1 := hC.self_of_nhds
    rw [sub_self, zero_pow (by omega), norm_zero, mul_zero, hfc, hN.zero, sub_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  refine intuitive_diverges h (hP.mono fun N hN => hN.inverse hgc hgd hfg) hU hUR hne fun x hx => ?_
  obtain ⟨l, hl⟩ := hall x hx
  refine ⟨1 - l, (hl.const_sub 1).congr' ?_⟩
  filter_upwards [hone] with N hN
  simp [hN]

end IntuitiveDivergence
