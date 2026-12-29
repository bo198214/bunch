import ShishikuraLean.CurveSide
import ShishikuraLean.Schroeder
import ShishikuraLean.LogGraph
import ShishikuraLean.Pole

/-!
# The region near a fixed point

In the coordinate `ζ = log χ`, with the Schröder function `χ`, the curve `γ` is the graph of a
function `g` near the fixed point `p`, and `F ∘ γ` is the graph of `X ↦ g (X - κ) + θ`. The region
`D` is exactly the part between these graphs.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- The logarithmic coordinate near `p`. -/
structure EC (F : ℂ → ℂ) (p : ℂ) (γ γ' : ℝ → ℂ) (χ : ℂ → ℂ) (κ θ a₀ η M : ℝ) (ψ : ℂ → ℂ)
    (g T : ℝ → ℝ) : Prop where
  ψ0 : ψ 0 = p
  ψa : AnalyticAt ℂ ψ 0
  χp : χ p = 0
  χa : AnalyticAt ℂ χ p
  zχ : ∀ ζ : ℂ, ζ.re < M → χ (ψ (exp ζ)) = exp ζ ∧ F (ψ (exp ζ)) = ψ (exp (ζ + (κ + θ * I))) ∧
    AnalyticAt ℂ χ (ψ (exp ζ)) ∧ AnalyticAt ℂ ψ (exp ζ)
  inv : ∀ᶠ z in 𝓝 p, ψ (χ z) = z
  θ0 : 0 < θ
  θ1 : θ < 2 * π
  η0 : 0 < η
  η1 : 8 * η ≤ θ
  η2 : 8 * η ≤ 2 * π - θ
  gc : Continuous g
  gb : ∀ X, |g X - a₀| < η
  cur : ∀ X < M, T X ∈ Ioo (0:ℝ) 1 ∧ γ (T X) = ψ (exp (X + g X * I)) ∧ ∃ g' k : ℝ, k < 0 ∧
    deriv χ (γ (T X)) * γ' (T X) / χ (γ (T X)) = k * (1 + g' * I)
  late : ∀ N, ∀ᶠ t in 𝓝[<] (1:ℝ), ∃ X < N, X < M ∧ T X = t

lemma Adm.exists_EC {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O : Set ℂ} (A : Adm F p q γ γ' O)
    {χ : ℂ → ℂ} {κ θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 2 * π)
    (hχ : AnalyticAt ℂ χ p) (h0 : χ p = 0) (h1 : _root_.deriv χ p ≠ 0)
    (he : ∀ᶠ z in 𝓝 p, χ (F z) = exp (κ + θ * I) * χ z) :
    ∃ a₀ η M ψ g T, EC F p γ γ' χ κ θ a₀ η M ψ g T := by
  have hFa : AnalyticAt ℂ F p := A.hol.analyticAt (A.opn.mem_nhds A.pO)
  obtain ⟨ρ, hρ, ψ, a1, a2, a3⟩ := exists_schroeder_inv hFa A.fp hχ h0 h1 he univ_mem
  set η := min θ (2 * π - θ) / 8 with hη
  have hη0 : 0 < η := div_pos (lt_min hθ (by linarith)) (by norm_num)
  have h1m : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle : 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hγt : Tendsto γ (𝓝[<] 1) (𝓝 p) := by
    have := A.contγ 1 h1m
    rw [ContinuousWithinAt, A.at1] at this; exact this.mono_left hle
  have hγ't : Tendsto γ' (𝓝[<] 1) (𝓝 (γ' 1)) := (A.cont' 1 h1m).tendsto.mono_left hle
  have hIoo : Ioo (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hv : HasDerivWithinAt (fun t => χ (γ t)) (_root_.deriv χ p * γ' 1) (Icc 0 1) 1 := by
    have e1 : HasDerivAt χ (_root_.deriv χ p) (γ 1) := by
      rw [A.at1]; exact hχ.differentiableAt.hasDerivAt
    exact e1.comp_hasDerivWithinAt 1 (A.deriv 1 h1m)
  obtain ⟨M, g, T, b1, b2, b3, b4⟩ := exists_logGraph (v := fun t => χ (γ t))
    (v' := fun t => _root_.deriv χ (γ t) * γ' t) (A := _root_.deriv χ p * γ' 1)
    (mul_ne_zero h1 (A.ne' 1 h1m))
    (by
      filter_upwards [hγt.eventually hχ.eventually_analyticAt, hIoo] with t e1 e2
      exact e1.differentiableAt.hasDerivAt.comp t (A.hasDeriv e2))
    ((hχ.deriv.continuousAt.tendsto.comp hγt).mul hγ't)
    (by
      have e1 := (hasDerivWithinAt_iff_tendsto_slope.1 hv).mono_left
        (show 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1 \ {1}] 1 by
          rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one' ℝ)]
          exact nhdsWithin_mono _ fun t ht => ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩)
      refine e1.congr fun t => ?_
      rw [slope_def_module, A.at1, h0, sub_zero, Complex.real_smul]
      push_cast; rw [div_eq_inv_mul])
    hη0 (S := Ioo 0 1 ∩ {t | ψ (χ (γ t)) = γ t}) (inter_mem hIoo (hγt.eventually a3))
  set M' := min M (min (Real.log ρ) (Real.log ρ - κ)) with hM'
  refine ⟨_, η, M', ψ, g, T, a1, (a2 0 (mem_ball_self hρ)).2.2.2.2, h0, hχ, ?_, a3, hθ, hθ', hη0,
    ?_, ?_, b1, b2, ?_, ?_⟩
  · intro ζ hζ
    have e1 : exp ζ ∈ ball (0:ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hρ]
      exact hζ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨c1, c2, -, c3, c4⟩ := a2 _ e1
    refine ⟨c1, ?_, c3, c4⟩
    rw [c2, Complex.exp_add ζ, mul_comm]
  · rw [hη]; linarith [min_le_left θ (2 * π - θ)]
  · rw [hη]; linarith [min_le_right θ (2 * π - θ)]
  · intro X hX
    obtain ⟨c1, c2, g', k, c3, -, c4⟩ := b3 X (hX.trans_le (min_le_left _ _))
    refine ⟨c1.1, ?_, g', k, c3, c4⟩
    rw [← c2]; exact c1.2.symm
  · intro N
    filter_upwards [b4 (min N M')] with t ⟨X, e1, _, e3⟩
    exact ⟨X, e1.trans_le (min_le_left _ _), e1.trans_le (min_le_right _ _), e3⟩

/-- The region between two graphs. -/
def Btw (f₁ f₂ : ℝ → ℝ) (N : ℝ) : Set ℂ := {ζ | ζ.re < N ∧ f₁ ζ.re < ζ.im ∧ ζ.im < f₂ ζ.re}

lemma Btw_preconn {f₁ f₂ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h : ∀ x, f₁ x < f₂ x)
    (N : ℝ) : IsPreconnected (Btw f₁ f₂ N) := by
  have h3 : IsPreconnected (Iio N ×ˢ Ioo (0:ℝ) 1) := isPreconnected_Iio.prod isPreconnected_Ioo
  have h4 : Continuous fun w : ℝ × ℝ =>
      ((w.1:ℂ) + ((f₁ w.1 + w.2 * (f₂ w.1 - f₁ w.1) : ℝ) : ℂ) * I) := by fun_prop
  convert h3.image _ h4.continuousOn using 1
  ext ζ
  constructor
  · rintro ⟨a, b, c⟩
    have hp := sub_pos.2 (h ζ.re)
    refine ⟨(ζ.re, (ζ.im - f₁ ζ.re) / (f₂ ζ.re - f₁ ζ.re)), ⟨a, div_pos (sub_pos.2 b) hp,
      (div_lt_one hp).2 (by linarith)⟩, ?_⟩
    simp only [div_mul_cancel₀ _ hp.ne', add_sub_cancel]
    exact re_add_im ζ
  · rintro ⟨⟨x, s⟩, ⟨a, b, c⟩, rfl⟩
    have hp := sub_pos.2 (h x)
    simp only at a b c
    refine ⟨by simpa using a, ?_, ?_⟩ <;> simp <;> nlinarith

namespace EC

variable {F : ℂ → ℂ} {p : ℂ} {γ γ' : ℝ → ℂ} {χ : ℂ → ℂ} {κ θ a₀ η M : ℝ} {ψ : ℂ → ℂ} {g T : ℝ → ℝ}
  (E : EC F p γ γ' χ κ θ a₀ η M ψ g T)
include E

lemma gap (X Y : ℝ) : g X + 6 * η < g Y + θ ∧ g Y + θ + 6 * η < g X + 2 * π := by
  have h1 := abs_lt.1 (E.gb X)
  have h2 := abs_lt.1 (E.gb Y)
  constructor <;> linarith [E.η1, E.η2]

lemma near {W : Set ℂ} (hW : W ∈ 𝓝 p) : ∃ N, ∀ ζ : ℂ, ζ.re < N → ψ (exp ζ) ∈ W := by
  have h1 : Tendsto ψ (𝓝 0) (𝓝 p) := by have := E.ψa.continuousAt; rwa [ContinuousAt, E.ψ0] at this
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (h1 hW)
  refine ⟨Real.log r, fun ζ hζ => h2 ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]; exact hζ

lemma ne_p {ζ : ℂ} (h : ζ.re < M) : ψ (exp ζ) ≠ p := fun h1 => by
  have := (E.zχ ζ h).1
  rw [h1, E.χp] at this; exact exp_ne_zero _ this.symm

lemma eq_iff {ζ ξ : ℂ} (h : ζ.re < M) (h' : ξ.re < M) (he : ψ (exp ζ) = ψ (exp ξ)) :
    ζ.re = ξ.re ∧ ∃ n : ℤ, ζ.im = ξ.im + n * (2 * π) := by
  have h1 := (E.zχ ζ h).1
  rw [he, (E.zχ ξ h').1, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 := congrArg re hn
  have h3 := congrArg im hn
  simp at h2 h3
  exact ⟨h2.symm, -n, by push_cast; linarith⟩

/-- Points near `p` in the logarithmic coordinate. -/
lemma surj (f : ℝ → ℝ) (N : ℝ) : ∀ᶠ z in 𝓝 p, z = p ∨ ∃ ζ : ℂ, ζ.re < N ∧ f ζ.re ≤ ζ.im ∧
    ζ.im < f ζ.re + 2 * π ∧ z = ψ (exp ζ) := by
  have h1 : Tendsto χ (𝓝 p) (𝓝 0) := by have := E.χa.continuousAt; rwa [ContinuousAt, E.χp] at this
  filter_upwards [E.inv, h1.eventually (ball_mem_nhds (0:ℂ) (Real.exp_pos N))] with z h2 h3
  by_cases hz : χ z = 0
  · left; rw [← h2, hz, E.ψ0]
  right
  set X := Real.log ‖χ z‖ with hX
  have h4 : ∃ n : ℤ, f X ≤ arg (χ z) + n * (2 * π) ∧ arg (χ z) + n * (2 * π) < f X + 2 * π := by
    refine ⟨⌈(f X - arg (χ z)) / (2 * π)⌉, ?_, ?_⟩
    · have := Int.le_ceil ((f X - arg (χ z)) / (2 * π))
      rw [div_le_iff₀ Real.two_pi_pos] at this; linarith
    · have := Int.ceil_lt_add_one ((f X - arg (χ z)) / (2 * π))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at this; linarith
  obtain ⟨n, h5, h6⟩ := h4
  have h7 : exp (log (χ z) + n * (2 * π * I)) = χ z := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hz]
  have e1 : (log (χ z) + n * (2 * π * I)).re = X := by simp [Complex.log_re, hX]
  have e2 : (log (χ z) + n * (2 * π * I)).im = arg (χ z) + n * (2 * π) := by
    simp [Complex.log_im]
  refine ⟨log (χ z) + n * (2 * π * I), ?_, ?_, ?_, ?_⟩
  · rw [e1, hX, Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)]; exact mem_ball_zero_iff.1 h3
  · rw [e1, e2]; exact h5
  · rw [e1, e2]; exact h6
  · rw [h7, h2]

/-- The image curve is a graph, too. -/
lemma curF {X : ℝ} (h : X < M) :
    F (γ (T X)) = ψ (exp ((X + κ : ℝ) + (g X + θ : ℝ) * I)) := by
  rw [(E.cur X h).2.1, (E.zχ (X + g X * I) (by simpa using h)).2.1]
  congr 2; push_cast; ring

/-- The derivative across the curve. -/
lemma cross {X : ℝ} (h : X < M) (s : ℝ) (hs : s ≠ 0) :
    ∃ v, HasDerivAt (fun ε : ℝ => ψ (exp (X + (g X + s * ε : ℝ) * I))) v 0 ∧
      0 < (-s) * (v / γ' (T X)).im := by
  obtain ⟨h1, h2, g', k, hk, h3⟩ := E.cur X h
  set ζ : ℂ := X + g X * I with hζ
  have hζM : ζ.re < M := by simpa [hζ] using h
  obtain ⟨c1, -, c3, c4⟩ := E.zχ ζ hζM
  have h4 : HasDerivAt (fun ε : ℝ => ((X:ℂ) + (g X + s * ε : ℝ) * I)) (s * I) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul s).const_add (g X)).ofReal_comp.mul_const I
    simpa using this.const_add (X:ℂ)
  have h5 : ((X:ℂ) + (g X + s * (0:ℝ) : ℝ) * I) = ζ := by rw [hζ]; simp
  have e1 : HasDerivAt ψ (deriv ψ (exp ζ)) (exp ζ) := c4.differentiableAt.hasDerivAt
  have e2 : HasDerivAt (fun ζ => ψ (exp ζ)) (deriv ψ (exp ζ) * exp ζ) ζ := by
    exact e1.comp ζ (Complex.hasDerivAt_exp ζ)
  have e3 : HasDerivAt χ (deriv χ (ψ (exp ζ))) (ψ (exp ζ)) := c3.differentiableAt.hasDerivAt
  have e4 : deriv χ (ψ (exp ζ)) * (deriv ψ (exp ζ) * exp ζ) = exp ζ := by
    refine (e3.comp ζ e2).unique ((Complex.hasDerivAt_exp ζ).congr_of_eventuallyEq ?_)
    have : ∀ᶠ ξ : ℂ in 𝓝 ζ, ξ.re < M :=
      (isOpen_lt continuous_re continuous_const).mem_nhds hζM
    filter_upwards [this] with ξ hξ using (E.zχ ξ hξ).1
  refine ⟨deriv ψ (exp ζ) * exp ζ * (s * I), ?_, ?_⟩
  · have e2' := e2
    rw [← h5] at e2'
    have := e2'.comp (0:ℝ) h4
    rw [h5] at this; exact this
  · rw [h2, c1] at h3
    set w := deriv ψ (exp ζ) * exp ζ with hw
    set m := deriv χ (ψ (exp ζ)) with hm
    have hne : exp ζ ≠ 0 := exp_ne_zero _
    have hm0 : m ≠ 0 := by rintro h; rw [h, zero_mul] at e4; exact hne e4.symm
    have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne
    have hg0 : (1 + g' * I : ℂ) ≠ 0 := by
      intro h; have := congrArg re h; simp at this
    have h6 : γ' (T X) = k * (1 + g' * I) * w := by
      have : m * γ' (T X) = m * (k * (1 + g' * I) * w) := by
        rw [div_eq_iff hne] at h3
        rw [h3]; linear_combination -(k * (1 + g' * I)) * e4
      exact mul_left_cancel₀ hm0 this
    have hw0 : w ≠ 0 := by rintro h; rw [h, mul_zero] at e4; exact hne e4.symm
    have h7 : w * (s * I) / γ' (T X) = ((s / (k * (1 + g' ^ 2)) : ℝ) : ℂ) * (g' + I) := by
      have h8 : (1 + (g':ℂ) ^ 2) ≠ 0 := by
        have : (0:ℝ) < 1 + g' ^ 2 := by positivity
        exact_mod_cast this.ne'
      have h9 : (s * I : ℂ) * (1 + g' ^ 2) = s * (g' + I) * (1 + g' * I) := by
        linear_combination (-(s:ℂ) * g') * I_sq
      rw [h6, mul_comm w, mul_div_mul_right _ _ hw0]; push_cast
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hk0 hg0) (mul_ne_zero hk0 h8)]
      linear_combination (k:ℂ) * h9
    rw [h7, im_ofReal_mul]
    simp only [add_im, ofReal_im, I_im, zero_add, mul_one]
    rw [mul_div_assoc', ← neg_div_neg_eq]
    have : 0 < 1 + g' ^ 2 := by positivity
    exact div_pos (by nlinarith [mul_self_pos.2 hs]) (by nlinarith)

end EC

end Shishikura
