/-
The `2 sinh` method (tommy1729, Paulsen) and its variants: `slog(x) = lim α(exp_b^n x) - n`,
where `α` is the regular Abel function of `f(y) = b^y - κ b^(-q y)` at a repelling fixed point.
-/
import NonAnalyticLean.Abel
import NonAnalyticLean.BaseChange

open Set Filter Topology

namespace NonAnalytic

/-- `lim α(g^n x) - n` -/
noncomputable def slogLim (g α : ℝ → ℝ) (x : ℝ) : ℝ := limUnder atTop fun n : ℕ => α (g^[n] x) - n

/-- what is proved about a super-logarithm `F = lim α(g^n x) - n` of `g`: the limit exists, `F` is a
continuous Abel function of `g`, and neither `F` nor an inverse function is analytic anywhere -/
structure NowhereAnalyticSlog (g α : ℝ → ℝ) : Prop where
  lim : ∀ x, Tendsto (fun n : ℕ => α (g^[n] x) - n) atTop (𝓝 (slogLim g α x))
  abel : ∀ x, slogLim g α (g x) = slogLim g α x + 1
  cont : Continuous (slogLim g α)
  mono : StrictMono (slogLim g α)
  not_analytic : ∀ x, ¬ AnalyticAt ℝ (slogLim g α) x
  inverse : ∀ σ : ℝ → ℝ, (∀ x, σ (slogLim g α x) = x) → ∀ x, ¬ AnalyticAt ℝ σ (slogLim g α x)

/-- **The method with the auxiliary function `f`**, for each analytic Abel function `α` of `f`. -/
theorem auxiliary_method {β κ q p : ℝ} {α : ℝ → ℝ} (D : Dom β univ) (hk : 0 < κ) (hq : 0 < q)
    (hp : fr β κ q p = p) (A : IsAbel (fr β κ q) p α) : NowhereAnalyticSlog (er β) α := by
  have hb := D.hβ
  obtain ⟨h, h1, J⟩ := (li_inv hb hk hq).exists_limit D hk hq.le
  set L := li β κ q with hL
  have hLp : L p = p := by have := li_fr hb hk hq p; rwa [hp] at this
  have hLgt : ∀ y, p < y → p < L y := fun y hy => by
    have := li_strictMono hb hk hq hy; rwa [← hL, hLp] at this
  have hαL : ∀ n z, p < z → p < L^[n] z ∧ α (L^[n] z) + n = α z := by
    intro n z hz
    induction n with
    | zero => exact ⟨hz, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 := hLgt _ ih.1
      have h3 := A.eq _ h2
      rw [hL, fr_li hb hk hq] at h3
      refine ⟨h2, ?_⟩
      rw [← ih.2, hL, h3]; push_cast; ring
  have hfm := fr_strictMono hb hk.le hq.le
  have hgt : ∀ x, p < h x := by
    intro x
    by_contra hle
    have hle' : ∀ n, (fr β κ q)^[n] (h x) ≤ p := by
      intro n
      induction n with
      | zero => exact not_lt.1 hle
      | succ n ih =>
        rw [Function.iterate_succ_apply']; exact (hfm.monotone ih).trans hp.le
    obtain ⟨n, hn⟩ := ((D.top x (mem_univ x)).eventually_gt_atTop p).exists
    have h2 := J.ge _ (J.iter_mem (mem_univ x) n)
    rw [J.iter_eq (mem_univ x)] at h2
    linarith [hle' n]
  have hlim : ∀ x, Tendsto (fun n : ℕ => α ((er β)^[n] x) - n) atTop (𝓝 (α (h x))) := by
    intro x
    have h2 := (A.analytic _ (hgt x)).continuousAt.tendsto.comp (h1 x (mem_univ x))
    refine h2.congr' ?_
    filter_upwards [(D.top x (mem_univ x)).eventually_gt_atTop p] with n hn
    have := (hαL n _ hn).2
    simp only [Function.comp]; linarith
  have hF : slogLim (er β) α = fun x => α (h x) := funext fun x => (hlim x).limUnder_eq
  have hna : ∀ x, ¬ AnalyticAt ℝ (fun y => α (h y)) x := fun x =>
    J.comp_not_analyticAt (mem_univ x) (A.analytic _ (hgt x)) (A.deriv_pos _ (hgt x)).ne'
  have hc : ∀ x, ContinuousAt (fun y => α (h y)) x := fun x =>
    ContinuousAt.comp (g := α) (A.analytic _ (hgt x)).continuousAt (J.continuousAt (mem_univ x))
  have hαm : StrictMonoOn α (Ioi p) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi p)
      (fun y hy => (A.analytic y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy; exact A.deriv_pos y hy
  have hhm : Monotone h := fun x y hxy => by
    refine le_of_tendsto_of_tendsto' (h1 x (mem_univ x)) (h1 y (mem_univ y)) fun n => ?_
    exact ((li_strictMono hb hk hq).monotone.iterate n) (((er_strictMono hb).monotone.iterate n) hxy)
  have hhs : StrictMono h := by
    refine hhm.strictMono_of_injective fun x y hxy => ?_
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this y x hxy.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt
    refine J.not_analyticAt (mem_univ m) ((analyticAt_const (v := h x)).congr ?_)
    filter_upwards [Ioo_mem_nhds hm1 hm2] with z hz
    exact le_antisymm (hhm hz.1.le) ((hhm hz.2.le).trans hxy.symm.le)
  exact
  { lim := fun x => by rw [hF]; exact hlim x
    abel := fun x => by
      rw [hF]; simp only
      rw [J.eq x (mem_univ x), A.eq _ (hgt x)]
    cont := by rw [hF]; exact continuous_iff_continuousAt.2 hc
    mono := by rw [hF]; exact fun x y hxy => hαm (hgt x) (hgt y) (hhs hxy)
    not_analytic := by rw [hF]; exact hna
    inverse := by
      rw [hF]; intro σ hσ x
      exact inverse_not_analyticAt isOpen_univ (fun y _ => hc y) (fun y _ => hna y)
        (fun y _ => hσ y) (mem_univ x) }

/-- **Variants for base `e`**: `f(y) = e^y - e^(-q y)`, `q > 0`, fixed point 0. -/
theorem exp_sub_exp_method {q : ℝ} (hq : 0 < q) :
    (∃ α, IsAbel (fun y => Real.exp y - Real.exp (-q * y)) 0 α ∧
      IsRegular (fun y => Real.exp y - Real.exp (-q * y)) 0 α) ∧
    ∀ α, IsAbel (fun y => Real.exp y - Real.exp (-q * y)) 0 α →
      NowhereAnalyticSlog Real.exp α := by
  have e1 : fr 1 1 q = fun y => Real.exp y - Real.exp (-q * y) := by ext y; simp [fr]
  have e2 : er 1 = Real.exp := by ext y; simp [er]
  have hp : fr 1 1 q 0 = 0 := by simp [fr]
  rw [← e1, ← e2]
  refine ⟨exists_regular one_pos one_pos hq hp fun y hy => ?_, fun α A =>
    auxiliary_method (dom_univ (by rw [Real.exp_lt_one_iff]; norm_num)) one_pos hq hp A⟩
  have h1 : 1 ≤ Real.exp (1 * y) := Real.one_le_exp (by linarith)
  have h2 : 0 < 1 * (q * 1) * Real.exp (-(q * 1) * y) := by positivity
  unfold frd; linarith

/-- **The `2 sinh` method.** The regular Abel function `α` of `2 sinh` at 0 exists, and for each
analytic Abel function `α` of `2 sinh` on `(0, ∞)` with `α' > 0` the super-logarithm
`lim α(exp^n x) - n` is analytic at no real number. -/
theorem two_sinh_method :
    (∃ α, IsAbel (fun y => 2 * Real.sinh y) 0 α ∧ IsRegular (fun y => 2 * Real.sinh y) 0 α) ∧
    ∀ α, IsAbel (fun y => 2 * Real.sinh y) 0 α → NowhereAnalyticSlog Real.exp α := by
  have e : (fun y => 2 * Real.sinh y) = fun y => Real.exp y - Real.exp (-1 * y) := by
    ext y; rw [Real.sinh_eq]; ring_nf
  rw [e]; exact exp_sub_exp_method one_pos

/-- **Paulsen's version for all bases** `b > e^(1/e)`:
`f(y) = b^y - (1 + ln ln b) / (ln b)² · b^(-y)` with the fixed point `p = - ln ln b / ln b`. -/
theorem paulsen_method {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    let f : ℝ → ℝ := fun y =>
      b ^ y - (1 + Real.log (Real.log b)) / Real.log b ^ 2 * b ^ (-y)
    let p := -Real.log (Real.log b) / Real.log b
    (∃ α, IsAbel f p α ∧ IsRegular f p α) ∧
      ∀ α, IsAbel f p α → NowhereAnalyticSlog (fun y : ℝ => b ^ y) α := by
  intro f p
  have hb0 : 0 < b := (Real.exp_pos _).trans hb
  have D := dom_of_gt hb
  have hβ := D.hβ
  have hl : Real.exp (-1) < Real.log b := (Real.lt_log_iff_exp_lt hb0).2 hb
  have hll : 0 < 1 + Real.log (Real.log b) := by
    have := (Real.lt_log_iff_exp_lt hβ).2 hl; linarith
  set β := Real.log b with hβdef
  set κ := (1 + Real.log β) / β ^ 2 with hκ
  have hk : 0 < κ := by positivity
  have e1 : fr β κ 1 = f := by
    ext y; simp only [fr, f]
    rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0]; simp; rfl
  have e2 : er β = fun y : ℝ => b ^ y := er_log hb0
  have hpβ : p = -Real.log β / β := rfl
  have hpe : Real.exp (β * p) = 1 / β := by
    have : β * p = -Real.log β := by rw [hpβ]; field_simp
    rw [this, Real.exp_neg, Real.exp_log hβ, one_div]
  have hpe' : Real.exp (-(1 * β) * p) = β := by
    have : -(1 * β) * p = Real.log β := by rw [hpβ]; field_simp
    rw [this, Real.exp_log hβ]
  have hp : fr β κ 1 p = p := by
    rw [fr, hpe, hpe', hκ, hpβ]; field_simp; ring
  rw [← e1, ← e2]
  refine ⟨exists_regular hβ hk one_pos hp fun y hy => ?_, fun α A =>
    auxiliary_method D hk one_pos hp A⟩
  have h1 : 1 / β ≤ Real.exp (β * y) := by
    rw [← hpe]; exact Real.exp_le_exp.2 (by gcongr)
  have h2 : 1 ≤ β * Real.exp (β * y) := by
    rw [div_le_iff₀ hβ] at h1; linarith
  have h3 : 0 < κ * (1 * β) * Real.exp (-(1 * β) * y) := by positivity
  unfold frd; linarith

end NonAnalytic
