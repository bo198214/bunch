import ShishikuraLean.Liouville

/-!
# Limits at the ends of the cylinder

A solution near `Im w = ∞` whose energy decays exponentially has a limit there: the oscillation on
suitable horizontal lines decays exponentially, and between them we use the maximum principle.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

/-- The energy of a box is exponentially small. -/
lemma box_le {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ w, 0 ≤ g w) {ε : ℝ} (hε : 0 < ε)
    (hE : IntegrableOn (fun w : ℂ => Real.cosh (ε * w.im) * g w) S) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) :
    ∫ y in a..b, ∫ x in (0:ℝ)..1, g (x + y * I) ≤
      2 * Real.exp (-(ε * (a - 1))) * ∫ w in S, Real.cosh (ε * w.im) * g w := by
  set ψ : ℝ → ℝ := fun y => max 0 (min 1 (min (y - a + 1) (b + 1 - y))) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => le_max_left _ _
  have hψ1 : ∀ y, ψ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
  have hψa : ∀ y, y < a - 1 → ψ y = 0 := fun y hy => max_eq_left
    ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have hψb : ∀ y, b + 1 < y → ψ y = 0 := fun y hy => max_eq_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  have hψab : ∀ y ∈ Icc a b, ψ y = 1 := by
    intro y hy
    simp only [hψ]
    rw [min_eq_left (le_min (by linarith [hy.1]) (by linarith [hy.2])), max_eq_right zero_le_one]
  set F : ℂ → ℝ := fun w => ψ w.im * g w with hF
  have hFc : Continuous F := by fun_prop
  have hF0 : ∀ w : ℂ, b + 1 < |w.im| → F w = 0 := by
    intro w hw
    rcases lt_abs.1 hw with h | h
    · simp [hF, hψb _ h]
    · simp [hF, hψa w.im (by linarith)]
  have hFi : IntegrableOn F S := integrableOn_S hFc hF0
  have hlin : ∀ y, Continuous fun x : ℝ => F (x + y * I) := fun y => by fun_prop
  have hpc : Continuous fun y : ℝ => ∫ x in (0:ℝ)..1, F (x + y * I) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
  have h1 : ∫ y in a..b, ∫ x in (0:ℝ)..1, g (x + y * I) =
      ∫ y in a..b, ∫ x in (0:ℝ)..1, F (x + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    have him : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
    simp only [hF, him, hψab y hy, one_mul]
  have h2 : ∫ y in a..b, ∫ x in (0:ℝ)..1, F (x + y * I) ≤
      ∫ y in (-(b + 1))..(b + 1), ∫ x in (0:ℝ)..1, F (x + y * I) :=
    intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
      (Eventually.of_forall fun y => intervalIntegral.integral_nonneg zero_le_one
        fun x _ => mul_nonneg (hψ0 _) (hg0 _)) (hpc.intervalIntegrable _ _)
  rw [← integral_S hFc (by linarith) hF0] at h2
  rw [h1]
  refine h2.trans ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on hFi (hE.const_mul _) measurableSet_S fun w _ => ?_
  by_cases hw : w.im < a - 1
  · simp only [hF, hψa _ hw, zero_mul]
    have := Real.cosh_pos (ε * w.im)
    have := hg0 w
    positivity
  · rw [not_lt] at hw
    have h3 : 1 ≤ 2 * Real.exp (-(ε * (a - 1))) * Real.cosh (ε * w.im) := by
      rw [Real.cosh_eq]
      have h4 : 1 ≤ Real.exp (-(ε * (a - 1))) * Real.exp (ε * w.im) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
      have h5 : 0 < Real.exp (-(ε * (a - 1))) * Real.exp (-(ε * w.im)) := by positivity
      calc (1:ℝ) ≤ Real.exp (-(ε * (a - 1))) * Real.exp (ε * w.im) +
          Real.exp (-(ε * (a - 1))) * Real.exp (-(ε * w.im)) := by linarith
        _ = _ := by ring
    calc F w ≤ 1 * g w := mul_le_mul_of_nonneg_right (hψ1 _) (hg0 w)
      _ ≤ (2 * Real.exp (-(ε * (a - 1))) * Real.cosh (ε * w.im)) * g w :=
        mul_le_mul_of_nonneg_right h3 (hg0 w)
      _ = _ := by ring

/-- The arithmetic-geometric mean inequality in the form that is used here. -/
lemma amgm {s : ℝ} (hs : 0 < s) (t : ℝ) : t ≤ (t ^ 2 / s + s) / 2 := by
  have h : (t ^ 2 / s + s) / 2 - t = (t - s) ^ 2 / (2 * s) := by field_simp; ring
  have : 0 ≤ (t - s) ^ 2 / (2 * s) := by positivity
  linarith

theorem Beltrami.limit_top (B : Beltrami μ k) {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : ∀ w, u (w + 1) = u w) {N : ℝ} (heq : ∀ w : ℂ, N < w.im → Db u w = μ w * Dw u w)
    {ε : ℝ} (hε : 0 < ε)
    (hE : IntegrableOn (fun w : ℂ => Real.cosh (ε * w.im) * ‖Dw u w‖ ^ 2) S) :
    ∃ A, ∀ δ > 0, ∃ Y : ℝ, ∀ w : ℂ, Y ≤ w.im → ‖u w - A‖ < δ := by
  have hud := hu.differentiable (by simp)
  have cD := (contDiff_Dw hu).continuous
  have cu := hu.continuous
  set O := {w : ℂ | N < w.im} with hO
  have hOo : IsOpen O := isOpen_lt continuous_const continuous_im
  have hsol : IsSol μ u O := ⟨hu.contDiffOn, heq⟩
  set g : ℂ → ℝ := fun w => ‖Dw u w‖ ^ 2 with hg
  have hgc : Continuous g := by fun_prop
  set J := max N 1 + 1 with hJ
  have hJN : N < J := by have := le_max_left N 1; linarith
  have hJ1 : 1 ≤ J := by have := le_max_right N 1; linarith
  set E := ∫ w in S, Real.cosh (ε * w.im) * g w with hEdef
  have hE0 : 0 ≤ E := integral_nonneg fun w => mul_nonneg (Real.cosh_pos _).le (by positivity)
  -- the scale `s n`
  set r := Real.exp (-(ε / 2)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  set K := 2 * Real.exp (-(ε * (J - 1))) * E + 1 with hK
  have hK0 : 0 < K := by positivity
  set s : ℕ → ℝ := fun n => Real.sqrt K * r ^ n with hs
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hsq : ∀ n, s n ^ 2 = K * Real.exp (-(ε * n)) := by
    intro n
    rw [hs, mul_pow, Real.sq_sqrt hK0.le, ← pow_mul, hr, ← Real.exp_natCast_mul]
    congr 2; push_cast; ring
  have hanti : ∀ n, s (n + 1) ≤ s n := fun n => by
    simp only [hs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n))
      (Real.sqrt_nonneg _)
  have hbox : ∀ (n : ℕ) (b : ℝ), J + n ≤ b →
      ∫ y in (J + n)..b, ∫ x in (0:ℝ)..1, g (x + y * I) ≤ s n ^ 2 := by
    intro n b hb
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    refine (box_le hgc (fun w => by positivity) hε hE (by linarith) hb).trans ?_
    rw [hsq, hK]
    have : Real.exp (-(ε * (J + n - 1))) = Real.exp (-(ε * (J - 1))) * Real.exp (-(ε * n)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]
    have := Real.exp_pos (-(ε * n))
    nlinarith
  have hGc : Continuous fun y : ℝ => ∫ x in (0:ℝ)..1, g (x + y * I) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
  have hLc : Continuous fun y : ℝ => ∫ x in (0:ℝ)..1, ‖Dw u (x + y * I)‖ := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
  -- bounds for the derivatives
  have hDb : ∀ w : ℂ, N < w.im → ‖Db u w‖ ≤ ‖Dw u w‖ := by
    intro w hw
    rw [heq w hw, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((B.bound w).trans B.k_lt.le)
  have hd : ∀ (w v : ℂ), N < w.im → ‖v‖ = 1 → ‖fderiv ℝ u w v‖ ≤ 2 * ‖Dw u w‖ := by
    intro w v hw hv
    rw [fderiv_apply_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, hv]
    linarith [hDb w hw]
  have him : ∀ x y : ℝ, ((x : ℂ) + y * I).im = y := fun x y => by simp
  -- good lines
  have hline : ∀ n : ℕ, ∃ y ∈ Icc (J + n) (J + n + 1),
      ∫ x in (0:ℝ)..1, g (x + y * I) ≤ s n ^ 2 := by
    intro n
    obtain ⟨y, hy, hmin⟩ := (isCompact_Icc (a := J + n) (b := J + n + 1)).exists_isMinOn
      ⟨J + n, by simp⟩ hGc.continuousOn
    refine ⟨y, hy, le_trans ?_ (hbox n (J + n + 1) (by linarith))⟩
    have h1 : ∫ _ in (J + n)..(J + n + 1), (∫ x in (0:ℝ)..1, g (x + y * I)) ≤
        ∫ t in (J + n)..(J + n + 1), ∫ x in (0:ℝ)..1, g (x + t * I) :=
      intervalIntegral.integral_mono_on (by linarith) (by simp)
        (hGc.intervalIntegrable _ _) fun t ht => hmin ht
    simpa using h1
  choose Yn hY hYg using hline
  have hYN : ∀ n, N < Yn n := fun n => by
    have : (0:ℝ) ≤ n := n.cast_nonneg
    linarith [(hY n).1]
  set c : ℕ → ℂ := fun n => u (Yn n * I) with hc
  -- oscillation on good lines
  have hosc01 : ∀ (n : ℕ) (x : ℝ), x ∈ Icc (0:ℝ) 1 → ‖u (x + Yn n * I) - c n‖ ≤ 2 * s n := by
    intro n x hx
    have hc1 : Continuous fun x : ℝ => fderiv ℝ u (x + Yn n * I) 1 :=
      (continuous_fderiv_apply' hu 1).continuous.comp (by fun_prop)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_hor hud t (Yn n)) (hc1.intervalIntegrable 0 x)
    simp only [ofReal_zero, zero_add] at h1
    rw [hc, ← h1]
    have h2 : ‖∫ t in (0:ℝ)..x, fderiv ℝ u (t + Yn n * I) 1‖ ≤
        ∫ t in (0:ℝ)..1, 2 * ‖Dw u (t + Yn n * I)‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
      refine (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hc1.norm.intervalIntegrable _ _)).trans ?_
      exact intervalIntegral.integral_mono_on zero_le_one (hc1.norm.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun t _ => hd _ _ (by rw [him]; exact hYN n) norm_one
    refine h2.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have h3 : ∫ t in (0:ℝ)..1, ‖Dw u (t + Yn n * I)‖ ≤
        ∫ t in (0:ℝ)..1, (g (t + Yn n * I) / s n + s n) / 2 :=
      intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => amgm (hs0 n) _
    have h4 : ∫ t in (0:ℝ)..1, (g (t + Yn n * I) / s n + s n) / 2 =
        ((∫ t in (0:ℝ)..1, g (t + Yn n * I)) / s n + s n) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
        intervalIntegral.integral_div]
      · simp
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    have h5 : (∫ t in (0:ℝ)..1, g (t + Yn n * I)) / s n ≤ s n := by
      rw [div_le_iff₀ (hs0 n), ← sq]; exact hYg n
    linarith
  have hosc : ∀ (n : ℕ) (w : ℂ), w.im = Yn n → ‖u w - c n‖ ≤ 2 * s n := by
    intro n w hw
    rw [← per_fold hp w]
    have h1 : fold w = ((fold w).re : ℂ) + Yn n * I := by
      rw [← hw, ← fold_im w, re_add_im]
    rw [h1]
    exact hosc01 n _ ⟨(fold_mem w).1, (fold_mem w).2.le⟩
  -- comparison of consecutive lines
  have hstep : ∀ n : ℕ, ‖c n - c (n + 1)‖ ≤ 8 * s n := by
    intro n
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    have a1 := hY n
    have a2 := hY (n + 1)
    push_cast at a2
    have hle : Yn n ≤ Yn (n + 1) := by linarith [a1.2, a2.1]
    -- integral over the box of `‖∂u‖`
    have hb1 : ∫ y in (J + n)..(J + n + 2), ∫ x in (0:ℝ)..1, ‖Dw u (x + y * I)‖ ≤ 2 * s n := by
      have h1 : ∫ y in (J + n)..(J + n + 2), ∫ x in (0:ℝ)..1, ‖Dw u (x + y * I)‖ ≤
          ∫ y in (J + n)..(J + n + 2), ((∫ x in (0:ℝ)..1, g (x + y * I)) / s n + s n) / 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) (hLc.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun y _ => ?_
        have h4 : ∫ t in (0:ℝ)..1, (g (t + y * I) / s n + s n) / 2 =
            ((∫ t in (0:ℝ)..1, g (t + y * I)) / s n + s n) / 2 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
            intervalIntegral.integral_div]
          · simp
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
        rw [← h4]
        exact intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => amgm (hs0 n) _
      have h2 : ∫ y in (J + n)..(J + n + 2), ((∫ x in (0:ℝ)..1, g (x + y * I)) / s n + s n) / 2 =
          ((∫ y in (J + n)..(J + n + 2), ∫ x in (0:ℝ)..1, g (x + y * I)) / s n + 2 * s n) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
          intervalIntegral.integral_div]
        · simp
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      have h3 : (∫ y in (J + n)..(J + n + 2), ∫ x in (0:ℝ)..1, g (x + y * I)) / s n ≤ s n := by
        rw [div_le_iff₀ (hs0 n), ← sq]; exact hbox n _ (by linarith)
      have := hs0 n
      linarith
    have hswap : ∫ y in (J + n)..(J + n + 2), ∫ x in (0:ℝ)..1, ‖Dw u (x + y * I)‖ =
        ∫ x in (0:ℝ)..1, ∫ y in (J + n)..(J + n + 2), ‖Dw u (x + y * I)‖ := by
      apply intervalIntegral_intervalIntegral_swap
      have hc2 : Continuous (Function.uncurry fun y x : ℝ => ‖Dw u (x + y * I)‖) := by
        unfold Function.uncurry; fun_prop
      have h1 : IntegrableOn (Function.uncurry fun y x : ℝ => ‖Dw u (x + y * I)‖)
          (uIcc (J + n) (J + n + 2) ×ˢ uIcc (0:ℝ) 1) (volume : Measure (ℝ × ℝ)) :=
        hc2.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      have h2 := h1.mono_set (Set.prod_mono (uIoc_subset_uIcc (a := J + n) (b := J + n + 2))
        (uIoc_subset_uIcc (a := (0:ℝ)) (b := 1)))
      exact h2
    have hHc : Continuous fun x : ℝ => ∫ y in (J + n)..(J + n + 2), ‖Dw u (x + y * I)‖ := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop)
    obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
      ⟨0, by simp⟩ hHc.continuousOn
    have hxs : ∫ y in (J + n)..(J + n + 2), ‖Dw u (x + y * I)‖ ≤ 2 * s n := by
      rw [hswap] at hb1
      refine le_trans ?_ hb1
      have h1 : ∫ _ in (0:ℝ)..1, (∫ y in (J + n)..(J + n + 2), ‖Dw u (x + y * I)‖) ≤
          ∫ t in (0:ℝ)..1, ∫ y in (J + n)..(J + n + 2), ‖Dw u (t + y * I)‖ :=
        intervalIntegral.integral_mono_on zero_le_one (by simp)
          (hHc.intervalIntegrable _ _) fun t ht => hmin ht
      simpa using h1
    have hc1 : Continuous fun y : ℝ => fderiv ℝ u (x + y * I) I :=
      (continuous_fderiv_apply' hu I).continuous.comp (by fun_prop)
    have hdiff : ‖u (x + Yn (n + 1) * I) - u (x + Yn n * I)‖ ≤ 4 * s n := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_ver hud x t) (hc1.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
      have h2 : ∫ y in (Yn n)..(Yn (n + 1)), ‖fderiv ℝ u (x + y * I) I‖ ≤
          ∫ y in (Yn n)..(Yn (n + 1)), 2 * ‖Dw u (x + y * I)‖ :=
        intervalIntegral.integral_mono_on hle (hc1.norm.intervalIntegrable _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun t ht => hd _ _ (by rw [him]; exact (hYN n).trans_le ht.1) norm_I
      have h3 : ∫ y in (Yn n)..(Yn (n + 1)), 2 * ‖Dw u (x + y * I)‖ ≤
          ∫ y in (J + n)..(J + n + 2), 2 * ‖Dw u (x + y * I)‖ :=
        intervalIntegral.integral_mono_interval a1.1 hle (by linarith [a2.2])
          (Eventually.of_forall fun _ => by positivity)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_const_mul (a := J + n)] at h3
      linarith
    have b1 := hosc01 n x hx
    have b2 := hosc01 (n + 1) x hx
    have b3 := hanti n
    calc ‖c n - c (n + 1)‖ = ‖-(u (x + Yn n * I) - c n) - (u (x + Yn (n + 1) * I) - u (x + Yn n * I))
          + (u (x + Yn (n + 1) * I) - c (n + 1))‖ := by congr 1; ring
      _ ≤ ‖u (x + Yn n * I) - c n‖ + ‖u (x + Yn (n + 1) * I) - u (x + Yn n * I)‖ +
          ‖u (x + Yn (n + 1) * I) - c (n + 1)‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
        rw [norm_neg]
      _ ≤ 8 * s n := by linarith
  have hgeo : ∀ n, dist (c n) (c (n + 1)) ≤ 8 * Real.sqrt K * r ^ n := fun n => by
    rw [dist_eq_norm]; refine (hstep n).trans (le_of_eq ?_); simp only [hs]; ring
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hgeo)
  have hcA : ∀ n, ‖c n - A‖ ≤ 8 * s n / (1 - r) := fun n => by
    have := dist_le_of_le_geometric_of_tendsto r _ hr1 hgeo hA n
    rw [dist_eq_norm] at this
    refine this.trans (le_of_eq ?_); simp only [hs]; ring
  refine ⟨A, fun δ hδ => ?_⟩
  -- the bound between the lines
  set C := 18 + 8 / (1 - r) with hC
  have h1r : 0 < 1 - r := by linarith
  have hC0 : 0 < C := by positivity
  have hbd : ∀ (n : ℕ) (w : ℂ), Yn n ≤ w.im → w.im ≤ Yn (n + 2) → ‖u w - A‖ ≤ C * s n := by
    intro n w h1 h2
    have hlt : Yn n < Yn (n + 2) := by
      have a1 := (hY n).2
      have a2 := (hY (n + 2)).1
      push_cast at a2; linarith
    have hm := B.max_principle (hsol.sub_const hOo (c n)) hOo (fun w => by simp only [hp]) hlt
      (fun w h _ => (hYN n).trans_le h) (M := 18 * s n) (fun w hw => ?_) w h1 h2
    · have := hcA n
      calc ‖u w - A‖ = ‖(u w - c n) + (c n - A)‖ := by congr 1; ring
        _ ≤ 18 * s n + 8 * s n / (1 - r) := (norm_add_le _ _).trans (add_le_add hm this)
        _ = C * s n := by rw [hC]; ring
    · have h3 := hs0 n
      rcases hw with hw | hw
      · exact (hosc n w hw).trans (by linarith)
      · have b1 := hosc (n + 2) w hw
        have b2 := hstep n
        have b3 := hstep (n + 1)
        have b4 := hanti n
        have b5 := hanti (n + 1)
        calc ‖u w - c n‖ = ‖(u w - c (n + 2)) - (c (n + 1) - c (n + 1 + 1)) - (c n - c (n + 1))‖ := by
              congr 1; ring
          _ ≤ ‖u w - c (n + 2)‖ + ‖c (n + 1) - c (n + 1 + 1)‖ + ‖c n - c (n + 1)‖ :=
              (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
          _ ≤ 18 * s n := by
              have b5' : s (n + 2) ≤ s (n + 1) := b5
              linarith
  have hlim : Tendsto (fun n => C * s n) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (Real.sqrt K)).const_mul C
    simpa [hs] using this
  obtain ⟨n₀, hn₀⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨J + n₀ + 1, fun w hw => ?_⟩
  obtain ⟨n, hn, h1, h2⟩ : ∃ n : ℕ, n₀ ≤ n ∧ J + n + 1 ≤ w.im ∧ w.im ≤ J + n + 2 := by
    have h0 : 0 ≤ w.im - J - 1 := by
      have : (0:ℝ) ≤ n₀ := n₀.cast_nonneg
      linarith
    refine ⟨⌊w.im - J - 1⌋₊, Nat.le_floor (by linarith), ?_, ?_⟩
    · linarith [Nat.floor_le h0]
    · linarith [Nat.lt_floor_add_one (w.im - J - 1)]
  have a1 := (hY n).2
  have a2 := (hY (n + 2)).1
  push_cast at a2
  exact (hbd n w (by linarith) (by linarith)).trans_lt (hn₀ n hn)

/-! ### Reflection -/

lemma wirtinger_conj {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f (conj w)) :
    Dw (fun z => conj (f (conj z))) w = conj (Dw f (conj w)) ∧
    Db (fun z => conj (f (conj z))) w = conj (Db f (conj w)) := by
  have h1 : HasFDerivAt (fun z : ℂ => conj z) (conjCLE : ℂ →L[ℝ] ℂ) w := conjCLE.hasFDerivAt
  have h2 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w ((hasFDerivAt_lin hf).comp w h1)
  have h3 : lin (conj (Dw f (conj w))) (conj (Db f (conj w))) = (conjCLE : ℂ →L[ℝ] ℂ) ∘L
      (lin (Dw f (conj w)) (Db f (conj w)) ∘L (conjCLE : ℂ →L[ℝ] ℂ)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [lin]
  exact HasFDerivAt.wirtinger (h3 ▸ h2)

lemma Beltrami.conj (B : Beltrami μ k) : Beltrami (fun w => conj (μ (conj w))) k where
  per w := by simp [B.per]
  cont := continuous_conj.comp (B.cont.comp continuous_conj)
  k_nonneg := B.k_nonneg
  k_lt := B.k_lt
  bound w := by rw [RCLike.norm_conj]; exact B.bound _
  chart z := by
    obtain ⟨O, hO, hz, H, hH, hHe⟩ := B.chart (conj z)
    refine ⟨(fun w => conj w) ⁻¹' O, hO.preimage continuous_conj, hz,
      fun w => conj (H (conj w)), ?_, fun w hw => ?_⟩
    · exact conjCLE.contDiff.comp_contDiffOn
        (hH.comp conjCLE.contDiff.contDiffOn fun w hw => hw)
    · have := wirtinger_conj (w := w)
        ((hH.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp))
      rw [this.1, this.2, (hHe _ hw).2, map_mul]
      exact ⟨by simpa using (hHe _ hw).1, rfl⟩

theorem Beltrami.limit_bot (B : Beltrami μ k) {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hp : ∀ w, u (w + 1) = u w) {N : ℝ} (heq : ∀ w : ℂ, w.im < -N → Db u w = μ w * Dw u w)
    {ε : ℝ} (hε : 0 < ε)
    (hE : IntegrableOn (fun w : ℂ => Real.cosh (ε * w.im) * ‖Dw u w‖ ^ 2) S) :
    ∃ A, ∀ δ > 0, ∃ Y : ℝ, ∀ w : ℂ, w.im ≤ -Y → ‖u w - A‖ < δ := by
  have hud := hu.differentiable (by simp)
  have hD := fun w : ℂ => wirtinger_conj (f := u) (w := w) (hud _)
  obtain ⟨A, hA⟩ := B.conj.limit_top (u := fun w => conj (u (conj w))) (N := N) (ε := ε)
    (conjCLE.contDiff.comp (hu.comp conjCLE.contDiff)) (fun w => by simp [hp])
    (fun w hw => by
      rw [(hD w).1, (hD w).2, heq _ (by simpa using hw), map_mul]) hε (by
    simp only [(hD _).1, RCLike.norm_conj]
    have h1 : MeasurePreserving (fun z : ℂ => conj z) := conjLIE.measurePreserving
    have h2 : MeasurableEmbedding (fun z : ℂ => conj z) :=
      conjLIE.toHomeomorph.measurableEmbedding
    have h3 := (h1.integrableOn_comp_preimage h2).2 hE
    have h4 : (fun z : ℂ => conj z) ⁻¹' S = S := by ext w; simp [S]
    rw [h4] at h3
    refine h3.congr_fun (fun w _ => ?_) measurableSet_S
    simp)
  refine ⟨conj A, fun δ hδ => ?_⟩
  obtain ⟨Y, hY⟩ := hA δ hδ
  refine ⟨Y, fun w hw => ?_⟩
  have := hY (conj w) (by simp; linarith)
  rw [conj_conj, ← RCLike.norm_conj, map_sub, conj_conj] at this
  exact this

end Shishikura
