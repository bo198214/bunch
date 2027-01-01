/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Main
import FiniteJulia.Growth.SlowResidual
import FiniteJulia.Growth.BernsteinExterior
import FiniteJulia.Growth.ExponentialAlternative

/-!
# No convergence on the disk of convergence of Kneser's superlogarithm

On the closed disk with the radius `|L|`, where `L` is the upper fixed point of `exp`, the maximum
of the solutions of the intuitive method grows exponentially in `N`.

If the maximum grew more slowly along a subsequence, it would also grow slowly near `L`. Then the
residual `q (exp z) - q z - 1`, which has a zero of order `N` at `0`, would tend to `0` at `L`.
But its value at `L` is `-1`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

variable {s : WeldSystem} {v : ℕ → ℕ}

local notation "L" => upperFixedPoint

/-- The solutions as functions -/
def q (N : ℕ) (z : ℂ) : ℂ := (intPoly N).eval z

theorem q_diff (N : ℕ) : Differentiable ℂ (q N) := (intPoly N).differentiable

theorem one_lt_R : 1 < ‖L‖ := upperFixedPoint_spec.one_lt

/-- A function with a zero of order `n` at `0` -/
theorem zero_order_bound {f g : ℂ → ℂ} {n : ℕ} {ρ B : ℝ} (hρ : 0 < ρ) (hf : Differentiable ℂ f)
    (hg : AnalyticAt ℂ g 0) (he : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z ^ n * g z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ ρ) : ‖f z‖ ≤ (‖z‖ / ρ) ^ n * B := by
  have hm : Tendsto (fun w : ℂ => (ρ : ℂ) * w) (𝓝 0) (𝓝 0) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)
  obtain ⟨c, hc, hw⟩ := exists_div_pow (G := fun w => f (ρ * w)) (n := n)
    (hf.comp (differentiable_id.const_mul _)).diffContOnCl
    ⟨fun w => (ρ : ℂ) ^ n * g (ρ * w), analyticAt_const.mul
      (AnalyticAt.comp (by rwa [mul_zero]) (analyticAt_const.mul analyticAt_id)), by
        filter_upwards [hm.eventually he] with w hw
        rw [hw]; ring⟩
  have h1 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖c w‖ ≤ B := fun w h =>
    norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc (fun v hv => by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv
      have h2 := hb (ρ * v) (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le, hv, mul_one])
      have h3 := congrArg norm (hw v)
      rw [norm_mul, norm_pow, hv, one_pow, one_mul] at h3
      rwa [← h3]) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr h)
  have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have hn : ‖z / ρ‖ = ‖z‖ / ρ := by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le]
  have h2 := hw (z / ρ)
  simp only [mul_div_cancel₀ z hρ0] at h2
  rw [h2, norm_mul, norm_pow, hn]
  exact mul_le_mul_of_nonneg_left (h1 _ (by rw [hn]; exact (div_le_one hρ).mpr hz)) (by positivity)

/-- Away from the fixed points the chart is away from the corresponding boundary points. -/
theorem weight_away {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 1)) (hu : G s.u = L)
    (hu' : G (conj s.u) = conj L) {a : ℝ} (ha : ‖L‖ < a) :
    ∃ c > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → a ≤ ‖G w‖ → c ≤ ‖wt s w‖ := by
  have hK : IsCompact {w ∈ closedBall (0 : ℂ) 1 | G w ∈ {z : ℂ | a ≤ ‖z‖}} :=
    (isCompact_closedBall 0 1).of_isClosed_subset
      (hG.preimage_isClosed_of_isClosed isClosed_closedBall
        (isClosed_le continuous_const continuous_norm)) (fun _ h => h.1)
  have hwt : Continuous fun w => ‖wt s w‖ := continuous_iff_continuousAt.mpr fun w =>
    (analyticAt_edgePoly s.δ w).continuousAt.norm
  rcases eq_empty_or_nonempty {w ∈ closedBall (0 : ℂ) 1 | G w ∈ {z : ℂ | a ≤ ‖z‖}} with h | h
  · refine ⟨1, one_pos, fun w hw haw => ?_⟩
    exact absurd (show w ∈ {w ∈ closedBall (0 : ℂ) 1 | G w ∈ {z : ℂ | a ≤ ‖z‖}} from
      ⟨mem_closedBall_zero_iff.mpr hw, haw⟩) (by rw [h]; exact notMem_empty w)
  · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn h hwt.continuousOn
    refine ⟨‖wt s w₀‖, norm_pos_iff.mpr (edgePoly_ne_zero ?_ ?_), fun w hw haw =>
      hmin ⟨mem_closedBall_zero_iff.mpr hw, haw⟩⟩
    · rintro rfl
      have h1 : a ≤ ‖G s.u‖ := hw₀.2
      rw [hu] at h1; linarith
    · rintro rfl
      have h1 : a ≤ ‖G (conj s.u)‖ := hw₀.2
      rw [hu', norm_conj] at h1; linarith

/-- Slow growth on the disk implies slow growth on the whole core and its closure. -/
theorem slow_core (s : WeldSystem) (hs : SlowOn v (q ∘ v) (closedBall 0 ‖L‖)) {M : ℝ} {N₀ : ℕ}
    (hM : ∀ N ≥ N₀, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖q N (s.X w)‖ ^ 4 ≤ M ∧
      ‖wt s w‖ * ‖q N (exp (s.X w))‖ ^ 4 ≤ M) (hv : ∀ n, N₀ ≤ v n) :
    SlowOn v (q ∘ v) (closure (weldingCore s.X)) := by
  have hR : 0 < ‖L‖ := one_pos.trans one_lt_R
  intro c hc
  have hc0 : 0 < c := one_pos.trans hc
  have hsq : 1 < √c := Real.lt_sqrt_of_sq_lt (by rwa [one_pow])
  have hss : √c * √c = c := Real.mul_self_sqrt hc0.le
  obtain ⟨B, hB, hb⟩ := hs (√c) hsq
  have ha : ‖L‖ < √c * ‖L‖ := lt_mul_of_one_lt_left hR hsq
  have hXc := s.charts.inside.continuousOn_ball
  have hXu : s.X s.u = L := s.charts.tip.1
  have hXu' : s.X (conj s.u) = conj L := by rw [X_conj s.unit.le, hXu]
  obtain ⟨c₁, hc₁, h1⟩ := weight_away hXc hXu hXu' ha
  obtain ⟨c₂, hc₂, h2⟩ := weight_away (G := fun w => exp (s.X w)) (s := s) hXc.cexp
    (by simp only []; rw [hXu, upperFixedPoint_spec.fixed])
    (by simp only []; rw [hXu', exp_conj, upperFixedPoint_spec.fixed]) ha
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ _).trans (hM N₀ le_rfl 0 (by simp)).1
  let D := B + (1 + M / c₁) + (1 + M / c₂)
  have hD1 : B ≤ D := by
    have h3 : 0 ≤ M / c₁ := by positivity
    have h4 : 0 ≤ M / c₂ := by positivity
    simp only [D]; linarith
  have hD2 : 1 + M / c₁ ≤ D := by
    have h4 : 0 ≤ M / c₂ := by positivity
    simp only [D]; linarith
  have hD3 : 1 + M / c₂ ≤ D := by
    have h3 : 0 ≤ M / c₁ := by positivity
    simp only [D]; linarith
  have hD : 0 < D := hB.trans_le hD1
  refine ⟨D, hD, fun n z hz => ?_⟩
  have hp1 : 1 ≤ c ^ v n := one_le_pow₀ hc.le
  have hdisk (z : ℂ) (hz : ‖z‖ ≤ √c * ‖L‖) : ‖q (v n) z‖ ≤ D * c ^ v n := by
    have h3 : ‖q (v n) z‖ ≤ B * c ^ v n := by
      rcases le_total ‖z‖ ‖L‖ with h | h
      · refine (hb n z (mem_closedBall_zero_iff.mpr h)).trans ?_
        have : √c ≤ c := by nlinarith
        gcongr
      · have hb' (z : ℂ) (hz : ‖z‖ ≤ ‖L‖) : ‖(intPoly (v n)).eval z‖ ≤ B * √c ^ v n :=
          hb n z (mem_closedBall_zero_iff.mpr hz)
        have h4 := polynomial_growth_exterior (intPoly_deg _) hR hb' h
        have h5 : (‖z‖ / ‖L‖) ^ v n ≤ √c ^ v n :=
          pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hR).mpr hz) _
        calc ‖q (v n) z‖ ≤ (‖z‖ / ‖L‖) ^ v n * (B * √c ^ v n) := h4
          _ ≤ √c ^ v n * (B * √c ^ v n) := mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = B * c ^ v n := by nth_rw 3 [← hss]; rw [mul_pow]; ring
    exact h3.trans (by gcongr)
  have hcl : IsClosed {z | ‖q (v n) z‖ ≤ D * c ^ v n} :=
    isClosed_le (q_diff _).continuous.norm continuous_const
  refine closure_minimal (fun z hz => ?_) hcl hz
  change ‖q (v n) z‖ ≤ _
  by_cases hzn : ‖z‖ ≤ √c * ‖L‖
  · exact hdisk z hzn
  push_neg at hzn
  have hfin {x : ℝ} (hx : x ≤ D) : x ≤ D * c ^ v n := hx.trans (le_mul_of_one_le_right hD.le hp1)
  rcases hz with (hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · exact hdisk z ((mem_ball_zero_iff.mp hz).le.trans ha.le)
  · have hw' := (mem_ball_zero_iff.mp hw).le
    exact hfin ((le_of_wt hc₁ (h1 w hw' hzn.le) (hM _ (hv n) w hw').1).trans hD2)
  · have hw' := (mem_ball_zero_iff.mp hw).le
    exact hfin ((le_of_wt hc₂ (h2 w hw' hzn.le) (hM _ (hv n) w hw').2).trans hD3)

/-- Slow growth near the disk and near the fixed point is impossible. -/
theorem no_slow_near (hv : StrictMono v) (hsol : ∀ n, IsIntuitive (v n) (intPoly (v n))) {r : ℝ}
    (hr : 0 < r) (hs : SlowOn v (q ∘ v) (ball 0 ‖L‖ ∪ ball L r)) : False := by
  have hR : 0 < ‖L‖ := one_pos.trans one_lt_R
  let V := ball (0 : ℂ) ‖L‖ ∪ ball L r
  let W := V ∩ exp ⁻¹' V
  have hW : IsOpen W := by
    have hV : IsOpen V := isOpen_ball.union isOpen_ball
    exact hV.inter (hV.preimage continuous_exp)
  let f (n : ℕ) (z : ℂ) : ℂ := q (v n) (exp z) - q (v n) z - 1
  have hfd (n : ℕ) : Differentiable ℂ (f n) :=
    (((q_diff _).comp differentiable_exp).sub (q_diff _)).sub_const _
  have hf : SlowOn v f W := by
    intro c hc
    obtain ⟨B, hB, hb⟩ := hs c hc
    refine ⟨2 * B + 1, by linarith, fun n z hz => ?_⟩
    have h1 : 1 ≤ c ^ v n := one_le_pow₀ hc.le
    have h2 := hb n _ hz.1
    have h3 := hb n _ hz.2
    calc ‖f n z‖ ≤ ‖q (v n) (exp z)‖ + ‖q (v n) z‖ + ‖(1 : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ B * c ^ v n + B * c ^ v n + c ^ v n := by
          rw [norm_one]; exact add_le_add (add_le_add h3 h2) h1
      _ = _ := by ring
  have hL : upperFixedPoint ∈ V := Or.inr (mem_ball_self hr)
  have hLW : upperFixedPoint ∈ W := ⟨hL, by
    rw [mem_preimage, upperFixedPoint_spec.fixed]; exact hL⟩
  have hseg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (t : ℂ) * L ∈ W := by
    rcases eq_or_lt_of_le h1 with rfl | h1
    · rwa [ofReal_one, one_mul]
    · refine ⟨Or.inl ?_, Or.inl ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg h0]
        exact mul_lt_of_lt_one_left hR h1
      · have h2 : ‖L‖ = Real.exp (upperFixedPoint).re := by
          rw [← norm_exp, upperFixedPoint_spec.fixed]
        have h3 : 0 < (upperFixedPoint).re := by
          have h := one_lt_R
          rwa [h2, Real.one_lt_exp_iff] at h
        rw [mem_ball_zero_iff, norm_exp, re_ofReal_mul, h2, Real.exp_lt_exp]
        exact mul_lt_of_lt_one_left h3 h1
  have h0W : (0 : ℂ) ∈ W := by simpa using hseg 0 le_rfl zero_le_one
  let U := connectedComponentIn W 0
  have hLU : upperFixedPoint ∈ U := by
    have hpre : IsPreconnected ((fun t : ℝ => (t : ℂ) * L) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (by fun_prop)
    exact hpre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht.1 ht.2) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hfast : FastAt v f 0 := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds h0W)
    obtain ⟨B, hB, hb⟩ := hf 2 one_lt_two
    refine ⟨ρ / 4, B, 1 / 2, by positivity, hB.le, by norm_num, by norm_num, fun n z hz => ?_⟩
    have hz' : ‖z‖ ≤ ρ / 4 := mem_closedBall_zero_iff.mp hz
    obtain ⟨g, hg, he⟩ := Approx.factor (hsol n)
    have h1 := zero_order_bound hρ (hfd n) hg he
      (fun z hz => hb n z (hball (mem_closedBall_zero_iff.mpr hz))) (z := z) (by linarith)
    calc ‖f n z‖ ≤ (‖z‖ / ρ) ^ v n * (B * 2 ^ v n) := h1
      _ ≤ (1 / 4) ^ v n * (B * 2 ^ v n) := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
          rw [div_le_iff₀ hρ]; linarith
      _ = B * (1 / 2) ^ v n := by
          rw [show (1 / 2 : ℝ) = 1 / 4 * 2 by norm_num, mul_pow]; ring
  have h1 := (geometric_propagation hW.connectedComponentIn isPreconnected_connectedComponentIn
    (fun n z _ => (hfd n).analyticAt z)
    (fun K _ hK => hf.mono (hK.trans (connectedComponentIn_subset _ _)))
    (mem_connectedComponentIn h0W) hfast _ hLU).tendsto hv
  have h2 : ∀ n, f n L = -1 := fun n => by
    simp only [f, upperFixedPoint_spec.fixed]; ring
  simp only [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at h3

theorem no_slow (hv : StrictMono v) : ¬ SlowOn v (q ∘ v) (closedBall 0 ‖L‖) := by
  intro hs
  obtain ⟨s, -⟩ := Preprint.geometry
  obtain ⟨M, N₀, h⟩ := exists_solution_bound s
  -- drop the first members of the sequence
  let u (n : ℕ) := v (n + N₀)
  have hu : StrictMono u := fun a b hab => hv (by omega)
  have hge (n : ℕ) : N₀ ≤ u n := (Nat.le_add_left _ _).trans (hv.id_le _)
  have hsu : SlowOn u (q ∘ u) (closedBall 0 ‖L‖) := fun c hc => by
    obtain ⟨C, hC, hb⟩ := hs c hc
    exact ⟨C, hC, fun n => hb (n + N₀)⟩
  have hcore := slow_core s hsu (fun N hN => (h N hN).2.2.2) hge
  obtain ⟨r, hr, hsub⟩ := s.strip.chart_around s.charts
  refine no_slow_near hu (fun n => (h _ (hge n)).2.1) hr (v := u) ?_
  refine (hsu.mono ball_subset_closedBall).union fun c hc => ?_
  obtain ⟨C, hC, hb⟩ := hcore c hc
  refine ⟨C, hC, fun n z hz => ?_⟩
  exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball (q_diff _).diffContOnCl
    (fun y hy => hb n y (hsub (by rwa [frontier_ball _ hr.ne'] at hy))) (subset_closure hz)

/-- **Divergence.** On the closed disk of convergence of Kneser's superlogarithm, the maximum of
the solutions of the intuitive method grows at least exponentially in the size of the system. -/
theorem intuitive_exponential_growth : ∃ c : ℝ, 1 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∃ z ∈ closedBall (0 : ℂ) ‖L‖, c ^ N < ‖(intPoly N).eval z‖ :=
  exponential_alternative (f := q) fun _ hv => no_slow hv

/-- **No convergence on the open disk.** No subsequence of the solutions converges locally
uniformly on the open disk of convergence of Kneser's superlogarithm, whatever the limit is. -/
theorem intuitive_not_tendsto {v : ℕ → ℕ} (hv : StrictMono v) (f : ℂ → ℂ) :
    ¬ TendstoLocallyUniformlyOn (fun n z => (intPoly (v n)).eval z) f atTop (ball 0 ‖L‖) := by
  intro h
  have hR : 0 < ‖L‖ := one_pos.trans one_lt_R
  obtain ⟨c, hc, hev⟩ := intuitive_exponential_growth
  -- a slightly smaller disk
  have hc0 : 0 < c := one_pos.trans hc
  have hsq : 1 < √c := Real.lt_sqrt_of_sq_lt (by rwa [one_pow])
  have hss : √c * √c = c := Real.mul_self_sqrt hc0.le
  let a := ‖L‖ / √c
  have ha : 0 < a := div_pos hR (one_pos.trans hsq)
  have haL : a < ‖L‖ := div_lt_self hR hsq
  have hsub : closedBall (0 : ℂ) a ⊆ ball 0 ‖L‖ := closedBall_subset_ball haL
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h _ hsub
    (isCompact_closedBall 0 a)
  have hfc : ContinuousOn f (closedBall 0 a) := hu.continuousOn
    (Eventually.of_forall fun n => (intPoly _).continuous.continuousOn)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) a).exists_bound_of_continuousOn hfc
  have h1 := Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos
  have h2 : Tendsto (fun n => √c ^ v n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsq).comp hv.tendsto_atTop
  obtain ⟨n, h3, h4, z, hz, h5⟩ := (h1.and ((h2.eventually_ge_atTop (B + 1)).and
    (hv.tendsto_atTop.eventually hev))).exists
  have hb (y : ℂ) (hy : ‖y‖ ≤ a) : ‖(intPoly (v n)).eval y‖ ≤ B + 1 := by
    have hy' := mem_closedBall_zero_iff.mpr hy
    have h6 := h3 y hy'
    rw [dist_comm, dist_eq_norm] at h6
    have h7 := norm_add_le ((intPoly (v n)).eval y - f y) (f y)
    rw [sub_add_cancel] at h7
    linarith [hB y hy']
  have hB0 : 0 ≤ B + 1 := (norm_nonneg _).trans (hb 0 (by rw [norm_zero]; exact ha.le))
  have h6 : ‖(intPoly (v n)).eval z‖ ≤ √c ^ v n * (B + 1) := by
    rcases le_total ‖z‖ a with h | h
    · exact (hb z h).trans (le_mul_of_one_le_left hB0 (one_le_pow₀ hsq.le))
    · refine (polynomial_growth_exterior (intPoly_deg _) ha hb h).trans ?_
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hB0
      rw [div_le_iff₀ ha]
      simp only [a]
      rw [mul_div_cancel₀ _ (one_pos.trans hsq).ne']
      exact mem_closedBall_zero_iff.mp hz
  have h7 : √c ^ v n * (B + 1) ≤ c ^ v n := by
    nth_rw 2 [← hss]
    rw [mul_pow]
    gcongr
  linarith

end
end IntuitiveBaseE
