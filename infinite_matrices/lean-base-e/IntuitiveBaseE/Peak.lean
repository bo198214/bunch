/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Wide

/-!
# No peak on the circle

If the sequence tends to zero on the core, then also its weighted values on the unit circle,
uniformly: along points `w i` of the circle that converge to a regular point by the limit of the
residual, and along points that converge to `u` by the enlargement there.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

namespace Run
variable {s : WeldSystem} (t : Run s) {b : ℂ} {w : ℕ → ℂ}

private theorem regular_peak (h0 : t.η₀ = 0) (hc : ∀ z ∈ core s, germLim t.l t.f z = 0)
    (hw : ∀ i, ‖w i‖ = 1) (hb : Tendsto w t.l (𝓝 b)) (h1 : b ≠ s.u) (h2 : b ≠ conj s.u) :
    Tendsto (fun i => t.f i (s.X (w i))) t.l (𝓝 0) ∧
      Tendsto (fun i => t.f i (exp (s.X (w i)))) t.l (𝓝 0) := by
  have hb1 : ‖b‖ = 1 := tendsto_nhds_unique hb.norm (by simp [hw])
  have hη : Tendsto (fun i => (t.η i : ℂ)) t.l (𝓝 0) := by
    have h := (continuous_ofReal.tendsto _).comp t.hη
    rwa [h0, ofReal_zero] at h
  have h3 : Tendsto (fun i => t.f i (exp (s.X (w i))) - t.f i (s.X (w i))) t.l (𝓝 0) := by
    have h4 := ((t.res_germ hb1.le h1 h2).tendsto hb).norm
    have h5 : germLim t.l t.res b = 0 := t.C₀_zero hb1.le h1 h2
    rw [h5, norm_zero] at h4
    have h6 : Tendsto (fun i => w i ^ t.n i * t.res i (w i)) t.l (𝓝 0) :=
      squeeze_zero_norm (fun i => by rw [norm_mul, norm_pow, hw i, one_pow, one_mul]) h4
    have h7 := h6.add hη
    rw [add_zero] at h7
    exact h7.congr fun i => by rw [← t.res_eq]; ring
  have core {G : ℂ → ℂ} (hG : ContinuousAt G b) (h : G b ∈ core s) :
      Tendsto (fun i => t.f i (G (w i))) t.l (𝓝 0) := by
    have h4 := (t.core_germ h).tendsto (hG.tendsto.comp hb)
    rwa [hc _ h] at h4
  obtain ⟨hX, ⟨-, h⟩ | ⟨-, h⟩⟩ := contact hb1 h1 h2
  · have h4 := core (G := fun w => exp (s.X w)) hX.cexp.continuousAt h
    refine ⟨?_, h4⟩
    have h5 := h4.sub h3
    rw [sub_zero] at h5
    exact h5.congr fun i => by ring
  · have h4 := core hX.continuousAt h
    refine ⟨h4, ?_⟩
    have h5 := h3.add h4
    rw [add_zero] at h5
    exact h5.congr fun i => by ring

private theorem tip_peak (hw : ∀ i, ‖w i‖ = 1) (hu : ∀ i, w i ≠ s.u)
    (hb : Tendsto w t.l (𝓝 s.u)) :
    Tendsto (fun i => ‖wt s (w i)‖ * ‖t.f i (s.X (w i))‖ ^ 4) t.l (𝓝 0) ∧
      Tendsto (fun i => ‖wt s (w i)‖ * ‖t.f i (exp (s.X (w i)))‖ ^ 4) t.l (𝓝 0) := by
  have hδ := s.charts.lift.pos
  have hδ' := s.charts.lift.lt
  have hup : ∀ᶠ i in (t.l : Filter ℕ), 0 < (w i).im :=
    ((continuous_im.tendsto _).comp hb).eventually (lt_mem_nhds s.height)
  let S : ℕ → ℂ := fun i => weldingMobius s.δ (w i)
  have hS0 : Tendsto S t.l (𝓝 0) := by
    have h := (weldingMobius_analyticAt hδ hδ' s.height.le).continuousAt.tendsto.comp hb
    rwa [weldingMobius_at_unit] at h
  have hSne : ∀ᶠ i in (t.l : Filter ℕ), S i ≠ 0 := hup.mono fun i hi h =>
    hu i ((weldingMobius_eq_zero_iff hδ hδ' hi.le).mp h)
  have hSre (i : ℕ) : S i = ((S i).re : ℂ) := by
    refine (conj_eq_iff_re.mp (conj_eq_iff_im.mpr ?_)).symm
    simp only [S, weldingMobius_im, hw i]; simp
  let a : ℕ → ℝ := fun i => Real.log ‖S i‖
  have ha : Tendsto a t.l atBot := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hS0.norm,
      hSne.mono fun i hi => norm_pos_iff.mpr hi⟩)
  let z : Zoom s := ⟨t, a, ha⟩
  have hcase : ∃ v : ℂ, (v.im = 0 ∨ v.im = Real.pi) ∧ ∀ᶠ i in (t.l : Filter ℕ), z.g.s i v = S i := by
    have h : ∀ᶠ i in (t.l : Filter ℕ), z.g.s i 0 = S i ∨ z.g.s i (Real.pi * I) = S i := by
      filter_upwards [hSne] with i hi
      have h1 : exp (a i : ℂ) = ‖S i‖ := by
        rw [← ofReal_exp, Real.exp_log (norm_pos_iff.mpr hi)]
      have h2 : ‖S i‖ = |(S i).re| := by
        conv_lhs => rw [hSre i]
        rw [norm_real, Real.norm_eq_abs]
      have h3 (v : ℂ) : z.g.s i v = ‖S i‖ * exp v := by
        rw [← h1, ← exp_add]; rfl
      rw [h3, h3, exp_zero, exp_pi_mul_I, h2]
      rcases le_total 0 (S i).re with h | h
      · left; rw [abs_of_nonneg h, mul_one, ← hSre]
      · right; rw [abs_of_nonpos h, ofReal_neg, mul_neg, mul_one, neg_neg, ← hSre]
    rcases Ultrafilter.eventually_or.mp h with h | h
    · exact ⟨0, Or.inl (by simp), h⟩
    · exact ⟨Real.pi * I, Or.inr (by simp), h⟩
  obtain ⟨v, hv, hs⟩ := hcase
  obtain ⟨h1, h2⟩ := z.zoom_zero hv
  have hW : ∀ᶠ i in (t.l : Filter ℕ), z.g.W i v = w i := by
    filter_upwards [hs, hup] with i hi hi'
    have h3 : z.g.W i v = weldingMobius s.δ (S i) := congrArg (weldingMobius s.δ) hi
    rw [h3]
    refine weldingMobius_invol (fun h => ?_) (weldingMobius_ne_conj hδ hδ' hi'.le)
    rw [h, conj_im] at hi'
    linarith [s.height]
  have hv' : v.im ∈ Icc 0 Real.pi := by
    rcases hv with h | h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]
  have key : ∀ᶠ i in (t.l : Filter ℕ), s.X (w i) = z.g.U i v ∧
      exp (s.X (w i)) = z.g.U i (v - fullTurn) ∧ ‖wt s (w i)‖ ≤ 4 * z.σ i ^ 4 := by
    filter_upwards [hW, hs, hSne, prod_at_point (z.g.near_chart v)] with i h3 h4 h5 ⟨h6, h7, h8⟩
    have hx : s.X (w i) = z.g.U i v := by
      rw [← h3]
      exact (h6.x_chart s.charts (by rw [TipZoom.q_im]; exact hv')).trans
        (h7 ⟨by linarith [hv'.1, Real.pi_pos], hv'.2⟩)
    refine ⟨hx, by rw [hx]; exact h8.symm, ?_⟩
    have h9 : ‖wt s (z.g.W i v)‖ = ‖z.g.s i v‖ * ‖z.g.W i v - conj s.u‖ ^ 2 := h6.weight
    rw [h3, h4] at h9
    rw [h9, z.σ_four]
    have h10 : Real.exp (z.a i) = ‖S i‖ := Real.exp_log (norm_pos_iff.mpr h5)
    rw [h10]
    have h11 : ‖w i - conj s.u‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [hw i, norm_conj, s.unit]; norm_num)
    nlinarith [norm_nonneg (S i), norm_nonneg (w i - conj s.u),
      mul_nonneg (norm_nonneg (S i)) (sub_nonneg.mpr h11),
      mul_nonneg (mul_nonneg (norm_nonneg (S i)) (norm_nonneg (w i - conj s.u)))
        (sub_nonneg.mpr h11)]
  have fin {p : ℕ → ℂ} {e : ℕ → ℂ} (hp : Tendsto p t.l (𝓝 0))
      (he : ∀ᶠ i in (t.l : Filter ℕ), p i = z.σ i * e i ∧ ‖wt s (w i)‖ ≤ 4 * z.σ i ^ 4) :
      Tendsto (fun i => ‖wt s (w i)‖ * ‖e i‖ ^ 4) t.l (𝓝 0) := by
    have h3 := (hp.norm.pow 4).const_mul 4
    rw [norm_zero, zero_pow (by norm_num), mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h3
    filter_upwards [he] with i ⟨h4, h5⟩
    rw [h4, norm_mul, norm_real, Real.norm_of_nonneg (z.σ_pos i).le, mul_pow, ← mul_assoc]
    gcongr
  exact ⟨fin h1 (key.mono fun i h => ⟨by rw [h.1]; rfl, h.2.2⟩),
    fin h2 (key.mono fun i h => ⟨by rw [h.2.1]; rfl, h.2.2⟩)⟩

/-- There are no points of the upper half of the circle with weighted values `≥ 1`. -/
theorem no_peak (h0 : t.η₀ = 0) (hc : ∀ z ∈ core s, germLim t.l t.f z = 0)
    (hw : ∀ i, ‖w i‖ = 1) (hi : ∀ i, 0 ≤ (w i).im) :
    ¬ ∀ i, 1 ≤ ‖wt s (w i)‖ * ‖t.f i (s.X (w i))‖ ^ 4 ∨
      1 ≤ ‖wt s (w i)‖ * ‖t.f i (exp (s.X (w i)))‖ ^ 4 := by
  intro hp
  obtain ⟨b, hb, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (t.l.map w)
    (le_principal_iff.mpr (mem_map.mpr (univ_mem' fun i => mem_sphere_zero_iff_norm.mpr (hw i))))
  have hlim' : Tendsto w t.l (𝓝 b) := hlim
  have hbi : 0 ≤ b.im := ge_of_tendsto ((continuous_im.tendsto _).comp hlim')
    (Eventually.of_forall hi)
  have hu (i : ℕ) : w i ≠ s.u := by
    intro h
    have h1 := hp i
    rw [h] at h1
    simp only [wt, edgePoly, sub_self, zero_mul, norm_zero] at h1
    norm_num at h1
  have h2 : b ≠ conj s.u := by
    rintro rfl
    rw [conj_im] at hbi
    linarith [s.height]
  have key : Tendsto (fun i => ‖wt s (w i)‖ * ‖t.f i (s.X (w i))‖ ^ 4) t.l (𝓝 0) ∧
      Tendsto (fun i => ‖wt s (w i)‖ * ‖t.f i (exp (s.X (w i)))‖ ^ 4) t.l (𝓝 0) := by
    by_cases h1 : b = s.u
    · subst h1; exact t.tip_peak hw hu hlim'
    · obtain ⟨h3, h4⟩ := t.regular_peak h0 hc hw hlim' h1 h2
      have h5 := (analyticAt_edgePoly s.δ b).continuousAt.norm.tendsto.comp hlim'
      have h6 := h5.mul (h3.norm.pow 4)
      have h7 := h5.mul (h4.norm.pow 4)
      rw [norm_zero, zero_pow (by norm_num), mul_zero] at h6 h7
      exact ⟨h6, h7⟩
  obtain ⟨i, h3, h4⟩ := ((key.1.eventually (gt_mem_nhds one_pos)).and
    (key.2.eventually (gt_mem_nhds one_pos))).exists
  rcases hp i with h | h <;> linarith

end Run
end
end IntuitiveBaseE
