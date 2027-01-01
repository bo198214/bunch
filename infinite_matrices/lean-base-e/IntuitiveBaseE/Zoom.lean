/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Seam
import IntuitiveBaseE.Flat

/-!
# Enlargement at the fixed point

Near `u` we use the variable `ζ = log W(w) - a i` with a sequence `a i → -∞`. The change of
variables is the one of Unal's `TipZoom`. The functions of this file are
`P i ζ = e^(a i / 4) f i (X w)`, its companion `P i (ζ - 2πi)` for `exp (X w)`, the quotients
`C i`, `H i` by `w ^ n i` and the function `Q i` with the period `K`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

variable {s : WeldSystem}

theorem exists_tipForm (s : WeldSystem) : Nonempty (TipForm (stripLift upperFixedPoint s.F)) :=
  s.strip.tipForm

/-- The change of variables near `u`, as a `TipZoom`. The sequence `B` has no meaning here. -/
def geo (t : Run s) (a : ℕ → ℝ) (ha : Tendsto a t.l atBot) : TipZoom where
  l := t.l
  δ := s.δ
  Z := stripLift upperFixedPoint s.F
  X := s.X
  Y := s.Y
  n := t.n
  B := fun i => (s.charts.uniform_edge_bound s.strip).choose * (t.n i + 1)
  a := a
  edge := by
    obtain ⟨hB, hb⟩ := (s.charts.uniform_edge_bound s.strip).choose_spec
    set B := (s.charts.uniform_edge_bound s.strip).choose
    refine edge_normalization_of_weight s.charts (s.charts.regular s.strip)
      (s.charts.strict_match_circle s.strip) t.hn ?_ fun i w hw => ?_
    · exact (((tendsto_natCast_atTop_atTop (R := ℝ)).comp t.hn).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop hB
    · have h (z : ℂ) : ‖z / ((B * (t.n i + 1) : ℝ) : ℂ)‖ ≤ ‖z / (B : ℂ)‖ := by
        rw [norm_div, norm_div, norm_real, norm_real, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg hB.le]
        gcongr
        exact le_mul_of_one_le_right hB.le (by simp)
      exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h _) 2)
          (norm_nonneg _)).trans (hb (t.n i) w hw).1,
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h _) 2)
          (norm_nonneg _)).trans (hb (t.n i) w hw).2⟩
  d := (exists_tipForm s).some
  left := ha

/-- Two sequences that differ by a small change of the variable have the same limit. -/
theorem germ_shift {l : Ultrafilter ℕ} {F G : ℕ → ℂ → ℂ} {e : ℕ × ℂ → ℂ} {v : ℂ}
    (he : Tendsto e ((l : Filter ℕ) ×ˢ 𝓝 v) (𝓝 0))
    (h : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 v, G p.1 p.2 = F p.1 (p.2 + e p))
    (hd : ∀ᶠ p in (l : Filter ℕ) ×ˢ 𝓝 v, DifferentiableAt ℂ (G p.1) p.2)
    (hF : GermBound l F v) : GermBound l G v ∧ germLim l G v = germLim l F v := by
  have ht : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + e p)) ((l : Filter ℕ) ×ˢ 𝓝 v)
      ((l : Filter ℕ) ×ˢ 𝓝 v) := by
    have h1 := (tendsto_snd (f := (l : Filter ℕ)) (g := 𝓝 v)).add he
    rw [add_zero] at h1
    exact tendsto_fst.prodMk h1
  obtain ⟨C, hC⟩ := hF.prod_bound
  have hG : GermBound l G v := GermBound.of_prod hd (C := C) (by
    filter_upwards [h, ht.eventually hC] with p h1 h2
    rwa [h1])
  refine ⟨hG, tendsto_nhds_unique hG.tendsto_const ?_⟩
  have h3 : Tendsto (fun i => v + e (i, v)) (l : Filter ℕ) (𝓝 v) := by
    have := (tendsto_const_nhds (x := v)).add (he.comp (tendsto_id.prodMk tendsto_const_nhds))
    rwa [add_zero] at this
  exact (hF.tendsto h3).congr' ((prod_at_point h).mono fun i hi => hi.symm)

/-- The envelope -/
def env (K : ℝ) (v : ℂ) : ℝ := K * Real.exp (-v.re / 4)

theorem env_cont (K : ℝ) : Continuous (env K) := by unfold env; fun_prop

theorem env_conj (K : ℝ) (v : ℂ) : env K (conj v) = env K v := by rw [env, env, conj_re]

theorem env_nonneg {K : ℝ} (hK : 0 ≤ K) (v : ℂ) : 0 ≤ env K v := by unfold env; positivity

/-- The data of the enlargement -/
structure Zoom (s : WeldSystem) where
  t : Run s
  a : ℕ → ℝ
  ha : Tendsto a t.l atBot

namespace Zoom
variable (z : Zoom s)

abbrev g : TipZoom := geo z.t z.a z.ha
abbrev near (v : ℂ) := (z.t.l : Filter ℕ) ×ˢ 𝓝 v

def σ (i : ℕ) : ℝ := Real.exp (z.a i / 4)
def P (i : ℕ) (v : ℂ) : ℂ := z.σ i * z.t.f i (z.g.U i v)
def Q (i : ℕ) (v : ℂ) : ℂ := z.σ i * z.t.f i (z.g.d.flat (z.g.q i v))
def small (i : ℕ) : ℂ := z.σ i * z.t.η i
def C (i : ℕ) (v : ℂ) : ℂ := (P z i (v - fullTurn) - P z i v - small z i) / z.g.power i v
def H (i : ℕ) (v : ℂ) : ℂ := P z i v / z.g.power i v

theorem σ_pos (i : ℕ) : 0 < z.σ i := Real.exp_pos _

theorem σ_four (i : ℕ) : z.σ i ^ 4 = Real.exp (z.a i) := by
  rw [σ, ← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem σ_zero : Tendsto z.σ z.t.l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (z.ha.atBot_div_const (by norm_num))

theorem small_zero : Tendsto z.small z.t.l (𝓝 0) := by
  have h1 := z.σ_zero.mul z.t.hη
  rw [zero_mul] at h1
  have h := (continuous_ofReal.tendsto 0).comp h1
  rw [ofReal_zero] at h
  exact h.congr fun i => by simp [small]

theorem small_le : ∀ᶠ i in z.t.l, ‖z.small i‖ ≤ 1 := by
  have h := z.small_zero.norm
  rw [norm_zero] at h
  exact h.eventually (ge_mem_nhds one_pos)

theorem near_shift (v : ℂ) : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 - fullTurn)) (z.near v)
    (z.near (v - fullTurn)) := tendsto_fst.prodMk (tendsto_snd.sub_const _)

theorem near_shift' (v : ℂ) : Tendsto (fun p : ℕ × ℂ => (p.1, p.2 + fullTurn)) (z.near v)
    (z.near (v + fullTurn)) := tendsto_fst.prodMk (tendsto_snd.add_const _)

/-! ### Regularity -/

theorem P_diff (v : ℂ) : ∀ᶠ p in z.near v, DifferentiableAt ℂ (z.P p.1) p.2 := by
  filter_upwards [z.g.near_U_diff v] with p h
  exact ((z.t.f_diff p.1).differentiableAt.comp _ h).const_mul _

theorem Q_diff (v : ℂ) : ∀ᶠ p in z.near v, DifferentiableAt ℂ (z.Q p.1) p.2 := by
  have h := (z.g.near_power_arg v).mul_const (z.g.d.g 0)
  rw [zero_mul] at h
  filter_upwards [h.eventually z.g.d.hol.eventually_analyticAt] with p h
  have hq : DifferentiableAt ℂ (z.g.q p.1) p.2 := by unfold TipZoom.q; fun_prop
  have h1 : DifferentiableAt ℂ (fun v => exp (tipLambda * z.g.q p.1 v) * z.g.d.g 0) p.2 :=
    (hq.const_mul _).cexp.mul_const _
  exact ((z.t.f_diff p.1).differentiableAt.comp _ (h.differentiableAt.comp p.2 h1)).const_mul _

theorem H_diff (v : ℂ) : ∀ᶠ p in z.near v, DifferentiableAt ℂ (z.H p.1) p.2 := by
  filter_upwards [z.P_diff v, z.g.near_power v] with p h1 h2
  exact h1.div h2.1 h2.2

theorem Ps_diff (v : ℂ) :
    ∀ᶠ p in z.near v, DifferentiableAt ℂ (fun v => z.P p.1 (v - fullTurn)) p.2 := by
  filter_upwards [(z.near_shift v).eventually (z.P_diff _)] with p h
  exact DifferentiableAt.comp (g := z.P p.1) p.2 h (differentiableAt_id.sub_const _)

theorem C_diff (v : ℂ) : ∀ᶠ p in z.near v, DifferentiableAt ℂ (z.C p.1) p.2 := by
  filter_upwards [z.P_diff v, z.Ps_diff v, z.g.near_power v] with p h1 h2 h3
  exact ((h2.sub h1).sub_const _).div h3.1 h3.2

/-! ### `P` and `Q` -/

theorem Q_germ {v : ℂ} (h : GermBound z.t.l z.P v) :
    GermBound z.t.l z.Q v ∧ germLim z.t.l z.Q v = germLim z.t.l z.P v := by
  refine germ_shift (e := fun p => z.g.d.back (z.g.s p.1 p.2)) ?_ ?_ (z.Q_diff v) h
  · have h := z.g.d.back_hol.continuousAt.tendsto.comp (z.g.near_s v)
    rwa [z.g.d.back_zero] at h
  · filter_upwards [(z.g.near_s v).eventually z.g.d.flat_raw] with p h
    rw [Q, h _ rfl, P, TipZoom.U, TipZoom.q, TipZoom.q, add_assoc]

theorem P_germ {v : ℂ} (h : GermBound z.t.l z.Q v) :
    GermBound z.t.l z.P v ∧ germLim z.t.l z.P v = germLim z.t.l z.Q v := by
  refine germ_shift (e := fun p => z.g.d.corr (z.g.s p.1 p.2)) ?_ ?_ (z.P_diff v) h
  · have h := z.g.d.corr_hol.continuousAt.tendsto.comp (z.g.near_s v)
    rwa [z.g.d.corr_zero] at h
  · filter_upwards [(z.g.near_s v).eventually
      (z.g.d.unitHol.continuousAt.eventually_ne z.g.d.unit)] with p h
    rw [P, TipZoom.U, z.g.d.raw_flat h, Q, TipZoom.q, TipZoom.q, add_assoc]
    rfl

theorem Q_periodic (i : ℕ) (v : ℂ) : z.Q i (v + tipPeriod) = z.Q i v := by
  rw [Q, Q, TipZoom.q, TipZoom.q, ← add_assoc, z.g.d.flat_periodic]

theorem germ_translate {F : ℕ → ℂ → ℂ} {l : Ultrafilter ℕ} {v c : ℂ}
    (h : GermBound l F (v + c)) : GermBound l (fun i w => F i (w + c)) v := by
  obtain ⟨r, hr, C, hC⟩ := h
  have hm {w : ℂ} (hw : w ∈ ball v r) : w + c ∈ ball (v + c) r := by
    rw [mem_ball, dist_add_right]; exact hw
  exact ⟨r, hr, C, hC.mono fun i hi => ⟨hi.1.comp (differentiableOn_id.add_const _)
    (fun w hw => hm hw), fun w hw => hi.2 _ (hm hw)⟩⟩

theorem Q_translate {v : ℂ} (h : GermBound z.t.l z.Q (v + tipPeriod)) : GermBound z.t.l z.Q v := by
  have h1 := germ_translate h
  have h2 : (fun i w => z.Q i (w + tipPeriod)) = z.Q := funext fun i => funext fun w =>
    z.Q_periodic i w
  rwa [h2] at h1

theorem Q_translate' {v : ℂ} (h : GermBound z.t.l z.Q (v - tipPeriod)) : GermBound z.t.l z.Q v := by
  have h1 := germ_translate (v := v) (c := -tipPeriod) h
  have h2 : (fun i w => z.Q i (w + -tipPeriod)) = z.Q := funext fun i => funext fun w => by
    rw [← z.Q_periodic i, neg_add_cancel_right]
  rwa [h2] at h1

theorem lim_periodic (v : ℂ) :
    germLim z.t.l z.Q (v + tipPeriod) = germLim z.t.l z.Q v := by
  rw [germLim, germLim]
  simp_rw [z.Q_periodic]

/-! ### Bounds -/

private theorem le_env {x D S e : ℝ} (hS : 0 < S) (hD : 0 ≤ D)
    (h : Real.exp e * S * x ^ 4 ≤ D) : x ≤ (1 + D / S) * Real.exp (-e / 4) := by
  have h1 : x ^ 4 ≤ D / S * Real.exp (-e / 4) ^ 4 := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (-e / 4) = -e by push_cast; ring, Real.exp_neg,
      ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    linarith
  have h2 : D / S ≤ (1 + D / S) ^ 4 := by
    have h3 : 0 ≤ D / S := by positivity
    have h4 : 1 + D / S ≤ (1 + D / S) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h3 : x ^ 4 ≤ ((1 + D / S) * Real.exp (-e / 4)) ^ 4 := by
    rw [mul_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3

theorem C_eq {i : ℕ} {v : ℂ} (h1 : z.g.power i v ≠ 0) (h2 : s.X (z.g.W i v) = z.g.U i v)
    (h3 : z.g.U i (v - fullTurn) = exp (z.g.U i v)) : z.C i v = z.σ i * z.t.res i (z.g.W i v) := by
  have h := z.t.res_eq i (z.g.W i v)
  rw [h2, ← h3] at h
  have h4 : z.g.W i v ^ z.t.n i = z.g.power i v := rfl
  rw [C, div_eq_iff h1, P, P, small]
  rw [h4] at h
  linear_combination (z.σ i : ℂ) * h

/-- The constant of the bounds -/
def K : ℝ := 1 + (4 * z.t.M + z.t.Cr) / tipSep s.δ ^ 2

theorem sep_pos : 0 < tipSep s.δ ^ 2 :=
  pow_pos (tipSep_pos s.charts.lift.pos s.charts.lift.lt) 2

theorem K_nonneg : 0 ≤ z.K := by
  have := z.t.M_nonneg
  have := z.t.Cr_nonneg
  have := sep_pos (s := s)
  rw [K]; positivity

private theorem bound {i : ℕ} {v b : ℂ} {D : ℝ} (hw : TipWindow s.δ (z.g.s i v)) (hD : 0 ≤ D)
    (hD' : D ≤ 4 * z.t.M + z.t.Cr) (hb : ‖wt s (z.g.W i v)‖ * ‖b‖ ^ 4 ≤ D) :
    ‖(z.σ i : ℂ) * b‖ ≤ env z.K v := by
  have hS := sep_pos (s := s)
  have h1 : Real.exp v.re * tipSep s.δ ^ 2 * ‖(z.σ i : ℂ) * b‖ ^ 4 ≤ D := by
    refine le_trans ?_ hb
    have h2 := hw.sep_weight
    have h3 : ‖z.g.s i v‖ = Real.exp (z.a i) * Real.exp v.re := z.g.norm_s i v
    rw [h3] at h2
    rw [norm_mul, mul_pow, norm_real, Real.norm_of_nonneg (z.σ_pos i).le, z.σ_four]
    calc _ = Real.exp (z.a i) * Real.exp v.re * tipSep s.δ ^ 2 * ‖b‖ ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
  refine (le_env hS hD h1).trans ?_
  rw [env, K]
  gcongr

theorem inner (v : ℂ) : ∀ᶠ p in z.near v, p.2.im ∈ Icc 0 Real.pi →
    ‖z.P p.1 p.2‖ ≤ env z.K p.2 ∧ ‖z.P p.1 (p.2 - fullTurn)‖ ≤ env z.K p.2 ∧
      ‖z.C p.1 p.2‖ ≤ env z.K p.2 := by
  have hM := z.t.M_nonneg
  have hC := z.t.Cr_nonneg
  filter_upwards [z.g.near_chart v, z.g.near_power v] with p ⟨hw, h1, h2⟩ h3 hy
  have hx : s.X (z.g.W p.1 p.2) = z.g.U p.1 p.2 :=
    (hw.x_chart s.charts (by rw [TipZoom.q_im]; exact hy)).trans
      (h1 ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
  have hn : ‖z.g.W p.1 p.2‖ ≤ 1 := hw.inside (by rw [TipZoom.q_im]; exact hy)
  have hb := z.t.bd p.1 _ hn
  rw [hx, ← h2] at hb
  refine ⟨z.bound hw hM (by linarith) hb.1, z.bound hw hM (by linarith) hb.2, ?_⟩
  rw [z.C_eq h3.2 hx h2]
  exact z.bound hw hC (by linarith) (z.t.res_bd p.1 hn)

theorem outer (v : ℂ) : ∀ᶠ p in z.near v, p.2.im ∈ Icc (-Real.pi) 0 →
    ‖z.H p.1 p.2‖ ≤ env z.K p.2 ∧ ‖(z.g.power p.1 p.2)⁻¹‖ ≤ 1 := by
  have hM := z.t.M_nonneg
  have hC := z.t.Cr_nonneg
  filter_upwards [z.g.near_chart v] with p ⟨hw, h1, h2⟩ hy
  have hx : s.Y (z.g.W p.1 p.2) = z.g.U p.1 p.2 :=
    (hw.y_chart s.charts (by rw [TipZoom.q_im]; exact hy)).trans
      (h1 ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)
  have hn : 1 ≤ ‖z.g.W p.1 p.2‖ := hw.outside (by rw [TipZoom.q_im]; exact hy)
  constructor
  · have hH : z.H p.1 p.2 = z.σ p.1 * z.t.ext p.1 (z.g.W p.1 p.2) := by
      rw [H, P, Run.ext, hx, mul_div_assoc]; rfl
    rw [hH]
    refine z.bound hw (D := 4 * z.t.M) (by linarith) (by linarith) ((z.t.ext_bd p.1 hn).trans ?_)
    have h4 : ‖z.g.W p.1 p.2‖ ≤ 2 := hw.bound
    nlinarith [norm_nonneg (z.g.W p.1 p.2), mul_nonneg hM (sub_nonneg.mpr h4)]
  · rw [norm_inv, TipZoom.power, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hn)

theorem near_Ioo {a b : ℝ} {v : ℂ} (hv : v.im ∈ Ioo a b) :
    ∀ᶠ p in z.near v, p.2.im ∈ Ioo a b :=
  (tendsto_snd (f := (z.t.l : Filter ℕ)) (g := 𝓝 v)).eventually
    (continuous_im.continuousAt.eventually (isOpen_Ioo.mem_nhds hv))

/-- `P` on the band of the interior chart -/
theorem P_upper {v : ℂ} (hv : v.im ∈ Ioo 0 Real.pi) : GermBound z.t.l z.P v := by
  refine GermBound.of_majorant (z.P_diff v) (env_cont z.K).continuousAt ?_
  filter_upwards [z.inner v, z.near_Ioo hv] with p h1 h2
  exact (h1 ⟨h2.1.le, h2.2.le⟩).1

/-- `P` on the band of the companion -/
theorem P_lower {v : ℂ} (hv : v.im ∈ Ioo (-2 * Real.pi) (-Real.pi)) : GermBound z.t.l z.P v := by
  refine GermBound.of_majorant (z.P_diff v) (env_cont z.K).continuousAt ?_
  filter_upwards [(z.near_shift' v).eventually (z.inner _), z.near_Ioo hv] with p h1 h2
  have h3 := (h1 (by
    simp only [add_im, fullTurn_im]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩)).2.1
  simpa [env] using h3

theorem power_conj {i : ℕ} {v : ℂ} (h : ‖z.g.s i v‖ < 1) :
    z.g.power i v * conj (z.g.power i (conj v)) = 1 := by
  rw [TipZoom.power, TipZoom.power, map_pow, ← mul_pow, TipZoom.W, TipZoom.W, TipZoom.s_conj]
  have h1 : weldingMobius z.g.δ (z.g.s i v) * conj (weldingMobius z.g.δ (conj (z.g.s i v))) = 1 :=
    weldingMobius_reflect _ h
  rw [h1, one_pow]

theorem jump (v : ℂ) : ∀ᶠ p in z.near v, p.2.im ∈ Icc 0 Real.pi →
    ‖z.P p.1 (p.2 - fullTurn) - z.P p.1 p.2 - z.small p.1‖ * ‖z.P p.1 (conj p.2)‖ ≤
      env z.K p.2 ^ 2 := by
  have hc : Tendsto (fun p : ℕ × ℂ => (p.1, conj p.2)) (z.near v) (z.near (conj v)) :=
    tendsto_fst.prodMk ((continuous_conj.tendsto v).comp tendsto_snd)
  filter_upwards [z.inner v, hc.eventually (z.outer _), z.g.near_power v,
    hc.eventually (z.g.near_power _), z.g.near_chart v] with p h1 h2 h3 h4 h5 hy
  have h6 := (h1 hy).2.2
  have h7 := (h2 (by rw [conj_im]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)).1
  simp only at h7 h4
  rw [env_conj] at h7
  have h8 := congrArg norm (z.power_conj h5.1.small)
  rw [norm_mul, norm_conj, norm_one] at h8
  have h9 : z.P p.1 (p.2 - fullTurn) - z.P p.1 p.2 - z.small p.1 =
      z.C p.1 p.2 * z.g.power p.1 p.2 := by rw [C, div_mul_cancel₀ _ h3.2]
  have h10 : z.P p.1 (conj p.2) = z.H p.1 (conj p.2) * z.g.power p.1 (conj p.2) := by
    rw [H, div_mul_cancel₀ _ h4.2]
  rw [h9, h10, norm_mul, norm_mul]
  calc _ = ‖z.C p.1 p.2‖ * ‖z.H p.1 (conj p.2)‖ *
        (‖z.g.power p.1 p.2‖ * ‖z.g.power p.1 (conj p.2)‖) := by ring
    _ ≤ env z.K p.2 * env z.K p.2 := by
        rw [h8, mul_one]
        exact mul_le_mul h6 h7 (norm_nonneg _) (env_nonneg z.K_nonneg _)
    _ = _ := (sq _).symm

end Zoom
end
end IntuitiveBaseE
