/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Peak
import IntuitiveBaseE.Rigid
import IntuitiveBaseE.System

/-!
# The main estimate

The real solutions of the systems with right side `η`, `|η| ≤ 1`, are bounded on the closed disk of
the chart with the weight `|(w-u)(w-ū)|^(1/4)`, uniformly for all large `N`. In particular the
systems are uniquely solvable for large `N`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate
noncomputable section

variable {s : WeldSystem}

namespace Run
variable (t : Run s)

/-- The limit of a bounded sequence is a solution of Abel's equation on the core. -/
theorem coreAbel : CoreAbel s t.η₀ (germLim t.l t.f) where
  hol := fun _ hz => (t.core_germ hz).analyticAt
  zero := tendsto_nhds_unique (t.core_germ zero_mem).tendsto_const
    (tendsto_const_nhds.congr fun i => (t.zero i).symm)
  step := fun w hw => by
    have h1 := (t.core_germ (exp_mem_core hw)).tendsto_const
    have h2 := (t.core_germ (mem_core hw)).tendsto_const
    have h3 := (t.res_germ hw.le (ne_tip hw.ne).1 (ne_tip hw.ne).2).tendsto_const
    have h4 : Tendsto (fun i => w ^ t.n i) t.l (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw).comp t.hn
    have h5 := (h2.add ((continuous_ofReal.tendsto _).comp t.hη)).add (h4.mul h3)
    rw [zero_mul, add_zero] at h5
    refine tendsto_nhds_unique h1 (h5.congr fun i => ?_)
    have h6 := t.res_eq i w
    simp only [Function.comp_apply]
    rw [← h6]; ring
  real := fun x hx => by
    have h1 := (t.core_germ hx).tendsto_const
    refine tendsto_nhds_unique ((continuous_im.tendsto _).comp h1)
      (tendsto_const_nhds.congr fun i => ?_)
    have h2 := t.real i x
    rw [conj_ofReal] at h2
    exact (conj_eq_iff_im.mp h2.symm).symm
  weight := ⟨t.M, fun w hw => le_of_tendsto
    (((t.core_germ (mem_core hw)).tendsto_const.norm.pow 4).const_mul _)
    (Eventually.of_forall fun i => (t.bd i w hw.le).1)⟩

end Run

/-- `p` is real on the real axis. -/
def RealP (p : Polynomial ℂ) : Prop := ∀ z, p.eval (conj z) = conj (p.eval z)

private theorem max_circle {F : ℂ → ℂ} (hF : Differentiable ℂ F) {G : ℂ → ℂ}
    (hG : DiffContOnCl ℂ G (ball 0 1)) {m : ℝ}
    (h : ∀ w : ℂ, ‖w‖ = 1 → ‖wt s w‖ * ‖F (G w)‖ ^ 4 ≤ m) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖wt s w‖ * ‖F (G w)‖ ^ 4 ≤ m := by
  have hd : DiffContOnCl ℂ (fun w => wt s w * F (G w) ^ 4) (ball 0 1) := by
    have h1 : Differentiable ℂ (wt s) := fun w => (analyticAt_edgePoly s.δ w).differentiableAt
    have h2 : Differentiable ℂ (fun z : ℂ => F z ^ 4) := hF.pow 4
    exact h1.diffContOnCl.smul (h2.comp_diffContOnCl hG)
  have h1 := norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := m) (fun v hv => by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv
    rw [norm_mul, norm_pow]
    exact h v hv) (z := w) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr hw)
  rwa [norm_mul, norm_pow] at h1

/-- The weighted maximum of a polynomial -/
private theorem exists_max {p : Polynomial ℂ} (hp : RealP p) : ∃ m : ℝ, 0 ≤ m ∧
    (∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ≤ m ∧
      ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4 ≤ m) ∧
    ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ w.im ∧ (m ≤ ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ∨
      m ≤ ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4) := by
  let A : ℂ → ℝ := fun w => ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4
  let B : ℂ → ℝ := fun w => ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4
  have hX : ContinuousOn s.X (sphere 0 1) :=
    s.charts.inside.continuousOn_ball.mono sphere_subset_closedBall
  have hwt : Continuous (wt s) := continuous_iff_continuousAt.mpr fun w =>
    (analyticAt_edgePoly s.δ w).continuousAt
  have hA : ContinuousOn A (sphere 0 1) :=
    hwt.norm.continuousOn.mul ((p.continuous.comp_continuousOn hX).norm.pow 4)
  have hB : ContinuousOn B (sphere 0 1) :=
    hwt.norm.continuousOn.mul ((p.continuous.comp_continuousOn hX.cexp).norm.pow 4)
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ (hA.sup hB)
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hle (v : ℂ) (hv : ‖v‖ = 1) : max (A v) (B v) ≤ max (A w) (B w) :=
    hmax (mem_sphere_zero_iff_norm.mpr hv)
  have hcA : A (conj w) = A w := by
    simp only [A]; rw [wt_conj, X_conj hw1.le, hp, norm_conj]
  have hcB : B (conj w) = B w := by
    simp only [B]; rw [wt_conj, X_conj hw1.le, exp_conj, hp, norm_conj]
  have hor : max (A w) (B w) ≤ A w ∨ max (A w) (B w) ≤ B w := by
    rcases le_total (A w) (B w) with h | h
    · right; rw [max_eq_right h]
    · left; rw [max_eq_left h]
  refine ⟨max (A w) (B w), le_max_of_le_left (by positivity), fun v hv => ⟨?_, ?_⟩, ?_⟩
  · exact max_circle p.differentiable s.charts.inside
      (fun v hv => (le_max_left _ _).trans (hle v hv)) hv
  · exact max_circle (F := fun z => p.eval (exp z)) (p.differentiable.comp differentiable_exp)
      s.charts.inside (fun v hv => (le_max_right _ _).trans (hle v hv)) hv
  · rcases le_total 0 w.im with h | h
    · exact ⟨w, hw1, h, hor⟩
    · refine ⟨conj w, by rw [norm_conj, hw1], by rw [conj_im]; linarith, ?_⟩
      change _ ≤ A (conj w) ∨ _ ≤ B (conj w)
      rwa [hcA, hcB]

/-- The main estimate -/
theorem exists_bound (s : WeldSystem) : ∃ (M : ℝ) (N₀ : ℕ), ∀ N ≥ N₀, ∀ η : ℝ, |η| ≤ 1 →
    ∀ p : Polynomial ℂ, RealP p → Approx N η p → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ≤ M ∧ ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4 ≤ M := by
  by_contra! hcon
  -- a sequence with maxima that tend to infinity
  have h1 (i : ℕ) : ∃ N ≥ i, ∃ η : ℝ, |η| ≤ 1 ∧ ∃ p : Polynomial ℂ, RealP p ∧ Approx N η p ∧
      ∃ m : ℝ, (i : ℝ) + 1 ≤ m ∧ (∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ≤ m ∧
        ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4 ≤ m) ∧
      ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ w.im ∧ (m ≤ ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ∨
        m ≤ ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4) := by
    obtain ⟨N, hN, η, hη, p, hp, ha, w, hw, hbig⟩ := hcon (i + 1) i
    obtain ⟨m, -, h2, h3⟩ := exists_max (s := s) hp
    refine ⟨N, hN, η, hη, p, hp, ha, m, ?_, h2, h3⟩
    obtain ⟨h4, h5⟩ := h2 w hw
    by_contra! h6
    exact absurd (hbig (h4.trans h6.le)) (not_lt.mpr (h5.trans h6.le))
  choose n hn η hη p hp ha m hm hb w hw hi hpk using h1
  have hm0 (i : ℕ) : 0 < m i := (by positivity : (0 : ℝ) < (i : ℝ) + 1).trans_le (hm i)
  let r : ℕ → ℝ := fun i => √(√(m i))
  have hr (i : ℕ) : r i ^ 4 = m i := by
    have h2 : r i ^ 4 = (r i ^ 2) ^ 2 := by ring
    rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (hm0 i).le]
  have hr0 (i : ℕ) : 0 < r i := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hm0 i))
  have hr1 (i : ℕ) : 1 ≤ r i := by
    by_contra! h2
    have h3 := pow_lt_one₀ (hr0 i).le h2 (by norm_num : (4 : ℕ) ≠ 0)
    rw [hr] at h3
    linarith [hm i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hrt : Tendsto r atTop atTop := by
    have h2 : Tendsto m atTop atTop := tendsto_atTop_mono (fun i => by linarith [hm i])
      tendsto_natCast_atTop_atTop
    have h3 : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x =>
        (Real.sqrt_eq_rpow x).symm
    exact h3.comp (h3.comp h2)
  have hlt : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hev (i : ℕ) (z : ℂ) : (Polynomial.C ((r i : ℂ)⁻¹) * p i).eval z = (r i : ℂ)⁻¹ * (p i).eval z := by
    simp
  have hsc (i : ℕ) (x : ℝ) (z : ℂ) : x * ‖(Polynomial.C ((r i : ℂ)⁻¹) * p i).eval z‖ ^ 4 =
      (x * ‖(p i).eval z‖ ^ 4) / m i := by
    rw [hev, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (hr0 i).le, mul_pow, inv_pow, hr]
    ring
  let t : Run s :=
    { l := hyperfilter ℕ
      n := n
      p := fun i => Polynomial.C ((r i : ℂ)⁻¹) * p i
      η := fun i => (r i)⁻¹ * η i
      η₀ := 0
      M := 1
      hn := (tendsto_atTop_mono hn tendsto_id).mono_left hlt
      hη := by
        have h2 : Tendsto (fun i => (r i)⁻¹) atTop (𝓝 0) := hrt.inv_tendsto_atTop
        refine (squeeze_zero_norm (fun i => ?_) h2).mono_left hlt
        rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (hr0 i).le)]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (hr0 i).le) (hη i)
      small := fun i => by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hr0 i).le)]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ (hr1 i)) (abs_nonneg _) (hη i)
      deg := fun i => ((ha i).smul _).deg
      zero := fun i => ((ha i).smul _).zero
      real := fun i z => by
        simp only [hev]
        rw [hp i, map_mul, map_inv₀, conj_ofReal]
      eq := fun i => by
        have h2 := ((ha i).smul ((r i : ℂ)⁻¹)).factor
        simpa using h2
      bd := fun i w hw => by
        simp only [hsc]
        exact ⟨(div_le_one (hm0 i)).mpr (hb i w hw).1, (div_le_one (hm0 i)).mpr (hb i w hw).2⟩ }
  have hzero : ∀ z ∈ core s, germLim t.l t.f z = 0 := by
    have h2 := t.coreAbel
    have h3 := h2.eq_kneser
    have h4 : (0 : ℂ) ∈ dom s := by
      have h := Icc_dom (s := s) (x := 0) ⟨le_rfl, zero_le_one⟩
      rwa [ofReal_zero] at h
    refine h2.hol.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
      core_pre zero_mem ?_
    filter_upwards [dom_open.mem_nhds h4] with z hz
    have h5 := h3 hz
    have h6 : t.η₀ = 0 := rfl
    rw [h6, ofReal_zero] at h5
    simpa using h5
  refine t.no_peak rfl hzero hw hi fun i => ?_
  have h2 (z : ℂ) : ‖wt s (w i)‖ * ‖t.f i z‖ ^ 4 = (‖wt s (w i)‖ * ‖(p i).eval z‖ ^ 4) / m i :=
    hsc i _ z
  rw [h2, h2, one_le_div (hm0 i), one_le_div (hm0 i)]
  exact hpk i

end
end IntuitiveBaseE
