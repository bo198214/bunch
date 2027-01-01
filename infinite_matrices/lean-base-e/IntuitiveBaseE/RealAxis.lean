/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Main
import FiniteJulia.Preprint.Tetration

/-!
# Kneser's superlogarithm on the real axis and Kneser's tetration on `(-2, ∞)`

The solutions of the intuitive method are continued from `[0,1]` to the real axis with the
equation `S (exp x) = S x + 1`. They converge uniformly on the real axis. For large `N` they are
strictly increasing on `[0,1]`, and the inverse functions converge locally uniformly on `(-2, ∞)`
to Kneser's tetration.
-/

namespace IntuitiveBaseE
open FiniteJulia Filter Metric Set Topology
open FiniteJulia.Reconstruction (UnitCoord root extend T J)
noncomputable section

/-! ### Continuation with Abel's equation -/

theorem exists_log_lt (x : ℝ) : ∃ n : ℕ, Real.log^[n] x < 1 := by
  by_contra! h
  have h1 (n : ℕ) : Real.log^[n] x ≤ x - n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one]
      have := Real.log_le_sub_one_of_pos (one_pos.trans_le (h n))
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (x - 1)
  linarith [h n, h1 n]

private theorem exp_lt_one' {x : ℝ} (hx : x < 0) : Real.exp x < 1 := by
  rwa [← Real.exp_zero, Real.exp_lt_exp]

/-- The number of logarithms that are needed to get below `1` -/
def level (x : ℝ) : ℕ := Nat.find (exists_log_lt x)

/-- The continuation of a function on `[0,1]` with the equation `S (exp x) = S x + 1` -/
def slogExt (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then b (Real.exp x) - 1 else b (Real.log^[level x] x) + level x

theorem level_zero {x : ℝ} (hx : x < 1) : level x = 0 :=
  (Nat.find_eq_zero _).mpr (by simpa using hx)

theorem level_exp {x : ℝ} (hx : 0 ≤ x) : level (Real.exp x) = level x + 1 := by
  refine (Nat.find_eq_iff _).mpr ⟨?_, fun n hn => ?_⟩
  · rw [Function.iterate_succ_apply, Real.log_exp]
    exact Nat.find_spec (exists_log_lt x)
  · rcases n with _ | n
    · simpa using hx
    · rw [Function.iterate_succ_apply, Real.log_exp]
      exact Nat.find_min (exists_log_lt x) (by unfold level at hn; omega)

theorem level_mem {x : ℝ} (hx : 0 ≤ x) : Real.log^[level x] x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨?_, Nat.find_spec (exists_log_lt x)⟩
  rcases h : level x with _ | n
  · simpa using hx
  · rw [Function.iterate_succ_apply']
    have h1 := Nat.find_min (exists_log_lt x) (m := n) (by
      have : Nat.find (exists_log_lt x) = n + 1 := h
      omega)
    exact Real.log_nonneg (not_lt.mp h1)

/-- Abel's equation holds on the whole real axis. -/
theorem slogExt_exp (b : ℝ → ℝ) (x : ℝ) : slogExt b (Real.exp x) = slogExt b x + 1 := by
  rw [slogExt, if_neg (Real.exp_pos x).not_gt]
  rcases lt_or_ge x 0 with hx | hx
  · rw [slogExt, if_pos hx, level_zero (exp_lt_one' hx)]
    simp
  · rw [slogExt, if_neg hx.not_gt, level_exp hx, Function.iterate_succ_apply, Real.log_exp]
    push_cast; ring

theorem slogExt_eq {b : ℝ → ℝ} (h : b 1 = b 0 + 1) {x : ℝ} (hx : x ∈ J) : slogExt b x = b x := by
  rcases hx.2.eq_or_lt with rfl | h1
  · have h2 := slogExt_exp b 0
    rw [Real.exp_zero] at h2
    rw [h2, h, slogExt, if_neg (lt_irrefl _), level_zero one_pos]
    simp
  · rw [slogExt, if_neg hx.1.not_gt, level_zero h1]
    simp

theorem slogExt_iterate (b : ℝ → ℝ) (x : ℝ) (k : ℕ) :
    slogExt b (Real.exp^[k] x) = slogExt b x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', slogExt_exp, ih]; push_cast; ring

/-- The continuation does not increase the distance. -/
theorem slogExt_uniform {B : ℕ → ℝ → ℝ} {b : ℝ → ℝ} (h : TendstoUniformlyOn B b atTop J) :
    TendstoUniformly (fun n => slogExt (B n)) (slogExt b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x
  unfold slogExt
  split_ifs with hx
  · rw [dist_sub_right]
    exact hn _ ⟨(Real.exp_pos x).le, (exp_lt_one' hx).le⟩
  · rw [dist_add_right]
    have h1 := level_mem (not_lt.mp hx)
    exact hn _ ⟨h1.1, h1.2.le⟩

/-! ### The inverse function -/

section Inverse
variable {b : ℝ → ℝ} (hb : UnitCoord b)
include hb

theorem slogExt_extend {y : ℝ} (hy : -2 < y) : slogExt b (extend b y) = y + 1 := by
  have hseam : b 1 = b 0 + 1 := by rw [hb.zero, hb.one, zero_add]
  unfold extend
  split_ifs with h
  · have hJ : y + 2 ∈ J := ⟨by linarith, by linarith⟩
    have h1 := hb.solve hJ
    have h2 := slogExt_exp b (Real.log (root b (y + 2)))
    rw [Real.exp_log (hb.root_pos hJ (by linarith)), slogExt_eq hseam h1.1, h1.2] at h2
    linarith
  · have h0 : 0 ≤ y + 1 := by linarith
    have hJ : y + 1 - ⌊y + 1⌋₊ ∈ J :=
      ⟨sub_nonneg.mpr (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (y + 1)]⟩
    have h1 := hb.solve hJ
    rw [slogExt_iterate, slogExt_eq hseam h1.1, h1.2]
    ring

theorem root_left {x : ℝ} (hx : x ∈ J) : root b (b x) = x := by
  have h1 : b x ∈ J := by
    have h0 := hb.mono.monotoneOn (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ J) hx hx.1
    have h2 := hb.mono.monotoneOn hx (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ J) hx.2
    rw [hb.zero] at h0
    rw [hb.one] at h2
    exact ⟨h0, h2⟩
  exact ((hb.solve_iff hx h1).mp rfl).symm

/-- `y = slogExt b x - 1` is the height of `x`. -/
theorem extend_slogExt (x : ℝ) : -2 < slogExt b x - 1 ∧ extend b (slogExt b x - 1) = x := by
  have h0J : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1J : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  rcases lt_or_ge x 0 with hx | hx
  · have hJ : Real.exp x ∈ J := ⟨(Real.exp_pos x).le, (exp_lt_one' hx).le⟩
    have h1 := hb.mono h0J hJ (Real.exp_pos x)
    have h2 := hb.mono hJ h1J (exp_lt_one' hx)
    rw [hb.zero] at h1
    rw [hb.one] at h2
    rw [slogExt, if_pos hx]
    refine ⟨by linarith, ?_⟩
    rw [extend, if_pos (by linarith), show b (Real.exp x) - 1 - 1 + 2 = b (Real.exp x) by ring,
      root_left hb hJ, Real.log_exp]
  · have hs := level_mem hx
    have hJ : Real.log^[level x] x ∈ J := ⟨hs.1, hs.2.le⟩
    have h1 := hb.mono.monotoneOn h0J hJ hs.1
    have h2 := hb.mono hJ h1J hs.2
    rw [hb.zero] at h1
    rw [hb.one] at h2
    have hk (k : ℕ) (y : ℝ) (hy : -2 < y) : extend b (y + k) = Real.exp^[k] (extend b y) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih, ← hb.shift (by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith)]
        push_cast; ring_nf
    have hlog (k : ℕ) (hk : k ≤ level x) : Real.exp^[k] (Real.log^[k] x) = x := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h3 : 1 ≤ Real.log^[k] x := not_lt.mp (Nat.find_min (exists_log_lt x) hk)
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          Real.exp_log (one_pos.trans_le h3), ih (by omega)]
    have hn : (0 : ℝ) ≤ level x := Nat.cast_nonneg _
    rw [slogExt, if_neg hx.not_gt]
    refine ⟨by linarith, ?_⟩
    rw [show b (Real.log^[level x] x) + level x - 1 = (b (Real.log^[level x] x) - 1) + level x by
      ring, hk _ _ (by linarith),
      hb.base (h := b (Real.log^[level x] x) - 1) ⟨by linarith, by linarith⟩, sub_add_cancel,
      root_left hb hJ, hlog _ le_rfl]

end Inverse

/-! ### Convergence of the inverse functions -/

private theorem uniform_union {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S S' : Set ℝ}
    (h : TendstoUniformlyOn F f atTop S) (h' : TendstoUniformlyOn F f atTop S') :
    TendstoUniformlyOn F f atTop (S ∪ S') := fun u hu => by
  filter_upwards [h u hu, h' u hu] with n h1 h2 x hx
  exact hx.elim (h1 x) (h2 x)

/-- A continuous function preserves uniform convergence if the limit stays in a compact set. -/
theorem uniform_post {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {S : Set ℝ} {l m A : ℝ} (hlm : l < m)
    (hg : ContinuousOn g (Icc l (A + 1))) (hf : ∀ x ∈ S, f x ∈ Icc m A)
    (h : TendstoUniformlyOn F f atTop S) :
    TendstoUniformlyOn (fun n x => g (F n x)) (fun x => g (f x)) atTop S := by
  refine (isCompact_Icc.uniformContinuousOn_of_continuous hg).comp_tendstoUniformlyOn_eventually
    ?_ (fun x hx => (⟨by linarith [(hf x hx).1], by linarith [(hf x hx).2]⟩ :
      f x ∈ Icc l (A + 1))) h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (min (m - l) 1)
    (lt_min (by linarith) one_pos)] with n hn x hx
  have h1 := hn x hx
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := min_le_left (m - l) 1
  have h3 := min_le_right (m - l) 1
  have h4 := hf x hx
  exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

theorem extend_limit {B : ℕ → ℝ → ℝ} {b : ℝ → ℝ} (hb : UnitCoord b)
    (hB : ∀ᶠ n in atTop, UnitCoord (B n)) (h : TendstoUniformlyOn B b atTop J) :
    TendstoLocallyUniformlyOn (fun n => extend (B n)) (extend b) atTop (Ioi (-2)) := by
  have hroot := hb.inverse_limit hB h
  have h0 : TendstoUniformlyOn (fun n => extend (B n)) (extend b) atTop (Icc (-1) 0) := by
    have h1 := (hroot.comp fun y : ℝ => y + 1).mono
      (show Icc (-1 : ℝ) 0 ⊆ (fun y : ℝ => y + 1) ⁻¹' J from fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine (h1.congr ?_).congr_right fun y hy => (hb.base hy).symm
    filter_upwards [hB] with n hn y hy
    exact (hn.base hy).symm
  -- upwards, with the exponential function
  have hup (k : ℕ) : TendstoUniformlyOn (fun n => extend (B n)) (extend b) atTop (Icc (-1) k) ∧
      ∃ A : ℝ, ∀ y ∈ Icc (-1 : ℝ) k, extend b y ∈ Icc 0 A := by
    induction k with
    | zero =>
      refine ⟨by simpa using h0, 1, fun y hy => ?_⟩
      have hy' : y ∈ Icc (-1 : ℝ) 0 := by simpa using hy
      rw [hb.base hy']
      exact (hb.solve (show y + 1 ∈ J from ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).1
    | succ k ih =>
      obtain ⟨h1, A, hA⟩ := ih
      have hstep : ∀ y ∈ Icc (0 : ℝ) (k + 1), y - 1 ∈ Icc (-1 : ℝ) k := fun y hy =>
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hs {c : ℝ → ℝ} (hc : UnitCoord c) : ∀ y ∈ Icc (0 : ℝ) (k + 1),
          Real.exp (extend c (y - 1)) = extend c y := fun y hy => by
        rw [← hc.shift (by linarith [hy.1]), sub_add_cancel]
      have h2 := uniform_post (l := -1) (by norm_num) Real.continuous_exp.continuousOn hA h1
      have h3 : TendstoUniformlyOn (fun n => extend (B n)) (extend b) atTop (Icc 0 (k + 1)) := by
        refine (((h2.comp fun y : ℝ => y - 1).mono hstep).congr ?_).congr_right (hs hb)
        filter_upwards [hB] with n hn
        exact hs hn
      have hsub : Icc (-1 : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Icc (-1) 0 ∪ Icc 0 (k + 1) := fun y hy => by
        have h4 := hy.2
        push_cast at h4
        rcases le_total y 0 with h | h
        · exact Or.inl ⟨hy.1, h⟩
        · exact Or.inr ⟨h, h4⟩
      refine ⟨(uniform_union h0 h3).mono hsub, max A (Real.exp A), fun y hy => ?_⟩
      rcases hsub hy with h4 | h4
      · have h5 := hA y ⟨h4.1, h4.2.trans (Nat.cast_nonneg k)⟩
        exact ⟨h5.1, h5.2.trans (le_max_left _ _)⟩
      · rw [← hs hb y h4]
        exact ⟨(Real.exp_pos _).le,
          (Real.exp_le_exp.mpr (hA _ (hstep y h4)).2).trans (le_max_right _ _)⟩
  -- downwards, with the logarithm
  have hdown {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
      TendstoUniformlyOn (fun n => extend (B n)) (extend b) atTop (Icc (-2 + d) (-1)) := by
    have hdJ : d ∈ J := ⟨hd.le, hd1⟩
    have hm := hb.root_pos hdJ hd
    have hstep : ∀ y ∈ Icc (-2 + d) (-1), y + 1 ∈ Icc (-1 : ℝ) 0 := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hs {c : ℝ → ℝ} (hc : UnitCoord c) : ∀ y ∈ Icc (-2 + d) (-1),
        Real.log (extend c (y + 1)) = extend c y := fun y hy => by
      rw [hc.shift (by linarith [hy.1]), Real.log_exp]
    have hr : ∀ y ∈ Icc (-2 + d) (-1), extend b (y + 1) ∈ Icc (root b d) 1 := fun y hy => by
      rw [hb.base (hstep y hy)]
      have hJ : y + 1 + 1 ∈ J := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨hb.root_mono.monotoneOn hdJ hJ (by linarith [hy.1]), (hb.solve hJ).1.2⟩
    have h2 := uniform_post (l := root b d / 2) (by linarith)
      (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [hx.1])) hr
      ((h0.comp fun y : ℝ => y + 1).mono hstep)
    refine (h2.congr ?_).congr_right (hs hb)
    filter_upwards [hB] with n hn
    exact hs hn
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨a, ha, hamin⟩ := hKc.exists_isLeast hne
  obtain ⟨c, hc⟩ := hKc.bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have ha2 : -2 < a := hK ha
  refine (uniform_union (hdown (d := min (a + 2) 1) (lt_min (by linarith) one_pos)
    (min_le_right _ _)) (hup k).1).mono fun y hy => ?_
  rcases le_total y (-1) with h1 | h1
  · exact Or.inl ⟨by linarith [hamin hy, min_le_left (a + 2) 1], h1⟩
  · exact Or.inr ⟨h1, (hc hy).trans hk.le⟩

/-! ### The intuitive method -/

/-- The solution of the `N × N` system as a real function -/
def intReal (N : ℕ) (x : ℝ) : ℝ := ((intPoly N).eval (x : ℂ)).re

theorem intReal_eq (N : ℕ) (x : ℝ) : (intReal N x : ℂ) = (intPoly N).eval (x : ℂ) := by
  have h := intPoly_real N x
  rw [Complex.conj_ofReal] at h
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp h.symm).symm

/-- Kneser's superlogarithm on `[0,1]` with the value `0` at `0` -/
def kneserReal (x : ℝ) : ℝ := (kneser x).re + 1

theorem kneserReal_coord : UnitCoord kneserReal := Reconstruction.exact_coord

private theorem re_uniform {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {S : Set ℝ}
    (h : TendstoUniformlyOn F f atTop S) :
    TendstoUniformlyOn (fun n x => (F n x).re) (fun x => (f x).re) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with n hn x hx
  rw [Real.dist_eq, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hn x hx)

theorem intReal_limit : TendstoUniformlyOn intReal kneserReal atTop J :=
  (re_uniform intuitive_tendsto_kneser_Icc).congr_right fun x _ => by simp [kneserReal]

private theorem real_deriv {f : ℂ → ℂ} {x : ℝ} (hf : DifferentiableAt ℂ f x) :
    HasDerivAt (fun x : ℝ => (f x).re) (deriv f x).re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt.comp_ofReal

/-- For large `N` the solution is a strictly increasing map of `[0,1]` onto itself. -/
theorem eventually_coord : ∀ᶠ N in atTop, UnitCoord (intReal N) := by
  obtain ⟨U, hU, -, hI, hUd, h⟩ := intuitive_tendsto_kneser
  have hka (x : ℝ) (hx : x ∈ J) : AnalyticAt ℂ kneser x :=
    kneser_chart.holo _ (mem_ball_zero_iff.mp (hUd (hI x hx)))
  have hkd (x : ℝ) (hx : x ∈ J) := real_deriv (hka x hx).differentiableAt
  -- the derivative of the limit is positive
  have hpos (x : ℝ) (hx : x ∈ J) : 0 < (deriv kneser x).re := by
    have h1 : 0 ≤ (deriv kneser x).re := by
      have h2 : HasDerivWithinAt kneserReal (deriv kneser x).re J x :=
        ((hkd x hx).add_const 1).hasDerivWithinAt
      have h3 := kneserReal_coord.mono.monotoneOn.derivWithin_nonneg (x := x)
      rwa [h2.derivWithin (uniqueDiffOn_Icc one_pos x hx)] at h3
    refine h1.lt_of_ne fun h0 => ?_
    have h4 : deriv kneser x = 0 := by
      refine Complex.ext h0.symm ?_
      have h5 : (fun z => kneser z) =ᶠ[𝓝 (x : ℂ)] fun z =>
          (starRingEnd ℂ) (kneser ((starRingEnd ℂ) z)) := by
        filter_upwards [hU.mem_nhds (hI x hx)] with z hz
        rw [kneser_chart.conj_eq z (mem_ball_zero_iff.mp (hUd hz)), Complex.conj_conj]
      have h6 := (hka x hx).differentiableAt.hasDerivAt.conj_conj
      rw [Complex.conj_ofReal] at h6
      have h7 := (h6.congr_of_eventuallyEq h5).unique (hka x hx).differentiableAt.hasDerivAt
      exact Complex.conj_eq_iff_im.mp h7
    exact kneser_chart.conformal _ (mem_ball_zero_iff.mp (hUd (hI x hx))) h4
  have hcont : ContinuousOn (fun x : ℝ => (deriv kneser x).re) J := fun x hx =>
    (Complex.continuous_re.continuousAt.comp ((hka x hx).deriv.continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨m, hm, hmle⟩ := isCompact_Icc.exists_forall_le' hcont hpos
  -- convergence of the derivatives
  have hd := h.deriv (Eventually.of_forall fun N =>
    (intPoly N).differentiable.differentiableOn) hU
  have hd1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hd
    (Complex.ofReal '' Icc (0 : ℝ) 1) (by rintro _ ⟨x, hx, rfl⟩; exact hI x hx)
    (isCompact_Icc.image Complex.continuous_ofReal)
  have hd2 := re_uniform ((hd1.comp Complex.ofReal).mono fun x hx => ⟨x, hx, rfl⟩)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hd2 m hm, eventually_unique_solution,
    eventually_ge_atTop 1] with N hN hsol hN1
  have hder (x : ℝ) := real_deriv (x := x) ((intPoly N).differentiable x)
  have hc : Continuous (intReal N) := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hz : (intPoly N).eval 0 = 0 := ((hsol.2 _).mpr rfl).zero
  refine ⟨hc.continuousOn, ?_, by simp [intReal, hz], ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun x hx => ?_
    have hx' : x ∈ J := interior_subset hx
    have h1 := hN x hx'
    have h2 := hmle x hx'
    have h3 : deriv (intReal N) x = (deriv (fun z => (intPoly N).eval z) (x : ℂ)).re :=
      (hder x).deriv
    rw [h3]
    simp only [Function.comp_apply, deriv_add_const, Real.dist_eq, abs_lt] at h1
    linarith [h1.2]
  · obtain ⟨g, -, hg⟩ := Approx.factor ((hsol.2 _).mpr rfl)
    have h1 := hg.self_of_nhds
    rw [Complex.exp_zero, hz, zero_pow (by omega), zero_mul, sub_zero, sub_eq_zero] at h1
    simp [intReal, h1]

/-- The approximation of the superlogarithm on the real axis: the solution of the `N × N` system
on `[0,1]`, continued with Abel's equation -/
def slogN (N : ℕ) : ℝ → ℝ := slogExt (intReal N)

/-- Kneser's superlogarithm on the real axis, with the value `0` at `0` -/
def slog : ℝ → ℝ := slogExt kneserReal

/-- The approximation of the tetration: `tetN N y = x` if `slogN N x = y + 1` -/
def tetN (N : ℕ) : ℝ → ℝ := extend (intReal N)

/-- Kneser's tetration on `(-2, ∞)` -/
def tet : ℝ → ℝ := extend kneserReal

/-- **The real axis.** The solutions of the intuitive method for base `e`, continued from `[0,1]`
with Abel's equation, converge uniformly on the whole real axis to Kneser's superlogarithm. -/
theorem slog_tendsto : TendstoUniformly slogN slog atTop := slogExt_uniform intReal_limit

/-- `slog` is Kneser's superlogarithm: it satisfies Abel's equation on the real axis, and on
`[0,1]` it is `kneser + 1`. -/
theorem slog_spec : (∀ x, slog (Real.exp x) = slog x + 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, (slog x : ℂ) = kneser x + 1 := by
  refine ⟨slogExt_exp _, fun x hx => ?_⟩
  have h1 : slog x = kneserReal x := slogExt_eq (by
    rw [kneserReal_coord.zero, kneserReal_coord.one, zero_add]) hx
  have h2 := kneser_chart.conj_eq (x : ℂ) (by
    change ‖(x : ℂ)‖ < ‖upperFixedPoint‖
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt upperFixedPoint_spec.one_lt)
  rw [Complex.conj_ofReal] at h2
  have h3 := Complex.conj_eq_iff_im.mp h2.symm
  rw [h1, kneserReal]
  exact Complex.ext (by simp) (by simp [h3])

/-- For large `N` the approximation `slogN N` satisfies Abel's equation on the real axis, is the
solution of the system on `[0,1]`, and has the inverse function `tetN N`. -/
theorem slogN_spec : ∀ᶠ N in atTop, (∀ x, slogN N (Real.exp x) = slogN N x + 1) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (slogN N x : ℂ) = (intPoly N).eval (x : ℂ)) ∧
    (∀ x, -2 < slogN N x - 1 ∧ tetN N (slogN N x - 1) = x) ∧
    ∀ y > -2, slogN N (tetN N y) = y + 1 := by
  filter_upwards [eventually_coord] with N hN
  refine ⟨slogExt_exp _, fun x hx => ?_, extend_slogExt hN, fun y hy => slogExt_extend hN hy⟩
  have h1 : slogN N x = intReal N x := slogExt_eq (by rw [hN.zero, hN.one, zero_add]) hx
  rw [h1, intReal_eq]

/-- `tet` is Kneser's tetration: the inverse function of his superlogarithm. -/
theorem tet_spec : tet 0 = 1 ∧ (∀ y > -2, tet (y + 1) = Real.exp (tet y)) ∧
    (∀ x, -2 < slog x - 1 ∧ tet (slog x - 1) = x) ∧ ∀ y > -2, slog (tet y) = y + 1 :=
  ⟨kneserReal_coord.at_zero, fun _ hy => kneserReal_coord.shift hy,
    extend_slogExt kneserReal_coord, fun _ hy => slogExt_extend kneserReal_coord hy⟩

/-- **Tetration.** The inverse functions of the continued solutions of the intuitive method for
base `e` converge to Kneser's tetration, uniformly on each compact subset of `(-2, ∞)`. -/
theorem tet_tendsto : TendstoLocallyUniformlyOn tetN tet atTop (Ioi (-2)) :=
  extend_limit kneserReal_coord eventually_coord intReal_limit

end
end IntuitiveBaseE
