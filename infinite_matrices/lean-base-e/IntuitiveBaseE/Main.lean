/-
Copyright (c) 2027 Henryk Trappmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
-/
import IntuitiveBaseE.Bound
import FiniteJulia.Germs.VitaliPatch

/-!
# The intuitive method for base `e` converges to Kneser's superlogarithm near `[0,1]`

For all large `N` the `N × N` system has exactly one solution `intPoly N`. These polynomials
converge locally uniformly on a domain that contains `[0,1]`, and the limit is `kneser + 1`.
-/

namespace IntuitiveBaseE
open FiniteJulia Complex Filter Metric Set Topology
open scoped ComplexConjugate Nat
noncomputable section

variable {s : WeldSystem} {N : ℕ}

/-! ### Solvability -/

theorem approx_real_zero {M : ℝ} (hM : ∀ η : ℝ, |η| ≤ 1 →
    ∀ p : Polynomial ℂ, RealP p → Approx N η p → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ≤ M ∧ ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4 ≤ M)
    {p : Polynomial ℂ} (hp : RealP p) (ha : Approx N 0 p) : p = 0 := by
  have h1 (w : ℂ) (hw : ‖w‖ < 1) : p.eval (s.X w) = 0 := by
    by_contra hne
    have hwt : 0 < ‖wt s w‖ := norm_pos_iff.mpr
      (edgePoly_ne_zero (ne_tip (s := s) hw.ne).1 (ne_tip (s := s) hw.ne).2)
    have ha0 : 0 < ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 :=
      mul_pos hwt (pow_pos (norm_pos_iff.mpr hne) _)
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4))
    rw [div_lt_iff₀ ha0] at hn
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (n : ℝ) + 1 := ⟨_, rfl⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 := ha.smul (c : ℂ)
    rw [mul_zero] at h2
    have h3 := (hM 0 (by simp) (Polynomial.C (c : ℂ) * p) (fun z => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, hp z, map_mul, conj_ofReal])
      (by simpa using h2) w hw.le).1
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith), mul_pow] at h3
    have h4 : (n : ℝ) ≤ c ^ 4 := by
      have := le_self_pow₀ (by linarith : (1 : ℝ) ≤ c) (by norm_num : (4 : ℕ) ≠ 0)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 ha0.le]
  have h2 := X_at (s := s) (w := 0) (by simp)
  have h3 : ∀ᶠ z in 𝓝 (s.X 0), p.eval z = 0 := by
    filter_upwards [eventually_image h2 (eventually_ball (by simp))]
    rintro _ ⟨v, hv, rfl⟩
    exact h1 v hv
  refine Polynomial.eq_zero_of_infinite_isRoot p ?_
  exact (infinite_of_mem_nhds (s.X 0) h3)

theorem approx_zero {M : ℝ} (hM : ∀ η : ℝ, |η| ≤ 1 →
    ∀ p : Polynomial ℂ, RealP p → Approx N η p → ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖wt s w‖ * ‖p.eval (s.X w)‖ ^ 4 ≤ M ∧ ‖wt s w‖ * ‖p.eval (exp (s.X w))‖ ^ 4 ≤ M)
    {p : Polynomial ℂ} (ha : Approx N 0 p) : p = 0 := by
  have hs := ha.star
  rw [map_zero] at hs
  have h1 : p + star' p = 0 := approx_real_zero hM (fun z => by
    simp only [Polynomial.eval_add, star'_eval, map_add, conj_conj]; ring) (by simpa using ha.add hs)
  have h2 : Polynomial.C I * p + Polynomial.C (-I) * star' p = 0 :=
    approx_real_zero hM (fun z => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, star'_eval, map_add,
        map_mul, conj_conj]
      rw [Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C, map_neg,
        conj_I]; ring)
      (by simpa using (ha.smul I).add (hs.smul (-I)))
  refine Polynomial.funext fun z => ?_
  have h3 := congrArg (Polynomial.eval z) h1
  have h4 := congrArg (Polynomial.eval z) h2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero]
    at h3 h4 ⊢
  linear_combination (1 / 2) * h3 - (I / 2) * h4 + (p.eval z / 2 - (star' p).eval z / 2) * I_sq

/-- The right side of the system -/
def rhs (N : ℕ) : Fin N → ℝ := fun i => if (i : ℕ) = 0 then 1 else 0

/-- The solution of the `N × N` system (the polynomial `0` if the matrix is not invertible) -/
def intPoly (N : ℕ) : Polynomial ℂ := polyOf (Matrix.mulVec (intMatrix N)⁻¹ (rhs N))

theorem intPoly_deg (N : ℕ) : (intPoly N).natDegree ≤ N := polyOf_deg _

theorem intPoly_real (N : ℕ) : RealP (intPoly N) := polyOf_real _

/-- Everything that the main estimate gives for the solutions of the systems -/
theorem exists_solution_bound (s : WeldSystem) : ∃ (M : ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
    (intMatrix N).det ≠ 0 ∧ IsIntuitive N (intPoly N) ∧
    (∀ p, IsIntuitive N p → p = intPoly N) ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖(intPoly N).eval (s.X w)‖ ^ 4 ≤ M ∧
      ‖wt s w‖ * ‖(intPoly N).eval (exp (s.X w))‖ ^ 4 ≤ M := by
  obtain ⟨M, N₀, h⟩ := exists_bound s
  refine ⟨M, max N₀ 1, fun N hN => ?_⟩
  have hM := h N ((le_max_left _ _).trans hN)
  have hpos : 0 < N := (le_max_right _ _).trans hN
  have hdet : (intMatrix N).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : Approx N ((0 : ℝ) : ℂ) (polyOf v) := approx_of_matrix hpos (by
      rw [hz]; funext i; simp)
    rw [ofReal_zero] at h1
    have h2 := approx_real_zero hM (polyOf_real v) h1
    refine hv (funext fun j => ?_)
    have h3 := polyOf_coeff v j
    rw [h2, Polynomial.coeff_zero] at h3
    exact_mod_cast h3.symm
  have hsol : IsIntuitive N (intPoly N) := by
    have h1 : Approx N ((1 : ℝ) : ℂ) (intPoly N) := approx_of_matrix hpos (by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
      rfl)
    rwa [ofReal_one] at h1
  refine ⟨hdet, hsol, fun p hp => ?_, hM 1 (by simp) _ (intPoly_real N) (by
    rw [ofReal_one]; exact hsol)⟩
  have h1 := Approx.add hp (Approx.smul hsol (-1))
  have h2 := approx_zero hM (p := p + Polynomial.C (-1) * intPoly N) (by simpa using h1)
  have h3 : p = -(Polynomial.C (-1) * intPoly N) := eq_neg_of_add_eq_zero_left h2
  simpa using h3

/-! ### Convergence -/

/-- A bound near a point of the core that does not depend on the function -/
theorem local_bound {M : ℝ} {z : ℂ} (hz : z ∈ core s) : ∃ r > 0, ∃ C : ℝ, ∀ f : ℂ → ℂ,
    (∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖f (s.X w)‖ ^ 4 ≤ M ∧
      ‖wt s w‖ * ‖f (exp (s.X w))‖ ^ 4 ≤ M) → ∀ v ∈ ball z r, ‖f v‖ ≤ C := by
  have key {G : ℂ → ℂ} {w : ℂ} (hw : ‖w‖ < 1) (hG : AnalyticAt ℂ G w ∧ deriv G w ≠ 0) :
      ∃ r > 0, ∃ C : ℝ, ∀ f : ℂ → ℂ, (∀ w : ℂ, ‖w‖ ≤ 1 → ‖wt s w‖ * ‖f (G w)‖ ^ 4 ≤ M) →
        ∀ v ∈ ball (G w) r, ‖f v‖ ≤ C := by
    obtain ⟨a, ha, hl⟩ := wt_lower (ne_tip (s := s) hw.ne).1 (ne_tip (s := s) hw.ne).2
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_image hG (hl.and (eventually_ball hw)))
    refine ⟨r, hr, 1 + M / a, fun f hf v hv => ?_⟩
    obtain ⟨v, ⟨h1, h2⟩, rfl⟩ := h v hv
    exact le_of_wt ha h1 (hf v h2.le)
  rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain ⟨r, hr, C, h⟩ := key (mem_ball_zero_iff.mp hw) (X_at (mem_ball_zero_iff.mp hw))
    exact ⟨r, hr, C, fun f hf => h f fun w hw => (hf w hw).1⟩
  · obtain ⟨r, hr, C, h⟩ := key (mem_ball_zero_iff.mp hw) (exp_X_at (mem_ball_zero_iff.mp hw))
    exact ⟨r, hr, C, fun f hf => h f fun w hw => (hf w hw).2⟩

theorem tendsto_dom {z : ℂ} (hz : z ∈ dom s) :
    Tendsto (fun N => (intPoly N).eval z) atTop (𝓝 (kneser z + 1)) := by
  obtain ⟨M, N₀, h⟩ := exists_solution_bound s
  rw [tendsto_iff_ultrafilter]
  intro l hl
  have hge (i : ℕ) : N₀ ≤ max i N₀ := le_max_right _ _
  let t : Run s :=
    { l := l
      n := fun i => max i N₀
      p := fun i => intPoly (max i N₀)
      η := fun _ => 1
      η₀ := 1
      M := M
      hn := (tendsto_atTop_mono (fun i => le_max_left i N₀) tendsto_id).mono_left hl
      hη := tendsto_const_nhds
      small := fun _ => by simp
      deg := fun i => (h _ (hge i)).2.1.deg
      zero := fun i => (h _ (hge i)).2.1.zero
      real := fun i => intPoly_real _
      eq := fun i => by simpa using (h _ (hge i)).2.1.factor
      bd := fun i => (h _ (hge i)).2.2.2 }
  have h1 := (t.core_germ (dom_core hz)).tendsto_const
  have h2 : germLim t.l t.f z = kneser z + 1 := by
    have h3 : germLim t.l t.f z = ((1 : ℝ) : ℂ) * (kneser z + 1) := t.coreAbel.eq_kneser hz
    rwa [ofReal_one, one_mul] at h3
  rw [h2] at h1
  refine h1.congr' (hl ?_)
  filter_upwards [eventually_ge_atTop N₀] with i hi
  change (intPoly (max i N₀)).eval z = _
  rw [max_eq_left hi]

theorem dom_zero : (0 : ℂ) ∈ dom s := by
  have h := Icc_dom (s := s) (x := 0) ⟨le_rfl, zero_le_one⟩
  rwa [ofReal_zero] at h

theorem locally_uniform (s : WeldSystem) :
    TendstoLocallyUniformlyOn (fun N z => (intPoly N).eval z) (fun z => kneser z + 1) atTop
      (dom s) := by
  obtain ⟨M, N₀, h⟩ := exists_solution_bound s
  have h1 : TendstoLocallyUniformlyOn (fun n z => (intPoly (n + N₀)).eval z)
      (fun z => kneser z + 1) atTop (dom s) := by
    refine vitali_patch dom_open dom_conn (fun n => (intPoly _).differentiable.differentiableOn)
      (fun x hx => ?_) (fun z hz => ?_) dom_zero (Eventually.frequently ?_)
    · obtain ⟨r, hr, C, hC⟩ := local_bound (M := M) (dom_core hx)
      exact ⟨_, ball_mem_nhds x hr, C, fun n => hC _ (h _ (Nat.le_add_left _ _)).2.2.2⟩
    · exact ((kneser_chart.holo z (mem_ball_zero_iff.mp (dom_disk hz))).add
        analyticAt_const).differentiableAt.differentiableWithinAt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (dom_open.mem_nhds (dom_zero (s := s)))] with z hz
      exact (tendsto_dom hz).comp (tendsto_add_atTop_nat N₀)
  intro u hu x hx
  obtain ⟨t, ht, h2⟩ := h1 u hu x hx
  obtain ⟨N₁, h3⟩ := eventually_atTop.mp h2
  refine ⟨t, ht, eventually_atTop.mpr ⟨N₁ + N₀, fun n hn => ?_⟩⟩
  have h4 := h3 (n - N₀) (by omega)
  simp only [Nat.sub_add_cancel (show N₀ ≤ n by omega)] at h4
  exact h4

/-- The derivatives converge, too. -/
theorem iterated_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ n, Differentiable ℂ (F n)) (h : TendstoLocallyUniformlyOn F f atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) atTop U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    refine ih.deriv (Eventually.of_forall fun n => ?_) hU
    exact ((hF n).contDiff (n := ⊤)).differentiable_iteratedDeriv k
      (by exact_mod_cast WithTop.coe_lt_top _) |>.differentiableOn

/-! ### The theorems -/

/-- **Solvability.** For all large `N` the `N × N` matrix of the intuitive method for base `e` at
the expansion point `0` is invertible, and the truncated Abel equation has exactly one polynomial
solution, also among the polynomials with complex coefficients. -/
theorem eventually_unique_solution : ∀ᶠ N : ℕ in atTop, (intMatrix N).det ≠ 0 ∧
    ∀ p : Polynomial ℂ, IsIntuitive N p ↔ p = intPoly N := by
  obtain ⟨s, -⟩ := Preprint.geometry
  obtain ⟨M, N₀, h⟩ := exists_solution_bound s
  filter_upwards [eventually_ge_atTop N₀] with N hN
  obtain ⟨h1, h2, h3, -⟩ := h N hN
  exact ⟨h1, fun p => ⟨h3 p, fun he => he ▸ h2⟩⟩

/-- **Convergence.** The solutions of the intuitive method for base `e` at the expansion point `0`
converge locally uniformly on a domain that contains `[0,1]`. The limit is Kneser's
superlogarithm, normalised by the value `0` at `0`. -/
theorem intuitive_tendsto_kneser : ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U) ∧ U ⊆ ball 0 ‖upperFixedPoint‖ ∧
    TendstoLocallyUniformlyOn (fun N z => (intPoly N).eval z) (fun z => kneser z + 1) atTop U := by
  obtain ⟨s, -⟩ := Preprint.geometry
  exact ⟨dom s, dom_open, dom_conn, fun x hx => Icc_dom hx, dom_disk, locally_uniform s⟩

/-- **Uniform convergence on `[0,1]`** -/
theorem intuitive_tendsto_kneser_Icc :
    TendstoUniformlyOn (fun N (x : ℝ) => (intPoly N).eval (x : ℂ)) (fun x => kneser x + 1) atTop
      (Icc (0 : ℝ) 1) := by
  obtain ⟨U, hU, -, hI, -, h⟩ := intuitive_tendsto_kneser
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp h (ofReal '' Icc (0 : ℝ) 1)
    (by rintro _ ⟨x, hx, rfl⟩; exact hI x hx) (isCompact_Icc.image continuous_ofReal)
  exact (h1.comp ofReal).mono fun x hx => ⟨x, hx, rfl⟩

/-- **Convergence of the coefficients.** Each coefficient converges to the Taylor coefficient of
Kneser's superlogarithm. -/
theorem intuitive_coeff_tendsto (k : ℕ) : Tendsto (fun N => (intPoly N).coeff k) atTop
    (𝓝 (iteratedDeriv k (fun z => kneser z + 1) 0 / (k ! : ℂ))) := by
  obtain ⟨U, hU, -, hI, -, h⟩ := intuitive_tendsto_kneser
  have h0 : (0 : ℂ) ∈ U := by simpa using hI 0 ⟨le_rfl, zero_le_one⟩
  have h1 := ((iterated_limit hU (fun n => (intPoly n).differentiable) h k).tendsto_at h0).div_const
    (k ! : ℂ)
  refine h1.congr fun N => ?_
  have h2 : iteratedDeriv k (fun z => (intPoly N).eval z) 0 =
      (Polynomial.derivative^[k] (intPoly N)).eval 0 := by
    have h3 (j : ℕ) : iteratedDeriv j (fun z => (intPoly N).eval z) =
        fun z => (Polynomial.derivative^[j] (intPoly N)).eval z := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
        funext z
        exact Polynomial.deriv _
    rw [h3]
  rw [h2, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

end
end IntuitiveBaseE
