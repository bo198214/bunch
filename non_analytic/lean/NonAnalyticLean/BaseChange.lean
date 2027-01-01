/-
The change of base `μ_{a,b}(x) = lim log_a^n (exp_b^n x)`, `1 < a < b` (Lévy, Walker, Fox).
-/
import NonAnalyticLean.Limit

open Set Filter Topology

namespace NonAnalytic

/-- `log_a^n (exp_b^n x)` -/
noncomputable def muSeq (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.logb a)^[n] ((fun y : ℝ => b ^ y)^[n] x)

/-- the change of base function `μ_{a,b}` -/
noncomputable def mu (a b x : ℝ) : ℝ := limUnder atTop fun n => muSeq a b n x

lemma er_log {b : ℝ} (hb : 0 < b) : er (Real.log b) = fun y : ℝ => b ^ y := by
  ext y; rw [er, Real.rpow_def_of_pos hb]

/-- Walker's logarithm with a shifted argument, the inverse of `exp(β y) - d` -/
noncomputable def logi (β d y : ℝ) : ℝ := Real.log (y + d) / β

lemma logi_inv {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) : Inv β d 0 (logi β d) where
  mono := fun y z hy hyz => by
    unfold logi; gcongr
  ge := fun y => by
    rw [logi, le_div_iff₀ hβ, Real.le_log_iff_exp_le (by have := Real.exp_pos (β * y); unfold er; linarith),
      er, mul_comm]; linarith
  le := by
    have h1 : Tendsto (fun y => (Real.exp β - 1) * er β y) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ)).const_mul_atTop
        (by linarith [Real.add_one_lt_exp hβ.ne'])
    filter_upwards [h1.eventually_ge_atTop (1 + d)] with y hy
    have hp := Real.exp_pos (β * y)
    rw [logi, div_le_iff₀ hβ, Real.log_le_iff_le_exp (by unfold er; linarith)]
    have : Real.exp ((y + 1) * β) = Real.exp β * er β y := by
      rw [er, ← Real.exp_add]; congr 1; ring
    rw [this]; linarith
  inv := fun z hz => by
    have : 0 < z + d := by linarith
    rw [fr, logi, mul_div_cancel₀ _ hβ.ne', Real.exp_log this]; simp

section
variable {a b : ℝ} (ha : 1 < a) (hab : a < b)
include ha hab

/-- the constant `d` and the affine function `τ` -/
lemma shift_pos : 0 < (Real.log (Real.log b) - Real.log (Real.log a)) / Real.log b := by
  have h1 := Real.log_pos ha
  have h2 := Real.log_lt_log (by linarith) hab
  exact div_pos (sub_pos.2 (Real.log_lt_log h1 h2)) (h1.trans h2)

lemma muSeq_eq (x : ℝ) (n : ℕ) :
    muSeq a b (n + 2) x = Real.log b / Real.log a *
      ((logi (Real.log b) ((Real.log (Real.log b) - Real.log (Real.log a)) / Real.log b))^[n]
        ((er (Real.log b))^[n] x)
        + (Real.log (Real.log b) - Real.log (Real.log a)) / Real.log b) := by
  have hla := Real.log_pos ha
  have hlab := Real.log_lt_log (by linarith) hab
  have hlb := hla.trans hlab
  have hd := shift_pos ha hab
  set d := (Real.log (Real.log b) - Real.log (Real.log a)) / Real.log b with hdef
  have hdb : d * Real.log b = Real.log (Real.log b) - Real.log (Real.log a) := by
    rw [hdef]; field_simp
  have I := logi_inv hlb hd
  have hr : 0 < Real.log b / Real.log a := by positivity
  -- one step
  have step : ∀ y, 0 < y → Real.logb a (Real.log b / Real.log a * (y + d))
      = Real.log b / Real.log a * (logi (Real.log b) d y + d) := by
    intro y hy
    rw [Real.logb, Real.log_mul hr.ne' (by linarith), Real.log_div hlb.ne' hla.ne', ← hdb, logi]
    field_simp; ring
  have hit : ∀ j ≤ n, (Real.logb a)^[j] (Real.log b / Real.log a * ((er (Real.log b))^[n] x + d))
      = Real.log b / Real.log a * ((logi (Real.log b) d)^[j] ((er (Real.log b))^[n] x) + d) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega), step _ (I.iter_pos x (by omega) le_rfl),
        Function.iterate_succ_apply']
  rw [← hit n le_rfl, muSeq, ← er_log (by linarith : 0 < b), Function.iterate_add_apply, Nat.add_comm n 2,
    Function.iterate_add_apply (er (Real.log b))]
  congr 1
  set y := (er (Real.log b))^[n] x
  change Real.logb a (Real.logb a (er (Real.log b) (er (Real.log b) y))) = _
  have e1 : Real.logb a (er (Real.log b) (er (Real.log b) y))
      = Real.log b / Real.log a * er (Real.log b) y := by
    rw [Real.logb, er, Real.log_exp]; ring
  have e2 : Real.log (er (Real.log b) y) = Real.log b * y := Real.log_exp _
  rw [e1, Real.logb, Real.log_mul hr.ne' (show er (Real.log b) y ≠ 0 from (Real.exp_pos _).ne'), e2,
    Real.log_div hlb.ne' hla.ne', ← hdb]
  field_simp; ring

/-- `μ_{a,b}` is an affine function of a function `h` as in the main theorem. -/
theorem mu_conj {S : Set ℝ} (D : Dom (Real.log b) S) :
    ∃ d > 0, ∃ h : ℝ → ℝ, Conj (Real.log b) d 0 S h ∧
      (∀ x ∈ S, Tendsto (fun n => muSeq a b n x) atTop (𝓝 (mu a b x))) ∧
      ∀ x ∈ S, mu a b x = Real.log b / Real.log a * (h x + d) := by
  have hd := shift_pos ha hab
  obtain ⟨h, h1, h2⟩ := (logi_inv D.hβ hd).exists_limit D hd le_rfl
  have h3 : ∀ x ∈ S, Tendsto (fun n => muSeq a b n x) atTop (𝓝 (Real.log b / Real.log a *
      (h x + (Real.log (Real.log b) - Real.log (Real.log a)) / Real.log b))) := by
    intro x hx
    rw [← tendsto_add_atTop_iff_nat 2]
    simp only [muSeq_eq ha hab]
    exact ((h1 x hx).add_const _).const_mul _
  exact ⟨_, hd, h, h2, fun x hx => tendsto_nhds_limUnder ⟨_, h3 x hx⟩,
    fun x hx => (h3 x hx).limUnder_eq⟩

/-- **The change of base is nowhere analytic**, and neither is an Abel function `A ∘ μ_{a,b}`
with analytic `A`, `A' ≠ 0`, nor an inverse function of it. -/
theorem change_of_base {S : Set ℝ} (D : Dom (Real.log b) S) :
    (∀ x ∈ S, Tendsto (fun n => muSeq a b n x) atTop (𝓝 (mu a b x))) ∧
    (∀ x ∈ S, mu a b (b ^ x) = a ^ mu a b x) ∧
    (∀ x ∈ S, ContinuousAt (mu a b) x ∧ ¬ AnalyticAt ℝ (mu a b) x) ∧
    ∀ A : ℝ → ℝ, (∀ x ∈ S, AnalyticAt ℝ A (mu a b x) ∧ deriv A (mu a b x) ≠ 0) →
      (∀ x ∈ S, ¬ AnalyticAt ℝ (fun y => A (mu a b y)) x) ∧
      ∀ σ : ℝ → ℝ, (∀ x ∈ S, σ (A (mu a b x)) = x) →
        ∀ x ∈ S, ¬ AnalyticAt ℝ σ (A (mu a b x)) := by
  have hla := Real.log_pos ha
  have hlb := D.hβ
  have hr : Real.log b / Real.log a ≠ 0 := by positivity
  obtain ⟨d, hd, h, J, h1, h2⟩ := mu_conj ha hab D
  have hev : ∀ x ∈ S, (fun y => Real.log b / Real.log a * (h y + d)) =ᶠ[𝓝 x] mu a b :=
    fun x hx => by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy using (h2 y hy).symm
  have hcont : ∀ x ∈ S, ContinuousAt (mu a b) x := fun x hx =>
    (((J.continuousAt hx).add_const d).const_mul _).congr (hev x hx)
  have comp : ∀ A : ℝ → ℝ, (∀ x ∈ S, AnalyticAt ℝ A (mu a b x) ∧ deriv A (mu a b x) ≠ 0) →
      ∀ x ∈ S, ¬ AnalyticAt ℝ (fun y => A (mu a b y)) x := by
    intro A hA x hx ha'
    obtain ⟨hA1, hA2⟩ := hA x hx
    rw [h2 x hx] at hA1 hA2
    set T : ℝ → ℝ := fun y => Real.log b / Real.log a * (y + d) with hT
    have hTd : HasDerivAt T (Real.log b / Real.log a) (h x) := by
      simpa using ((hasDerivAt_id (h x)).add_const d).const_mul (Real.log b / Real.log a)
    have hTa : AnalyticAt ℝ T (h x) := by rw [hT]; fun_prop
    refine J.comp_not_analyticAt (A := fun y => A (T y)) hx
      (AnalyticAt.comp (g := A) (f := T) hA1 hTa) ?_ (ha'.congr ?_)
    · have := (hA1.differentiableAt.hasDerivAt).comp (h x) hTd
      rw [show deriv (fun y => A (T y)) (h x) = _ from this.deriv]
      exact mul_ne_zero hA2 hr
    · filter_upwards [hev x hx] with y hy
      change A (mu a b y) = A (Real.log b / Real.log a * (h y + d)); rw [← hy]
  refine ⟨h1, fun x hx => ?_, fun x hx => ⟨hcont x hx, ?_⟩, fun A hA => ⟨comp A hA, ?_⟩⟩
  · have h3 : Tendsto (fun n => a ^ muSeq a b (n + 1) x) atTop (𝓝 (a ^ mu a b x)) :=
      ((Real.continuous_const_rpow (by linarith)).tendsto _).comp
        ((h1 x hx).comp (tendsto_add_atTop_nat 1))
    have hx' : b ^ x ∈ S := by
      have := D.maps x hx; rwa [er_log (by linarith)] at this
    refine tendsto_nhds_unique (h1 _ hx') (Tendsto.congr' ?_ h3)
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpos : 0 < muSeq a b (k + 2) (b ^ x) := by
      rw [muSeq_eq ha hab]
      have hdp := shift_pos ha hab
      have := (logi_inv hlb hdp).low (b ^ x) k k le_rfl _ le_rfl
      rw [Nat.sub_self] at this
      have h4 : 0 < b ^ x := Real.rpow_pos_of_pos (by linarith) _
      have h5 := h4.trans_le this
      positivity
    have e : muSeq a b (k + 2 + 1) x = Real.logb a (muSeq a b (k + 2) (b ^ x)) := by
      rw [muSeq, Function.iterate_succ_apply', Function.iterate_succ_apply]; rfl
    rw [e, Real.rpow_logb (by linarith) (by linarith) hpos]
  · exact comp id (fun y hy => ⟨analyticAt_id, by simp⟩) x hx
  · intro σ hσ x hx
    exact inverse_not_analyticAt D.isOpen
      (fun y hy => ContinuousAt.comp (g := A) (hA y hy).1.continuousAt (hcont y hy))
      (comp A hA) hσ hx
end

lemma dom_of_gt {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) : Dom (Real.log b) univ :=
  dom_univ ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hb)).2 hb)

/-- `b > e^(1/e)`: the change of base is analytic at no real number. -/
theorem mu_not_analyticAt {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (hb : Real.exp (Real.exp (-1)) < b) (x : ℝ) : ¬ AnalyticAt ℝ (mu a b) x :=
  ((change_of_base ha hab (dom_of_gt hb)).2.2.1 x (mem_univ x)).2

/-- `b ≤ e^(1/e)`: the change of base is analytic at no number above the upper fixed point `p`
of `b^x` (the one with `p ≥ e`). -/
theorem mu_not_analyticAt_of_fixed {a b p : ℝ} (ha : 1 < a) (hab : a < b) (hp : b ^ p = p)
    (hpe : Real.exp 1 ≤ p) {x : ℝ} (hx : p < x) : ¬ AnalyticAt ℝ (mu a b) x := by
  have hb : 0 < b := by linarith
  have D : Dom (Real.log b) (Ioi p) :=
    dom_Ioi (Real.log_pos (ha.trans hab)) (by rw [er_log hb]; exact hp) hpe
  exact ((change_of_base ha hab D).2.2.1 x hx).2

/-- Consequence: a nowhere analytic super-logarithm differs from each super-logarithm `K` that is
analytic somewhere (for example Kneser's) by more than a constant. -/
theorem not_eq_add_const {F K : ℝ → ℝ} {x : ℝ} (hF : ¬ AnalyticAt ℝ F x) (hK : AnalyticAt ℝ K x) :
    ¬ ∃ c, ∀ y, F y = K y + c := by
  rintro ⟨c, hc⟩
  exact hF ((hK.add analyticAt_const).congr (Eventually.of_forall fun y => (hc y).symm))

end NonAnalytic
