/-
Existence of the limit `h = lim L^n ∘ exp_b^n`, where `L` is an inverse function of
`f(y) = exp(β y) - κ exp(-q β y)`, and orbits of `exp(β x)` that tend to infinity.
-/
import NonAnalyticLean.Compose

open Set Filter Topology

namespace NonAnalytic

/-- an open set, unbounded above, on which the iterates of `exp (β x)` tend to infinity -/
structure Dom (β : ℝ) (S : Set ℝ) : Prop where
  hβ : 0 < β
  isOpen : IsOpen S
  up : ∀ x ∈ S, ∀ y, x ≤ y → y ∈ S
  maps : ∀ x ∈ S, er β x ∈ S
  top : ∀ x ∈ S, Tendsto (fun n => (er β)^[n] x) atTop atTop

lemma er_strictMono {β : ℝ} (hb : 0 < β) : StrictMono (er β) := fun x y h =>
  Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left h hb)

lemma er_continuous (β : ℝ) : Continuous (er β) := by unfold er; fun_prop

lemma tendsto_iterate_atTop {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (h : ∀ y, x ≤ y → y < f y) : Tendsto (fun n => f^[n] x) atTop atTop := by
  have hge : ∀ n, x ≤ f^[n] x := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (h _ ih).le
  have hm : Monotone fun n => f^[n] x := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact (h _ (hge n)).le
  rcases tendsto_atTop_of_monotone hm with h1 | ⟨l, hl⟩
  · exact h1
  · have h2 := isFixedPt_of_tendsto_iterate hl hf.continuousAt
    have h3 : x ≤ l := ge_of_tendsto' hl hge
    exact absurd h2 (h l h3).ne'

lemma dom_univ {β : ℝ} (hβ : Real.exp (-1) < β) : Dom β univ where
  hβ := (Real.exp_pos _).trans hβ
  isOpen := isOpen_univ
  up := fun _ _ _ _ => mem_univ _
  maps := fun _ _ => mem_univ _
  top := fun x _ => by
    refine tendsto_iterate_atTop (er_continuous β) fun y _ => ?_
    have hp := Real.exp_pos (β * y)
    rcases le_or_gt y 0 with h | h
    · exact h.trans_lt hp
    · have h1 := Real.add_one_le_exp (β * y - 1)
      have h2 : er β y = Real.exp 1 * Real.exp (β * y - 1) := by
        rw [er, ← Real.exp_add]; congr 1; ring
      have h3 : 1 < Real.exp 1 * β := by
        have := mul_lt_mul_of_pos_left hβ (Real.exp_pos 1)
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      rw [h2]
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
      nlinarith

lemma dom_Ioi {β p : ℝ} (hβ : 0 < β) (hp : er β p = p) (hpe : Real.exp 1 ≤ p) :
    Dom β (Ioi p) := by
  have hp0 : 0 < p := (Real.exp_pos _).trans_le hpe
  have hlog : Real.log p = β * p := by rw [← Real.log_exp (β * p)]; congr 1; exact hp.symm
  have h1 : 1 ≤ β * p := by rw [← hlog, Real.le_log_iff_exp_le hp0]; exact hpe
  have key : ∀ y, p < y → y < er β y := by
    intro y hy
    have hy0 := hp0.trans hy
    have h2 : Real.log (y / p) < y / p - 1 :=
      Real.log_lt_sub_one_of_pos (by positivity) (by
        rw [ne_eq, div_eq_one_iff_eq hp0.ne']; exact hy.ne')
    rw [Real.log_div hy0.ne' hp0.ne', hlog] at h2
    rw [er, ← Real.log_lt_iff_lt_exp hy0]
    have h3 : 0 < y / p - 1 := by rw [sub_pos, one_lt_div hp0]; exact hy
    have h4 : β * y = β * p * (y / p - 1) + β * p := by field_simp; ring
    nlinarith
  exact
  { hβ := hβ, isOpen := isOpen_Ioi, up := fun x hx y hxy => lt_of_lt_of_le hx hxy
    maps := fun x hx => lt_trans hx (key x hx)
    top := fun x hx => tendsto_iterate_atTop (er_continuous β)
      fun y hy => key y (lt_of_lt_of_le hx hy) }

/-- properties of the inverse function `L` of `f` that are used for the limit -/
structure Inv (β κ q : ℝ) (L : ℝ → ℝ) : Prop where
  mono : ∀ y z, 0 < y → y ≤ z → L y ≤ L z
  ge : ∀ y, y ≤ L (er β y)
  le : ∀ᶠ y in atTop, L (er β y + 1) ≤ y + 1
  inv : ∀ z, 0 < z → fr β κ q (L z) = z

namespace Inv
variable {β κ q : ℝ} {L : ℝ → ℝ} (I : Inv β κ q L)
include I

lemma low (x : ℝ) (n : ℕ) : ∀ j ≤ n, ∀ z, (er β)^[n] x ≤ z → (er β)^[n - j] x ≤ L^[j] z := by
  intro j
  induction j with
  | zero => intro _ z hz; simpa using hz
  | succ j ih =>
    intro hj z hz
    have h1 := ih (by omega) z hz
    have e : n - j = (n - (j + 1)) + 1 := by omega
    rw [e, Function.iterate_succ_apply'] at h1
    rw [Function.iterate_succ_apply']
    exact (I.ge _).trans (I.mono _ _ (Real.exp_pos _) h1)

lemma iter_pos (x : ℝ) {n j : ℕ} (hj : j < n) {z : ℝ} (hz : (er β)^[n] x ≤ z) : 0 < L^[j] z := by
  have h1 := I.low x n j hj.le z hz
  have e : n - j = (n - (j + 1)) + 1 := by omega
  rw [e, Function.iterate_succ_apply'] at h1
  exact (Real.exp_pos _).trans_le h1

lemma iter_mono (x : ℝ) (n : ℕ) : ∀ j ≤ n, ∀ z z', (er β)^[n] x ≤ z → z ≤ z' →
    L^[j] z ≤ L^[j] z' := by
  intro j
  induction j with
  | zero => intro _ z z' _ h; exact h
  | succ j ih =>
    intro hj z z' hz h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact I.mono _ _ (I.iter_pos x (by omega) hz) (ih (by omega) z z' hz h)

lemma iter_inv (x : ℝ) (n : ℕ) : ∀ j ≤ n, ∀ z, (er β)^[n] x ≤ z →
    (fr β κ q)^[j] (L^[j] z) = z := by
  intro j
  induction j with
  | zero => intro _ z _; rfl
  | succ j ih =>
    intro hj z hz
    rw [Function.iterate_succ_apply (fr β κ q), Function.iterate_succ_apply' L,
      I.inv _ (I.iter_pos x (by omega) hz)]
    exact ih (by omega) z hz

lemma seq_mono (x : ℝ) : Monotone fun n => L^[n] ((er β)^[n] x) :=
  monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply L, Function.iterate_succ_apply' (er β)]
    exact I.iter_mono x n n le_rfl _ _ le_rfl (I.ge _)

/-- Existence of `h`, and `h` satisfies the assumptions of the main theorem. -/
theorem exists_limit {S : Set ℝ} (D : Dom β S) (hκ : 0 < κ) (hq : 0 ≤ q) :
    ∃ h : ℝ → ℝ, (∀ x ∈ S, Tendsto (fun n => L^[n] ((er β)^[n] x)) atTop (𝓝 (h x))) ∧
      Conj β κ q S h := by
  have hb := D.hβ
  obtain ⟨a, ha⟩ := eventually_atTop.1
    ((I.le.and (Conj.eventually_two_mul_le hb)).and (eventually_ge_atTop 0))
  -- to the right of `a` the sequence is bounded by `x + 1`
  have hstay : ∀ x, a ≤ x → ∀ n, a ≤ (er β)^[n] x := by
    intro x hx n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 := (ha _ ih).1.2; have h2 := (ha _ ih).2; linarith
  have hbd : ∀ x, a ≤ x → ∀ n, L^[n] ((er β)^[n] x + 1) ≤ x + 1 := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ ih
      rw [Function.iterate_succ_apply L, Function.iterate_succ_apply' (er β)]
      refine I.iter_mono x n n le_rfl _ _ ?_ (ha _ (hstay x hx n)).1.1
      refine (I.ge _).trans (I.mono _ _ (Real.exp_pos _) (by linarith))
  have hbd2 : ∀ x, a ≤ x → ∀ n, L^[n] ((er β)^[n] x) ≤ x + 1 := fun x hx n =>
    (I.iter_mono x n n le_rfl _ _ le_rfl (by linarith)).trans (hbd x hx n)
  have hex : ∀ x ∈ S, ∃ l, Tendsto (fun n => L^[n] ((er β)^[n] x)) atTop (𝓝 l) := by
    intro x hx
    obtain ⟨m, hm⟩ := ((D.top x hx).eventually_ge_atTop a).exists
    have hB : ∀ n, L^[n + m] ((er β)^[n + m] x) ≤ L^[m] ((er β)^[m] x + 1) := by
      intro n
      rw [Nat.add_comm n m, Function.iterate_add_apply L m n, Nat.add_comm m n,
        Function.iterate_add_apply (er β) n m]
      refine I.iter_mono x m m le_rfl _ _ ?_ (hbd2 _ hm n)
      exact I.seq_mono ((er β)^[m] x) (Nat.zero_le n)
    refine ⟨_, tendsto_atTop_ciSup (I.seq_mono x) ⟨L^[m] ((er β)^[m] x + 1), ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact (I.seq_mono x (Nat.le_add_right n m)).trans (hB n)
  choose! h hh using hex
  refine ⟨h, hh, ?_⟩
  exact
  { hβ := hb, hκ := hκ, hq := hq, isOpen := D.isOpen, up := D.up, maps := D.maps, top := D.top
    eq := fun x hx => by
      have hc : Continuous (fr β κ q) := by unfold fr; fun_prop
      have h1 := (hc.tendsto (h x)).comp ((hh x hx).comp (tendsto_add_atTop_nat 1))
      refine tendsto_nhds_unique (hh _ (D.maps x hx)) (h1.congr fun n => ?_)
      simp only [Function.comp]
      rw [Function.iterate_succ_apply' L, I.inv _ (I.iter_pos x (Nat.lt_succ_self n) le_rfl),
        Function.iterate_succ_apply]
    ge := fun x hx => ge_of_tendsto' (hh x hx) fun n => I.seq_mono x (Nat.zero_le n)
    bdd := ⟨a, 1, fun x hx hax => le_of_tendsto' (hh x hx) (hbd2 x hax)⟩ }

end Inv
end NonAnalytic
