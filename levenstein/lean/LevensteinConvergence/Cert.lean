import LevensteinConvergence.OrbitE

/-! # Certificates: orbits of small disks under `log` and `exp` -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- centre `x + iy`, radius `ρ`, and a bound `B` for the distance to the fixed point -/
structure Ent where
  x : ℤ
  y : ℤ
  ρ : ℤ
  B : ℤ

noncomputable def Ent.pt (e : Ent) : ℂ := cx e.x e.y
/-- the disk -/
noncomputable def Ent.D (e : Ent) : Set ℂ := closedBall e.pt (e.ρ / (T : ℝ))

lemma Ent.mem_D {e : Ent} {z : ℂ} : z ∈ e.D ↔ ‖z - e.pt‖ ≤ e.ρ / (T : ℝ) := by
  rw [Ent.D, mem_closedBall, dist_eq_norm]

def node (e : Ent) : Bool :=
  decide (0 < e.ρ) && decide (e.ρ < e.y) && decide (0 ≤ e.B - e.ρ - 64) &&
  decide ((e.x - PX) * (e.x - PX) + (e.y - PY) * (e.y - PY)
    ≤ (e.B - e.ρ - 64) * (e.B - e.ρ - 64)) &&
  decide (3 * e.B < 2 * 1475856900)

/-- bound for the argument of one factor, in units `2^{-30}` -/
def cr (e : Ent) : ℤ := (7854 * e.B * T) / (10000 * (1475856900 - e.B)) + 1

/-- the disk of `e` is mapped by `log` into the disk of `e'` -/
def down (e e' : Ent) : Bool :=
  let δ := e.ρ + 16
  let K := δ * T / e'.ρ + 1
  expok e'.x e'.y e.x e.y && decide (0 < e'.ρ) && decide (e'.ρ ≤ T) && decide (0 ≤ e'.y) &&
  decide (e'.y ≤ 3 * T) && decide (0 ≤ K) &&
  decide ((16 + δ + K) * (16 + δ + K) ≤ e.x * e.x + e.y * e.y)

/-- the disk of `e'` is mapped by `exp` into the disk of `e` -/
def up (e e' : Ent) : Bool :=
  let K := (e.ρ - 16) * (T - e'.ρ) / e'.ρ
  expok e'.x e'.y e.x e.y && decide (0 < e'.ρ) && decide (e'.ρ < T) &&
  decide (e'.y + e'.ρ ≤ 3 * T) && decide (16 ≤ K) &&
  decide (e.x * e.x + e.y * e.y ≤ (K - 16) * (K - 16))

def chk (st : Ent → Ent → Bool) : Ent → List Ent → Bool
  | e, [] => node e
  | e, e' :: l => node e && st e e' && chk st e' l
def last : Ent → List Ent → Ent
  | e, [] => e
  | _, e' :: l => last e' l
def crs : Ent → List Ent → ℤ
  | _, [] => 0
  | e, e' :: l => cr e + crs e' l

lemma D_HH {e : Ent} (h : node e = true) {z : ℂ} (hz : z ∈ e.D) : z ∈ HH := by
  simp only [node, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := h
  rw [Ent.mem_D] at hz
  have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hz)).1
  have h4 : (e.ρ : ℝ) / (T : ℝ) < e.y / (T : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast h2) T_pos
  have h5 : e.pt.im = e.y / (T : ℝ) := rfl
  rw [mem_HH]; rw [Complex.sub_im, h5] at h3; linarith

variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma D_dist {e : Ent} (h : node e = true) {z : ℂ} (hz : z ∈ e.D) :
    ‖z - p‖ ≤ e.B / (T : ℝ) := by
  simp only [node, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, h3⟩, h4⟩, -⟩ := h
  rw [Ent.mem_D] at hz
  have h5 : ‖e.pt - cx PX PY‖ ≤ ((e.B - e.ρ - 64 : ℤ) : ℝ) / (T : ℝ) := by
    rw [Ent.pt, cx_sub]; exact norm_cx_le h3 h4
  have h6 := p_near B
  rw [norm_sub_rev] at h6
  calc ‖z - p‖ = ‖(z - e.pt) + (e.pt - cx PX PY) + (cx PX PY - p)‖ := by congr 1; ring
    _ ≤ e.ρ / (T : ℝ) + ((e.B - e.ρ - 64 : ℤ) : ℝ) / (T : ℝ) + 64 / (T : ℝ) :=
      norm_add₃_le.trans (add_le_add (add_le_add hz h5) h6)
    _ = _ := by push_cast; ring

lemma D_gk {e : Ent} (h : node e = true) {z : ℂ} (hz : z ∈ e.D) :
    |(gk p z).im| ≤ cr e / (T : ℝ) := by
  have h1 := D_dist B h hz
  have h0 := D_HH h hz
  simp only [node, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨k1, -⟩, k2⟩, -⟩, h5⟩ := h
  have hB0 : 0 ≤ e.B := by omega
  have h6 : (3 : ℝ) * e.B < 2 * 1475856900 := by exact_mod_cast h5
  have hB0' : (0 : ℝ) ≤ e.B := by exact_mod_cast hB0
  have hT := T_pos
  refine (gk_im B h0 h1 (P := 1475856900 / (T : ℝ)) (by positivity) (norm_p_ge B) ?_).trans ?_
  · rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h6 hT
  · have hd : (0 : ℝ) < 1475856900 - e.B := by linarith
    have e1 : (e.B / (T : ℝ)) / (2 * (1475856900 / (T : ℝ) - e.B / (T : ℝ)))
        = e.B / (2 * (1475856900 - e.B)) := by
      rw [← sub_div]; field_simp
    rw [e1]
    have hdz : 0 < 10000 * (1475856900 - e.B) := by omega
    have h7 := Int.lt_ediv_add_one_mul_self (7854 * e.B * T) hdz
    have h8 : (7854 * e.B * (T : ℝ)) < cr e * (10000 * (1475856900 - e.B)) := by
      rw [cr]; exact_mod_cast h7
    have hπ : π / 2 ≤ 1.5708 := by linarith [Real.pi_lt_d4]
    calc π / 2 * (e.B / (2 * (1475856900 - e.B))) ≤ 1.5708 * (e.B / (2 * (1475856900 - e.B))) := by
          gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ hT, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        generalize ((T : ℤ) : ℝ) = t at h8 ⊢
        linarith

omit B in
lemma down_sound {e e' : Ent} (h : down e e' = true) {z : ℂ} (hz : z ∈ e.D) (hH : z ∈ HH) :
    Complex.log z ∈ e'.D := by
  simp only [down, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  set K := (e.ρ + 16) * T / e'.ρ + 1 with hK
  have hT := T_pos
  rw [Ent.mem_D] at hz ⊢
  have hE := expok_sound h1
  change ‖cexp e'.pt - e.pt‖ ≤ _ at hE
  have h8 : ((16 + (e.ρ + 16) + K : ℤ) : ℝ) / (T : ℝ) ≤ ‖e.pt‖ := le_norm_cx h7
  have h9 : ((e.ρ + 16 + K : ℤ) : ℝ) / (T : ℝ) ≤ ‖cexp e'.pt‖ := by
    have := norm_sub_norm_le e.pt (cexp e'.pt)
    rw [norm_sub_rev] at this
    have e1 : ((16 + (e.ρ + 16) + K : ℤ) : ℝ) / (T : ℝ)
      = ((e.ρ + 16 + K : ℤ) : ℝ) / (T : ℝ) + 16 / (T : ℝ) := by push_cast; ring
    linarith
  have hδ : ‖z - cexp e'.pt‖ ≤ ((e.ρ + 16 : ℤ) : ℝ) / (T : ℝ) := by
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ e.pt _
      _ ≤ e.ρ / (T : ℝ) + 16 / (T : ℝ) := add_le_add hz (by rw [norm_sub_rev]; exact hE)
      _ = _ := by push_cast; ring
  have h10 : (e.ρ + 16) * T < K * e'.ρ := Int.lt_ediv_add_one_mul_self _ h2
  have hKp : 0 < K ∨ K = 0 := by omega
  have hδ0 : 0 ≤ ((e.ρ + 16 : ℤ) : ℝ) / (T : ℝ) := (norm_nonneg _).trans hδ
  have hρ0 : 0 ≤ e.ρ + 16 := by
    by_contra hc; rw [not_le] at hc
    have : ((e.ρ + 16 : ℤ) : ℝ) / (T : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hc) hT
    linarith
  have hK0 : 0 < K := by
    rcases hKp with h | h
    · exact h
    · rw [h] at h10; have : (0 : ℤ) ≤ (e.ρ + 16) * T := mul_nonneg hρ0 (by norm_num)
      omega
  have h11 : ((K : ℤ) : ℝ) / (T : ℝ) ≤ ‖cexp e'.pt‖ - ((e.ρ + 16 : ℤ) : ℝ) / (T : ℝ) := by
    have e1 : ((e.ρ + 16 + K : ℤ) : ℝ) / (T : ℝ)
      = ((e.ρ + 16 : ℤ) : ℝ) / (T : ℝ) + (K : ℝ) / (T : ℝ) := by push_cast; ring
    linarith
  have him : e'.pt.im = e'.y / (T : ℝ) := rfl
  refine log_step hH hδ ?_ ?_ ?_ ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h11 (by positivity))
    rw [div_mul_div_comm, div_le_div_iff₀ hT (by positivity)]
    have : (((e.ρ + 16) * T : ℤ) : ℝ) ≤ ((K * e'.ρ : ℤ) : ℝ) := by exact_mod_cast h10.le
    rw [Int.cast_mul, Int.cast_mul] at this
    nlinarith
  · have : 0 < (K : ℝ) / (T : ℝ) := div_pos (by exact_mod_cast hK0) hT
    linarith
  · rw [him]; have : (0 : ℝ) ≤ e'.y := by exact_mod_cast h4
    positivity
  · rw [him, div_le_iff₀ hT]; exact_mod_cast h5
  · rw [div_le_one hT]; exact_mod_cast h3

omit B in
/-- `|e^z - e^{o}|` on a disk -/
lemma exp_ball {z o : ℂ} {ε : ℝ} (hz : ‖z - o‖ ≤ ε) (h1 : ε < 1) :
    ‖cexp z - cexp o‖ ≤ ‖cexp o‖ * (ε / (1 - ε)) := by
  have e : cexp z - cexp o = cexp o * (cexp (z - o) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; congr 2 <;> ring
  rw [e, norm_mul]
  have hε : 0 ≤ ε := (norm_nonneg _).trans hz
  gcongr
  have h2 : ‖cexp (z - o) - 1‖ ≤ Real.exp ‖z - o‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (z - o) 1
  have h3 : Real.exp ε ≤ 1 / (1 - ε) := by
    have := Real.add_one_le_exp (-ε)
    rw [Real.exp_neg] at this
    have h4 : 0 < 1 - ε := by linarith
    rw [le_div_iff₀ h4]
    calc Real.exp ε * (1 - ε) ≤ Real.exp ε * (Real.exp ε)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)
  have h4 : 0 < 1 - ε := by linarith
  calc _ ≤ Real.exp ε - 1 := h2.trans (sub_le_sub_right (Real.exp_le_exp.2 hz) _)
    _ ≤ 1 / (1 - ε) - 1 := by linarith
    _ = _ := by field_simp; ring

omit B in
lemma up_sound {e e' : Ent} (h : up e e' = true) {z : ℂ} (hz : z ∈ e'.D) (hH : z ∈ HH) :
    cexp z ∈ e.D ∧ Complex.log (cexp z) = z := by
  simp only [up, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  set K := (e.ρ - 16) * (T - e'.ρ) / e'.ρ with hK
  have hT := T_pos
  rw [Ent.mem_D] at hz ⊢
  have hE := expok_sound h1
  change ‖cexp e'.pt - e.pt‖ ≤ _ at hE
  have him : e'.pt.im = e'.y / (T : ℝ) := rfl
  constructor
  · have h8 : ‖e.pt‖ ≤ ((K - 16 : ℤ) : ℝ) / (T : ℝ) := norm_cx_le (by omega) h6
    have h9 : ‖cexp e'.pt‖ ≤ (K : ℝ) / (T : ℝ) := by
      have := norm_sub_norm_le (cexp e'.pt) e.pt
      have e1 : ((K - 16 : ℤ) : ℝ) / (T : ℝ) = (K : ℝ) / (T : ℝ) - 16 / (T : ℝ) := by
        push_cast; ring
      linarith
    have h3' : (e'.ρ : ℝ) < (T : ℝ) := by exact_mod_cast h3
    have h2' : (0 : ℝ) < e'.ρ := by exact_mod_cast h2
    have h10 := exp_ball hz (by rw [div_lt_one hT]; exact h3')
    have e2 : (e'.ρ : ℝ) / (T : ℝ) / (1 - e'.ρ / (T : ℝ)) = e'.ρ / ((T : ℝ) - e'.ρ) := by
      have : (T : ℝ) - e'.ρ ≠ 0 := by intro h; linarith
      have h7 : 1 - (e'.ρ : ℝ) / (T : ℝ) ≠ 0 := by
        intro h; apply this; field_simp at h; linarith
      field_simp
    rw [e2] at h10
    have h11 : K * e'.ρ ≤ (e.ρ - 16) * (T - e'.ρ) := Int.ediv_mul_le _ h2.ne'
    have h11' : (K : ℝ) * e'.ρ ≤ (e.ρ - 16) * ((T : ℝ) - e'.ρ) := by exact_mod_cast h11
    have hd : (0 : ℝ) < (T : ℝ) - e'.ρ := by linarith
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cexp e'.pt) _
      _ ≤ (K : ℝ) / (T : ℝ) * (e'.ρ / ((T : ℝ) - e'.ρ)) + 16 / (T : ℝ) := by
        refine add_le_add (h10.trans ?_) hE
        gcongr
      _ ≤ ((e.ρ : ℝ) - 16) / (T : ℝ) + 16 / (T : ℝ) := by
        gcongr
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hT]
        nlinarith
      _ = _ := by ring
  · have h7 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hz)).2
    rw [Complex.sub_im, him] at h7
    have h8 : (e'.y : ℝ) / (T : ℝ) + e'.ρ / (T : ℝ) ≤ 3 := by
      rw [← add_div, div_le_iff₀ hT]; exact_mod_cast h4
    have h9 := mem_HH.1 hH
    exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])

lemma chk_down : ∀ (l : List Ent) (e : Ent), chk down e l = true → ∀ z ∈ e.D,
    Complex.log^[l.length] z ∈ (last e l).D ∧ |(gs p l.length z).im| ≤ crs e l / (T : ℝ) := by
  intro l
  induction l with
  | nil => intro e _ z hz; exact ⟨hz, by simp [gs, crs]⟩
  | cons e' l ih =>
    intro e h z hz
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hH := D_HH h1 hz
    obtain ⟨h4, h5⟩ := ih e' h3 _ (down_sound h2 hz hH)
    refine ⟨by simpa [last] using h4, ?_⟩
    have h6 := D_gk B h1 hz
    rw [List.length_cons, gs, crs, Complex.add_im]
    push_cast
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add h6 h5)

lemma chk_up : ∀ (l : List Ent) (e : Ent), chk up e l = true → ∀ W ∈ (last e l).D,
    ∃ z ∈ e.D, Complex.log^[l.length] z = W ∧ |(gs p l.length z).im| ≤ crs e l / (T : ℝ) := by
  intro l
  induction l with
  | nil => intro e _ z hz; exact ⟨z, hz, rfl, by simp [gs, crs]⟩
  | cons e' l ih =>
    intro e h W hW
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨z', h4, h5, h6⟩ := ih e' h3 W hW
    have hn : node e' = true := by
      cases l with
      | nil => exact h3
      | cons a l => simp only [chk, Bool.and_eq_true] at h3; exact h3.1.1
    obtain ⟨h7, h8⟩ := up_sound h2 h4 (D_HH hn h4)
    refine ⟨cexp z', h7, by rw [List.length_cons, Function.iterate_succ_apply, h8, h5], ?_⟩
    have h9 := D_gk B h1 h7
    rw [List.length_cons, gs, crs, Complex.add_im, h8]
    push_cast
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add h9 h6)

omit B in
lemma chk_last (st : Ent → Ent → Bool) : ∀ (l : List Ent) (e : Ent), chk st e l = true →
    node (last e l) = true := by
  intro l
  induction l with
  | nil => intro e h; exact h
  | cons e' l ih =>
    intro e h
    simp only [chk, Bool.and_eq_true] at h
    exact ih e' h.2

end Num
end Levenstein
