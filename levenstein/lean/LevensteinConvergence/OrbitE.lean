import LevensteinConvergence.Num

/-! # Verified evaluation of the regular Abel function for base `e` -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- the fixed point in units `2^{-30}` -/
abbrev PX : ℤ := 341591103
abbrev PY : ℤ := 1435845901
/-- lower bound for `|p|` -/
abbrev PN : ℤ := 1475857000

lemma lg_one (z : ℂ) : lg (Real.exp 1) z = Complex.log z := by simp [lg]
lemma lg_one' : lg (Real.exp 1) = Complex.log := funext lg_one
lemma ex_one (z : ℂ) : ex (Real.exp 1) z = cexp z := by simp [ex]

lemma norm_sub_div (x y : ℤ) : ((x - y : ℤ) : ℝ) / (T : ℝ) = x / (T : ℝ) - y / (T : ℝ) := by
  push_cast; ring

variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma exp_p : cexp p = p := by simpa using B.fix
lemma im_p_lt : p.im < π := by simpa using B.im_lt

omit B in
lemma log_step {z o' : ℂ} {δ ε : ℝ} (hz : z ∈ HH) (hz' : ‖z - cexp o'‖ ≤ δ)
    (hε : δ ≤ ε * (‖cexp o'‖ - δ)) (hδ : δ < ‖cexp o'‖) (h0 : 0 ≤ o'.im) (h1 : o'.im ≤ 3)
    (h2 : ε ≤ 1) : ‖Complex.log z - o'‖ ≤ ε := by
  refine log_near (Complex.exp_log (ne_zero_of_HH hz)) hz' hε hδ ?_
  rw [Complex.log_im]
  have h3 := (arg_HH hz)
  have h4 := Real.pi_gt_three
  have : |z.arg - o'.im| < 3 + π - 3 + 1 := by rw [abs_lt]; constructor <;> linarith [h3.1, h3.2]
  linarith

/-- the fixed point is where it should be -/
lemma p_near : ‖p - cx PX PY‖ ≤ 64 / (T : ℝ) := by
  have h1 : ‖cexp (cx PX PY) - cx PX PY‖ ≤ 16 / (T : ℝ) := expok_sound (by decide +kernel)
  have h2 : (1475857000 : ℝ) / (T : ℝ) ≤ ‖cx PX PY‖ := by
    have := le_norm_cx (x := PX) (y := PY) (d := PN) (by norm_num)
    simpa using this
  have h3 : ‖cx PX PY‖ - 16 / (T : ℝ) ≤ ‖cexp (cx PX PY)‖ := by
    have := norm_sub_norm_le (cx PX PY) (cexp (cx PX PY))
    rw [norm_sub_rev] at this; linarith
  have him : (cx PX PY).im = PY / (T : ℝ) := rfl
  have hstep : ∀ z ∈ closedBall (cx PX PY) (64 / (T : ℝ)), z ∈ HH →
      Complex.log z ∈ closedBall (cx PX PY) (64 / (T : ℝ)) := by
    intro z hz hzH
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h4 : ‖z - cexp (cx PX PY)‖ ≤ 80 / (T : ℝ) := by
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cx PX PY) _
        _ ≤ 64 / (T : ℝ) + 16 / (T : ℝ) := add_le_add hz (by rw [norm_sub_rev]; exact h1)
        _ = _ := by ring
    refine log_step hzH h4 ?_ ?_ ?_ ?_ ?_
    · norm_num at h2 h3 ⊢; linarith
    · norm_num at h2 h3 ⊢; linarith
    · rw [him]; norm_num
    · rw [him]; norm_num
    · norm_num
  have hH : cx PX PY ∈ HH := by rw [mem_HH, him]; norm_num
  have h5 : ∀ n, (lg (Real.exp 1))^[n] (cx PX PY) ∈ closedBall (cx PX PY) (64 / (T : ℝ)) := by
    intro n
    induction n with
    | zero => exact mem_closedBall_self (by norm_num)
    | succ n ih =>
      rw [Function.iterate_succ_apply', lg_one]
      exact hstep _ ih (B.iter_mem hH n)
  have h6 := isClosed_closedBall.mem_of_tendsto (B.tendsto_iter hH) (Eventually.of_forall h5)
  rwa [mem_closedBall, dist_eq_norm] at h6

lemma norm_p_ge : (1475856900 : ℝ) / (T : ℝ) ≤ ‖p‖ := by
  have h2 : (1475857000 : ℝ) / (T : ℝ) ≤ ‖cx PX PY‖ := by
    have := le_norm_cx (x := PX) (y := PY) (d := PN) (by norm_num)
    simpa using this
  have := norm_sub_norm_le (cx PX PY) p
  rw [norm_sub_rev] at this
  have h3 := p_near B
  norm_num at h2 h3 ⊢; linarith

lemma norm_p_le : ‖p‖ ≤ 1475920000 / (T : ℝ) := by
  have h2 : ‖cx PX PY‖ ≤ (1475919400 : ℝ) / (T : ℝ) := by
    have := norm_cx_le (x := PX) (y := PY) (d := 1475919400) (by norm_num) (by norm_num)
    simpa using this
  have := norm_sub_norm_le p (cx PX PY)
  have h3 := p_near B
  norm_num at h2 h3 ⊢; linarith

lemma log_div_p {z : ℂ} (hz : z ∈ HH) : Complex.log z - p = Complex.log (z / p) := by
  have h1 := arg_HH hz
  have h2 := B.im_pos
  have h3 := im_p_lt B
  have e : cexp (Complex.log z - p) = z / p := by
    rw [Complex.exp_sub, Complex.exp_log (ne_zero_of_HH hz), exp_p B]
  rw [← e, Complex.log_exp] <;> rw [Complex.sub_im, Complex.log_im] <;> linarith [h1.1, h1.2]

omit B in
lemma log_le {u : ℂ} (hu : ‖u‖ < 1) : ‖Complex.log (1 + u)‖ ≤ ‖u‖ / (1 - ‖u‖) := by
  have h3 : 0 < 1 - ‖u‖ := sub_pos.2 hu
  refine (Complex.norm_log_one_add_le hu).trans ?_
  rw [← sub_nonneg]
  have : ‖u‖ / (1 - ‖u‖) - (‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 + ‖u‖) = ‖u‖ ^ 2 / (2 * (1 - ‖u‖)) := by
    field_simp; ring
  rw [this]; positivity

/-- `gk = log (1+u)` with a small `u` -/
lemma gk_form {z : ℂ} (hz : z ∈ HH) {β : ℝ} (hβ : ‖z - p‖ ≤ β * ‖p‖) (hβ1 : β < 1) :
    ∃ u : ℂ, gk p z = Complex.log (1 + u) ∧ ‖u‖ ≤ β / (2 * (1 - β)) := by
  have hp : p ≠ 0 := B.p_ne
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hβ0 : 0 ≤ β := by
    have := (norm_nonneg _).trans hβ
    by_contra h; rw [not_le] at h; nlinarith
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  rcases eq_or_ne z p with rfl | hne
  · exact ⟨0, by rw [B.gk_p]; simp, by rw [norm_zero]; positivity⟩
  set v := z / p - 1 with hv
  have hvn : ‖v‖ ≤ β := by
    have : v = (z - p) / p := by rw [hv]; field_simp
    rw [this, norm_div, div_le_iff₀ hpn]; exact hβ
  have hv0 : v ≠ 0 := by
    intro h; rw [hv, sub_eq_zero, div_eq_one_iff_eq hp] at h; exact hne h
  have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hlog : Complex.log z - p = Complex.log (1 + v) := by
    rw [log_div_p B hz, hv]; congr 1; ring
  refine ⟨(Complex.log (1 + v) - v) / v, ?_, ?_⟩
  · rw [gk]; congr 1
    have h := sub_smul_dslope Complex.log p z
    rw [smul_eq_mul, B.log_p] at h
    simp only [Real.log_exp, Complex.ofReal_one, mul_one] at h
    rw [hlog] at h
    have h2 : z - p = p * v := by rw [hv]; field_simp
    rw [h2] at h
    field_simp
    linear_combination h
  · have h3 := Complex.norm_log_one_add_sub_self_le (hvn.trans_lt hβ1)
    have h4 : 0 < 1 - ‖v‖ := by linarith
    rw [norm_div, div_le_iff₀ hv0']
    refine h3.trans ?_
    have h5 : (1 - ‖v‖)⁻¹ ≤ (1 - β)⁻¹ := by gcongr
    calc ‖v‖ ^ 2 * (1 - ‖v‖)⁻¹ / 2 = ‖v‖ * (1 - ‖v‖)⁻¹ / 2 * ‖v‖ := by ring
      _ ≤ β * (1 - β)⁻¹ / 2 * ‖v‖ := by gcongr
      _ = _ := by field_simp

/-- crude bound for the argument of one factor -/
lemma gk_im {z : ℂ} (hz : z ∈ HH) {b P : ℝ} (hb : ‖z - p‖ ≤ b) (hP : 0 < P) (hP' : P ≤ ‖p‖)
    (h3 : 3 * b < 2 * P) : |(gk p z).im| ≤ π / 2 * (b / (2 * (P - b))) := by
  have hb0 := (norm_nonneg _).trans hb
  have h1 : b / P < 2 / 3 := by rw [div_lt_iff₀ hP]; linarith
  obtain ⟨u, hu, hun⟩ := gk_form B hz (β := b / P) (by
    refine hb.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hP]; gcongr) (by linarith)
  have e : b / P / (2 * (1 - b / P)) = b / (2 * (P - b)) := by
    have : P - b ≠ 0 := by intro h; linarith
    have : 1 - b / P ≠ 0 := by intro h; linarith
    field_simp
  rw [e] at hun
  have h4 : b / (2 * (P - b)) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [hu, Complex.log_im]
  exact (arg_near (hun.trans_lt h4)).trans (by gcongr)

/-- the tail of the series near `p` -/
lemma GG_near {z : ℂ} (hz : z ∈ HH) (h : ‖z - p‖ ≤ 1 / 50) :
    ‖GG (Real.exp 1) p z‖ ≤ 2 * ‖z - p‖ := by
  have hP : (1.374 : ℝ) ≤ ‖p‖ := by
    refine le_trans ?_ (norm_p_ge B); norm_num
  have hpn : 0 < ‖p‖ := by linarith
  have key : ∀ w ∈ HH, ‖w - p‖ ≤ 1 / 50 →
      ‖Complex.log w - p‖ ≤ 3 / 4 * ‖w - p‖ ∧ ‖gk p w‖ ≤ 1 / 2 * ‖w - p‖ := by
    intro w hw hwp
    set x := ‖w - p‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hβ : x / ‖p‖ ≤ 0.728 * x := by
      rw [div_le_iff₀ hpn]; nlinarith
    have hβ0 : 0 ≤ x / ‖p‖ := by positivity
    have hβ1 : x / ‖p‖ < 0.015 := by linarith
    constructor
    · have e : Complex.log w - p = Complex.log (1 + (w - p) / p) := by
        rw [log_div_p B hw]; congr 1; have := B.p_ne; field_simp; ring
      have hn : ‖(w - p) / p‖ = x / ‖p‖ := norm_div _ _
      rw [e]
      refine (log_le (by rw [hn]; linarith)).trans ?_
      rw [hn, div_le_iff₀ (by linarith)]; nlinarith
    · obtain ⟨u, hu, hun⟩ := gk_form B hw (β := x / ‖p‖) (by rw [div_mul_cancel₀ _ hpn.ne']) (by linarith)
      have h1 : ‖u‖ ≤ 0.37 * x := by
        refine hun.trans ?_
        rw [div_le_iff₀ (by linarith)]; nlinarith
      rw [hu]
      refine (log_le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg u]
  have hit : ∀ n, ‖(lg (Real.exp 1))^[n] z - p‖ ≤ (3 / 4) ^ n * ‖z - p‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : ‖(lg (Real.exp 1))^[n] z - p‖ ≤ 1 / 50 := ih.trans
        ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans h)
      rw [Function.iterate_succ_apply', lg_one]
      refine (key _ (B.iter_mem hz n) h1).1.trans ?_
      rw [pow_succ]; nlinarith
  have hs : HasSum (fun n : ℕ => 1 / 2 * ‖z - p‖ * (3 / 4 : ℝ) ^ n) (2 * ‖z - p‖) := by
    have := (hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 2 * ‖z - p‖)
    convert this using 1; ring
  refine tsum_of_norm_bounded hs fun n => ?_
  have h1 := hit n
  have h2 : ‖(lg (Real.exp 1))^[n] z - p‖ ≤ 1 / 50 := h1.trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans h)
  refine (key _ (B.iter_mem hz n) h2).2.trans ?_
  nlinarith

omit B in
/-- partial sums of `GG` -/
noncomputable def gs (p : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z => gk p z + gs p n (Complex.log z)

lemma GG_gs (n : ℕ) : ∀ {z : ℂ}, z ∈ HH →
    GG (Real.exp 1) p z = gs p n z + GG (Real.exp 1) p (Complex.log^[n] z) := by
  induction n with
  | zero => intro z _; simp [gs]
  | succ n ih =>
    intro z hz
    have h := B.lg_mem hz
    rw [lg_one] at h
    rw [B.GG_step hz, lg_one, ih h, gs, Function.iterate_succ_apply]; ring

lemma exp_gs (n : ℕ) : ∀ {z : ℂ}, z ∈ HH →
    (z - p) * cexp (gs p n z) = p ^ n * (Complex.log^[n] z - p) := by
  induction n with
  | zero => intro z _; simp [gs]
  | succ n ih =>
    intro z hz
    have h := B.lg_mem hz
    rw [lg_one] at h
    have h1 := B.gk_key hz
    rw [lg_one] at h1
    simp only [Real.log_exp, Complex.ofReal_one, mul_one] at h1
    rw [gs, Complex.exp_add, ← mul_assoc, h1, Function.iterate_succ_apply, mul_assoc, ih h]; ring

end Num
end Levenstein
