import LevensteinConvergence.Cert

/-! # Values and inverse values of `AA = log χ` with error bounds -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- approximation of `p^26` in units `2^{-30}` -/
abbrev LX : ℤ := -4106082573390
abbrev LY : ℤ := -877795199815

def ipw (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let r := ipw x y n; (r.1 * x - r.2 * y, r.1 * y + r.2 * x)

lemma ipw_sound (x y : ℤ) (n : ℕ) :
    ((ipw x y n).1 : ℂ) + (ipw x y n).2 * I = ((x : ℂ) + y * I) ^ n := by
  induction n with
  | zero => simp [ipw]
  | succ n ih =>
    rw [pow_succ, ← ih, ipw]; push_cast
    linear_combination (-((ipw x y n).2 : ℂ) * y) * I_mul_I

lemma pow_diff {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1)
        = a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖b‖ ^ (n + 1) ≤ M ^ (n + 1) := by gcongr
    calc ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b‖ ^ (n + 1)
        ≤ M * ((n + 1) * M ^ n * ‖a - b‖) + ‖a - b‖ * M ^ (n + 1) := by gcongr
      _ = _ := by push_cast; ring

lemma pw_dec : let r := ipw PX PY 26
    (r.1 - LX * T ^ 25) * (r.1 - LX * T ^ 25) + (r.2 - LY * T ^ 25) * (r.2 - LY * T ^ 25)
      ≤ (T ^ 25) * (T ^ 25) := by decide +kernel

/-- last entry of the orbit against `l = log(p^26 (o-p))` -/
def fin (lx ly a b : ℤ) (e : Ent) : Bool :=
  let dx := e.x - PX
  let dy := e.y - PY
  let u := LX * dx - LY * dy - a * T
  let v := LX * dy + LY * dx - b * T
  expok lx ly a b && decide (u * u + v * v ≤ (2 * T) * (2 * T)) && decide (1000 * e.B ≤ T)

/-- the branch of the logarithm is the right one -/
def brOK (e : Ent) (S ly ε : ℤ) : Bool :=
  decide (S - ly + ε ≤ 6 * T) && decide (e.y + e.ρ + 64 < PY) &&
  (decide (S + ly + ε ≤ 3 * T) ||
    (decide (PX + e.ρ + 64 < e.x) && decide (10 * (S + ly + ε) ≤ 47 * T)))

variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma pw_near : ‖p ^ 26 - cx LX LY‖ ≤ 5000000 / (T : ℝ) := by
  have h1 := p_near B
  have hp1 : ‖p‖ ≤ 1.3746 := (norm_p_le B).trans (by norm_num)
  have hp2 : ‖cx PX PY‖ ≤ 1.3746 := by
    have := norm_cx_le (x := PX) (y := PY) (d := 1475919400) (by norm_num) (by norm_num)
    refine this.trans ?_; norm_num
  have h2 := pow_diff hp1 hp2 25
  have h3 : ‖cx PX PY ^ 26 - cx LX LY‖ ≤ 1 / (T : ℝ) := by
    have h4 := norm_int_le (d := T ^ 25) (by positivity) pw_dec
    have hT : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
    have e : cx PX PY ^ 26 - cx LX LY = ((((ipw PX PY 26).1 - LX * T ^ 25 : ℤ) : ℂ)
        + (((ipw PX PY 26).2 - LY * T ^ 25 : ℤ) : ℂ) * I) / (T : ℂ) ^ 26 := by
      rw [eq_div_iff (pow_ne_zero _ hT), cx_eq, cx_eq, div_pow, ← ipw_sound, sub_mul,
        div_mul_cancel₀ _ (pow_ne_zero _ hT)]
      have : ((LX : ℂ) + LY * I) / (T : ℂ) * (T : ℂ) ^ 26 = (LX + LY * I) * (T : ℂ) ^ 25 := by
        rw [pow_succ]; field_simp
      rw [this]
      generalize ipw PX PY 26 = r
      push_cast; ring
    rw [e, norm_div, norm_pow, Complex.norm_intCast, abs_of_pos T_pos]
    refine (div_le_div_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    push_cast; rw [pow_succ]; field_simp
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cx PX PY ^ 26) _
    _ ≤ (25 + 1) * 1.3746 ^ 25 * (64 / (T : ℝ)) + 1 / (T : ℝ) := by
      refine add_le_add (h2.trans ?_) h3
      have e : ((25 : ℕ) : ℝ) = 25 := by norm_num
      rw [e]; gcongr
    _ ≤ _ := by norm_num

lemma pw_ge : (3900 : ℝ) ≤ ‖p ^ 26‖ := by
  rw [norm_pow]
  calc (3900 : ℝ) ≤ (1475856900 / (T : ℝ)) ^ 26 := by norm_num
    _ ≤ _ := by have := norm_p_ge B; gcongr

lemma pw_le : ‖p ^ 26‖ ≤ 3950 := by
  rw [norm_pow]
  calc _ ≤ (1475920000 / (T : ℝ)) ^ 26 := by have := norm_p_le B; gcongr
    _ ≤ _ := by norm_num

/-- `e^l` is close to `p^26 (o - p)` -/
lemma fin_sound {lx ly a b : ℤ} {e : Ent} (hn : node e = true) (h : fin lx ly a b e = true) :
    ‖p ^ 26 * (e.pt - p) - cexp (cx lx ly)‖ ≤ 257818 / (T : ℝ) := by
  have hT := T_pos
  have hTc : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
  simp only [fin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h4 := expok_sound h1
  have h5 := norm_int_le (by norm_num) h2
  simp only [node, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨k1, -⟩, k3⟩, k4⟩, -⟩ := hn
  have h6 : ‖e.pt - cx PX PY‖ ≤ 1 / 1000 := by
    rw [Ent.pt, cx_sub]; refine (norm_cx_le k3 k4).trans ?_
    rw [div_le_div_iff₀ hT (by norm_num)]
    have : (e.B - e.ρ - 64) * 1000 ≤ 1 * T := by omega
    exact_mod_cast this
  have h7 : ‖cx LX LY * (e.pt - cx PX PY) - cx a b‖ ≤ 2 / (T : ℝ) := by
    have e1 : cx LX LY * (e.pt - cx PX PY) - cx a b
        = (((LX * (e.x - PX) - LY * (e.y - PY) - a * T : ℤ) : ℂ)
          + ((LX * (e.y - PY) + LY * (e.x - PX) - b * T : ℤ) : ℂ) * I) / ((T : ℂ) * (T : ℂ)) := by
      rw [Ent.pt, cx_sub, cx_eq, cx_eq, cx_eq, eq_div_iff (mul_ne_zero hTc hTc)]
      field_simp
      push_cast
      linear_combination ((LY : ℂ) * (e.y - PY)) * I_mul_I
    rw [e1, norm_div, norm_mul, Complex.norm_intCast, abs_of_pos hT,
      div_le_div_iff₀ (by positivity) hT]
    rw [Int.cast_mul] at h5
    push_cast at h5 ⊢
    nlinarith
  have e2 : p ^ 26 * (e.pt - p) - cexp (cx lx ly)
      = ((p ^ 26 - cx LX LY) * (e.pt - cx PX PY) + p ^ 26 * (cx PX PY - p))
        + ((cx LX LY * (e.pt - cx PX PY) - cx a b) + (cx a b - cexp (cx lx ly))) := by ring
  rw [e2]
  have h8 := p_near B
  rw [norm_sub_rev] at h8 h4
  have b1 : ‖(p ^ 26 - cx LX LY) * (e.pt - cx PX PY)‖ ≤ 5000000 / (T : ℝ) * (1 / 1000) := by
    rw [norm_mul]; have := pw_near B; gcongr
  have b2 : ‖p ^ 26 * (cx PX PY - p)‖ ≤ 3950 * (64 / (T : ℝ)) := by
    rw [norm_mul]; have := pw_le B; gcongr
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (5000000 / (T : ℝ) * (1 / 1000) + 3950 * (64 / (T : ℝ))) + (2 / (T : ℝ) + 16 / (T : ℝ)) :=
      add_le_add (add_le_add b1 b2) (add_le_add h7 h4)
    _ = _ := by ring

lemma br_Str {e : Ent} {S ly ε : ℤ} (hn : node e = true) (h : brOK e S ly ε = true) {z : ℂ}
    (hz : z ∈ e.D) : z ∈ Str p := by
  refine ⟨D_HH hn hz, ?_⟩
  simp only [brOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.2
  rw [Ent.mem_D] at hz
  have h3 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hz)).2
  have h4 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (p_near B))).1
  have h5 : e.pt.im = e.y / (T : ℝ) := rfl
  have h6 : (cx PX PY).im = PY / (T : ℝ) := rfl
  rw [Complex.sub_im, h5] at h3
  rw [Complex.sub_im, h6] at h4
  have h7 : ((e.y + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) < PY / (T : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast h1) T_pos
  rw [show ((e.y + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ)
    = e.y / (T : ℝ) + e.ρ / (T : ℝ) + 64 / (T : ℝ) by push_cast; ring] at h7
  linarith

lemma br_sound {e : Ent} {S lx ly ε : ℤ} (hn : node e = true) (h : brOK e S ly ε = true) {z g : ℂ}
    (hz : z ∈ e.D) (hg : |g.im| ≤ S / (T : ℝ)) :
    |(Complex.log (z - p) + g).im - (cx lx ly).im| + ε / (T : ℝ) < 2 * π := by
  have hT := T_pos
  have hS := br_Str B hn h hz
  simp only [brOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  have him : (z - p).im < 0 := by rw [Complex.sub_im]; linarith [hS.2]
  have a1 := Complex.neg_pi_lt_arg (z - p)
  have a2 := Complex.arg_neg_iff.2 him
  have g1 := (abs_le.1 hg).1
  have g2 := (abs_le.1 hg).2
  have hl : (cx lx ly).im = ly / (T : ℝ) := rfl
  have hπ := Real.pi_gt_d4
  rw [Complex.add_im, Complex.log_im, hl]
  have b1 : (S : ℝ) / (T : ℝ) - ly / (T : ℝ) + ε / (T : ℝ) ≤ 6 := by
    rw [← sub_div, ← add_div, div_le_iff₀ hT]; exact_mod_cast h1
  have b2 : -(z - p).arg + (S : ℝ) / (T : ℝ) + ly / (T : ℝ) + ε / (T : ℝ) < 2 * π := by
    rcases h2 with h2 | ⟨h2, h3⟩
    · have : (S : ℝ) / (T : ℝ) + ly / (T : ℝ) + ε / (T : ℝ) ≤ 3 := by
        rw [← add_div, ← add_div, div_le_iff₀ hT]; exact_mod_cast h2
      linarith
    · have : (S : ℝ) / (T : ℝ) + ly / (T : ℝ) + ε / (T : ℝ) ≤ 47 / 10 := by
        rw [← add_div, ← add_div, div_le_div_iff₀ hT (by norm_num)]
        have : (S + ly + ε) * 10 ≤ 47 * T := by omega
        exact_mod_cast this
      have hre : 0 ≤ (z - p).re := by
        rw [Ent.mem_D] at hz
        have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hz)).1
        have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (p_near B))).2
        have h5 : e.pt.re = e.x / (T : ℝ) := rfl
        have h6 : (cx PX PY).re = PX / (T : ℝ) := rfl
        rw [Complex.sub_re, h5] at h3
        rw [Complex.sub_re, h6] at h4
        have h7 : ((PX + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) < e.x / (T : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast h2) hT
        rw [show ((PX + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ)
          = PX / (T : ℝ) + e.ρ / (T : ℝ) + 64 / (T : ℝ) by push_cast; ring] at h7
        rw [Complex.sub_re]; linarith
      have := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)).1
      linarith
  have b3 : |(z - p).arg + g.im - ly / (T : ℝ)| < 2 * π - ε / (T : ℝ) := by
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- certificate for a value of `AA` on a disk: `|AA z - l| ≤ (ε + 2B)/T` -/
def evOK (e : Ent) (l : List Ent) (lx ly a b ε : ℤ) : Bool :=
  let f := last e l
  let δ := 257818 + 3950 * f.ρ
  let K := δ * T / ε + 1
  decide (l.length = 26) && chk down e l && fin lx ly a b f && brOK e (crs e l) ly ε &&
  decide (0 < ε) && decide ((16 + δ + K) * (16 + δ + K) ≤ a * a + b * b)

theorem ev_sound {e : Ent} {l : List Ent} {lx ly a b ε : ℤ} (h : evOK e l lx ly a b ε = true)
    {z : ℂ} (hz : z ∈ e.D) : z ∈ Str p ∧
    ‖AA (Real.exp 1) p z - cx lx ly‖ ≤ (ε + 2 * (last e l).B : ℤ) / (T : ℝ) := by
  have hT := T_pos
  simp only [evOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hnl := chk_last down l e h2
  have hn : node e = true := by
    cases l with
    | nil => exact h2
    | cons a l => simp only [chk, Bool.and_eq_true] at h2; exact h2.1.1
  obtain ⟨c1, c2⟩ := chk_down B l e h2 z hz
  have hS := br_Str B hn h4 hz
  have hbr := br_sound (lx := lx) B hn h4 hz c2
  rw [h1] at c1 hbr
  have hf := fin_sound B hnl h3
  set f := last e l
  set W := Complex.log^[26] z with hW
  have hzp : z - p ≠ 0 := slitPlane_ne_zero (Str_slit hS)
  have hexp : cexp (Complex.log (z - p) + gs p 26 z) = p ^ 26 * (W - p) := by
    rw [Complex.exp_add, Complex.exp_log hzp, exp_gs B 26 (Str_sub hS)]
  have hWH : W ∈ HH := D_HH hnl c1
  have hWp := D_dist B hnl c1
  have hρ : 0 < f.ρ := by
    simp only [node, Bool.and_eq_true, decide_eq_true_eq] at hnl; exact hnl.1.1.1.1
  have hB : 1000 * f.B ≤ T := by
    simp only [fin, Bool.and_eq_true, decide_eq_true_eq] at h3; exact h3.2
  have hE : ‖cexp (cx lx ly) - cx a b‖ ≤ 16 / (T : ℝ) := by
    simp only [fin, Bool.and_eq_true, decide_eq_true_eq] at h3; exact expok_sound h3.1.1
  refine ⟨hS, ?_⟩
  set δ := 257818 + 3950 * f.ρ with hδ
  set K := δ * T / ε + 1 with hK
  have hδ0 : 0 < δ := by omega
  have hK0 : 0 < K := by
    have : 0 ≤ δ * T / ε := Int.ediv_nonneg (mul_nonneg hδ0.le (by norm_num)) h5.le
    omega
  have h10 : δ * T < K * ε := Int.lt_ediv_add_one_mul_self _ h5
  have h8 : ((16 + δ + K : ℤ) : ℝ) / (T : ℝ) ≤ ‖cx a b‖ := le_norm_cx h6
  have h9 : (K : ℝ) / (T : ℝ) ≤ ‖cexp (cx lx ly)‖ - (δ : ℝ) / (T : ℝ) := by
    have := norm_sub_norm_le (cx a b) (cexp (cx lx ly))
    rw [norm_sub_rev] at this
    have e1 : ((16 + δ + K : ℤ) : ℝ) / (T : ℝ)
      = 16 / (T : ℝ) + (δ : ℝ) / (T : ℝ) + (K : ℝ) / (T : ℝ) := by push_cast; ring
    linarith
  have h11 : ‖p ^ 26 * (W - p) - cexp (cx lx ly)‖ ≤ (δ : ℝ) / (T : ℝ) := by
    have e1 : p ^ 26 * (W - p) - cexp (cx lx ly)
        = (p ^ 26 * (f.pt - p) - cexp (cx lx ly)) + p ^ 26 * (W - f.pt) := by ring
    rw [e1]
    have b2 : ‖p ^ 26 * (W - f.pt)‖ ≤ 3950 * (f.ρ / (T : ℝ)) := by
      rw [norm_mul]; have := pw_le B; have := Ent.mem_D.1 c1; gcongr
    refine (norm_add_le _ _).trans ((add_le_add hf b2).trans (le_of_eq ?_))
    rw [hδ]; push_cast; ring
  have h12 : ‖Complex.log (z - p) + gs p 26 z - cx lx ly‖ ≤ ε / (T : ℝ) := by
    refine log_near hexp h11 ?_ ?_ hbr
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h9
        (div_nonneg (by exact_mod_cast h5.le) hT.le))
      rw [div_mul_div_comm, div_le_div_iff₀ hT (by positivity)]
      have : ((δ * T : ℤ) : ℝ) ≤ ((K * ε : ℤ) : ℝ) := by exact_mod_cast h10.le
      rw [Int.cast_mul, Int.cast_mul] at this
      nlinarith
    · have : 0 < (K : ℝ) / (T : ℝ) := div_pos (by exact_mod_cast hK0) hT
      linarith
  have hBr : (f.B : ℝ) / (T : ℝ) ≤ 1 / 50 := by
    rw [div_le_div_iff₀ hT (by norm_num)]
    have : f.B * 50 ≤ 1 * T := by
      have : 0 < T := by norm_num
      omega
    exact_mod_cast this
  have h13 := (GG_near B hWH (hWp.trans hBr)).trans
    (mul_le_mul_of_nonneg_left hWp (by norm_num : (0 : ℝ) ≤ 2))
  have e2 : AA (Real.exp 1) p z - cx lx ly
      = (Complex.log (z - p) + gs p 26 z - cx lx ly) + GG (Real.exp 1) p W := by
    rw [AA, GG_gs B 26 (Str_sub hS)]; ring
  rw [e2]
  refine (norm_add_le _ _).trans ((add_le_add h12 h13).trans (le_of_eq ?_))
  push_cast; ring

/-- near `p` the function `AA` can be inverted -/
lemma solve_near {A l : ℂ} (hA : ‖A - l‖ ≤ 1 / 20) (hl : ‖cexp l‖ ≤ 1.301) :
    ∃ s : ℂ, ‖s - A‖ ≤ 1 / 1250 ∧ ‖cexp s / p ^ 26‖ ≤ 1 / 2500 ∧ p + cexp s / p ^ 26 ∈ HH ∧
      s + GG (Real.exp 1) p (p + cexp s / p ^ 26) = A := by
  have hpw := pw_ge B
  have hp0 : p ^ 26 ≠ 0 := pow_ne_zero _ B.p_ne
  generalize p ^ 26 = P at hpw hp0 ⊢
  have him : (1 : ℝ) < p.im := by
    have h4 := (abs_le.1 ((Complex.abs_im_le_norm _).trans (p_near B))).1
    have h6 : (cx PX PY).im = PY / (T : ℝ) := rfl
    rw [Complex.sub_im, h6] at h4; norm_num at h4; linarith
  have hsm : ∀ s ∈ closedBall A (1 / 10), ‖cexp s / P‖ ≤ 1 / 2500 := by
    intro s hs
    rw [mem_closedBall, dist_eq_norm] at hs
    have h1 : ‖s - l‖ ≤ 3 / 20 := by
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ A _
        _ ≤ 1 / 10 + 1 / 20 := add_le_add hs hA
        _ = _ := by norm_num
    have h2 := exp_ball h1 (by norm_num)
    have h3 : ‖cexp s‖ ≤ 1.56 := by
      have h4 := norm_sub_norm_le (cexp s) (cexp l)
      have h5 : ‖cexp l‖ * (3 / 20 / (1 - 3 / 20)) ≤ 1.301 * (3 / 20 / (1 - 3 / 20)) :=
        mul_le_mul_of_nonneg_right hl (by norm_num)
      have h6 : (1.301 : ℝ) * (3 / 20 / (1 - 3 / 20)) ≤ 0.25 := by norm_num
      linarith
    have h7 : (0 : ℝ) < ‖P‖ := by linarith
    have h8 : (1.56 : ℝ) ≤ 1 / 2500 * 3900 := by norm_num
    rw [norm_div, div_le_iff₀ h7]
    exact h3.trans (h8.trans (mul_le_mul_of_nonneg_left hpw (by norm_num)))
  have hH : ∀ s ∈ closedBall A (1 / 10), p + cexp s / P ∈ HH := by
    intro s hs
    have h0 : |(cexp s / P).im| ≤ ‖cexp s / P‖ := Complex.abs_im_le_norm _
    have h1 : |(cexp s / P).im| ≤ 1 / 2500 := le_trans h0 (hsm s hs)
    have h2 := (abs_le.1 h1).1
    rw [mem_HH, Complex.add_im]; linarith
  have hG : ∀ s ∈ closedBall A (1 / 10),
      ‖GG (Real.exp 1) p (p + cexp s / P)‖ ≤ 1 / 1250 := by
    intro s hs
    have h1 := hsm s hs
    have h2 := GG_near B (hH s hs) (by rw [add_sub_cancel_left]; linarith)
    rw [add_sub_cancel_left] at h2; linarith
  set f : ℂ → ℂ := fun s => s + GG (Real.exp 1) p (p + cexp s / P) with hf
  have hd : DifferentiableOn ℂ f (closedBall A (1 / 10)) := by
    refine differentiableOn_id.add (B.GG_diffOn.comp (t := HH) ?_ hH)
    exact ((Complex.differentiable_exp.div_const _).const_add _).differentiableOn
  have hA' : A ∈ closedBall A (1 / 10) := mem_closedBall_self (by norm_num)
  have hdiff : ∀ s ∈ closedBall A (1 / 10), ‖s - A‖ - 1 / 625 ≤ ‖f s - f A‖ := by
    intro s hs
    have e : s - A = (f s - f A) - (GG (Real.exp 1) p (p + cexp s / P)
        - GG (Real.exp 1) p (p + cexp A / P)) := by simp only [hf]; ring
    have h1 := norm_sub_le (f s - f A) (GG (Real.exp 1) p (p + cexp s / P)
        - GG (Real.exp 1) p (p + cexp A / P))
    rw [← e] at h1
    have h2 := (norm_sub_le _ _).trans (add_le_add (hG s hs) (hG A hA'))
    linarith
  have hcl : DiffContOnCl ℂ f (ball A (1 / 10)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by norm_num)]; exact hd
  have himg := hcl.ball_subset_image_closedBall (ε := 9 / 100) (by norm_num) (fun z hz => by
      have h1 := hdiff z (sphere_subset_closedBall hz)
      rw [mem_sphere, dist_eq_norm] at hz
      rw [hz] at h1; linarith) (by
      rw [Filter.Frequently]
      intro hev
      have hev' : ∀ᶠ z in 𝓝 A, f z = f A := by filter_upwards [hev] with z hz using not_not.1 hz
      have han : AnalyticOnNhd ℂ f (ball A (1 / 10)) :=
        (hd.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
      have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) hev'
      have hx : A + (1 / 20 : ℝ) ∈ ball A (1 / 10 : ℝ) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]; norm_num
      have h1 := hdiff _ (ball_subset_closedBall hx)
      rw [heq hx, sub_self, norm_zero, add_sub_cancel_left, Complex.norm_real] at h1
      norm_num at h1)
  obtain ⟨s, hs, hsA⟩ := himg (show A ∈ ball (f A) (9 / 100 / 2) by
    rw [mem_ball, dist_eq_norm]
    have : A - f A = -GG (Real.exp 1) p (p + cexp A / P) := by simp only [hf]; ring
    rw [this, norm_neg]; linarith [hG A hA'])
  refine ⟨s, ?_, hsm s hs, hH s hs, hsA⟩
  have : s - A = -GG (Real.exp 1) p (p + cexp s / P) := by rw [← hsA]; simp only [hf]; ring
  rw [this, norm_neg]; exact hG s hs

/-- certificate for an inverse value: `AA` takes on the disk of `e` every value `A` with
`|A - l| ≤ εA/T` -/
def invOK (e : Ent) (l : List Ent) (lx ly a b εA : ℤ) : Bool :=
  let f := last e l
  let ε := εA + 858994
  let K := (3900 * f.ρ - 257818) * (T - ε) / ε
  decide (l.length = 26) && chk up e l && fin lx ly a b f && brOK e (crs e l) ly ε &&
  decide (0 < εA) && decide (20 * εA ≤ T) && decide (100 * (a * a + b * b) ≤ (13 * T) * (13 * T)) &&
  decide (16 ≤ K) && decide (a * a + b * b ≤ (K - 16) * (K - 16))

set_option linter.constructorNameAsVariable false in
theorem inv_sound {e : Ent} {l : List Ent} {lx ly a b εA : ℤ} (h : invOK e l lx ly a b εA = true)
    {A : ℂ} (hA : ‖A - cx lx ly‖ ≤ εA / (T : ℝ)) :
    ∃ z ∈ e.D, z ∈ Str p ∧ AA (Real.exp 1) p z = A := by
  have hT := T_pos
  simp only [invOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  have hnl := chk_last up l e h2
  have hn : node e = true := by
    cases l with
    | nil => exact h2
    | cons a l => simp only [chk, Bool.and_eq_true] at h2; exact h2.1.1
  have hf := fin_sound B hnl h3
  have hE : ‖cexp (cx lx ly) - cx a b‖ ≤ 16 / (T : ℝ) := by
    simp only [fin, Bool.and_eq_true, decide_eq_true_eq] at h3; exact expok_sound h3.1.1
  set f := last e l
  set ε := εA + 858994 with hε
  set K := (3900 * f.ρ - 257818) * (T - ε) / ε with hK
  have hE1 : ‖cexp (cx lx ly)‖ ≤ ‖cx a b‖ + 16 / (T : ℝ) := by
    have := norm_sub_norm_le (cexp (cx lx ly)) (cx a b); linarith
  have hab : ‖cx a b‖ ≤ 1.3 := by
    have h10 : (10 * a) * (10 * a) + (10 * b) * (10 * b) ≤ (13 * T) * (13 * T) := by linarith
    have h11 := norm_cx_le (by norm_num) h10
    have e1 : cx (10 * a) (10 * b) = 10 * cx a b := by rw [cx_eq, cx_eq]; push_cast; ring
    rw [e1, norm_mul] at h11
    norm_num at h11 ⊢; linarith
  have hK1 : ‖cexp (cx lx ly)‖ ≤ (K : ℝ) / (T : ℝ) := by
    have h10 := norm_cx_le (by omega) h9
    have e1 : ((K - 16 : ℤ) : ℝ) / (T : ℝ) = (K : ℝ) / (T : ℝ) - 16 / (T : ℝ) := by push_cast; ring
    linarith
  obtain ⟨s, s1, s2, s3, s4⟩ := solve_near B (A := A) (l := cx lx ly) (hA.trans (by
      rw [div_le_div_iff₀ hT (by norm_num)]
      have : εA * 20 ≤ 1 * T := by omega
      exact_mod_cast this)) (hE1.trans (by
      have : (16 : ℝ) / (T : ℝ) ≤ 0.001 := by norm_num
      linarith))
  set W := p + cexp s / p ^ 26 with hW
  have hε0 : 0 < ε := by omega
  have hε1 : ε < T := by have : 0 < T := by norm_num
                         have : T = 1073741824 := rfl
                         omega
  have hsl : ‖s - cx lx ly‖ ≤ (ε : ℝ) / (T : ℝ) := by
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ A _
      _ ≤ 1 / 1250 + εA / (T : ℝ) := add_le_add s1 hA
      _ ≤ 858994 / (T : ℝ) + εA / (T : ℝ) := add_le_add (by norm_num) le_rfl
      _ = _ := by rw [hε]; push_cast; ring
  have hp0 : p ^ 26 ≠ 0 := pow_ne_zero _ B.p_ne
  have hpw := pw_ge B
  have hWs : p ^ 26 * (W - p) = cexp s := by
    rw [hW, add_sub_cancel_left, mul_div_cancel₀ _ hp0]
  have hWD : W ∈ f.D := by
    rw [Ent.mem_D]
    have hε1' : (ε : ℝ) < (T : ℝ) := by exact_mod_cast hε1
    have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
    have h10 := exp_ball hsl (by rw [div_lt_one hT]; exact hε1')
    have e2 : (ε : ℝ) / (T : ℝ) / (1 - ε / (T : ℝ)) = ε / ((T : ℝ) - ε) := by
      have : (T : ℝ) - ε ≠ 0 := by intro h; linarith
      have h7 : 1 - (ε : ℝ) / (T : ℝ) ≠ 0 := by
        intro h; apply this; field_simp at h; linarith
      field_simp
    rw [e2] at h10
    have hd : (0 : ℝ) < (T : ℝ) - ε := by linarith
    have h11 : K * ε ≤ (3900 * f.ρ - 257818) * (T - ε) := Int.ediv_mul_le _ hε0.ne'
    have h11' : (K : ℝ) * ε ≤ (3900 * f.ρ - 257818) * ((T : ℝ) - ε) := by exact_mod_cast h11
    have h12 : ‖cexp s - cexp (cx lx ly)‖ ≤ (3900 * f.ρ - 257818) / (T : ℝ) := by
      refine h10.trans ((mul_le_mul_of_nonneg_right hK1 (by positivity)).trans ?_)
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hT]; nlinarith
    have e3 : p ^ 26 * (W - f.pt)
        = (cexp s - cexp (cx lx ly)) - (p ^ 26 * (f.pt - p) - cexp (cx lx ly)) := by
      rw [← hWs]; ring
    have h13 : ‖p ^ 26 * (W - f.pt)‖ ≤ 3900 * (f.ρ / (T : ℝ)) := by
      rw [e3]
      refine (norm_sub_le _ _).trans ((add_le_add h12 hf).trans (le_of_eq ?_)); ring
    rw [norm_mul] at h13
    have := norm_nonneg (W - f.pt)
    nlinarith
  obtain ⟨z, z1, z2, z3⟩ := chk_up B l e h2 W hWD
  have hS := br_Str B hn h4 z1
  have hbr := br_sound (lx := lx) B hn h4 z1 z3
  rw [h1] at z2 hbr
  have hzp : z - p ≠ 0 := slitPlane_ne_zero (Str_slit hS)
  have hexp : cexp (Complex.log (z - p) + gs p 26 z) = cexp s := by
    rw [Complex.exp_add, Complex.exp_log hzp, exp_gs B 26 (Str_sub hS), z2, hWs]
  have h14 : ‖Complex.log (z - p) + gs p 26 z - s‖ ≤ 0 := by
    refine log_near (δ := 0) hexp (by simp) (by simp) (norm_pos_iff.2 (Complex.exp_ne_zero _)) ?_
    have h15 := (Complex.abs_im_le_norm _).trans hsl
    rw [Complex.sub_im, abs_sub_comm] at h15
    have := abs_sub_le (Complex.log (z - p) + gs p 26 z).im (cx lx ly).im s.im
    linarith
  have h16 := sub_eq_zero.1 (norm_le_zero_iff.1 h14)
  refine ⟨z, z1, hS, ?_⟩
  rw [AA, GG_gs B 26 (Str_sub hS), z2, ← add_assoc, h16]; exact s4

end Num
end Levenstein
