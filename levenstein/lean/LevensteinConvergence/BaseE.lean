import LevensteinConvergence.GeomE

/-! # Lemma 3 of the article for base `e`: the structure `Geometry` -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma im_bounds : 1435845837 / (T : ℝ) ≤ p.im ∧ p.im ≤ 1435845965 / (T : ℝ) := by
  have h := abs_le.1 (im_near B)
  have e1 : (PY : ℝ) / (T : ℝ) = 1435845901 / (T : ℝ) := by norm_num
  rw [e1] at h
  have e2 : (1435845837 : ℝ) / (T : ℝ) = 1435845901 / (T : ℝ) - 64 / (T : ℝ) := by ring
  have e3 : (1435845965 : ℝ) / (T : ℝ) = 1435845901 / (T : ℝ) + 64 / (T : ℝ) := by ring
  rw [e2, e3]; constructor <;> linarith [h.1, h.2]

/-- The starting point of the curve: `|w₀ - Re p| = |e^{w₀} - Re p| = 7/10 · 4/5 · Im p`. -/
lemma exists_w0 : ∃ w0 : ℂ, ‖w0 - p.re‖ = 0.56 * p.im ∧ ‖cexp w0 - p.re‖ = 0.56 * p.im ∧
    w0 ∈ w0e.D := by
  have hT := T_pos
  obtain ⟨hk0, hk1, hx, hy, hρ⟩ := w0k_range
  obtain ⟨d1, d2⟩ := im_bounds B
  have hd := B.im_pos
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  set P : ℝ → ℂ := fun τ => (p.re : ℂ) + ((0.56 * p.im : ℝ) : ℂ) * U (-1) τ with hP
  have hPn : ∀ τ, ‖P τ - p.re‖ = 0.56 * p.im := by
    intro τ
    simp only [hP]
    rw [add_sub_cancel_left, norm_mul, U_norm hε, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_one]
  have hPd : ∀ τ σ, ‖P τ - P σ‖ ≤ 0.56 * p.im * (2 * |τ - σ|) := by
    intro τ σ
    have e : P τ - P σ = ((0.56 * p.im : ℝ) : ℂ) * (U (-1) τ - U (-1) σ) := by simp only [hP]; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (U_dist hε τ σ) (by positivity)
  have hPc : Continuous P := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨0.56 * p.im * 2, by positivity⟩) fun τ σ => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq]
    refine (hPd τ σ).trans (le_of_eq ?_)
    change _ = 0.56 * p.im * 2 * |τ - σ|; ring
  have hexp : ∀ {k x y a b : ℤ}, x ≤ 0 → onInner k x y = true → expok x y a b = true →
      ‖cexp (P (k / 65536)) - cx a b‖ ≤ 136 / (T : ℝ) := by
    intro k x y a b hx0 h1 h2
    have h3 := onInner_sound B h1
    rw [norm_sub_rev] at h3
    have h4 := exp_ball h3 (by norm_num)
    have h5 : ‖cexp (cx x y)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx0) hT.le
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cexp (cx x y)) _
      _ ≤ 1 * (118 / (T : ℝ) / (1 - 118 / (T : ℝ))) + 16 / (T : ℝ) :=
        add_le_add (h4.trans (mul_le_mul_of_nonneg_right h5 (by norm_num))) (expok_sound h2)
      _ ≤ _ := by norm_num
  have hre : ‖((PX / (T : ℝ) : ℝ) : ℂ) - p.re‖ ≤ 64 / (T : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact re_near B
  set g : ℝ → ℝ := fun τ => ‖cexp (P τ) - p.re‖ - 0.56 * p.im with hg
  have hgc : Continuous g := by
    have : Continuous fun τ => cexp (P τ) := Complex.continuous_exp.comp hPc
    exact (this.sub continuous_const).norm.sub continuous_const
  have g1 : g (w0k / 65536) ≤ 0 := by
    have h1 := hexp (by decide +kernel) q1_on q1_ok
    have h2 := norm_cx_le (by norm_num) q1_lt
    rw [← cx_re] at h2
    have h3 : ‖cexp (P (w0k / 65536)) - p.re‖ ≤ 136 / (T : ℝ) + ((Rin - 1000 : ℤ) : ℝ) / (T : ℝ)
        + 64 / (T : ℝ) := by
      have e : cexp (P (w0k / 65536)) - p.re = (cexp (P (w0k / 65536)) - cx w0q1.2.2.1 w0q1.2.2.2)
          + (cx w0q1.2.2.1 w0q1.2.2.2 - ((PX / (T : ℝ) : ℝ) : ℂ))
          + (((PX / (T : ℝ) : ℝ) : ℂ) - p.re) := by ring
      rw [e]; exact norm_add₃_le.trans (add_le_add (add_le_add h1 h2) hre)
    simp only [hg]; norm_num at h3 d1 ⊢; linarith
  have g2 : 0 ≤ g ((w0k + 1 : ℤ) / 65536) := by
    have h1 := hexp (by decide +kernel) q2_on q2_ok
    have h2 := le_norm_cx q2_gt
    rw [← cx_re] at h2
    have h3 : ((Rin + 1000 : ℤ) : ℝ) / (T : ℝ) ≤ 136 / (T : ℝ)
        + ‖cexp (P ((w0k + 1 : ℤ) / 65536)) - p.re‖ + 64 / (T : ℝ) := by
      have e : cx w0q2.2.2.1 w0q2.2.2.2 - ((PX / (T : ℝ) : ℝ) : ℂ)
          = (cx w0q2.2.2.1 w0q2.2.2.2 - cexp (P ((w0k + 1 : ℤ) / 65536)))
          + (cexp (P ((w0k + 1 : ℤ) / 65536)) - p.re)
          + ((p.re : ℂ) - ((PX / (T : ℝ) : ℝ) : ℂ)) := by ring
      rw [e] at h2
      rw [norm_sub_rev] at h1 hre
      exact h2.trans (norm_add₃_le.trans (add_le_add (add_le_add h1 le_rfl) hre))
    simp only [hg]; norm_num at h3 d2 ⊢; linarith
  have hle : (w0k : ℝ) / 65536 ≤ ((w0k + 1 : ℤ) : ℝ) / 65536 := by push_cast; gcongr; linarith
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc hle hgc.continuousOn ⟨g1, g2⟩
  refine ⟨P τ, hPn τ, by simpa [hg, sub_eq_zero] using hτ0, ?_⟩
  rw [Ent.mem_D]
  have h1 := onInner_sound B q1_on
  have h2 := hPd τ (w0k / 65536)
  have h3 : |τ - w0k / 65536| ≤ 1 / 65536 := by
    have := hτ.2; push_cast at this
    rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
    rw [add_div] at this; linarith
  have h4 : P τ - w0e.pt = (P τ - P (w0k / 65536)) - (cx w0q1.1 w0q1.2.1 - P (w0k / 65536)) := by
    rw [Ent.pt, hx, hy]; ring
  have h5 : (24700 : ℝ) / (T : ℝ) ≤ w0e.ρ / (T : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hρ) hT.le
  rw [h4]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans (le_trans ?_ h5))
  calc 0.56 * p.im * (2 * |τ - w0k / 65536|) + 118 / (T : ℝ)
      ≤ 0.56 * (1435845965 / (T : ℝ)) * (2 * (1 / 65536)) + 118 / (T : ℝ) := by gcongr
    _ ≤ _ := by norm_num

/-- the value at the starting point -/
lemma w0_val {w0 : ℂ} (h : w0 ∈ w0e.D) : w0 ∈ Str p ∧
    ‖AA (Real.exp 1) p w0 - cx l0x l0y‖ ≤ ε0 / (T : ℝ) := by
  obtain ⟨h1, h2⟩ := ev_sound B w0_ok h
  exact ⟨h1, h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ε0_ok) T_pos.le)⟩

/-- The upper half of the sampling circle: (E), (L), or `η` is small. -/
lemma arc_cases {w0 : ℂ} (hw0 : w0 ∈ w0e.D) {z : ℂ} (hz : ‖z - p.re‖ = 0.8 * p.im)
    (hi : 0 < z.im) : ‖cexp z - p.re‖ ≤ 0.56 * p.im ∨ ‖Complex.log z - p.re‖ ≤ 0.56 * p.im ∨
      0.18 ≤ ((AA (Real.exp 1) p z - AA (Real.exp 1) p w0) / p).im := by
  have hT := T_pos
  have hd := B.im_pos
  obtain ⟨d1, d2⟩ := im_bounds B
  have hr : (0 : ℝ) < 0.8 * p.im := by positivity
  have hrc : ((0.8 * p.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hzH : z ∈ HH := hi
  obtain ⟨left, τ, hτ, hu⟩ := U_exists (u := (z - p.re) / ((0.8 * p.im : ℝ) : ℂ)) (by
      rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']) (by
      rw [Complex.div_ofReal_im]; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
      positivity)
  have hzU : z = p.re + ((0.8 * p.im : ℝ) : ℂ) * U (if left then -1 else 1) τ := by
    rw [← hu, mul_div_cancel₀ _ hrc]; ring
  have hε : ((if left then -1 else 1 : ℝ)) ^ 2 = 1 := by cases left <;> simp
  obtain ⟨j, -, hj, hjτ⟩ := grid (a := 0) (b := 80) (n := 80) (by norm_num) (by norm_num) (t := τ)
    (by simpa using hτ.1) (by simpa using hτ.2)
  obtain ⟨P, hP⟩ : ∃ P, arcOK left (2 * (j : ℤ) + 1) P = true := by
    cases left
    · have := allFrom_sound _ _ arcR_ok j (by rw [lenR]; exact hj)
      simpa using this
    · have := allFrom_sound _ _ arcL_ok j (by rw [lenL]; exact hj)
      simpa using this
  simp only [arcOK, Bool.and_eq_true] at hP
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨h3, h4⟩ := onArc_sound B h1
  have hzD : z ∈ P.e.D := by
    rw [Ent.mem_D, h4]
    have h5 : ‖z - ((p.re : ℂ) + ((0.8 * p.im : ℝ) : ℂ)
        * U (if left then -1 else 1) ((2 * (j : ℤ) + 1 : ℤ) / 160))‖
        ≤ 0.8 * p.im * (2 * (1 / 160)) := by
      have e : z - ((p.re : ℂ) + ((0.8 * p.im : ℝ) : ℂ)
          * U (if left then -1 else 1) ((2 * (j : ℤ) + 1 : ℤ) / 160))
          = ((0.8 * p.im : ℝ) : ℂ) * (U (if left then -1 else 1) τ
            - U (if left then -1 else 1) ((2 * (j : ℤ) + 1 : ℤ) / 160)) := by rw [hzU]; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      refine mul_le_mul_of_nonneg_left ((U_dist hε _ _).trans ?_) hr.le
      have e2 : ((2 * (j : ℤ) + 1 : ℤ) : ℝ) / 160 = (2 * (j : ℝ) + 1) / (2 * (80 : ℕ)) := by
        push_cast; norm_num
      rw [e2]
      refine mul_le_mul_of_nonneg_left (hjτ.trans (le_of_eq (by norm_num))) (by norm_num)
    rw [norm_sub_rev] at h3
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 0.8 * (1435845965 / (T : ℝ)) * (2 * (1 / 160)) + 118 / (T : ℝ) :=
        add_le_add (h5.trans (by gcongr)) h3
      _ ≤ _ := by norm_num
  split at h2
  · split at h2
    · simp only [Bool.and_eq_true] at h2
      exact Or.inr (Or.inl (inInner_sound B h2.2 (down_sound h2.1 hzD hzH)))
    · exact absurd h2 (by simp)
  · split at h2
    · simp only [Bool.and_eq_true] at h2
      exact Or.inl (inInner_sound B h2.2 (up_sound h2.1 hzD hzH).1)
    · exact absurd h2 (by simp)
  · simp only [Bool.and_eq_true] at h2
    exact Or.inr (Or.inr (big_sound B h2.2 (ev_sound B h2.1 hzD).2 (w0_val B hw0).2))

/-- The curve `α_p(w(t)) = α_p(w₀) + t`. -/
lemma curve_pt {w0 : ℂ} (hw0 : w0 ∈ w0e.D) {a b : ℕ} (hab : a < b) (hb : b ≤ 32) {t : ℝ}
    (h0 : (a : ℝ) / (32 : ℕ) ≤ t) (h1 : t ≤ (b : ℝ) / (32 : ℕ)) :
    ∃ z ∈ Str p, AA (Real.exp 1) p z = AA (Real.exp 1) p w0 + t * p ∧
      ‖z - p.re‖ ≤ (if 8 ≤ a ∧ b ≤ 24 then 0.484 else 0.568) * p.im ∧
      -0.264 * p.im ≤ z.re - p.re ∧ z.re - p.re ≤ 0.344 * p.im := by
  have hT := T_pos
  have hd := B.im_pos
  obtain ⟨d1, d2⟩ := im_bounds B
  obtain ⟨j, ja, jb, hj⟩ := grid (by norm_num) hab h0 h1
  obtain ⟨P, hP⟩ := allFrom_sound _ _ curve_ok j (by rw [lenC]; omega)
  rw [zero_add] at hP
  simp only [curveOK, Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩ := hP
  set s := P.ε - ε0 - PU / 64 - 80 with hs
  have hA : ‖AA (Real.exp 1) p w0 + t * p - cx P.lx P.ly‖ ≤ P.ε / (T : ℝ) := by
    have b1 := (w0_val B hw0).2
    have ht1 : |t| ≤ 1 := by
      have : (b : ℝ) / (32 : ℕ) ≤ 1 := by
        rw [div_le_one (by norm_num)]; exact_mod_cast hb
      have h7 : 0 ≤ t := le_trans (by positivity) h0
      rw [abs_of_nonneg h7]; linarith
    have b2 : ‖(t : ℂ) * (p - cx PX PY)‖ ≤ 64 / (T : ℝ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (p_near B)
    have hpp : ‖cx PX PY‖ ≤ 1475920000 / (T : ℝ) := by
      have := norm_cx_le (x := PX) (y := PY) (d := 1475920000) (by norm_num) (by norm_num)
      simpa using this
    have b3 : ‖((t - (2 * j + 1) / (2 * (32 : ℕ)) : ℝ) : ℂ) * cx PX PY‖
        ≤ 1 / 64 * (1475920000 / (T : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hj.trans (le_of_eq (by norm_num))) hpp (norm_nonneg _) (by norm_num)
    have b4 : ‖(cx P.lx P.ly - cx l0x l0y) - (((2 * j + 1) / (2 * (32 : ℕ)) : ℝ) : ℂ) * cx PX PY‖
        ≤ s / (T : ℝ) := by
      have h7 := norm_int_le (by omega) h4
      have hTc : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
      have e : (cx P.lx P.ly - cx l0x l0y) - (((2 * j + 1) / (2 * (32 : ℕ)) : ℝ) : ℂ) * cx PX PY
          = (((64 * (P.lx - l0x) - (2 * (j : ℤ) + 1) * PX : ℤ) : ℂ)
            + ((64 * (P.ly - l0y) - (2 * (j : ℤ) + 1) * PY : ℤ) : ℂ) * I) / (64 * (T : ℂ)) := by
        rw [cx_sub, cx_eq, cx_eq]
        generalize PX = x
        generalize PY = y
        push_cast
        generalize ((T : ℤ) : ℂ) = τ at hTc ⊢
        field_simp; ring
      rw [e, norm_div, norm_mul, Complex.norm_intCast, abs_of_pos hT, div_le_div_iff₀ (by
        have : ‖(64 : ℂ)‖ = 64 := by norm_num
        rw [this]; positivity) hT]
      have : ‖(64 : ℂ)‖ = 64 := by norm_num
      rw [this]
      rw [Int.cast_mul] at h7
      have e64 : ((64 : ℤ) : ℝ) = 64 := by norm_num
      rw [e64] at h7
      generalize ((T : ℤ) : ℝ) = τ at hT ⊢
      nlinarith
    have e : AA (Real.exp 1) p w0 + t * p - cx P.lx P.ly
        = ((AA (Real.exp 1) p w0 - cx l0x l0y) + (t : ℂ) * (p - cx PX PY))
          + (((t - (2 * j + 1) / (2 * (32 : ℕ)) : ℝ) : ℂ) * cx PX PY
          - ((cx P.lx P.ly - cx l0x l0y)
            - (((2 * j + 1) / (2 * (32 : ℕ)) : ℝ) : ℂ) * cx PX PY)) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2))
      ((norm_sub_le _ _).trans (add_le_add b3 b4))).trans ?_)
    have e6 : (s : ℝ) = P.ε - ε0 - 23061250 - 80 := by
      have : s = P.ε - ε0 - 23061250 - 80 := by rw [hs]; norm_num
      rw [this]; push_cast; ring
    rw [e6]
    generalize ((T : ℤ) : ℝ) = τ at hT ⊢
    have : (ε0 : ℝ) / τ + 64 / τ + (1 / 64 * (1475920000 / τ) + (P.ε - ε0 - 23061250 - 80) / τ)
        = (P.ε - 16) / τ := by field_simp; ring
    rw [this]; gcongr; linarith
  obtain ⟨z, z1, z2, z3⟩ := inv_sound B h2 hA
  have hre : |z.re - P.e.x / (T : ℝ)| ≤ P.e.ρ / (T : ℝ) := by
    have := (Complex.abs_re_le_norm (z - P.e.pt)).trans (Ent.mem_D.1 z1)
    simpa [Ent.pt, cx] using this
  have hpr := abs_le.1 (re_near B)
  have hre' := abs_le.1 hre
  have k1 : (PX - P.e.x + P.e.ρ + 200 : ℝ) / (T : ℝ) ≤ 0.264 * (PY / (T : ℝ)) := by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hT.le
    have := (Int.cast_le (R := ℝ)).2 h8
    push_cast at this ⊢
    linarith
  have k2 : (P.e.x - PX + P.e.ρ + 200 : ℝ) / (T : ℝ) ≤ 0.344 * (PY / (T : ℝ)) := by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hT.le
    have := (Int.cast_le (R := ℝ)).2 h9
    push_cast at this ⊢
    linarith
  have k3 := abs_le.1 (im_near B)
  have k4 : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  have f1 : (PX - P.e.x + P.e.ρ + 200 : ℝ) / (T : ℝ)
      = PX / (T : ℝ) - P.e.x / (T : ℝ) + P.e.ρ / (T : ℝ) + 200 * (1 / (T : ℝ)) := by ring
  have f2 : (P.e.x - PX + P.e.ρ + 200 : ℝ) / (T : ℝ)
      = P.e.x / (T : ℝ) - PX / (T : ℝ) + P.e.ρ / (T : ℝ) + 200 * (1 / (T : ℝ)) := by ring
  have f3 : (64 : ℝ) / (T : ℝ) = 64 * (1 / (T : ℝ)) := by ring
  rw [f1] at k1; rw [f2] at k2; rw [f3] at k3 hpr
  refine ⟨z, z2, z3, (cap_sound B h5 h6 z1).trans ?_, by linarith, by linarith⟩
  by_cases hc : 8 ≤ a ∧ b ≤ 24
  · have hc' : 8 ≤ (j : ℤ) ∧ (j : ℤ) < 24 := by omega
    simp only [hc, hc', and_self, if_true]
    have e : ((694949416 - P.e.ρ - 200 + P.e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) = 694949280 / (T : ℝ) := by
      push_cast; ring
    rw [e]
    calc (694949280 : ℝ) / (T : ℝ) ≤ 0.484 * (1435845837 / (T : ℝ)) := by norm_num
      _ ≤ _ := by gcongr
  · rw [if_neg hc]
    have e : (((if 8 ≤ (j : ℤ) ∧ (j : ℤ) < 24 then 694949416 else 815560471) - P.e.ρ - 200
        + P.e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) ≤ 815560335 / (T : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hT.le
      have : ((if 8 ≤ (j : ℤ) ∧ (j : ℤ) < 24 then 694949416 else 815560471) - P.e.ρ - 200
        + P.e.ρ + 64 : ℤ) ≤ 815560335 := by split_ifs <;> omega
      exact_mod_cast this
    refine e.trans ?_
    calc (815560335 : ℝ) / (T : ℝ) ≤ 0.568 * (1435845837 / (T : ℝ)) := by norm_num
      _ ≤ _ := by gcongr

end Num
end Levenstein
