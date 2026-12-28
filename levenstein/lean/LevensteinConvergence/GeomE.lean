import LevensteinConvergence.Checks

/-! # The geometric estimates (Lemma 3 of the article) for base `e` -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein
namespace Num

/-- the unit circle, `ε = ±1` for the right and the left half, `τ` tangent of the half angle -/
noncomputable def U (ε τ : ℝ) : ℂ := ⟨ε * (1 - τ ^ 2) / (1 + τ ^ 2), 2 * τ / (1 + τ ^ 2)⟩

lemma U_norm {ε : ℝ} (hε : ε ^ 2 = 1) (τ : ℝ) : ‖U ε τ‖ = 1 := by
  have h : 0 < 1 + τ ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  simp only [U]
  have : ε * (1 - τ ^ 2) / (1 + τ ^ 2) * (ε * (1 - τ ^ 2) / (1 + τ ^ 2))
      + 2 * τ / (1 + τ ^ 2) * (2 * τ / (1 + τ ^ 2))
      = (ε ^ 2 * (1 - τ ^ 2) ^ 2 + 4 * τ ^ 2) / (1 + τ ^ 2) ^ 2 := by field_simp; ring
  rw [this, hε, div_eq_iff (by positivity)]; ring

lemma U_dist {ε : ℝ} (hε : ε ^ 2 = 1) (τ σ : ℝ) : ‖U ε τ - U ε σ‖ ≤ 2 * |τ - σ| := by
  have h : 0 < 1 + τ ^ 2 := by positivity
  have h' : 0 < 1 + σ ^ 2 := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
  simp only [U, Complex.sub_re, Complex.sub_im]
  have : (ε * (1 - τ ^ 2) / (1 + τ ^ 2) - ε * (1 - σ ^ 2) / (1 + σ ^ 2))
        * (ε * (1 - τ ^ 2) / (1 + τ ^ 2) - ε * (1 - σ ^ 2) / (1 + σ ^ 2))
      + (2 * τ / (1 + τ ^ 2) - 2 * σ / (1 + σ ^ 2)) * (2 * τ / (1 + τ ^ 2) - 2 * σ / (1 + σ ^ 2))
      = (ε ^ 2 * (2 * (σ ^ 2 - τ ^ 2)) ^ 2 + (2 * (τ - σ) * (1 - τ * σ)) ^ 2)
        / ((1 + τ ^ 2) * (1 + σ ^ 2)) ^ 2 := by field_simp; ring
  rw [this, hε, div_le_iff₀ (by positivity)]
  have e : 1 * (2 * (σ ^ 2 - τ ^ 2)) ^ 2 + (2 * (τ - σ) * (1 - τ * σ)) ^ 2
      = 4 * (τ - σ) ^ 2 * ((1 + τ ^ 2) * (1 + σ ^ 2)) := by ring
  rw [e]
  have h1 : 1 ≤ (1 + τ ^ 2) * (1 + σ ^ 2) := by nlinarith [sq_nonneg τ, sq_nonneg σ, sq_nonneg (τ * σ)]
  have h2 : 0 ≤ 4 * (τ - σ) ^ 2 := by positivity
  have h3 : (1 + τ ^ 2) * (1 + σ ^ 2) ≤ ((1 + τ ^ 2) * (1 + σ ^ 2)) ^ 2 := by nlinarith
  calc _ ≤ 4 * (τ - σ) ^ 2 * ((1 + τ ^ 2) * (1 + σ ^ 2)) ^ 2 := by gcongr
    _ = _ := by ring

lemma U_exists {u : ℂ} (hu : ‖u‖ = 1) (hi : 0 < u.im) :
    ∃ left : Bool, ∃ τ ∈ Icc (0 : ℝ) 1, u = U (if left then -1 else 1) τ := by
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; nlinarith
  have hx : u.re ^ 2 = |u.re| ^ 2 := (sq_abs _).symm
  have hx0 := abs_nonneg u.re
  have h3 : 0 < 1 + |u.re| := by linarith
  have h4 : 1 + (u.im / (1 + |u.re|)) ^ 2 = 2 / (1 + |u.re|) := by
    rw [div_pow]; field_simp; nlinarith
  have h5 : 1 - (u.im / (1 + |u.re|)) ^ 2 = |u.re| * (2 / (1 + |u.re|)) := by
    rw [div_pow]; field_simp; nlinarith
  refine ⟨decide (u.re < 0), u.im / (1 + |u.re|), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one h3]
    have : u.im ≤ 1 := by nlinarith [sq_nonneg u.re]
    linarith
  · apply Complex.ext
    · simp only [U]; rw [h4, h5]
      by_cases h : u.re < 0
      · simp only [h, decide_true, ite_true]; rw [abs_of_neg h] at h3 ⊢; field_simp
      · simp only [h, decide_false, Bool.false_eq_true, ite_false]
        rw [abs_of_nonneg (not_lt.1 h)] at h3 ⊢; field_simp
    · simp only [U]; rw [h4]; field_simp

lemma grid {a b n : ℕ} (hn : 0 < n) (hab : a < b) {t : ℝ} (h0 : (a : ℝ) / n ≤ t)
    (h1 : t ≤ (b : ℝ) / n) : ∃ j : ℕ, a ≤ j ∧ j < b ∧ |t - (2 * j + 1) / (2 * n)| ≤ 1 / (2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at h0
  rw [le_div_iff₀ hn'] at h1
  have key : ∀ j : ℕ, (j : ℝ) ≤ t * n → t * n ≤ j + 1 →
      |t - (2 * j + 1) / (2 * n)| ≤ 1 / (2 * n) := by
    intro j h2 h3
    have e : t - (2 * j + 1) / (2 * n) = (2 * (t * n) - (2 * j + 1)) / (2 * n) := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    gcongr
    rw [abs_le]; constructor <;> linarith
  by_cases h : ⌊t * n⌋₊ < b
  · refine ⟨⌊t * n⌋₊, Nat.le_floor h0, h, key _ (Nat.floor_le ?_) (Nat.lt_floor_add_one _).le⟩
    exact (Nat.cast_nonneg a).trans h0
  · have hb : (b : ℝ) ≤ t * n := (Nat.le_floor_iff ((Nat.cast_nonneg a).trans h0)).1 (not_lt.1 h)
    have e : ((b - 1 : ℕ) : ℝ) = b - 1 := by rw [Nat.cast_sub (by omega)]; simp
    exact ⟨b - 1, by omega, by omega, key _ (by rw [e]; linarith) (by rw [e]; linarith)⟩

variable {p : ℂ} (B : Base (Real.exp 1) p)
include B

lemma re_near : |PX / (T : ℝ) - p.re| ≤ 64 / (T : ℝ) := by
  have := (Complex.abs_re_le_norm _).trans (p_near B)
  rw [Complex.sub_re, abs_sub_comm] at this; exact this
lemma im_near : |PY / (T : ℝ) - p.im| ≤ 64 / (T : ℝ) := by
  have := (Complex.abs_im_le_norm _).trans (p_near B)
  rw [Complex.sub_im, abs_sub_comm] at this; exact this

/-- a point of a circle around `Re p` with radius `f · Im p` -/
lemma circ_near {f : ℝ} (hf0 : 0 ≤ f) (hf : f ≤ 0.8) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(((PX / (T : ℝ) : ℝ) : ℂ) + ((f * (PY / (T : ℝ)) : ℝ) : ℂ) * u)
      - ((p.re : ℂ) + ((f * p.im : ℝ) : ℂ) * u)‖ ≤ 115.2 / (T : ℝ) := by
  have e : (((PX / (T : ℝ) : ℝ) : ℂ) + ((f * (PY / (T : ℝ)) : ℝ) : ℂ) * u)
      - ((p.re : ℂ) + ((f * p.im : ℝ) : ℂ) * u)
      = ((PX / (T : ℝ) - p.re : ℝ) : ℂ) + ((f * (PY / (T : ℝ) - p.im) : ℝ) : ℂ) * u := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0]
  calc _ ≤ 64 / (T : ℝ) + 0.8 * (64 / (T : ℝ)) :=
        add_le_add (re_near B) (mul_le_mul hf (im_near B) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

omit B in
lemma int_pt {x y D u v X Y : ℤ} (hD : 0 < D) (hu : u = D * x - X) (hv : v = D * y - Y)
    (h : u * u + v * v ≤ (2 * D) * (2 * D)) :
    ‖cx x y - ((X : ℂ) + Y * I) / ((D : ℂ) * (T : ℂ))‖ ≤ 2 / (T : ℝ) := by
  have hT := T_pos
  have hTc : ((T : ℤ) : ℂ) ≠ 0 := by norm_num
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 := norm_int_le (by omega) h
  have e : cx x y - ((X : ℂ) + Y * I) / ((D : ℂ) * (T : ℂ))
      = ((u : ℂ) + v * I) / ((D : ℂ) * (T : ℂ)) := by
    rw [cx_eq, hu, hv]; field_simp; push_cast; ring
  rw [e, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_intCast, abs_of_pos hT,
    abs_of_pos hD', div_le_div_iff₀ (by positivity) hT]
  rw [Int.cast_mul] at h1
  generalize ((T : ℤ) : ℝ) = t at hT ⊢
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h1
  nlinarith

lemma onArc_sound {left : Bool} {m : ℤ} {e : Ent} (h : onArc left m e = true) :
    ‖e.pt - ((p.re : ℂ) + ((0.8 * p.im : ℝ) : ℂ) * U (if left then -1 else 1) (m / 160))‖
      ≤ 118 / (T : ℝ) ∧ e.ρ = 14358660 := by
  simp only [onArc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  have hT := T_pos
  have hD : 0 < 5 * (160 * 160 + m * m) := by nlinarith [mul_self_nonneg m]
  have hε : ((if left then -1 else 1 : ℝ)) ^ 2 = 1 := by cases left <;> simp
  have h3 := int_pt (x := e.x) (y := e.y) (D := 5 * (160 * 160 + m * m)) (X := 5 * (160 * 160 + m * m) * PX
      + (if left then -1 else 1) * (4 * PY * (160 * 160 - m * m)))
    (Y := 4 * PY * (2 * 160 * m)) hD (by ring) rfl h1
  have h4 := circ_near B (f := 0.8) (by norm_num) le_rfl (U_norm hε (m / 160))
  have hD' : (0 : ℝ) < 160 * 160 + m * m := by nlinarith [mul_self_nonneg (m : ℝ)]
  have e1 : ((5 * (160 * 160 + m * m) * PX
      + (if left then -1 else 1) * (4 * PY * (160 * 160 - m * m)) : ℤ) : ℂ)
      + ((4 * PY * (2 * 160 * m) : ℤ) : ℂ) * I
      = (((PX / (T : ℝ) : ℝ) : ℂ) + ((0.8 * (PY / (T : ℝ)) : ℝ) : ℂ)
        * U (if left then -1 else 1) (m / 160)) * (((5 * (160 * 160 + m * m) : ℤ) : ℂ) * (T : ℂ)) := by
    have hm : (1 : ℝ) + (m / 160) ^ 2 = (160 * 160 + m * m) / (160 * 160) := by field_simp
    have e2 : (((5 * (160 * 160 + m * m) : ℤ) : ℂ) * (T : ℂ))
        = ((5 * (160 * 160 + m * m) * (T : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e2]
    apply Complex.ext
    · cases left <;> simp [U, hm] <;> field_simp <;> ring
    · cases left <;> simp [U, hm] <;> field_simp <;> ring
  rw [e1, mul_div_cancel_right₀ _ (mul_ne_zero (by exact_mod_cast hD.ne') (by norm_num))] at h3
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / (T : ℝ) + 115.2 / (T : ℝ) := add_le_add h3 h4
    _ ≤ 118 / (T : ℝ) := by norm_num

lemma onInner_sound {k x y : ℤ} (h : onInner k x y = true) :
    ‖cx x y - ((p.re : ℂ) + ((0.56 * p.im : ℝ) : ℂ) * U (-1) (k / 65536))‖ ≤ 118 / (T : ℝ) := by
  simp only [onInner, decide_eq_true_eq] at h
  have hT := T_pos
  have hD : 0 < 100 * (65536 * 65536 + k * k) := by nlinarith [mul_self_nonneg k]
  have hε : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h3 := int_pt (x := x) (y := y) (D := 100 * (65536 * 65536 + k * k)) (X := 100 * (65536 * 65536 + k * k) * PX - 56 * PY * (65536 * 65536 - k * k))
    (Y := 56 * PY * (2 * 65536 * k)) hD (by ring) rfl h
  have h4 := circ_near B (f := 0.56) (by norm_num) (by norm_num) (U_norm hε (k / 65536))
  have e1 : ((100 * (65536 * 65536 + k * k) * PX - 56 * PY * (65536 * 65536 - k * k) : ℤ) : ℂ)
      + ((56 * PY * (2 * 65536 * k) : ℤ) : ℂ) * I
      = (((PX / (T : ℝ) : ℝ) : ℂ) + ((0.56 * (PY / (T : ℝ)) : ℝ) : ℂ)
        * U (-1) (k / 65536)) * (((100 * (65536 * 65536 + k * k) : ℤ) : ℂ) * (T : ℂ)) := by
    have hD' : (0 : ℝ) < 65536 * 65536 + k * k := by nlinarith [mul_self_nonneg (k : ℝ)]
    have hm : (1 : ℝ) + (k / 65536) ^ 2 = (65536 * 65536 + k * k) / (65536 * 65536) := by field_simp
    have e2 : (((100 * (65536 * 65536 + k * k) : ℤ) : ℂ) * (T : ℂ))
        = ((100 * (65536 * 65536 + k * k) * (T : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [e2]
    apply Complex.ext
    · simp [U, hm]; field_simp; ring
    · simp [U, hm]; field_simp; ring
  rw [e1, mul_div_cancel_right₀ _ (mul_ne_zero (by exact_mod_cast hD.ne') (by norm_num))] at h3
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / (T : ℝ) + 115.2 / (T : ℝ) := add_le_add h3 h4
    _ ≤ 118 / (T : ℝ) := by norm_num

omit B in
lemma cx_re (x y a : ℤ) : cx x y - ((a / (T : ℝ) : ℝ) : ℂ) = cx (x - a) y := by
  rw [cx_eq, cx_eq]; push_cast; ring

/-- distance to `Re p` -/
lemma cap_sound {e : Ent} {m : ℤ} (hm : 0 ≤ m) (h : (e.x - PX) * (e.x - PX) + e.y * e.y ≤ m * m)
    {z : ℂ} (hz : z ∈ e.D) : ‖z - p.re‖ ≤ ((m + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) := by
  rw [Ent.mem_D] at hz
  have h1 := norm_cx_le hm h
  rw [← cx_re] at h1
  have h2 : ‖((PX / (T : ℝ) : ℝ) : ℂ) - p.re‖ ≤ 64 / (T : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]; exact re_near B
  calc ‖z - p.re‖ = ‖(z - e.pt) + (e.pt - ((PX / (T : ℝ) : ℝ) : ℂ))
        + (((PX / (T : ℝ) : ℝ) : ℂ) - p.re)‖ := by congr 1; ring
    _ ≤ e.ρ / (T : ℝ) + m / (T : ℝ) + 64 / (T : ℝ) :=
      norm_add₃_le.trans (add_le_add (add_le_add hz h1) h2)
    _ = _ := by push_cast; ring

lemma inInner_sound {e : Ent} (h : inInner e = true) {z : ℂ} (hz : z ∈ e.D) :
    ‖z - p.re‖ ≤ 0.56 * p.im := by
  simp only [inInner, Bool.and_eq_true, decide_eq_true_eq] at h
  refine (cap_sound B h.1 h.2 hz).trans ?_
  have := (abs_le.1 (im_near B)).2
  have e1 : ((Rin - e.ρ + e.ρ + 64 : ℤ) : ℝ) / (T : ℝ) = 804073568 / (T : ℝ) := by push_cast; ring
  rw [e1]
  have h3 : (1435845837 : ℝ) / (T : ℝ) ≤ p.im := by
    have e2 : (1435845837 : ℝ) / (T : ℝ) = PY / (T : ℝ) - 64 / (T : ℝ) := by norm_num
    rw [e2]; linarith
  calc (804073568 : ℝ) / (T : ℝ) ≤ 0.56 * (1435845837 / (T : ℝ)) := by norm_num
    _ ≤ _ := by gcongr

lemma big_sound {P : Pc} (h : big P = true) {a a0 : ℂ}
    (ha : ‖a - cx P.lx P.ly‖ ≤ (P.ε + 2 * (last P.e P.l).B : ℤ) / (T : ℝ))
    (ha0 : ‖a0 - cx l0x l0y‖ ≤ ε0 / (T : ℝ)) : 0.18 ≤ ((a - a0) / p).im := by
  simp only [big, decide_eq_true_eq] at h
  have hT := T_pos
  set tot := P.ε + 2 * (last P.e P.l).B with htot
  set X := P.lx - l0x with hX
  set Y := P.ly - l0y with hY
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 B.p_ne
  have hpU := norm_p_le B
  have hr := re_near B
  have hi := im_near B
  set E := (a - a0) - cx X Y with hE
  have hEn : ‖E‖ ≤ ((tot + ε0 : ℤ) : ℝ) / (T : ℝ) := by
    have e1 : E = (a - cx P.lx P.ly) - (a0 - cx l0x l0y) := by rw [hE, hX, hY, ← cx_sub]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ((add_le_add ha ha0).trans (le_of_eq ?_)); push_cast; ring
  have e2 : ((a - a0) / p).im = ((a - a0) * conj p).im / ‖p‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.sq_norm]
    rw [← mul_assoc, Complex.im_mul_ofReal, div_eq_mul_inv]
  rw [e2, le_div_iff₀ (by positivity)]
  have e3 : ((a - a0) * conj p).im
      = (Y / (T : ℝ) * (PX / (T : ℝ)) - X / (T : ℝ) * (PY / (T : ℝ)))
        - Y / (T : ℝ) * (PX / (T : ℝ) - p.re) + X / (T : ℝ) * (PY / (T : ℝ) - p.im)
        + (E * conj p).im := by
    have : a - a0 = cx X Y + E := by rw [hE]; ring
    rw [this, add_mul, Complex.add_im]
    simp only [cx, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [e3]
  have b1 : |(E * conj p).im| ≤ ((tot + ε0 : ℤ) : ℝ) / (T : ℝ) * (1475920000 / (T : ℝ)) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hEn hpU hpn.le ((norm_nonneg _).trans hEn)
  have b2 : |(Y : ℝ) / (T : ℝ) * (PX / (T : ℝ) - p.re)| ≤ |(Y : ℝ)| / (T : ℝ) * (64 / (T : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos hT]; gcongr
  have b3 : |(X : ℝ) / (T : ℝ) * (PY / (T : ℝ) - p.im)| ≤ |(X : ℝ)| / (T : ℝ) * (64 / (T : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos hT]; gcongr
  have h' : (18 : ℝ) * 1475920000 * 1475920000 ≤ 100 * (Y * PX - X * PY - 64 * (|(X : ℝ)| + |(Y : ℝ)|)
      - ((tot + ε0 : ℤ) : ℝ) * 1475920000) := by
    have := (Int.cast_le (R := ℝ)).2 h
    push_cast at this ⊢; linarith
  have h3 : 0.18 * ‖p‖ ^ 2 ≤ 0.18 * (1475920000 / (T : ℝ)) ^ 2 := by gcongr
  refine h3.trans ?_
  have c1 := (abs_le.1 b1).1
  have c2 := (abs_le.1 b2).2
  have c3 := (abs_le.1 b3).1
  have h4 : (0.18 : ℝ) * (1475920000 / (T : ℝ)) ^ 2 ≤ (Y / (T : ℝ) * (PX / (T : ℝ))
      - X / (T : ℝ) * (PY / (T : ℝ))) - |(Y : ℝ)| / (T : ℝ) * (64 / (T : ℝ))
      - |(X : ℝ)| / (T : ℝ) * (64 / (T : ℝ))
      - ((tot + ε0 : ℤ) : ℝ) / (T : ℝ) * (1475920000 / (T : ℝ)) := by
    generalize ((T : ℤ) : ℝ) = t at hT ⊢
    have e4 : (Y / t * (PX / t) - X / t * (PY / t)) - |(Y : ℝ)| / t * (64 / t)
        - |(X : ℝ)| / t * (64 / t) - ((tot + ε0 : ℤ) : ℝ) / t * (1475920000 / t)
        = (Y * PX - X * PY - 64 * (|(X : ℝ)| + |(Y : ℝ)|)
          - ((tot + ε0 : ℤ) : ℝ) * 1475920000) / t ^ 2 := by field_simp; ring
    rw [e4, div_pow, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have e5 : (0.18 : ℝ) * 1475920000 ^ 2 = 18 * 1475920000 * 1475920000 / 100 := by norm_num
    rw [e5, div_le_iff₀ (by norm_num)]
    linarith only [h']
  linarith

end Num
end Levenstein
