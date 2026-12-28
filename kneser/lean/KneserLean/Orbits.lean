import KneserLean.Sheet

/-!
# Fibers of `e^{2πi α_p}` on the strip `Σ = {0 < Im z < Im p}`

We lift the orbit under `log_b` to the logarithm of `z - p`. The imaginary part of the lift strictly
decreases. Hence two points of `Σ` have the same value of `e^{2πi α_p}` if and only if
they belong to the same orbit *inside* `Σ`.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- `log` has difference quotients in the lower half-plane. -/
lemma im_dslope_log_neg {p z : ℂ} (hp : p ∈ HH) (hz : z ∈ HH) :
    (dslope Complex.log p z).im < 0 := by
  have hinv : ∀ w ∈ HH, (w⁻¹).im < 0 := by
    intro w hw
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hw) (Complex.normSq_pos.2 (ne_zero_of_HH hw))
  rcases eq_or_ne z p with rfl | hne
  · rw [dslope_same, (Complex.hasDerivAt_log (slit_of_HH hz)).deriv]
    exact hinv z hz
  have hzp : z - p ≠ 0 := sub_ne_zero.2 hne
  let ζ : ℝ → ℂ := fun t => p + t * (z - p)
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, ζ t ∈ HH := by
    intro t ht
    have := convex_HH.add_smul_sub_mem hp hz ht
    simpa [ζ] using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (Complex.log (ζ t) / (z - p)).im) ((ζ t)⁻¹).im t := by
    intro t ht
    have h1 : HasDerivAt ζ (z - p) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - p)).const_add p
      simpa [ζ] using this
    have h2 : HasDerivAt (fun t : ℝ => Complex.log (ζ t) / (z - p)) ((ζ t)⁻¹) t := by
      refine ((h1.clog_real (slit_of_HH (hζ t ht))).div_const (z - p)).congr_deriv ?_
      have := ne_zero_of_HH (hζ t ht)
      field_simp
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2)
  have hanti : StrictAntiOn (fun t : ℝ => (Complex.log (ζ t) / (z - p)).im) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact hinv _ (hζ t ht')
  have := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  rw [dslope_of_ne _ hne, slope_def_field, sub_div, Complex.sub_im]
  simpa [ζ, sub_neg] using this

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

/-- `y = Im p · ln b`, the argument of `p`. -/
lemma arg_p : p.arg = p.im * Real.log b := by
  rw [← Complex.log_im, B.log_p]; simp

lemma gk_im {z : ℂ} (hz : z ∈ HH) :
    -π < (gk p z).im - (ll b p).im ∧ (gk p z).im - (ll b p).im < 0 := by
  have h1 := im_dslope_log_neg B.p_mem hz
  have h2 : (dslope Complex.log p z).arg < 0 := Complex.arg_neg_iff.2 h1
  have h3 := Complex.neg_pi_lt_arg (dslope Complex.log p z)
  have h4 := arg_HH B.p_mem
  have hne : dslope Complex.log p z ≠ 0 := by intro h; simp [h] at h1
  have h5 : (gk p z).im = p.arg + (dslope Complex.log p z).arg := by
    rw [gk, Complex.log_im, Complex.arg_mul B.p_ne hne ⟨by linarith, by linarith⟩]
  rw [h5, B.ll_im, ← B.arg_p]
  constructor <;> linarith

/-- lift of the orbit `log_b^[j] z - p` to the logarithm -/
noncomputable def lift (_ : Base b p) (z : ℂ) (j : ℕ) : ℂ :=
  AA b p z - j * ll b p - GG b p ((lg b)^[j] z)

lemma lift_zero (z : ℂ) : B.lift z 0 = Complex.log (z - p) := by simp [lift, AA]

lemma lift_succ {z : ℂ} (hz : z ∈ HH) (j : ℕ) :
    B.lift z (j + 1) = B.lift z j - ll b p + gk p ((lg b)^[j] z) := by
  have h := B.GG_step (B.iter_mem hz j)
  simp only [lift]
  rw [Function.iterate_succ_apply', h]; push_cast; ring

lemma exp_lift {z : ℂ} (hz : z ∈ HH) (hzp : z ≠ p) (j : ℕ) :
    cexp (B.lift z j) = (lg b)^[j] z - p := by
  induction j with
  | zero => rw [B.lift_zero, Complex.exp_log (sub_ne_zero.2 hzp)]; rfl
  | succ j ih =>
    rw [B.lift_succ hz, Complex.exp_add, Complex.exp_sub, ih, B.exp_ll,
      Function.iterate_succ_apply', div_mul_eq_mul_div, B.gk_key (B.iter_mem hz j),
      mul_div_cancel_left₀ _ B.lam_ne]

lemma lift_im_succ {z : ℂ} (hz : z ∈ HH) (j : ℕ) :
    (B.lift z j).im - π < (B.lift z (j + 1)).im ∧ (B.lift z (j + 1)).im < (B.lift z j).im := by
  have := B.gk_im (B.iter_mem hz j)
  rw [B.lift_succ hz]
  simp only [Complex.add_im, Complex.sub_im]
  constructor <;> linarith

lemma lift_im_anti {z : ℂ} (hz : z ∈ HH) : Antitone fun j => (B.lift z j).im :=
  antitone_nat_of_succ_le fun j => (B.lift_im_succ hz j).2.le

lemma ne_p_of_Str {z : ℂ} (hz : z ∈ Str p) : z ≠ p := by
  rintro rfl; exact lt_irrefl _ hz.2

lemma log_im_Str {z : ℂ} (hz : z ∈ Str p) :
    -π < (Complex.log (z - p)).im ∧ (Complex.log (z - p)).im < 0 := by
  rw [Complex.log_im]
  refine ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 ?_⟩
  have := hz.2; simp; exact this

/-- Points of `Σ` whose values of `log χ` differ by `n log λ` belong to one orbit in `Σ`. -/
theorem orbit_of_AA {z w : ℂ} (hz : z ∈ Str p) (hw : w ∈ Str p) {n : ℕ}
    (h : AA b p z = AA b p w + n * ll b p) :
    (lg b)^[n] z = w ∧ ∀ j ≤ n, (lg b)^[j] z ∈ Str p := by
  have hzH := Str_sub hz
  have hwH := Str_sub hw
  have hzp := B.ne_p_of_Str hz
  have hwp := B.ne_p_of_Str hw
  have h1 : B.lift z n + GG b p ((lg b)^[n] z) = AA b p w := by
    rw [lift, h]; ring
  have h2 : (lg b)^[n] z = w := by
    refine B.chi_inj (B.iter_mem hzH n) hwH ?_
    rw [← B.exp_lift hzH hzp n, ← Complex.exp_add, h1, AA, Complex.exp_add,
      Complex.exp_log (sub_ne_zero.2 hwp)]
  refine ⟨h2, fun j hj => ⟨B.iter_mem hzH j, ?_⟩⟩
  have h3 : B.lift z n = Complex.log (w - p) := by
    rw [h2, AA] at h1; exact add_right_cancel h1
  have h4 := B.lift_im_anti hzH hj
  have h5 := B.lift_im_anti hzH (Nat.zero_le j)
  simp only [h3, B.lift_zero] at h4 h5
  have h6 := (B.log_im_Str hw).1
  have h7 := (B.log_im_Str hz).2
  have h8 := congrArg Complex.im (B.exp_lift hzH hzp j)
  rw [Complex.exp_im, Complex.sub_im] at h8
  have h9 : Real.sin (B.lift z j).im < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have := mul_neg_of_pos_of_neg (Real.exp_pos (B.lift z j).re) h9
  linarith

/-- `q = e^{2πi α_p}` -/
noncomputable def _root_.Levenstein.qq (b : ℝ) (p z : ℂ) : ℂ :=
  cexp (2 * π * I * regularAbel b p z)

lemma qq_eq (z : ℂ) : qq b p z = cexp (2 * π * I * (AA b p z / ll b p)) := rfl

/-- `z` is moved to `w` by `n` steps of `b^z` inside `Σ`. -/
def _root_.Levenstein.Orb (b : ℝ) (p : ℂ) (n : ℕ) (z w : ℂ) : Prop :=
  (ex b)^[n] z = w ∧ ∀ j ≤ n, (ex b)^[j] z ∈ Str p

lemma orb_of_lg {z w : ℂ} {n : ℕ} (h : (lg b)^[n] z = w) (hj : ∀ j ≤ n, (lg b)^[j] z ∈ Str p) :
    Orb b p n w z := by
  have key : ∀ i ≤ n, (ex b)^[i] w = (lg b)^[n - i] z := by
    intro i hi
    induction i with
    | zero => simpa using h.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        show n - i = (n - (i + 1)) + 1 by omega, Function.iterate_succ_apply',
        B.ex_lg (ne_zero_of_HH (Str_sub (hj _ (by omega))))]
  refine ⟨by simpa using key n le_rfl, fun j hjn => ?_⟩
  rw [key j hjn]; exact hj _ (by omega)

/-- **Fibers of `q`.** -/
theorem orb_of_qq {z w : ℂ} (hz : z ∈ Str p) (hw : w ∈ Str p) (h : qq b p z = qq b p w) :
    ∃ n, Orb b p n z w ∨ Orb b p n w z := by
  rw [B.qq_eq, B.qq_eq, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have hl := B.ll_ne
  have h2 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h1 : AA b p z = AA b p w + n * ll b p := by
    have : (2 * π * I : ℂ) * (AA b p z / ll b p) = 2 * π * I * (AA b p w / ll b p + n) := by
      rw [hn]; ring
    have := mul_left_cancel₀ h2 this
    field_simp at this
    linear_combination this
  rcases Int.le_total 0 n with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨e1, e2⟩ := B.orbit_of_AA hz hw (n := m) (by simpa using h1)
    exact ⟨m, Or.inr (B.orb_of_lg e1 e2)⟩
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    obtain ⟨e1, e2⟩ := B.orbit_of_AA hw hz (n := m) (by
      have : (n : ℂ) = -(m : ℂ) := by
        have : n = -(m : ℤ) := by omega
        rw [this]; simp
      rw [h1, this]; ring)
    exact ⟨m, Or.inl (B.orb_of_lg e1 e2)⟩

lemma qq_ex {z : ℂ} (hz : z ∈ Str p) : qq b p (ex b z) = qq b p z := by
  rw [qq, qq, B.regularAbel_ex hz, mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I,
    mul_one]

lemma AA_diffOn : DifferentiableOn ℂ (AA b p) (Str p) := by
  refine DifferentiableOn.add (fun z hz => ?_) (B.GG_diffOn.mono Str_sub)
  exact ((differentiableAt_id.sub_const p).clog (Str_slit hz)).differentiableWithinAt

lemma qq_diffOn : DifferentiableOn ℂ (qq b p) (Str p) :=
  ((B.AA_diffOn.div_const _).const_mul _).cexp

lemma qq_ne_zero (z : ℂ) : qq b p z ≠ 0 := Complex.exp_ne_zero _

lemma AA_injOn : InjOn (AA b p) (Str p) := by
  intro z hz w hw h
  exact (B.orbit_of_AA hz hw (n := 0) (by simpa using h)).1

end Base
end Levenstein
