import ContinuumSum.Upper

/-!
# Kneser's super-exponential

The inverse of Kneser's Abel function, continued to `ℂ ∖ (-∞, -2]`, its derivative and its behaviour for
`Im z → ±∞`.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Ansus

variable {b : ℝ} {p : ℂ} {Φ : ℂ → ℂ}

/-! ### Kneser's function on the real axis -/

lemma strip_real (B : Base b p) (x : ℝ) : |(x:ℂ).im| < p.im := by simpa using B.im_pos

lemma Good.real (B : Base b p) (G : Good b p Φ) (x : ℝ) : Φ x = ((Φ x).re : ℂ) := by
  have := G.K.symm x (strip_real B x)
  rw [Complex.conj_ofReal] at this
  exact (Complex.conj_eq_iff_re.1 this.symm).symm

lemma Good.diffAt (G : Good b p Φ) {z : ℂ} (hz : |z.im| < p.im) : DifferentiableAt ℂ Φ z :=
  G.K.holo.differentiableAt (Shishikura.isOpen_TT.mem_nhds hz)

lemma Good.mono (B : Base b p) (G : Good b p Φ) : StrictMono fun x : ℝ => (Φ x).re := by
  refine strictMono_of_deriv_pos fun x => ?_
  have h1 : HasDerivAt (fun x : ℝ => (Φ x).re) (deriv Φ x).re x :=
    (G.diffAt (strip_real B x)).hasDerivAt.real_of_complex
  rw [h1.deriv]; exact (G.der x).2

lemma Good.abel_real (B : Base b p) (G : Good b p Φ) (x : ℝ) :
    (Φ (Real.exp (x * Real.log b) : ℝ)).re = (Φ x).re + 1 := by
  have h := G.K.abel x (strip_real B x) (by rw [ex_ofReal]; exact strip_real B _)
  rw [ex_ofReal] at h
  rw [h]; simp

lemma Good.one (B : Base b p) (G : Good b p Φ) : Φ 1 = Φ 0 + 1 := by
  have h := G.K.abel 0 (by simpa using B.im_pos) (by simpa [ex] using B.im_pos)
  simpa [ex] using h

/-- `Φ` maps `ℝ` onto `(Φ(1) - 2, ∞)`. -/
lemma Good.range (B : Base b p) (G : Good b p Φ) {y : ℝ} (hy : (Φ 1).re - 2 < y) :
    ∃ x : ℝ, (Φ x).re = y := by
  have h1 : (Φ 1).re = (Φ 0).re + 1 := by rw [G.one B]; simp
  have hcont : Continuous fun x : ℝ => (Φ x).re := continuous_iff_continuousAt.2 fun x =>
    ((G.diffAt (strip_real B x)).hasDerivAt.real_of_complex).continuousAt
  have hbot : Tendsto (fun x : ℝ => (Φ x).re) atBot (𝓝 ((Φ 0).re - 1)) := by
    have h2 : Tendsto (fun x : ℝ => Real.exp (x * Real.log b)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const B.L_pos)
    have h3 := ((hcont.tendsto 0).comp h2).sub_const 1
    simp only [Complex.ofReal_zero] at h3
    refine h3.congr fun x => ?_
    change (Φ (Real.exp (x * Real.log b) : ℝ)).re - 1 = _
    rw [G.abel_real B]; ring
  have hbig : ∀ n : ℕ, ∃ x : ℝ, (Φ 0).re + n ≤ (Φ x).re := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Real.exp (x * Real.log b), by rw [G.abel_real B]; push_cast; linarith⟩
  obtain ⟨x₁, e1⟩ := (hbot.eventually_lt_const (show (Φ 0).re - 1 < y by linarith)).exists
  obtain ⟨n, hn⟩ := exists_nat_ge (y - (Φ 0).re)
  obtain ⟨x₂, e2⟩ := hbig n
  exact mem_range_of_exists_le_of_exists_ge hcont ⟨x₁, e1.le⟩ ⟨x₂, by linarith⟩

/-! ### The continuation -/

/-- the domain `ℂ ∖ (-∞, -2]` -/
def Dom : Set ℂ := {z | z.im ≠ 0 ∨ -2 < z.re}

/-- What we need to know about the super-exponential. -/
structure Sexp (b : ℝ) (p : ℂ) (Φ σ E v : ℂ → ℂ) : Prop where
  E_diff : Differentiable ℂ E
  E_mul : ∀ w, E (lam b p * w) = ex b (E w)
  E_deriv : deriv E 0 ≠ 0
  v_diff : DifferentiableOn ℂ v (ball 0 1)
  v_ne : ∀ y ∈ ball (0:ℂ) 1, 1 + 2 * π * I * y * deriv v y ≠ 0
  /-- `σ` in the upper half-plane -/
  upper : ∀ z : ℂ, 0 < z.im → σ z = E (XX b p v (z + Φ 1))
  diff : ∀ z ∈ Dom, DifferentiableAt ℂ σ z
  symm : ∀ z : ℂ, σ (conj z) = conj (σ z)
  /-- `σ` is the inverse of `Φ - Φ(1)` -/
  inv : ∀ z : ℂ, |z.im| < p.im → σ (Φ z - Φ 1) = z

lemma q_lt {ζ : ℂ} (h : 0 < ζ.im) : cexp (2 * π * I * ζ) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
  have : (2 * π * I * ζ).re = -(2 * π * ζ.im) := by simp
  rw [this]; have := Real.pi_pos; nlinarith [mul_pos this h]

lemma XX_deriv {v : ℂ → ℂ} (hv : DifferentiableOn ℂ v (ball 0 1)) {ζ : ℂ} (h : 0 < ζ.im) :
    HasDerivAt (XX b p v) (XX b p v ζ * (ll b p * (1 + 2 * π * I * cexp (2 * π * I * ζ) *
      deriv v (cexp (2 * π * I * ζ))))) ζ := by
  have h1 : HasDerivAt v (deriv v (cexp (2 * π * I * ζ))) (cexp (2 * π * I * ζ)) :=
    (hv.differentiableAt (isOpen_ball.mem_nhds (q_lt h))).hasDerivAt
  have h2 : HasDerivAt (fun ζ : ℂ => cexp (2 * π * I * ζ)) (cexp (2 * π * I * ζ) * (2 * π * I * 1)) ζ :=
    ((hasDerivAt_id ζ).const_mul _).cexp
  have h3 := (((hasDerivAt_id ζ).add (h1.comp ζ h2)).const_mul (ll b p)).cexp
  refine h3.congr_deriv ?_
  simp only [XX, id, Pi.add_apply, Function.comp]
  ring

theorem exists_sexp (B : Base b p) (G : Good b p Φ) : ∃ σ E v, Sexp b p Φ σ E v := by
  obtain ⟨E, hE, hE1, hE2, hE3⟩ := exists_entire B
  obtain ⟨v, hv, hv1, hv2⟩ := exists_v B G
  have hd := B.im_pos
  set H : ℂ → ℂ := fun ζ => E (XX b p v ζ) with hH
  have hHΦ : ∀ z ∈ Str p, H (Φ z) = z := fun z hz => by
    simp only [hH]; rw [hv2 z hz, hE1 z hz.1]
  have hHd : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ H ζ := fun ζ h =>
    (hE _).comp ζ (XX_deriv hv h).differentiableAt
  let J : ℝ → ℝ := Function.invFun fun x : ℝ => (Φ x).re
  have hJ : ∀ x : ℝ, J (Φ x).re = x := Function.leftInverse_invFun (G.mono B).injective
  let s : ℂ → ℂ := fun ζ => if 0 < ζ.im then H ζ else if ζ.im < 0 then conj (H (conj ζ))
    else (J ζ.re : ℂ)
  have s1 : ∀ ζ : ℂ, 0 < ζ.im → s ζ = H ζ := fun ζ h => ite_eq_left h
  have s2 : ∀ ζ : ℂ, ζ.im < 0 → s ζ = conj (H (conj ζ)) := fun ζ h => by
    simp only [s]; rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]
  have s3 : ∀ ζ : ℂ, ζ.im = 0 → s ζ = (J ζ.re : ℂ) := fun ζ h => by simp [s, h]
  have hssymm : ∀ ζ : ℂ, s (conj ζ) = conj (s ζ) := by
    intro ζ
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · rw [s1 _ (by simpa using h), s2 _ h, Complex.conj_conj]
    · rw [s3 _ (by simpa using h), s3 _ h]; simp
    · rw [s2 _ (by simpa using h), s1 _ h, Complex.conj_conj]
  -- `s` is the inverse of `Φ`
  have hsΦ : ∀ z : ℂ, |z.im| < p.im → s (Φ z) = z := by
    have up : ∀ z : ℂ, |z.im| < p.im → 0 < z.im → s (Φ z) = z := fun z h1 h2 => by
      have hz : z ∈ Str p := ⟨h2, (le_abs_self _).trans_lt h1⟩
      rw [s1 _ (G.pos z hz), hHΦ z hz]
    intro z hz
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 := up (conj z) (by simpa using hz) (by simpa using h)
      rw [G.K.symm z hz, hssymm] at h1
      exact (starRingEnd ℂ).injective h1
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
      rw [e, s3 _ (by rw [G.real B]; simp), hJ]
    · exact up z hz h
  have hsd : ∀ ζ : ℂ, ζ.im ≠ 0 ∨ (Φ 1).re - 2 < ζ.re → DifferentiableAt ℂ s ζ := by
    have up : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ s ζ := fun ζ h =>
      (hHd ζ h).congr_of_eventuallyEq (by
        filter_upwards [isOpen_HH.mem_nhds h] with w hw
        exact s1 w hw)
    intro ζ hζ
    rcases lt_trichotomy ζ.im 0 with h | h | h
    · have h1 := (up (conj ζ) (by simpa using h)).conj_conj
      rw [Complex.conj_conj] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [Function.comp, hssymm]
    · obtain ⟨x, hx⟩ := G.range B (hζ.resolve_left (not_not.2 h))
      have hζx : ζ = Φ x := by
        rw [G.real B x, hx]; exact Complex.ext (by simp) (by simpa using h)
      have ha : AnalyticAt ℂ Φ x :=
        G.K.holo.analyticAt (Shishikura.isOpen_TT.mem_nhds (strip_real B x))
      have hne : deriv Φ x ≠ 0 := fun h0 => by have := (G.der x).2; rw [h0] at this; simp at this
      have hs := ha.hasStrictDerivAt
      have h1 := (hs.to_localInverse hne).hasDerivAt
      have h2 : ∀ᶠ y in 𝓝 (Φ x), Φ (hs.localInverse Φ _ x hne y) = y := hs.eventually_right_inverse hne
      have h3 : hs.localInverse Φ _ x hne (Φ x) = x := (hs.eventually_left_inverse hne).self_of_nhds
      have h4 : ∀ᶠ y in 𝓝 (Φ x), |(hs.localInverse Φ _ x hne y).im| < p.im :=
        h1.continuousAt.eventually_mem (Shishikura.isOpen_TT.mem_nhds (by
          rw [h3]; exact strip_real B x))
      rw [hζx]
      refine h1.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [h2, h4] with y e1 e2
      nth_rw 1 [← e1]; exact hsΦ _ e2
    · exact up ζ h
  have h1r : Φ 1 = ((Φ 1).re : ℂ) := by simpa using G.real B 1
  have h1i : (Φ 1).im = 0 := by rw [h1r]; simp
  refine ⟨fun z => s (z + Φ 1), E, v, hE, hE2, hE3, hv, hv1, fun z hz => ?_, fun z hz => ?_,
    fun z => ?_, fun z hz => ?_⟩
  · exact s1 _ (by simpa [h1i] using hz)
  · refine DifferentiableAt.comp (g := s) z (hsd _ ?_) (differentiableAt_id.add_const _)
    rcases hz with h | h
    · left; simpa [h1i] using h
    · right; simp; linarith
  · rw [← hssymm, map_add]; congr 2; rw [h1r, Complex.conj_ofReal]
  · rw [sub_add_cancel]; exact hsΦ z hz

namespace Sexp
variable {σ E v : ℂ → ℂ}

lemma Dom_add {z : ℂ} (hz : z ∈ Dom) : z + 1 ∈ Dom := by
  rcases hz with h | h
  · left; simpa using h
  · right; simp; linarith

lemma im_one (B : Base b p) (G : Good b p Φ) : (Φ 1).im = 0 := by
  have h : Φ 1 = ((Φ 1).re : ℂ) := by simpa using G.real B 1
  rw [h]; simp

lemma real_eq (B : Base b p) (G : Good b p Φ) {x : ℝ} (hx : -2 < x) :
    ∃ t : ℝ, (x : ℂ) = Φ t - Φ 1 := by
  obtain ⟨t, ht⟩ := G.range B (y := x + (Φ 1).re) (by linarith)
  have h1 : Φ 1 = ((Φ 1).re : ℂ) := by simpa using G.real B 1
  refine ⟨t, ?_⟩
  rw [G.real B t, ht, h1]; simp

/-- `σ(z+1) = b^σ(z)` -/
theorem step (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) {z : ℂ} (hz : z ∈ Dom) :
    σ (z + 1) = ex b (σ z) := by
  have up : ∀ z : ℂ, 0 < z.im → σ (z + 1) = ex b (σ z) := by
    intro z h
    rw [S.upper _ (by simpa using h), S.upper z h, ← S.E_mul]
    congr 1
    have e1 : cexp (2 * π * I * (z + 1 + Φ 1)) = cexp (2 * π * I * (z + Φ 1)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
    rw [XX, XX, e1, lam, ← B.exp_ll, ← Complex.exp_add]
    congr 1; ring
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 := up (conj z) (by simpa using h)
    have h2 : conj z + 1 = conj (z + 1) := by simp
    rw [h2, S.symm, S.symm, Shishikura.ex_conj] at h1
    exact (starRingEnd ℂ).injective h1
  · obtain ⟨t, ht⟩ := real_eq B G (hz.resolve_left (not_not.2 h))
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    have h1 := G.K.abel t (strip_real B t) (by rw [ex_ofReal]; exact strip_real B _)
    rw [e, ht, S.inv _ (strip_real B t)]
    have h2 : Φ t - Φ 1 + 1 = Φ (ex b t) - Φ 1 := by rw [h1]; ring
    rw [h2, S.inv _ (by rw [ex_ofReal]; exact strip_real B _)]
  · exact up z h

lemma isOpen_Dom : IsOpen Dom :=
  (isOpen_ne_fun (f := Complex.im) (g := fun _ => 0) Complex.continuous_im continuous_const).union
    (isOpen_lt (f := fun _ => -2) (g := Complex.re) continuous_const Complex.continuous_re)

/-- `σ'(z+1) = ln(b) b^σ(z) σ'(z)` -/
theorem deriv_step (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) {z : ℂ} (hz : z ∈ Dom) :
    deriv σ (z + 1) = Real.log b * ex b (σ z) * deriv σ z := by
  have h1 : HasDerivAt (fun z => σ (z + 1)) (deriv σ (z + 1)) z :=
    (S.diff _ (Dom_add hz)).hasDerivAt.comp_add_const z 1
  have h2 : HasDerivAt (fun z => ex b (σ z)) (ex b (σ z) * (deriv σ z * Real.log b)) z :=
    ((S.diff z hz).hasDerivAt.mul_const _).cexp
  have h3 : (fun z => σ (z + 1)) =ᶠ[𝓝 z] fun z => ex b (σ z) :=
    eventually_of_mem (isOpen_Dom.mem_nhds hz) fun w hw => S.step B G hw
  rw [h1.unique (h2.congr_of_eventuallyEq h3)]; ring

/-- the derivative on the real axis is positive -/
theorem deriv_real (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) {x : ℝ} (hx : -2 < x) :
    (deriv σ x).im = 0 ∧ 0 < (deriv σ x).re := by
  obtain ⟨t, ht⟩ := real_eq B G hx
  have h1 : HasDerivAt σ (deriv σ x) (Φ t - Φ 1) := by
    rw [← ht]; exact (S.diff x (Or.inr (by simpa using hx))).hasDerivAt
  have h2 := h1.comp (t:ℂ) ((G.diffAt (strip_real B t)).hasDerivAt.sub_const (Φ 1))
  have h3 : HasDerivAt (σ ∘ fun z => Φ z - Φ 1) 1 (t:ℂ) :=
    (hasDerivAt_id (t:ℂ)).congr_of_eventuallyEq
      (eventually_of_mem (Shishikura.isOpen_TT.mem_nhds (strip_real B t)) fun z hz => S.inv z hz)
  have h4 := h2.unique h3
  obtain ⟨h5, h6⟩ := G.der t
  have h7 : deriv Φ t = ((deriv Φ t).re : ℂ) := Complex.ext (by simp) (by simpa using h5)
  rw [h7] at h4
  have h8 : deriv σ x = (((deriv Φ t).re)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left h4
  rw [h8]
  exact ⟨by simp, by simpa using h6⟩

theorem deriv_symm (S : Sexp b p Φ σ E v) (z : ℂ) : deriv σ (conj z) = conj (deriv σ z) := by
  have h : σ = conj ∘ σ ∘ conj := funext fun w => by simp [S.symm]
  nth_rw 1 [h]
  rw [_root_.deriv_conj_conj]; simp

/-- `σ'` in the upper half-plane -/
theorem deriv_upper (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) {z : ℂ} (hz : 0 < z.im) :
    deriv σ z = deriv E (XX b p v (z + Φ 1)) * (XX b p v (z + Φ 1) * (ll b p *
      (1 + 2 * π * I * cexp (2 * π * I * (z + Φ 1)) * deriv v (cexp (2 * π * I * (z + Φ 1)))))) := by
  have hz' : 0 < (z + Φ 1).im := by simpa [im_one B G] using hz
  have h1 : HasDerivAt (fun z => E (XX b p v (z + Φ 1))) _ z :=
    ((S.E_diff _).hasDerivAt.comp (z + Φ 1) (XX_deriv S.v_diff hz')).comp_add_const z (Φ 1)
  refine (h1.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_HH.mem_nhds hz] with w hw
  exact S.upper w hw

lemma E_near (S : Sexp b p Φ σ E v) : ∀ᶠ w in 𝓝 (0:ℂ), deriv E w ≠ 0 :=
  (S.E_diff.analyticAt 0).deriv.continuousAt.eventually_ne S.E_deriv

/-- **`σ'` has no zeros.** -/
theorem deriv_ne (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) {z : ℂ} (hz : z ∈ Dom) :
    deriv σ z ≠ 0 := by
  have up : ∀ z : ℂ, 0 < z.im → deriv σ z ≠ 0 := by
    intro z h
    have hl := one_lt_lam B
    -- far to the left
    have h1 : ∀ n : ℕ, XX b p v (z - n + Φ 1) = XX b p v (z + Φ 1) * (lam b p)⁻¹ ^ n := by
      intro n
      have e1 : cexp (2 * π * I * (z - n + Φ 1)) = cexp (2 * π * I * (z + Φ 1)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-n, by push_cast; ring⟩
      rw [XX, XX, e1, lam, ← B.exp_ll, ← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1; ring
    have h2 : Tendsto (fun n : ℕ => XX b p v (z - n + Φ 1)) atTop (𝓝 0) := by
      simp only [h1]
      have h3 : Tendsto (fun n : ℕ => (lam b p)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hl)
      simpa using h3.const_mul (XX b p v (z + Φ 1))
    obtain ⟨n, hn⟩ := (h2.eventually S.E_near).exists
    have hi : ∀ m : ℕ, 0 < (z - n + m).im := fun m => by simpa using h
    have h3 : deriv σ (z - n) ≠ 0 := by
      have h0 : 0 < (z - n).im := by simpa using h
      rw [S.deriv_upper B G h0]
      exact mul_ne_zero hn (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero B.ll_ne
        (S.v_ne _ (q_lt (by simpa [im_one B G] using h0)))))
    have h4 : ∀ m : ℕ, deriv σ (z - n + m) ≠ 0 := by
      intro m
      induction m with
      | zero => simpa using h3
      | succ m ih =>
        have e : z - n + ((m + 1 : ℕ) : ℂ) = z - n + m + 1 := by push_cast; ring
        rw [e, S.deriv_step B G (Or.inl (hi m).ne')]
        exact mul_ne_zero (mul_ne_zero B.L_ne (Complex.exp_ne_zero _)) ih
    simpa using h4 n
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 := up (conj z) (by simpa using h)
    rw [S.deriv_symm] at h1
    exact fun h0 => h1 (by rw [h0]; simp)
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h)
    rw [e]; intro h0
    have := (S.deriv_real B G (hz.resolve_left (not_not.2 h))).2
    rw [h0] at this; simp at this
  · exact up z h

/-- the part `x₁ ≤ Re z ≤ x₂` of the neighborhood of `+i∞` -/
def top (x₁ x₂ : ℝ) : Filter ℂ := comap Complex.im atTop ⊓ 𝓟 {z | x₁ ≤ z.re ∧ z.re ≤ x₂}

/-- **Behaviour at `i∞`:** `σ'(z) = m λ^z (1 + o(1))` on every vertical strip. -/
theorem asymp (B : Base b p) (G : Good b p Φ) (S : Sexp b p Φ σ E v) : ∃ m : ℂ, m ≠ 0 ∧
    ∀ x₁ x₂ : ℝ, Tendsto (fun z => deriv σ z * cexp (-(ll b p * z))) (top x₁ x₂) (𝓝 m) := by
  have hy : 0 < (ll b p).im := by rw [B.ll_im]; exact B.y_pos
  refine ⟨deriv E 0 * (cexp (ll b p * (Φ 1 + v 0)) * (ll b p * (1 + 2 * π * I * 0 * deriv v 0))),
    mul_ne_zero S.E_deriv (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero B.ll_ne (by simp))),
    fun x₁ x₂ => ?_⟩
  have hi : Tendsto Complex.im (top x₁ x₂) atTop := tendsto_comap.mono_left inf_le_left
  have hr : ∀ᶠ z in top x₁ x₂, x₁ ≤ z.re ∧ z.re ≤ x₂ :=
    (eventually_principal.2 fun _ h => h).filter_mono inf_le_right
  -- a linear function whose exponential tends to `0`
  have hlin : ∀ l : ℂ, 0 < l.im → Tendsto (fun z => cexp (l * (z + Φ 1))) (top x₁ x₂) (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun z : ℂ => |l.re| * (|x₁| + |x₂| + |(Φ 1).re|) - l.im * z.im) (top x₁ x₂)
        atBot := tendsto_atBot_add_const_left _ _
          (tendsto_neg_atTop_atBot.comp (hi.const_mul_atTop hl))
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [hr] with z hz
    have e : (l * (z + Φ 1)).re = l.re * (z.re + (Φ 1).re) - l.im * z.im := by
      simp [im_one B G]
    rw [e]
    have h2 : |z.re + (Φ 1).re| ≤ |x₁| + |x₂| + |(Φ 1).re| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le x₁, abs_nonneg x₂]
      · linarith [le_abs_self x₂, abs_nonneg x₁]
    have h3 : l.re * (z.re + (Φ 1).re) ≤ |l.re| * (|x₁| + |x₂| + |(Φ 1).re|) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; gcongr
    linarith
  have hq : Tendsto (fun z => cexp (2 * π * I * (z + Φ 1))) (top x₁ x₂) (𝓝 0) :=
    hlin _ (by simp [Real.pi_pos])
  have hv0 : AnalyticAt ℂ v 0 := S.v_diff.analyticAt (ball_mem_nhds _ one_pos)
  have hv := hv0.continuousAt.tendsto.comp hq
  have hv' := hv0.deriv.continuousAt.tendsto.comp hq
  have hX : Tendsto (fun z => XX b p v (z + Φ 1)) (top x₁ x₂) (𝓝 0) := by
    have h1 := (hlin _ hy).mul ((hv.const_mul (ll b p)).cexp)
    rw [zero_mul] at h1
    refine h1.congr fun z => ?_
    rw [← Complex.exp_add, XX]; congr 1; simp only [Function.comp]; ring
  have hE := (S.E_diff.analyticAt 0).deriv.continuousAt.tendsto.comp hX
  have h2 := hE.mul (((hv.const_add (Φ 1)).const_mul (ll b p)).cexp.mul
    (((hq.const_mul (2 * π * I)).mul hv').const_add 1 |>.const_mul (ll b p)))
  refine h2.congr' ?_
  filter_upwards [hi.eventually_gt_atTop 0] with z hz
  rw [S.deriv_upper B G hz]
  simp only [Function.comp]
  have h3 : cexp (ll b p * (Φ 1 + v (cexp (2 * π * I * (z + Φ 1)))))
      = XX b p v (z + Φ 1) * cexp (-(ll b p * z)) := by
    rw [XX, ← Complex.exp_add]; congr 1; ring
  rw [h3]; ring

end Sexp

end Ansus
