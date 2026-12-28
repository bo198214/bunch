import KneserLean.RegularAbel

/-! # Functional equation of `α_p` on the strip, and injectivity modulo `ℤ` -/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- the strip `Σ = {0 < Im z < Im p}` -/
def Str (p : ℂ) : Set ℂ := {z | 0 < z.im ∧ z.im < p.im}
/-- the sector `V = {0 < arg z < arg p}` -/
def Sec (p : ℂ) : Set ℂ := {z | 0 < z.im ∧ 0 < p.im * z.re - p.re * z.im}

lemma mem_Str {p z : ℂ} : z ∈ Str p ↔ 0 < z.im ∧ z.im < p.im := Iff.rfl
lemma mem_Sec {p z : ℂ} : z ∈ Sec p ↔ 0 < z.im ∧ 0 < p.im * z.re - p.re * z.im := Iff.rfl

lemma Str_sub {p : ℂ} : Str p ⊆ HH := fun _ h => h.1
lemma Sec_sub {p : ℂ} : Sec p ⊆ HH := fun _ h => h.1

lemma Str_slit {p z : ℂ} (h : z ∈ Str p) : z - p ∈ slitPlane := by
  right; have := h.2; simp; intro h; linarith
lemma Sec_slit {p z : ℂ} (hp : 0 < p.im) (h : z ∈ Sec p) : z - p ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  rw [not_or, not_lt, not_ne_iff] at hc
  have h1 : z.im = p.im := by have := hc.2; simp at this; linarith
  have h2 : z.re ≤ p.re := by have := hc.1; simp at this; linarith
  have := h.2; rw [h1] at this; nlinarith

lemma convex_Str (p : ℂ) : Convex ℝ (Str p) :=
  (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt p.im)

lemma isOpen_Str (p : ℂ) : IsOpen (Str p) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | z.im < p.im} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter h2
lemma isOpen_Sec (p : ℂ) : IsOpen (Sec p) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsOpen {z : ℂ | 0 < p.im * z.re - p.re * z.im} :=
    isOpen_lt continuous_const ((continuous_const.mul Complex.continuous_re).sub
      (continuous_const.mul Complex.continuous_im))
  exact h1.inter h2

/-- a continuous real function with integer values on a preconnected set is constant -/
lemma int_const {S : Set ℂ} (hS : IsPreconnected S) {f : ℂ → ℝ} (hf : ContinuousOn f S)
    (hi : ∀ z ∈ S, ∃ n : ℤ, f z = n) {a z : ℂ} (ha : a ∈ S) (hz : z ∈ S) : f z = f a := by
  by_contra hne
  obtain ⟨m, hm⟩ := hi a ha
  obtain ⟨n, hn⟩ := hi z hz
  have hmn : m ≠ n := by rintro rfl; exact hne (hn.trans hm.symm)
  rcases hmn.lt_or_gt with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    obtain ⟨x, hx, hx2⟩ := hS.intermediate_value ha hz hf
      (show (m : ℝ) + 1 / 2 ∈ Icc (f a) (f z) by rw [hm, hn]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := hi x hx
    rw [hk] at hx2
    have h2 : (m : ℝ) < k := by linarith
    have h3 : (k : ℝ) < m + 1 := by linarith
    have h2' : m < k := by exact_mod_cast h2
    have h3' : k < m + 1 := by exact_mod_cast h3
    omega
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    obtain ⟨x, hx, hx2⟩ := hS.intermediate_value hz ha hf
      (show (n : ℝ) + 1 / 2 ∈ Icc (f z) (f a) by rw [hm, hn]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := hi x hx
    rw [hk] at hx2
    have h2 : (n : ℝ) < k := by linarith
    have h3 : (k : ℝ) < n + 1 := by linarith
    have h2' : n < k := by exact_mod_cast h2
    have h3' : k < n + 1 := by exact_mod_cast h3
    omega

lemma abs_arg_lt_pi_of_slit {z : ℂ} (h : z ∈ slitPlane) : |z.arg| < π :=
  lt_of_le_of_ne (Complex.abs_arg_le_pi z) fun h2 => by
    rcases (abs_eq Real.pi_pos.le).1 h2 with h3 | h3
    · exact (Complex.mem_slitPlane_iff_arg.1 h).1 h3
    · exact absurd (Complex.neg_pi_lt_arg z) (by rw [h3]; exact lt_irrefl _)

/-- `log χ` with the principal branch of `log (z-p)` -/
noncomputable def AA (b : ℝ) (p z : ℂ) : ℂ := Complex.log (z - p) + GG b p z

namespace Base
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B
set_option linter.unusedSectionVars false

lemma sec_im (w : ℂ) : p.im * (ex b w).re - p.re * (ex b w).im
    = Real.exp (p.re * Real.log b + w.re * Real.log b) * Real.sin ((p.im - w.im) * Real.log b) := by
  have h1 : p = cexp (p * Real.log b) := B.fix.symm
  have hr : p.re = Real.exp (p.re * Real.log b) * Real.cos (p.im * Real.log b) := by
    have := congrArg Complex.re h1; rw [Complex.exp_re] at this; simpa using this
  have hi : p.im = Real.exp (p.re * Real.log b) * Real.sin (p.im * Real.log b) := by
    have := congrArg Complex.im h1; rw [Complex.exp_im] at this; simpa using this
  have hr2 : (ex b w).re = Real.exp (w.re * Real.log b) * Real.cos (w.im * Real.log b) := by
    rw [ex, Complex.exp_re]; simp
  have hi2 : (ex b w).im = Real.exp (w.re * Real.log b) * Real.sin (w.im * Real.log b) := by
    rw [ex, Complex.exp_im]; simp
  rw [hr2, hi2, sub_mul, Real.sin_sub, Real.exp_add]
  linear_combination (Real.exp (w.re * Real.log b) * Real.cos (w.im * Real.log b)) * hi
    - (Real.exp (w.re * Real.log b) * Real.sin (w.im * Real.log b)) * hr

lemma ex_im (w : ℂ) : (ex b w).im = Real.exp (w.re * Real.log b) * Real.sin (w.im * Real.log b) := by
  rw [ex, Complex.exp_im]; simp

lemma norm_ex (w : ℂ) : ‖ex b w‖ = Real.exp (w.re * Real.log b) := by
  rw [ex, Complex.norm_exp]; simp

/-- `b^z` maps the strip into the sector -/
lemma ex_Str {z : ℂ} (hz : z ∈ Str p) : ex b z ∈ Sec p := by
  have hL := B.L_pos
  have h2 := B.im_lt
  obtain ⟨h3, h4⟩ := hz
  constructor
  · rw [B.ex_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  · rw [B.sec_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith))

/-- `log_b` maps the sector into the strip -/
lemma lg_Sec {z : ℂ} (hz : z ∈ Sec p) : lg b z ∈ Str p := by
  have hL := B.L_pos
  have hzH := Sec_sub hz
  have h1 := B.lg_mem hzH
  refine ⟨h1, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  have h2 := B.sec_im (lg b z)
  rw [B.ex_lg (ne_zero_of_HH hzH)] at h2
  have h3 := B.lg_im_lt hzH
  rw [lt_div_iff₀ hL] at h3
  have h5 : Real.sin ((p.im - (lg b z).im) * Real.log b) ≤ 0 := by
    refine Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) ?_
    have := mul_pos B.im_pos hL; nlinarith
  have h4 := hz.2
  rw [h2] at h4
  exact absurd h4 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h5))

lemma ll_im : (ll b p).im = p.im * Real.log b := by
  rw [ll, mul_comm, Complex.log_ofReal_mul B.L_pos B.p_ne, B.log_p]; simp

lemma exp_ll : cexp (ll b p) = p * Real.log b := Complex.exp_log B.lam_ne

/-- the image of the vertical segment below `p`: direction seen from `p` -/
lemma arg_seg {t : ℝ} (h0 : 0 < t) (h1 : t < p.im) :
    (Complex.log (ex b (p - t * I) - p)).im = p.im * Real.log b - π / 2 - t * Real.log b / 2 := by
  have hL := B.L_pos
  have h2 := B.im_lt
  set θ := t * Real.log b with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < p.im * Real.log b := by rw [hθ]; gcongr
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set R := Real.log (2 * Real.sin (θ / 2)) with hR
  have hexpR : cexp (R : ℂ) = 2 * Complex.sin ((θ / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, hR, Real.exp_log (by positivity)]; push_cast; ring
  have key : ex b (p - t * I) - p
      = cexp (p * Real.log b + R + ((-(π / 2) - θ / 2 : ℝ) : ℂ) * I) := by
    have e1 : ex b (p - t * I) = p * cexp (-((θ : ℝ) : ℂ) * I) := by
      rw [ex, sub_mul, sub_eq_add_neg, Complex.exp_add, B.fix]; congr 2; rw [hθ]; push_cast; ring
    have e2 : cexp (((-(π / 2) - θ / 2 : ℝ) : ℂ) * I) = -I * cexp (-((θ / 2 : ℝ) : ℂ) * I) := by
      have : ((-(π / 2) - θ / 2 : ℝ) : ℂ) * I = (-(π / 2 * I)) + (-((θ / 2 : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have e3 : cexp (-((θ : ℝ) : ℂ) * I)
        = cexp (-((θ / 2 : ℝ) : ℂ) * I) * cexp (-((θ / 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : cexp (((θ / 2 : ℝ) : ℂ) * I) * cexp (-((θ / 2 : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [Complex.exp_add, Complex.exp_add, B.fix, hexpR, e1, e2, e3, Complex.sin]
    linear_combination (p) * e4
      + p * (cexp (-((θ / 2 : ℝ) : ℂ) * I) * cexp (-((θ / 2 : ℝ) : ℂ) * I)
        - cexp (((θ / 2 : ℝ) : ℂ) * I) * cexp (-((θ / 2 : ℝ) : ℂ) * I)) * I_mul_I
  have him : (p * Real.log b + R + ((-(π / 2) - θ / 2 : ℝ) : ℂ) * I : ℂ).im
      = p.im * Real.log b - π / 2 - θ / 2 := by
    simp; ring
  rw [key, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith), him]

/-- functional equation, first form -/
lemma fe_gk {z : ℂ} (hz : z ∈ Str p) :
    Complex.log (ex b z - p) + gk p (ex b z) = Complex.log (z - p) + ll b p := by
  have hp := B.im_pos
  have hL := B.L_pos
  set D : ℂ → ℂ := fun z => Complex.log (ex b z - p) + gk p (ex b z)
    - (Complex.log (z - p) + ll b p) with hD
  have hexcont : Continuous (ex b) := by unfold ex; fun_prop
  have hint : ∀ z ∈ Str p, ∃ n : ℤ, D z = n * (2 * π * I) := by
    intro z hz
    rw [← Complex.exp_eq_one_iff]
    have h1 := B.ex_Str hz
    have h2 := B.gk_key (Sec_sub h1)
    have h3 : -π < z.im * Real.log b := by have := mul_pos hz.1 hL; linarith [Real.pi_pos]
    have h4 : z.im * Real.log b ≤ π := by have := B.im_lt; have := hz.2; nlinarith
    rw [B.lg_ex h3 h4] at h2
    have h5 := slitPlane_ne_zero (Sec_slit hp h1)
    have h6 := slitPlane_ne_zero (Str_slit hz)
    simp only [hD]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log h5, Complex.exp_log h6,
      B.exp_ll, h2, div_eq_one_iff_eq (mul_ne_zero h6 B.lam_ne)]
    ring
  have hDc : ContinuousOn D (Str p) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) (ContinuousOn.add ?_ continuousOn_const)
    · exact ContinuousOn.clog (hexcont.continuousOn.sub continuousOn_const)
        fun z hz => Sec_slit hp (B.ex_Str hz)
    · exact B.gk_diffOn.continuousOn.comp hexcont.continuousOn fun z hz => Sec_sub (B.ex_Str hz)
    · exact ContinuousOn.clog (continuousOn_id.sub continuousOn_const) fun z hz => Str_slit hz
  have hf : ∀ z ∈ Str p, ∃ n : ℤ, (D z).im / (2 * π) = n := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    refine ⟨n, ?_⟩
    rw [hn, div_eq_iff (by positivity)]
    simp
  -- the base point `p - i Im p / 2`
  set t := p.im / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < p.im := by rw [ht]; linarith
  set a : ℂ := p - t * I with ha
  have ham : a ∈ Str p := by constructor <;> simp [ha] <;> linarith
  have hDa : (D a).im / (2 * π) = 0 := by
    obtain ⟨n, hn⟩ := hf a ham
    have h1 : (Complex.log (a - p)).im = -(π / 2) := by
      have : a - p = ((t : ℝ) : ℂ) * (-I) := by rw [ha]; ring
      rw [this, Complex.log_ofReal_mul ht0 (neg_ne_zero.2 I_ne_zero), Complex.log_neg_I]; simp
    have h2 := B.arg_seg ht0 ht1
    have h3 := abs_arg_lt_pi_of_slit (B.dslope_slit (Sec_sub (B.ex_Str ham)))
    have h4 : (gk p (ex b a)).im = (p * dslope Complex.log p (ex b a)).arg := by
      rw [gk, Complex.log_im]
    rw [← h4, abs_lt] at h3
    have h5 : (D a).im = (gk p (ex b a)).im - t * Real.log b / 2 := by
      simp only [hD, Complex.sub_im, Complex.add_im, h1, B.ll_im]
      rw [← ha] at h2
      rw [h2]; ring
    have h6 : t * Real.log b < π := lt_trans (by gcongr) B.im_lt
    have h7 : 0 < t * Real.log b := by positivity
    rw [hn]
    have h8 : (D a).im = n * (2 * π) := by rw [← hn]; field_simp
    have hπ := Real.pi_pos
    have h9 : (n : ℝ) < 1 := by nlinarith
    have h10 : (-1 : ℝ) < n := by nlinarith
    have h9' : n < 1 := by exact_mod_cast h9
    have h10' : -1 < n := by exact_mod_cast h10
    have : n = 0 := by omega
    simp [this]
  have h1 := int_const (convex_Str p).isPreconnected
    ((Complex.continuous_im.comp_continuousOn hDc).div_const (2 * π)) hf ham hz
  obtain ⟨n, hn⟩ := hint z hz
  have h2 : (D z).im / (2 * π) = 0 := h1.trans hDa
  rw [hn] at h2
  have h3 : n = 0 := by
    have hπ := Real.pi_pos.ne'
    simpa [hπ] using h2
  rw [h3] at hn
  simpa [hD, sub_eq_zero] using hn

/-- functional equation on the strip -/
lemma AA_ex {z : ℂ} (hz : z ∈ Str p) : AA b p (ex b z) = AA b p z + ll b p := by
  have h3 : -π < z.im * Real.log b := by
    have := mul_pos hz.1 B.L_pos; linarith [Real.pi_pos]
  have h4 : z.im * Real.log b ≤ π := by have := B.im_lt; have := hz.2; have := B.L_pos; nlinarith
  rw [AA, AA, B.GG_step (Sec_sub (B.ex_Str hz)), B.lg_ex h3 h4]
  linear_combination B.fe_gk hz

lemma AA_lg {z : ℂ} (hz : z ∈ Sec p) : AA b p z = AA b p (lg b z) + ll b p := by
  have := B.AA_ex (B.lg_Sec hz)
  rwa [B.ex_lg (ne_zero_of_HH (Sec_sub hz))] at this

lemma ll_ne : ll b p ≠ 0 := by
  intro h
  have h1 := B.ll_im
  rw [h] at h1
  have := mul_pos B.im_pos B.L_pos
  simp at h1; rcases h1 with h1 | h1 | h1 | h1 <;> simp_all

/-- `α_p(b^z) = α_p(z) + 1` on the strip -/
theorem regularAbel_ex {z : ℂ} (hz : z ∈ Str p) :
    regularAbel b p (ex b z) = regularAbel b p z + 1 := by
  have h := B.AA_ex hz
  have h2 := B.ll_ne
  simp only [AA] at h
  rw [regularAbel, regularAbel, h]; field_simp

/-- one lifted step of `log_b` turns the lower left sector (seen from `p`) further away -/
lemma lift_step {s : ℂ} (hz : p + cexp s ∈ HH) (hs : s.im ≤ -(π / 2)) :
    (s - ll b p + gk p (p + cexp s)).im < -(π / 2) := by
  have hp := B.im_pos
  have hL := B.L_pos
  by_contra hcon
  rw [not_lt] at hcon
  set zz : ℝ → ℂ := fun τ => p + cexp (s - τ) with hzz
  have hzH : ∀ τ : ℝ, 0 ≤ τ → zz τ ∈ HH := by
    intro τ hτ
    have e : cexp (s - τ) = (Real.exp (-τ) : ℂ) * cexp s := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [mem_HH]; simp only [hzz]
    rw [e, Complex.add_im, Complex.im_ofReal_mul]
    have h1 : 0 < p.im + (cexp s).im := by simpa using mem_HH.1 hz
    have h2 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h3 := Real.exp_pos (-τ)
    nlinarith
  have hcz : Continuous zz := by fun_prop
  set ψ : ℝ → ℝ := fun τ => (s - τ - ll b p + gk p (zz τ)).im with hψ
  have hψc : ContinuousOn ψ (Ici 0) := by
    refine Complex.continuous_im.comp_continuousOn (ContinuousOn.add (by fun_prop) ?_)
    exact B.gk_diffOn.continuousOn.comp hcz.continuousOn fun τ hτ => hzH τ hτ
  have hlim : Tendsto (fun τ => gk p (zz τ)) atTop (𝓝 0) := by
    have h1 : Tendsto zz atTop (𝓝 p) := by
      have h0 : Tendsto (fun τ : ℝ => cexp (s - τ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
        exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ s.re tendsto_neg_atTop_atBot)
      simpa [hzz] using h0.const_add p
    have h2 : ContinuousAt (gk p) p :=
      (B.gk_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
    have := h2.tendsto.comp h1
    rwa [B.gk_p] at this
  have hy : 0 < p.im * Real.log b := by positivity
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ ψ T < -(π / 2) := by
    have h1 := (hlim.eventually (Metric.ball_mem_nhds 0 hy)).and (eventually_ge_atTop (0 : ℝ))
    obtain ⟨T, h2, h3⟩ := h1.exists
    refine ⟨T, h3, ?_⟩
    have h4 : (gk p (zz T)).im < p.im * Real.log b :=
      (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt (by simpa using h2))
    simp only [hψ, Complex.add_im, Complex.sub_im, Complex.ofReal_im, B.ll_im]
    linarith
  have hψ0 : -(π / 2) ≤ ψ 0 := by simpa [hψ, hzz] using hcon
  obtain ⟨τ, hτ, hτ2⟩ := intermediate_value_Icc' hT0
    (hψc.mono Icc_subset_Ici_self) ⟨hT.le, hψ0⟩
  set z2 := zz τ with hz2
  have hz2H := hzH τ hτ.1
  set Λ := s - τ - ll b p + gk p z2 with hΛ
  have hΛim : Λ.im = -(π / 2) := hτ2
  set u := lg b z2 with hu
  have huH : u ∈ HH := B.lg_mem hz2H
  have hup : u - p = cexp Λ := by
    have h1 := B.gk_key hz2H
    have h2 : z2 - p = cexp (s - τ) := by simp [hz2, hzz]
    rw [h2] at h1
    rw [hΛ, Complex.exp_add, Complex.exp_sub, B.exp_ll, div_mul_eq_mul_div, h1]
    exact (mul_div_cancel_left₀ _ B.lam_ne).symm
  set ρ := Real.exp Λ.re with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hup2 : u = p - ρ * I := by
    have : cexp Λ = -(ρ * I) := by
      apply Complex.ext
      · rw [Complex.exp_re, hΛim, Real.cos_neg, Real.cos_pi_div_two]; simp
      · rw [Complex.exp_im, hΛim, Real.sin_neg, Real.sin_pi_div_two, ← hρ]; simp
    rw [← sub_add_cancel u p, hup, this]; ring
  have hρ1 : ρ < p.im := by
    have := mem_HH.1 huH; rw [hup2] at this; simp at this; exact this
  have huS : u ∈ Str p := ⟨huH, by rw [hup2]; simpa using hρ0⟩
  have hexu : ex b u = z2 := B.ex_lg (ne_zero_of_HH hz2H)
  have h1 := B.arg_seg hρ0 hρ1
  rw [← hup2, hexu] at h1
  have h2 := B.fe_gk huS
  have hπ := Real.pi_pos
  rw [hexu, hup, Complex.log_exp (by rw [hΛim]; linarith) (by rw [hΛim]; linarith)] at h2
  have h3 : Complex.log (z2 - p) = s - τ := by linear_combination h2
  rw [h3] at h1
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
  have : ρ * Real.log b < p.im * Real.log b := by gcongr
  linarith

/-- lifted orbit of `log_b` starting in the lower left quadrant seen from `p` -/
lemma lift_orbit {z : ℂ} (hz : z ∈ HH) (hzp : z ≠ p)
    (him : (Complex.log (z - p)).im ≤ -(π / 2)) (j : ℕ) :
    ∃ s : ℂ, p + cexp s = (lg b)^[j] z ∧ s + GG b p ((lg b)^[j] z) = AA b p z - j * ll b p ∧
      s.im ≤ -(π / 2) ∧ (0 < j → s.im < -(π / 2)) := by
  induction j with
  | zero =>
    refine ⟨Complex.log (z - p), ?_, ?_, him, fun h => absurd h (lt_irrefl _)⟩
    · rw [Complex.exp_log (sub_ne_zero.2 hzp)]; simp
    · simp [AA]
  | succ j ih =>
    obtain ⟨s, h1, h2, h3, -⟩ := ih
    have hzj := B.iter_mem hz j
    have h4 := B.lift_step (by rw [h1]; exact hzj) h3
    have h5 := B.gk_key hzj
    refine ⟨s - ll b p + gk p (p + cexp s), ?_, ?_, h4.le, fun _ => h4⟩
    · rw [Function.iterate_succ_apply', Complex.exp_add, Complex.exp_sub, B.exp_ll, h1]
      rw [← h1, add_sub_cancel_left, h1] at h5
      rw [div_mul_eq_mul_div, h5, mul_div_cancel_left₀ _ B.lam_ne]; ring
    · rw [Function.iterate_succ_apply', h1]
      rw [B.GG_step hzj] at h2
      push_cast; linear_combination h2

/-- `α_p` is injective modulo `ℤ` on the fundamental region, up to the identification of its two
boundary curves -/
theorem AA_inj {z w : ℂ} (hz : z ∈ Sec p) (hzn : ‖z‖ ≤ ‖p‖) (hw : w ∈ HH) (hwp : w ≠ p)
    (hwr : p.re ≤ w.re) {k : ℕ} (h : AA b p z = AA b p w + k * ll b p) :
    (k = 0 ∧ z = w) ∨ (k = 1 ∧ lg b z = w) := by
  have hzp : z ≠ p := by rintro rfl; have := hz.2; simp [mul_comm] at this
  have hchi : ∀ {z : ℂ}, z ≠ p → cexp (AA b p z) = (z - p) * cexp (GG b p z) := by
    intro z hz; rw [AA, Complex.exp_add, Complex.exp_log (sub_ne_zero.2 hz)]
  rcases k with _ | m
  · left; refine ⟨rfl, B.chi_inj (Sec_sub hz) hw ?_⟩
    rw [← hchi hzp, ← hchi hwp, h]; simp
  · right
    set z1 := lg b z with hz1
    have hz1S := B.lg_Sec hz
    have hz1p : z1 ≠ p := by
      intro h; have := hz1S.2; rw [← hz1, h] at this; exact lt_irrefl _ this
    have h1 : AA b p z1 = AA b p w + m * ll b p := by
      have := B.AA_lg hz; rw [h] at this; push_cast at this; linear_combination -this
    have hre : (z1 - p).re ≤ 0 := by
      have e : (lg b p).re = p.re := by rw [B.lg_p]
      rw [Complex.sub_re, ← e, hz1, B.lg_re, B.lg_re, ← sub_div]
      have := Real.log_le_log (norm_pos_iff.2 (ne_zero_of_HH (Sec_sub hz))) hzn
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) B.L_pos.le
    have him0 : (z1 - p).im < 0 := by have := hz1S.2; simp; exact this
    have harg : (Complex.log (z1 - p)).im ≤ -(π / 2) := by
      rw [Complex.log_im]
      by_contra hc
      rw [not_le] at hc
      have h2 : (z1 - p).arg < 0 := Complex.arg_neg_iff.2 him0
      have h3 : 0 < Real.cos (z1 - p).arg :=
        Real.cos_pos_of_mem_Ioo ⟨hc, by linarith [Real.pi_pos]⟩
      have h4 := Complex.norm_mul_cos_arg (z1 - p)
      have h5 : 0 < ‖z1 - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1p)
      nlinarith [mul_pos h5 h3]
    obtain ⟨s, h2, h3, h4, h5⟩ := B.lift_orbit (Str_sub hz1S) hz1p harg m
    have h6 : s + GG b p ((lg b)^[m] z1) = AA b p w := by rw [h3, h1]; ring
    have h7 : (lg b)^[m] z1 = w := by
      refine B.chi_inj (B.iter_mem (Str_sub hz1S) m) hw ?_
      rw [← hchi hwp, ← h6, Complex.exp_add, ← h2]; simp
    have h8 : s = Complex.log (w - p) := by
      rw [h7, AA] at h6; exact add_right_cancel h6
    have h9 : -(π / 2) ≤ s.im := by
      rw [h8, Complex.log_im]
      have := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (w - p).re by simpa using hwr)
      exact (abs_le.1 this).1
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact ⟨rfl, h7⟩
    · exact absurd (h5 hm) (not_lt.2 h9)

end Base
end Levenstein
