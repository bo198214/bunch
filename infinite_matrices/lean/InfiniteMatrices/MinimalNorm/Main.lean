import InfiniteMatrices.MinimalNorm.Liouville
import InfiniteMatrices.MinimalNorm.Conv

/-!
# Kneser's superlogarithm from infinitely many linear equations

The theorems of `infinite_matrices/text/minimal-norm-convergence.tex` for `f(z) = b^z`, `b > e^{1/e}`.

* `unique_accel`, `unique_plain` (Theorem 3): the infinite system has exactly one solution in `H_β`.
* `conv_accel` (Theorem 6), `conv_plain` (Corollary 7): convergence of the solutions with minimal norm.
* `cond_accel`, `cond_plain` (Theorem 8): the square systems converge if their solutions are bounded.
* `min_norm_method`, `square_systems`: the same, stated for all bases `b > e^{1/e}` and `e^{1/e} < b < e^{π/2}`.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

/-- The right-hand side `R = 1 + s - s ∘ f` of the equation `q ∘ f - q = R`. -/
noncomputable def RR (b : ℝ) (s : ℂ → ℂ) (z : ℂ) : ℂ := 1 + s z - s (ex b z)

/-- The coefficients of `g - g(0)` at `0`. -/
noncomputable def co (g : ℂ → ℂ) (m : ℕ) : ℂ := if m = 0 then 0 else tc g 0 m

section
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B

lemma ne_fix {w : ℂ} (hw : ‖w‖ < ‖p‖) (hr : w.re < p.re) : ex b w ≠ w := by
  intro h
  obtain ⟨k, hk⟩ := exists_exit B (mem_DD_of_lt hw)
  rw [Function.iterate_fixed h k] at hk
  exact absurd hk (not_le.2 hr)

lemma deriv_ex_ne (w : ℂ) : deriv (ex b) w ≠ 0 := by
  have h : HasDerivAt (ex b) (cexp (w * Real.log b) * (1 * Real.log b)) w :=
    ((hasDerivAt_id w).mul_const _).cexp
  rw [h.deriv, one_mul]
  exact mul_ne_zero (exp_ne_zero _) (by exact_mod_cast B.L_pos.ne')

/-- The power series with the coefficients `co g` is `g - g(0)`. -/
lemma ev_co {g : ℂ → ℂ} (hg : ∀ z, ‖z‖ < ‖p‖ → AnalyticAt ℂ g z) {z : ℂ} (hz : ‖z‖ < ‖p‖) :
    ev (co g) z = g z - g 0 := by
  have h1 : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0) (g z) :=
    hasSum_taylorSeries_on_ball (r := ‖p‖) (fun w hw =>
      (hg w (by simpa using hw)).differentiableAt.differentiableWithinAt) (by simpa using hz)
  have h2 := h1.sub (hasSum_ite_eq 0 (g 0))
  refine HasSum.tsum_eq (h2.congr_fun fun m => ?_)
  by_cases hm : m = 0
  · subst hm; simp [co]
  · simp only [co, hm, ite_false, tc, sub_zero, smul_eq_mul]; ring

section core
variable {Φ : ℂ → ℂ} (K : Kneser b p Φ) {s : ℂ → ℂ} (hs : ∀ z, ‖z‖ < ‖p‖ → AnalyticAt ℂ s z)
  {β : ℝ} (hx : MemH ‖p‖ β (co fun z => PS b p Φ z - s z))
include K hs

lemma ev_x {z : ℂ} (hz : ‖z‖ < ‖p‖) : ev (co fun z => PS b p Φ z - s z) z =
    PS b p Φ z - s z - (PS b p Φ 0 - s 0) :=
  ev_co B (fun w hw => (PS_an B K w (mem_DD_of_lt hw)).sub (hs w hw)) hz

include hx

lemma x_solves {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (n : ℕ) :
    Lam (ex b) w₀ (co fun z => PS b p Φ z - s z) n = tc (RR b s) w₀ n := by
  refine (system_iff B hw hr hx (R := RR b s) fun z hz hz' => ?_).2 (fun z hz hz' => ?_) n
  · exact (analyticAt_const.add (hs z hz)).sub ((hs _ ((norm_ex_lt B).2 hz')).comp (ex_an z))
  · rw [ev_x B K hs ((norm_ex_lt B).2 hz'), ev_x B K hs hz, PS_abel B hz', RR]; ring

theorem unique_core {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (hβ : 1 / 2 - sig b p < β)
    {c : ℕ → ℂ} (hc : MemH ‖p‖ β c) (h : ∀ n, Lam (ex b) w₀ c n = tc (RR b s) w₀ n) :
    c = co fun z => PS b p Φ z - s z := by
  have hρ := rho_pos B
  set x := co fun z => PS b p Φ z - s z with hxd
  have h1 : c - x = 0 := by
    refine unique_zero B hw hr hβ (hc.sub hρ hx).1 fun n => ?_
    have h2 := Lam_add (pt_of B hw hr) (hc.sub hρ hx).1 hx n
    rw [sub_add_cancel, h n, x_solves B K hs hx hw hr] at h2
    exact right_eq_add.1 h2
  exact sub_eq_zero.1 h1

/-- The value of `s + q` at `z`, normalized to the value `0` at `1 = f(0)`. -/
lemma limit_eq {z : ℂ} (hz : ‖z‖ < ‖p‖) :
    s z + ev (co fun z => PS b p Φ z - s z) z - (s 0 + 1) = PS b p Φ z - Φ 1 := by
  have hd := B.im_pos
  have h0 : PS b p Φ 0 = Φ 0 := PS_strip B K (by simpa using rho_pos B) (by simpa using hd)
  have h1 : Φ 1 = Φ 0 + 1 := by
    have := K.abel 0 (by simpa using hd) (by simpa [ex] using hd)
    simpa [ex] using this
  rw [ev_x B K hs hz, h0, h1]; ring

lemma normalize {ι : Type*} {l : Filter ι} {q : ι → ℕ → ℂ}
    (h : TendstoLocallyUniformlyOn (fun i => ev (q i)) (ev (co fun z => PS b p Φ z - s z)) l
      (ball 0 ‖p‖)) :
    TendstoLocallyUniformlyOn (fun i z => s z + ev (q i) z - (s 0 + 1)) (fun z => PS b p Φ z - Φ 1) l
        (ball 0 ‖p‖) ∧
      (1 < ‖p‖ → TendstoLocallyUniformlyOn (fun i z => s z + ev (q i) z - (s 1 + ev (q i) 1))
        (fun z => PS b p Φ z - Φ 1) l (ball 0 ‖p‖)) := by
  constructor
  · rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
    intro ε hε z hz
    obtain ⟨t, ht, h1⟩ := h ε hε z hz
    refine ⟨t ∩ ball 0 ‖p‖, inter_mem ht self_mem_nhdsWithin, h1.mono fun i hi y hy => ?_⟩
    have h2 := limit_eq B K hs hx (z := y) (by simpa using hy.2)
    rw [← h2, dist_eq_norm]
    have := hi y hy.1
    rw [dist_eq_norm] at this
    convert this using 2; ring
  · intro h1p
    have h1m : (1 : ℂ) ∈ ball (0 : ℂ) ‖p‖ := by simpa using h1p
    have h1v : PS b p Φ 1 = Φ 1 := PS_strip B K (by simpa using h1p) (by simpa using B.im_pos)
    have hpt := h.tendsto_at h1m
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
    intro ε hε z hz
    obtain ⟨t, ht, h1⟩ := h (ε / 2) (by positivity) z hz
    refine ⟨t ∩ ball 0 ‖p‖, inter_mem ht self_mem_nhdsWithin, ?_⟩
    filter_upwards [h1, (Metric.tendsto_nhds.1 hpt) (ε / 2) (by positivity)] with i hi hi1 y hy
    have h2 := limit_eq B K hs hx (z := y) (by simpa using hy.2)
    have h3 := limit_eq B K hs hx (z := 1) (by simpa using h1p)
    rw [h1v, sub_self] at h3
    have h4 := hi y hy.1
    rw [dist_comm] at hi1
    rw [dist_eq_norm] at h4 hi1 ⊢
    rw [← h2]
    have e : s y + ev (co fun z => PS b p Φ z - s z) y - (s 0 + 1) -
        (s y + ev (q i) y - (s 1 + ev (q i) 1)) =
        (ev (co fun z => PS b p Φ z - s z) y - ev (q i) y) -
          (ev (co fun z => PS b p Φ z - s z) 1 - ev (q i) 1) := by
      linear_combination h3
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith)

theorem conv_core {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (hβ : 1 / 2 - sig b p < β) :
    ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
      (∀ k, ∃! q, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b s) w₀) k (M k) q) ∧
      ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b s) w₀) k (M k) (Q k)) →
        Tendsto (fun k => nrm ‖p‖ β (Q k - co fun z => PS b p Φ z - s z)) atTop (𝓝 0) ∧
        TendstoLocallyUniformlyOn (fun k z => s z + ev (Q k) z - (s 0 + 1))
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖) ∧
        (1 < ‖p‖ → TendstoLocallyUniformlyOn (fun k z => s z + ev (Q k) z - (s 1 + ev (Q k) 1))
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖)) := by
  have hR : Lam (ex b) w₀ (co fun z => PS b p Φ z - s z) = tc (RR b s) w₀ :=
    funext (x_solves B K hs hx hw hr)
  obtain ⟨C, hC⟩ := conv_abstract (pt_of B hw hr).sys
    (right_inverse (pt_of B hw hr) (ne_fix B hw hr) (deriv_ex_ne B w₀) β)
    (fun c hc h => unique_zero B hw hr hβ hc h) hx
  rw [hR] at hC
  refine ⟨C, fun M hM => ⟨(hC M hM).1, fun Q hQ => ?_⟩⟩
  have h1 := (hC M hM).2 Q hQ
  exact ⟨h1, normalize B K hs hx
    (locUnif_of_nrm (rho_pos B) (fun k => (hQ k).sol.mem _ _) hx h1)⟩

theorem cond_core {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (hβ : 1 / 2 - sig b p < β)
    {S : Set ℕ} {q : ℕ → ℕ → ℂ} {C : ℝ}
    (hq : ∀ N ∈ S, IsSol (Lam (ex b) w₀) (tc (RR b s) w₀) N N (q N) ∧ nrm ‖p‖ β (q N) ≤ C) :
    (∀ m, Tendsto (fun N => q N m) (atTop ⊓ 𝓟 S) (𝓝 (co (fun z => PS b p Φ z - s z) m))) ∧
    TendstoLocallyUniformlyOn (fun N z => s z + ev (q N) z - (s 0 + 1))
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖) ∧
    (1 < ‖p‖ → TendstoLocallyUniformlyOn (fun N z => s z + ev (q N) z - (s 1 + ev (q N) 1))
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖)) := by
  have hS : ∀ᶠ N in atTop ⊓ 𝓟 S, N ∈ S := mem_inf_of_right (mem_principal_self S)
  have h1 := cond_abstract (pt_of B hw hr).sys (fun c hc h => unique_zero B hw hr hβ hc h) hx
    (l := atTop ⊓ 𝓟 S) (N := id) (tendsto_id.mono_left inf_le_left) (q := q)
    (hS.mono fun N hN => ⟨(hq N hN).1.mem _ _, fun n hn => by
      rw [x_solves B K hs hx hw hr]; exact (hq N hN).1.eqs n hn⟩)
    (hS.mono fun N hN => (hq N hN).2)
  exact ⟨h1, normalize B K hs hx (locUnif_of_coeff (rho_pos B)
    (hS.mono fun N hN => ⟨(hq N hN).1.mem _ _, (hq N hN).2⟩) hx h1)⟩

end core

section spaces
variable {Φ : ℂ → ℂ} (K : Kneser b p Φ) {β : ℝ}
include K

/-- `q* - q*(0) ∈ H_β` for `β < 1/2 + σ` -/
lemma mem_accel (hβ : β < 1 / 2 + sig b p) : MemH ‖p‖ β (co fun z => PS b p Φ z - SS b p z) := by
  obtain ⟨C, hC⟩ := coeff_qs B K
  refine memH_of_bound (rho_pos B) (κ := -sig b p - 1) (C := C) (by linarith) (by simp [co])
    fun m hm => ?_
  rw [co, if_neg (Nat.one_le_iff_ne_zero.1 hm)]
  exact hC m hm

/-- `Φ - Φ(0) ∈ H_β` for `β < 1/2` -/
lemma mem_plain (hβ : β < 1 / 2) : MemH ‖p‖ β (co fun z => PS b p Φ z - 0) := by
  obtain ⟨C, hC⟩ := coeff_PS B K
  refine memH_of_bound (rho_pos B) (κ := -1) (C := C) (by linarith) (by simp [co])
    fun m hm => ?_
  simpa only [co, Nat.one_le_iff_ne_zero.1 hm, ite_false, sub_zero] using hC m hm

end spaces

/-- On the real axis, and in the strip `|Im z| < Im p`, the logarithms in `s` are principal. -/
lemma SS_eq {z : ℂ} (hz : ‖z‖ < ‖p‖) (hi : |z.im| < p.im) :
    SS b p z = log (p - z) / ll b p + log (conj p - z) / conj (ll b p) := by
  have h1 := abs_lt.1 hi
  have h2 := re_pos_of_DD B.p_ne (z := conj z) (by simpa using hz.le) (fun h => by
    rw [← h] at h1; simp at h1)
  have h3 := logD_conj B (z := conj z) (Or.inl h2)
  rw [conj_conj, logD_eq B (by simpa using hz.le) (by simp; linarith)] at h3
  rw [SS, logD_eq B hz.le h1.2, h3, ← log_conj, map_sub, conj_conj]
  intro h
  have := (arg_eq_pi_iff.1 h).2
  simp at this
  linarith

/-- the singularities have modulus `ρ = |p|`, and `f` maps `Re z = a` to this circle; `a > -ρ` -/
lemma re_gt : -‖p‖ < p.re := by
  have h1 := abs_re_lt_norm.2 B.im_pos.ne'
  exact (abs_lt.1 h1).1

/-- For `b < e^{π/2}` the fixed point has a positive real part, and `w₀ = 0` is possible. -/
lemma re_pos_of_lt (hb : b < Real.exp (π / 2)) : 0 < p.re := by
  by_contra hcon
  push Not at hcon
  have hL := B.L_pos
  have hL2 : Real.log b < π / 2 := (Real.log_lt_iff_lt_exp (by linarith [B.one_lt])).2 hb
  set L := Real.log b with hLd
  have him := B.im_pos
  have h1 : p = cexp (p * L) := B.fix.symm
  have h2 : p.im = Real.exp (p.re * L) * Real.sin (p.im * L) := by
    conv_lhs => rw [h1]
    simp [exp_im]
  have h3 : p.re = Real.exp (p.re * L) * Real.cos (p.im * L) := by
    conv_lhs => rw [h1]
    simp [exp_re]
  have h4 : Real.exp (p.re * L) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hcon hL.le)
  have h5 : p.im ≤ 1 := by
    rw [h2]
    calc _ ≤ Real.exp (p.re * L) * 1 := by gcongr; exact Real.sin_le_one _
      _ ≤ 1 := by simpa using h4
  have h6 : p.im * L < π / 2 := by nlinarith
  have h7 : 0 < Real.cos (p.im * L) :=
    Real.cos_pos_of_mem_Ioo ⟨by have := mul_pos him hL; linarith [Real.pi_pos], h6⟩
  have : 0 < p.re := by rw [h3]; positivity
  linarith

/-! ### The theorems of the article -/

section theorems
variable {Φ : ℂ → ℂ} (K : Kneser b p Φ) {β : ℝ} {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re)

omit B in
lemma RR_zero : RR b (fun _ => 0) = fun _ => 1 := by ext; simp [RR]

include K hw hr

/-- **Theorem 3.** For `1/2 - σ < β < 1/2 + σ` the infinite system `Λ_n(q) = R_n`, `n ≥ 0`, has exactly one
solution in `H_β`. It consists of the coefficients of `q* - q*(0)`, where `q* = Φ - s`. -/
theorem unique_accel (hβ : 1 / 2 - sig b p < β) (hβ' : β < 1 / 2 + sig b p) :
    ∃ x, MemH ‖p‖ β x ∧ (∀ n, Lam (ex b) w₀ x n = tc (RR b (SS b p)) w₀ n) ∧
      (∀ c, MemH ‖p‖ β c → (∀ n, Lam (ex b) w₀ c n = tc (RR b (SS b p)) w₀ n) → c = x) ∧
      ∀ z, ‖z‖ < ‖p‖ → SS b p z + ev x z - (SS b p 0 + 1) = PS b p Φ z - Φ 1 :=
  have hs : ∀ z, ‖z‖ < ‖p‖ → AnalyticAt ℂ (SS b p) z := fun _ hz => SS_an B (mem_DD_of_lt hz)
  have hx := mem_accel B K hβ'
  ⟨_, hx, x_solves B K hs hx hw hr, fun _ => unique_core B K hs hx hw hr hβ,
    fun _ => limit_eq B K hs hx⟩

/-- **Theorem 3 without the acceleration**: `s = 0`, `R = 1`, for `1/2 - σ < β < 1/2`. -/
theorem unique_plain (hβ : 1 / 2 - sig b p < β) (hβ' : β < 1 / 2) :
    ∃ x, MemH ‖p‖ β x ∧ (∀ n, Lam (ex b) w₀ x n = tc (fun _ => 1) w₀ n) ∧
      (∀ c, MemH ‖p‖ β c → (∀ n, Lam (ex b) w₀ c n = tc (fun _ => 1) w₀ n) → c = x) ∧
      ∀ z, ‖z‖ < ‖p‖ → ev x z - 1 = PS b p Φ z - Φ 1 := by
  have hs : ∀ z, ‖z‖ < ‖p‖ → AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z := fun _ _ => analyticAt_const
  have hx := mem_plain B K hβ'
  rw [← RR_zero (b := b)]
  exact ⟨_, hx, x_solves B K hs hx hw hr, fun _ => unique_core B K hs hx hw hr hβ,
    fun _ hz => by simpa using limit_eq B K hs hx hz⟩

/-- **Theorem 6.** There is a constant `C` such that for `M(K) ≥ C K` the solutions `Q K` with minimal norm exist,
they are unique, and they converge to `q* - q*(0)` in the norm of `H_β`. Hence `s + Q K`, normalized to the
value `0` at `1`, converges to Kneser's superlogarithm, uniformly on compact subsets of the disc. The
normalization uses the value at `0` and Abel's equation, or, if `1` is in the disc, the value at `1`. -/
theorem conv_accel (hβ : 1 / 2 - sig b p < β) (hβ' : β < 1 / 2 + sig b p) :
    ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
      (∀ k, ∃! q, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b (SS b p)) w₀) k (M k) q) ∧
      ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b (SS b p)) w₀) k (M k) (Q k)) →
        Tendsto (fun k => nrm ‖p‖ β (Q k - co fun z => PS b p Φ z - SS b p z)) atTop (𝓝 0) ∧
        TendstoLocallyUniformlyOn (fun k z => SS b p z + ev (Q k) z - (SS b p 0 + 1))
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖) ∧
        (1 < ‖p‖ → TendstoLocallyUniformlyOn
          (fun k z => SS b p z + ev (Q k) z - (SS b p 1 + ev (Q k) 1))
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖)) :=
  conv_core B K (fun _ hz => SS_an B (mem_DD_of_lt hz)) (mem_accel B K hβ') hw hr hβ

/-- **Corollary 7**: Theorem 6 without the acceleration, for `1/2 - σ < β < 1/2`. -/
theorem conv_plain (hβ : 1 / 2 - sig b p < β) (hβ' : β < 1 / 2) :
    ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
      (∀ k, ∃! q, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (fun _ => 1) w₀) k (M k) q) ∧
      ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (fun _ => 1) w₀) k (M k) (Q k)) →
        Tendsto (fun k => nrm ‖p‖ β (Q k - co (PS b p Φ))) atTop (𝓝 0) ∧
        TendstoLocallyUniformlyOn (fun k z => ev (Q k) z - 1)
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖) ∧
        (1 < ‖p‖ → TendstoLocallyUniformlyOn (fun k z => ev (Q k) z - ev (Q k) 1)
          (fun z => PS b p Φ z - Φ 1) atTop (ball 0 ‖p‖)) := by
  have h := conv_core B K (s := fun _ => 0) (fun _ _ => analyticAt_const) (mem_plain B K hβ') hw hr hβ
  rw [RR_zero] at h
  simpa only [zero_add, sub_zero] using h

omit hw hr in
/-- **Theorem 8.** Let `0 < Re p`, that is `b < e^{π/2}` (`re_pos_of_lt`). If Fox's square systems with `N` equations
and `N` unknowns have solutions `q N` for `N ∈ S`, and if these are bounded in `H_β` for some `β > 1/2 - σ`, then they
converge along `S` to Kneser's superlogarithm, coefficientwise and uniformly on compact subsets of the disc. -/
theorem cond_accel (h0 : 0 < p.re) (hβ : 1 / 2 - sig b p < β) {S : Set ℕ} {q : ℕ → ℕ → ℂ} {C : ℝ}
    (hq : ∀ N ∈ S, IsSol (Lam (ex b) 0) (tc (RR b (SS b p)) 0) N N (q N)) (hC : ∀ N ∈ S, nrm ‖p‖ β (q N) ≤ C) :
    (∀ m, Tendsto (fun N => q N m) (atTop ⊓ 𝓟 S) (𝓝 (co (fun z => PS b p Φ z - SS b p z) m))) ∧
    TendstoLocallyUniformlyOn (fun N z => SS b p z + ev (q N) z - (SS b p 0 + 1))
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖) ∧
    (1 < ‖p‖ → TendstoLocallyUniformlyOn
      (fun N z => SS b p z + ev (q N) z - (SS b p 1 + ev (q N) 1))
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖)) := by
  have hρ := rho_pos B
  have hσ := sig_pos B
  have h1 : 1 / 2 - sig b p < min β (1 / 2) := lt_min hβ (by linarith)
  have h2 : min β (1 / 2) ≤ 1 / 2 := min_le_right _ _
  exact cond_core B K (fun _ hz => SS_an B (mem_DD_of_lt hz)) (mem_accel B K (by linarith))
    (by simpa using hρ) (by simpa using h0) h1 fun N hN =>
      ⟨hq N hN, (((hq N hN).mem ‖p‖ β).mono hρ (min_le_left _ _)).2.trans (hC N hN)⟩

omit hw hr in
/-- **Theorem 8 for the plain systems** of Walker and Robbins. -/
theorem cond_plain (h0 : 0 < p.re) (hβ : 1 / 2 - sig b p < β) {S : Set ℕ} {q : ℕ → ℕ → ℂ} {C : ℝ}
    (hq : ∀ N ∈ S, IsSol (Lam (ex b) 0) (tc (fun _ => 1) 0) N N (q N)) (hC : ∀ N ∈ S, nrm ‖p‖ β (q N) ≤ C) :
    (∀ m, Tendsto (fun N => q N m) (atTop ⊓ 𝓟 S) (𝓝 (co (PS b p Φ) m))) ∧
    TendstoLocallyUniformlyOn (fun N z => ev (q N) z - 1)
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖) ∧
    (1 < ‖p‖ → TendstoLocallyUniformlyOn (fun N z => ev (q N) z - ev (q N) 1)
      (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖)) := by
  have hρ := rho_pos B
  have hσ := sig_pos B
  obtain ⟨β', h1, h2⟩ := exists_between (lt_min hβ (show 1 / 2 - sig b p < 1 / 2 by linarith))
  rw [← RR_zero (b := b)] at hq
  have h := cond_core B K (s := fun _ => 0) (fun _ _ => analyticAt_const)
    (mem_plain B K (h2.trans_le (min_le_right _ _)))
    (by simpa using hρ) (by simpa using h0) h1 fun N hN =>
      ⟨hq N hN, (((hq N hN).mem ‖p‖ β).mono hρ (h2.le.trans (min_le_left _ _))).2.trans (hC N hN)⟩
  simpa only [zero_add, sub_zero] using h

end theorems

end

/-! ### Statements for all bases -/

/-- `S` is Kneser's superlogarithm to the base `b`, continued to the disc `|z| < |p|` around `0`. -/
structure IsSlog (b : ℝ) (p : ℂ) (S : ℂ → ℂ) : Prop where
  base : Base b p
  an : AnalyticOnNhd ℂ S (ball 0 ‖p‖)
  abel : ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → S (ex b z) = S z + 1
  zero : S 0 = -1
  kneser : ∃ Φ, Kneser b p Φ ∧ (∀ z, ‖z‖ < ‖p‖ → S z = PS b p Φ z - Φ 1) ∧
    ∀ z, ‖z‖ < ‖p‖ → |z.im| < p.im → S z = Φ z - Φ 1

theorem exists_isSlog {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) : ∃ p S, IsSlog b p S := by
  obtain ⟨p, B⟩ := exists_base hb
  obtain ⟨Φ, K, -⟩ := exists_kneser_inj B
  have hd := B.im_pos
  refine ⟨p, fun z => PS b p Φ z - Φ 1, B, fun z hz => ?_, fun z _ hr => ?_, ?_, Φ, K,
    fun _ _ => rfl, fun z hz hi => ?_⟩
  · exact (PS_an B K z (mem_DD_of_lt (by simpa using hz))).sub analyticAt_const
  · change PS b p Φ (ex b z) - _ = _
    rw [PS_abel B hr]; ring
  · change PS b p Φ 0 - Φ 1 = -1
    have := K.abel 0 (by simpa using hd) (by simpa [ex] using hd)
    rw [PS_strip B K (by simpa using rho_pos B) (by simpa using hd)]
    have h1 : Φ 1 = Φ 0 + 1 := by simpa [ex] using this
    rw [h1]; ring
  · change PS b p Φ z - _ = _
    rw [PS_strip B K hz hi]

/-- **The method with minimal norm converges to Kneser's superlogarithm for every base `b > e^{1/e}`**, with Fox's
acceleration (first part) and without it (second part), for every real `w₀` with `-ρ < w₀ < Re p`. -/
theorem min_norm_method {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ p S, IsSlog b p S ∧ (∃ w₀ : ℝ, -‖p‖ < w₀ ∧ w₀ < p.re) ∧ 0 < sig b p ∧
      ∀ w₀ : ℝ, -‖p‖ < w₀ → w₀ < p.re → ∀ β : ℝ, 1 / 2 - sig b p < β →
        (β < 1 / 2 + sig b p → ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
          (∀ k, ∃! q, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b (SS b p)) w₀) k (M k) q) ∧
          ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (RR b (SS b p)) w₀) k (M k) (Q k)) →
            TendstoLocallyUniformlyOn (fun k z => SS b p z + ev (Q k) z - (SS b p 0 + 1)) S atTop
              (ball 0 ‖p‖)) ∧
        (β < 1 / 2 → ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
          (∀ k, ∃! q, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (fun _ => 1) w₀) k (M k) q) ∧
          ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (Lam (ex b) w₀) ‖p‖ β (tc (fun _ => 1) w₀) k (M k) (Q k)) →
            TendstoLocallyUniformlyOn (fun k z => ev (Q k) z - 1) S atTop (ball 0 ‖p‖)) := by
  obtain ⟨p, S, hS⟩ := exists_isSlog hb
  have B := hS.base
  obtain ⟨Φ, K, hΦ, -⟩ := hS.kneser
  refine ⟨p, S, hS, exists_between (re_gt B) |>.imp fun _ h => h, sig_pos B,
    fun w₀ h1 h2 β hβ => ?_⟩
  have hw : ‖(w₀ : ℂ)‖ < ‖p‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨h1, h2.trans_le (re_le_norm p)⟩
  have hr : (w₀ : ℂ).re < p.re := by simpa using h2
  have hcongr : EqOn (fun z => PS b p Φ z - Φ 1) S (ball 0 ‖p‖) := fun z hz =>
    (hΦ z (by simpa using hz)).symm
  constructor
  · intro hβ'
    obtain ⟨C, hC⟩ := conv_accel B K hw hr hβ hβ'
    exact ⟨C, fun M hM => ⟨(hC M hM).1, fun Q hQ => ((hC M hM).2 Q hQ).2.1.congr_right hcongr⟩⟩
  · intro hβ'
    obtain ⟨C, hC⟩ := conv_plain B K hw hr hβ hβ'
    exact ⟨C, fun M hM => ⟨(hC M hM).1, fun Q hQ => ((hC M hM).2 Q hQ).2.1.congr_right hcongr⟩⟩

/-- **The original square systems converge to Kneser's superlogarithm if their solutions are bounded**, for
`e^{1/e} < b < e^{π/2}`, `w₀ = 0`: Fox's systems (first part), and those of Walker and Robbins (second part). -/
theorem square_systems {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) (hb' : b < Real.exp (π / 2)) :
    ∃ p S, IsSlog b p S ∧ ∀ β : ℝ, 1 / 2 - sig b p < β → ∀ (T : Set ℕ) (q : ℕ → ℕ → ℂ) (C : ℝ),
      (∀ N ∈ T, nrm ‖p‖ β (q N) ≤ C) →
        ((∀ N ∈ T, IsSol (Lam (ex b) 0) (tc (RR b (SS b p)) 0) N N (q N)) →
          TendstoLocallyUniformlyOn (fun N z => SS b p z + ev (q N) z - (SS b p 0 + 1)) S
            (atTop ⊓ 𝓟 T) (ball 0 ‖p‖)) ∧
        ((∀ N ∈ T, IsSol (Lam (ex b) 0) (tc (fun _ => 1) 0) N N (q N)) →
          TendstoLocallyUniformlyOn (fun N z => ev (q N) z - 1) S (atTop ⊓ 𝓟 T) (ball 0 ‖p‖)) := by
  obtain ⟨p, S, hS⟩ := exists_isSlog hb
  have B := hS.base
  obtain ⟨Φ, K, hΦ, -⟩ := hS.kneser
  have hcongr : EqOn (fun z => PS b p Φ z - Φ 1) S (ball 0 ‖p‖) := fun z hz =>
    (hΦ z (by simpa using hz)).symm
  have h0 := re_pos_of_lt B hb'
  exact ⟨p, S, hS, fun β hβ T q C hC =>
    ⟨fun hq => (cond_accel B K h0 hβ hq hC).2.1.congr_right hcongr,
      fun hq => (cond_plain B K h0 hβ hq hC).2.1.congr_right hcongr⟩⟩

end InfMat
