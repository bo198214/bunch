import InfiniteMatrices.Julia.Unique
import InfiniteMatrices.MinimalNorm.Main

/-!
# Kneser's superlogarithm from Julia's equation

The theorems of `infinite_matrices/text/minimal-norm-julia.tex` for `f(z) = b^z`, `b > e^{1/e}`. The unknown is
`q = j - 1`, where `j(0) = 1` and `j(b^z) = (b^z)' j(z)`.

* `unique_J` (Theorem 2): the infinite system has exactly one solution in `H_β`, `|β - 3/2| < σ`.
* `conv_J` (Theorem 5): convergence of the solutions with minimal norm.
* `cond_J` (Theorem 6): the square systems of Paulsen converge if their solutions are bounded.
* `min_norm_method_julia`, `square_systems_julia`: the same, stated for all bases `b > e^{1/e}` and
  `e^{1/e} < b < e^{π/2}`.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

/-- The right-hand side `R = f' - 1`. -/
noncomputable def RJ (b : ℝ) (z : ℂ) : ℂ := deriv (ex b) z - 1

/-- the integral of `1/(1 + q)` along the segment from `u` to `v`, `q = ev c` -/
noncomputable def segInt (c : ℕ → ℂ) (u v : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, (v - u) * (1 + ev c (u + t * (v - u)))⁻¹

/-- The superlogarithm from a solution `j = 1 + q` of Julia's equation: `∫_0^z 1/j` divided by `∫_{w₀}^{f(w₀)} 1/j`,
minus `1`. -/
noncomputable def slogJ (b : ℝ) (w₀ : ℂ) (c : ℕ → ℂ) (z : ℂ) : ℂ := segInt c 0 z / segInt c w₀ (ex b w₀) - 1

/-! ### Integrals of reciprocals -/

lemma seg_mem {r : ℝ} {u v : ℂ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u + t * (v - u)‖ ≤ r := by
  have e : u + t * (v - u) = ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
    Real.norm_of_nonneg ht.1]
  nlinarith [ht.1, ht.2]

/-- If `1 + q` is `J/a`, the integral is a difference of values of a primitive of `a/J`. -/
lemma segInt_eq {ρ : ℝ} {c : ℕ → ℂ} {F : ℂ → ℂ} {a : ℂ} (hF : ∀ z, ‖z‖ < ρ → AnalyticAt ℂ F z)
    (hc : ∀ z, ‖z‖ < ρ → (1 + ev c z)⁻¹ = a * deriv F z) {u v : ℂ} (hu : ‖u‖ < ρ) (hv : ‖v‖ < ρ) :
    segInt c u v = a * (F v - F u) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖u + t * (v - u)‖ < ρ := fun t ht =>
    (seg_mem (le_max_left ‖u‖ ‖v‖) (le_max_right _ _) ht).trans_lt (max_lt hu hv)
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => a * F (u + t * (v - u)))
      ((v - u) * (1 + ev c (u + t * (v - u)))⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := (hF _ (hmem t ht)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => u + (t : ℂ) * (v - u)) (1 * (v - u)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const (v - u)).const_add u
    refine ((h1.comp t h2).const_mul a).congr_deriv ?_
    rw [hc _ (hmem t ht)]; ring
  have hcont : ContinuousOn (fun t : ℝ => (v - u) * (1 + ev c (u + t * (v - u)))⁻¹) (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : ContinuousAt (fun t : ℝ => (v - u) * (a * deriv F (u + t * (v - u)))) t := by
      have h2 : ContinuousAt (fun t : ℝ => u + (t : ℂ) * (v - u)) t := by fun_prop
      exact continuousAt_const.mul (continuousAt_const.mul
        (ContinuousAt.comp (f := fun t : ℝ => u + (t : ℂ) * (v - u)) (hF _ (hmem t ht)).deriv.continuousAt h2))
    refine (h1.continuousWithinAt).congr (fun s hs => ?_) ?_
    · rw [uIcc_of_le zero_le_one] at hs
      simp only [hc _ (hmem s hs)]
    · simp only [hc _ (hmem t ht)]
  rw [segInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  simp; ring

/-- Uniform convergence of the reciprocals on `|z| ≤ r`. -/
lemma inv_unif {ρ : ℝ} {ι : Type*} {l : Filter ι} {q : ι → ℕ → ℂ} {x : ℕ → ℂ}
    (h : TendstoLocallyUniformlyOn (fun i => ev (q i)) (ev x) l (ball 0 ρ))
    (hxc : ContinuousOn (ev x) (ball 0 ρ)) (hx0 : ∀ z, ‖z‖ < ρ → 1 + ev x z ≠ 0) {r : ℝ} (hr : r < ρ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ z, ‖z‖ ≤ r → 1 + ev (q i) z ≠ 0 ∧
      ‖(1 + ev (q i) z)⁻¹ - (1 + ev x z)⁻¹‖ ≤ ε := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hr
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 h _ hsub (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (f := fun z => (1 + ev x z)⁻¹) ((continuousOn_const.add (hxc.mono hsub)).inv₀ fun z hz =>
      hx0 z (by simpa using hsub hz))
  set A := |M| + 1 with hA
  have hA0 : 0 < A := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hu
  filter_upwards [hu (min (1 / (2 * A)) (ε / (2 * A ^ 2))) (by positivity)] with i hi z hz
  have hzm : z ∈ closedBall (0 : ℂ) r := by simpa using hz
  have h0 := hx0 z (hz.trans_lt hr)
  have h1 := hi z hzm
  rw [dist_eq_norm] at h1
  have h2 : ‖(1 + ev x z)⁻¹‖ ≤ A := (hM z hzm).trans (by rw [hA]; linarith [le_abs_self M])
  have h3 : 1 / A ≤ ‖1 + ev x z‖ := by
    rw [norm_inv] at h2
    rw [one_div]; exact inv_le_of_inv_le₀ (norm_pos_iff.2 h0) h2
  have h4 : 1 / (2 * A) ≤ ‖1 + ev (q i) z‖ := by
    have h5 := norm_sub_norm_le (1 + ev x z) (1 + ev (q i) z)
    rw [add_sub_add_left_eq_sub] at h5
    have h6 := h1.trans_le (min_le_left _ _)
    have h7 : 1 / A = 1 / (2 * A) + 1 / (2 * A) := by field_simp; norm_num
    linarith
  have h5 : 0 < ‖1 + ev (q i) z‖ := lt_of_lt_of_le (by positivity) h4
  have h5' := norm_pos_iff.1 h5
  refine ⟨h5', ?_⟩
  have e : (1 + ev (q i) z)⁻¹ - (1 + ev x z)⁻¹ =
      (ev x z - ev (q i) z) * ((1 + ev (q i) z)⁻¹ * (1 + ev x z)⁻¹) := by field_simp; ring
  have h6 : ‖(1 + ev (q i) z)⁻¹‖ ≤ 2 * A := by
    rw [norm_inv]; rw [one_div] at h4
    exact inv_le_of_inv_le₀ (by positivity) h4
  rw [e, norm_mul, norm_mul]
  calc _ ≤ ε / (2 * A ^ 2) * (2 * A * A) := by gcongr; exact h1.le.trans (min_le_right _ _)
    _ = ε := by field_simp

lemma segInt_sub_le {ρ β β' : ℝ} (hρ : 0 < ρ) {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β' d) {r ε : ℝ}
    (hr : r < ρ) (hd0 : ∀ z, ‖z‖ ≤ r → 1 + ev d z ≠ 0)
    (h : ∀ z, ‖z‖ ≤ r → 1 + ev c z ≠ 0 ∧ ‖(1 + ev c z)⁻¹ - (1 + ev d z)⁻¹‖ ≤ ε) {u v : ℂ}
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : ‖segInt c u v - segInt d u v‖ ≤ ‖v - u‖ * ε := by
  have hint : ∀ {β : ℝ} {c : ℕ → ℂ}, MemH ρ β c → (∀ z, ‖z‖ ≤ r → 1 + ev c z ≠ 0) →
      IntervalIntegrable (fun t : ℝ => (v - u) * (1 + ev c (u + t * (v - u)))⁻¹) MeasureTheory.volume 0 1 := by
    intro β c hc h0
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := seg_mem hu hv ht
    have h2 : ContinuousAt (fun t : ℝ => u + (t : ℂ) * (v - u)) t := by fun_prop
    exact (continuousAt_const.mul ((continuousAt_const.add
      (ContinuousAt.comp (f := fun t : ℝ => u + (t : ℂ) * (v - u))
        (ev_an hρ hc (h1.trans_lt hr)).continuousAt h2)).inv₀ (h0 _ h1))).continuousWithinAt
  rw [segInt, segInt, ← intervalIntegral.integral_sub (hint hc fun z hz => (h z hz).1) (hint hd hd0)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ‖v - u‖ * ε)
    (f := fun t : ℝ => (v - u) * (1 + ev c (u + t * (v - u)))⁻¹ - (v - u) * (1 + ev d (u + t * (v - u)))⁻¹)
    fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [← mul_sub, norm_mul]
      gcongr
      exact (h _ (seg_mem hu hv ⟨ht.1.le, ht.2⟩)).2
  simpa using this

section
variable {b : ℝ} {p : ℂ} (B : Base b p)
include B

/-- The linear system is equivalent to Julia's equation. -/
theorem system_iffJ {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) {β : ℝ} {c : ℕ → ℂ} (hc : MemH ‖p‖ β c)
    {R : ℂ → ℂ} (hR : ∀ z, AnalyticAt ℂ R z) : (∀ n, LamJ (ex b) w₀ c n = tc R w₀ n) ↔
      ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → ev c (ex b z) - deriv (ex b) z * ev c z = R z := by
  have hL : AnalyticOnNhd ℂ (fun z => ev c (ex b z) - deriv (ex b) z * ev c z)
      {z : ℂ | ‖z‖ < ‖p‖ ∧ z.re < p.re} := fun z hz => (pt_of B hz.1 hz.2).anJ hc
  constructor
  · intro h z h1 h2
    have h3 : ∀ᶠ z in 𝓝 w₀, (ev c (ex b z) - deriv (ex b) z * ev c z) - R z = 0 := by
      refine eventually_zero_of_tc ((hL w₀ ⟨hw, hr⟩).sub (hR w₀)) fun n => ?_
      rw [tc_sub (hL w₀ ⟨hw, hr⟩) (hR w₀)]
      exact sub_eq_zero.2 (h n)
    exact hL.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hR z) (convex_left B).isPreconnected ⟨hw, hr⟩
      (h3.mono fun z hz => sub_eq_zero.1 hz) ⟨h1, h2⟩
  · intro h n
    refine tc_congr ?_ n
    have h1 : ∀ᶠ z : ℂ in 𝓝 w₀, ‖z‖ < ‖p‖ := (isOpen_lt continuous_norm continuous_const).mem_nhds hw
    have h2 : ∀ᶠ z : ℂ in 𝓝 w₀, z.re < p.re := (isOpen_lt continuous_re continuous_const).mem_nhds hr
    filter_upwards [h1, h2] with z a c using h z a c

lemma zero_DD : (0 : ℂ) ∈ DD p := mem_DD_of_lt (by simpa using rho_pos B)

section core
variable {Φ : ℂ → ℂ} (K : Kneser b p Φ) {β : ℝ}
include K

/-- the coefficients of `q* = J/J(0) - 1` -/
noncomputable def xJ (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) : ℕ → ℂ := co fun z => JJ b p Φ z / JJ b p Φ 0

omit B K in
lemma tc_div_const (g : ℂ → ℂ) (a : ℂ) (n : ℕ) : tc (fun z => g z / a) 0 n = tc g 0 n / a := by
  have := tc_const_mul (f := g) (z₀ := 0) a⁻¹ n
  rw [div_eq_inv_mul, ← this]; congr 1; ext z; rw [div_eq_inv_mul]

/-- `q* ∈ H_β` for `β < 3/2 + σ` -/
lemma mem_J (hβ : β < 3 / 2 + sig b p) : MemH ‖p‖ β (xJ b p Φ) := by
  obtain ⟨C, hC⟩ := coeff_J B K
  refine memH_of_bound (rho_pos B) (κ := -(sig b p + 1) - 1) (C := C * ‖JJ b p Φ 0‖⁻¹) (by linarith)
    (by simp [xJ, co]) fun m hm => ?_
  rw [xJ, co, if_neg (Nat.one_le_iff_ne_zero.1 hm), tc_div_const, norm_div, div_eq_mul_inv]
  calc _ ≤ C * (‖p‖ ^ m)⁻¹ * (m : ℝ) ^ (-(sig b p + 1) - 1) * ‖JJ b p Φ 0‖⁻¹ := by gcongr; exact hC m hm
    _ = _ := by ring

/-- `1 + q* = J/J(0)` -/
lemma one_add_xJ {z : ℂ} (hz : ‖z‖ < ‖p‖) : 1 + ev (xJ b p Φ) z = JJ b p Φ z / JJ b p Φ 0 := by
  have h0 := JJ_ne B K (zero_DD B)
  rw [xJ, ev_co B (fun w hw => (JJ_an B K w (mem_DD_of_lt hw)).div_const) hz, div_self h0]; ring

lemma xJ_solves (hx : MemH ‖p‖ β (xJ b p Φ)) {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (n : ℕ) :
    LamJ (ex b) w₀ (xJ b p Φ) n = tc (RJ b) w₀ n := by
  refine (system_iffJ B hw hr hx fun z => (ex_an z).deriv.sub analyticAt_const).2 (fun z hz hz' => ?_) n
  have h1 := one_add_xJ B K hz
  have h2 := one_add_xJ B K ((norm_ex_lt B).2 hz')
  rw [JJ_julia B K (mem_DD_of_lt hz) hz'] at h2
  change _ = deriv (ex b) z - 1
  linear_combination h2 - deriv (ex b) z * h1

/-- **The homogeneous system has only the solution `0`.** -/
theorem unique_zeroJ {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (hβ : 3 / 2 - sig b p < β)
    {c : ℕ → ℂ} (hc : MemH ‖p‖ β c) (h : ∀ n, LamJ (ex b) w₀ c n = 0) : c = 0 := by
  have hρ := rho_pos B
  have h1 := (system_iffJ B hw hr hc (R := fun _ => 0) fun z => analyticAt_const).1
    (fun n => by rw [h n]; simp [tc])
  obtain ⟨a, ha⟩ := julia_unique B K hβ hc 0 fun z hz hz' => by
    rw [zero_add, zero_add]; exact sub_eq_zero.1 (h1 z hz hz')
  have h0 := ha 0 (by simpa using hρ)
  rw [ev_zero hc.1, add_zero] at h0
  have ha0 : a = 0 := (mul_eq_zero.1 h0.symm).resolve_right (JJ_ne B K (zero_DD B))
  ext m
  rw [← tc_ev hρ hc m, tc_congr (g := fun _ => (0 : ℂ)) ?_ m]
  · simp [tc]
  · filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    have := ha z (by simpa using hz)
    rwa [ha0, zero_mul, zero_add] at this

theorem unique_coreJ {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re) (hβ : 3 / 2 - sig b p < β)
    (hx : MemH ‖p‖ β (xJ b p Φ)) {c : ℕ → ℂ} (hc : MemH ‖p‖ β c)
    (h : ∀ n, LamJ (ex b) w₀ c n = tc (RJ b) w₀ n) : c = xJ b p Φ := by
  have hd := (hc.sub (rho_pos B) hx).1
  refine sub_eq_zero.1 (unique_zeroJ B K hw hr hβ hd fun n => ?_)
  have h2 := (pt_of B hw hr).sysJ.add β _ _ hd hx n
  rw [sub_add_cancel, h n, xJ_solves B K hx hw hr] at h2
  exact right_eq_add.1 h2

/-- From solutions that converge to `J/J(0)` we get the superlogarithm. -/
lemma slogJ_tendsto (hx : MemH ‖p‖ β (xJ b p Φ)) {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re)
    {ι : Type*} {l : Filter ι} {q : ι → ℕ → ℂ} (hq : ∀ᶠ i in l, MemH ‖p‖ β (q i))
    (h : TendstoLocallyUniformlyOn (fun i => ev (q i)) (ev (xJ b p Φ)) l (ball 0 ‖p‖)) :
    (∀ r < ‖p‖, ∀ᶠ i in l, ∀ z, ‖z‖ ≤ r → 1 + ev (q i) z ≠ 0) ∧
    TendstoLocallyUniformlyOn (fun i => slogJ b w₀ (q i)) (fun z => PS b p Φ z - Φ 1) l (ball 0 ‖p‖) := by
  have hρ := rho_pos B
  have hd := B.im_pos
  have hw' := (norm_ex_lt B).2 hr
  have hJ0 := JJ_ne B K (zero_DD B)
  have hx0 : ∀ z, ‖z‖ < ‖p‖ → 1 + ev (xJ b p Φ) z ≠ 0 := fun z hz => by
    rw [one_add_xJ B K hz]; exact div_ne_zero (JJ_ne B K (mem_DD_of_lt hz)) hJ0
  have hxc : ContinuousOn (ev (xJ b p Φ)) (ball 0 ‖p‖) := (ev_diffOn hρ hx).continuousOn
  refine ⟨fun r hr => (inv_unif h hxc hx0 hr one_pos).mono fun i hi z hz => (hi z hz).1, ?_⟩
  set a := JJ b p Φ 0 with ha
  -- the integrals of the limit
  have hval : ∀ u v : ℂ, ‖u‖ < ‖p‖ → ‖v‖ < ‖p‖ →
      segInt (xJ b p Φ) u v = a * (PS b p Φ v - PS b p Φ u) := fun u v hu hv =>
    segInt_eq (fun z hz => PS_an B K z (mem_DD_of_lt hz)) (fun z hz => by
      rw [one_add_xJ B K hz, inv_div]
      change _ / (deriv (PS b p Φ) z)⁻¹ = _
      rw [div_inv_eq_mul]) hu hv
  have hden : segInt (xJ b p Φ) w₀ (ex b w₀) = a := by
    rw [hval _ _ hw hw', PS_abel B hr]; ring
  have h01 : PS b p Φ 0 + 1 = Φ 1 := by
    have := K.abel 0 (by simpa using hd) (by simpa [ex] using hd)
    rw [PS_strip B K (by simpa using hρ) (by simpa using hd)]
    simpa [ex] using this.symm
  have hlim : ∀ z, ‖z‖ < ‖p‖ → PS b p Φ z - Φ 1 = segInt (xJ b p Φ) 0 z / a - 1 := fun z hz => by
    rw [hval _ _ (by simpa using hρ) hz, mul_div_cancel_left₀ _ hJ0, ← h01]; ring
  refine locUnif_of_closedBall fun r₁ hr₁ => ?_
  set r := max r₁ (max ‖w₀‖ ‖ex b w₀‖) with hrd
  have hrρ : r < ‖p‖ := max_lt hr₁ (max_lt hw hw')
  have hr0 : 0 ≤ r := (norm_nonneg w₀).trans ((le_max_left _ _).trans (le_max_right _ _))
  -- the numerators converge uniformly, and the denominators converge
  have hnum : ∀ u, ‖u‖ ≤ r → TendstoUniformlyOn (fun i z => segInt (q i) u z) (fun z => segInt (xJ b p Φ) u z) l
      (closedBall 0 r) := by
    intro u hu
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hq, inv_unif h hxc hx0 hrρ (show 0 < ε / (2 * r + 1) by positivity)] with i hi1 hi2 z hz
    have hz : ‖z‖ ≤ r := by simpa using hz
    rw [dist_comm, dist_eq_norm]
    refine (segInt_sub_le hρ hi1 hx hrρ (fun z hz => hx0 z (hz.trans_lt hrρ)) hi2 hu hz).trans_lt ?_
    have h1 : ‖z - u‖ < 2 * r + 1 := by linarith [norm_sub_le z u]
    calc _ < (2 * r + 1) * (ε / (2 * r + 1)) := by gcongr
      _ = ε := by field_simp
  have hD : Tendsto (fun i => segInt (q i) w₀ (ex b w₀)) l (𝓝 a) := by
    have := (hnum w₀ ((le_max_left _ _).trans (le_max_right _ _))).tendsto_at (x := ex b w₀)
      (mem_closedBall_zero_iff.2 ((le_max_right _ _).trans (le_max_right r₁ _)))
    rwa [hden] at this
  -- the quotient
  have hN := hnum 0 (by simpa using hr0)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (f := fun z => segInt (xJ b p Φ) 0 z) (by
      refine ContinuousOn.congr (f := fun z => a * (PS b p Φ z - PS b p Φ 0)) (fun z hz => ?_) fun z hz =>
        hval 0 z (by simpa using hρ) ((mem_closedBall_zero_iff.1 hz).trans_lt hrρ)
      exact (continuousAt_const.mul ((PS_an B K z (mem_DD_of_lt ((mem_closedBall_zero_iff.1 hz).trans_lt
        hrρ))).continuousAt.sub continuousAt_const)).continuousWithinAt)
  have hDi : Tendsto (fun i => (segInt (q i) w₀ (ex b w₀))⁻¹) l (𝓝 a⁻¹) := hD.inv₀ hJ0
  rw [Metric.tendstoUniformlyOn_iff] at hN ⊢
  intro ε hε
  have ha1 : 0 < ‖a⁻¹‖ + 1 := by positivity
  filter_upwards [hN (ε / (2 * (‖a⁻¹‖ + 1))) (by positivity),
    (Metric.tendsto_nhds.1 hDi) (min 1 (ε / (2 * (|M| + 1)))) (by positivity)] with i h1 h2 z hz
  have hz1 : z ∈ closedBall (0 : ℂ) r := closedBall_subset_closedBall (le_max_left _ _) hz
  have hz2 : ‖z‖ < ‖p‖ := (mem_closedBall_zero_iff.1 hz1).trans_lt hrρ
  have h3 := h1 z hz1
  rw [dist_comm, dist_eq_norm] at h3
  rw [dist_eq_norm] at h2
  rw [dist_comm, dist_eq_norm, hlim z hz2, slogJ]
  set n := segInt (q i) 0 z
  set n' := segInt (xJ b p Φ) 0 z
  set d := (segInt (q i) w₀ (ex b w₀))⁻¹ with hd'
  have h4 : ‖d‖ ≤ ‖a⁻¹‖ + 1 := by
    have := norm_sub_norm_le d a⁻¹
    linarith [h2.trans_le (min_le_left _ _)]
  have h5 : ‖n'‖ < |M| + 1 := ((hM z hz1).trans (le_abs_self M)).trans_lt (lt_add_one _)
  have e : n / segInt (q i) w₀ (ex b w₀) - 1 - (n' / a - 1) = (n - n') * d + n' * (d - a⁻¹) := by
    rw [hd', div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul]
  have h6 : ‖n - n'‖ * ‖d‖ < ε / 2 := by
    calc _ ≤ ‖n - n'‖ * (‖a⁻¹‖ + 1) := by gcongr
      _ < ε / (2 * (‖a⁻¹‖ + 1)) * (‖a⁻¹‖ + 1) := by gcongr
      _ = _ := by field_simp
  have h7 : ‖n'‖ * ‖d - a⁻¹‖ ≤ ε / 2 := by
    calc _ ≤ (|M| + 1) * (ε / (2 * (|M| + 1))) := by
          gcongr; exact h2.le.trans (min_le_right _ _)
      _ = _ := by field_simp
  linarith

/-! ### The theorems of the article -/

variable {w₀ : ℂ} (hw : ‖w₀‖ < ‖p‖) (hr : w₀.re < p.re)

include hw hr

/-- **Theorem 2.** For `3/2 - σ < β < 3/2 + σ` the infinite system `Λ_n(q) = R_n`, `n ≥ 0`, has exactly one solution
in `H_β`, and `1 + q = J/J(0)` with `J = 1/Φ'`. (See also `julia_unique`.) -/
theorem unique_J (hβ : 3 / 2 - sig b p < β) (hβ' : β < 3 / 2 + sig b p) :
    ∃ x, MemH ‖p‖ β x ∧ (∀ n, LamJ (ex b) w₀ x n = tc (RJ b) w₀ n) ∧
      (∀ c, MemH ‖p‖ β c → (∀ n, LamJ (ex b) w₀ c n = tc (RJ b) w₀ n) → c = x) ∧
      ∀ z, ‖z‖ < ‖p‖ → 1 + ev x z = deriv (PS b p Φ) 0 / deriv (PS b p Φ) z := by
  have hx := mem_J B K hβ'
  exact ⟨_, hx, xJ_solves B K hx hw hr, fun _ => unique_coreJ B K hw hr hβ hx, fun z hz => by
    rw [one_add_xJ B K hz, JJ, JJ, inv_div_inv]⟩

/-- **Theorem 5.** There is a constant `C` such that for `M(K) ≥ C K` the solutions `Q K` with minimal norm exist, they
are unique, and they converge to `q*` in the norm of `H_β`. For large `K` the functions `1 + Q K` have no zeros in
`|z| ≤ r < ρ`, and the integrals `slogJ` converge to Kneser's superlogarithm, uniformly on compact subsets of the
disc. -/
theorem conv_J (hβ : 3 / 2 - sig b p < β) (hβ' : β < 3 / 2 + sig b p) :
    ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
      (∀ k, ∃! q, IsMin (LamJ (ex b) w₀) ‖p‖ β (tc (RJ b) w₀) k (M k) q) ∧
      ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (LamJ (ex b) w₀) ‖p‖ β (tc (RJ b) w₀) k (M k) (Q k)) →
        Tendsto (fun k => nrm ‖p‖ β (Q k - xJ b p Φ)) atTop (𝓝 0) ∧
        (∀ r < ‖p‖, ∀ᶠ k in atTop, ∀ z, ‖z‖ ≤ r → 1 + ev (Q k) z ≠ 0) ∧
        TendstoLocallyUniformlyOn (fun k => slogJ b w₀ (Q k)) (fun z => PS b p Φ z - Φ 1) atTop
          (ball 0 ‖p‖) := by
  have hx := mem_J B K hβ'
  have hR : LamJ (ex b) w₀ (xJ b p Φ) = tc (RJ b) w₀ := funext (xJ_solves B K hx hw hr)
  obtain ⟨C, hC⟩ := conv_abstract (pt_of B hw hr).sysJ
    (right_inverseJ (pt_of B hw hr) (ne_fix B hw hr) (deriv_ex_ne B w₀) (exp_ne_zero _) β)
    (fun c hc h => unique_zeroJ B K hw hr hβ hc h) hx
  rw [hR] at hC
  refine ⟨C, fun M hM => ⟨(hC M hM).1, fun Q hQ => ?_⟩⟩
  have h1 := (hC M hM).2 Q hQ
  exact ⟨h1, slogJ_tendsto B K hx hw hr (Eventually.of_forall fun k => (hQ k).sol.mem _ _)
    (locUnif_of_nrm (rho_pos B) (fun k => (hQ k).sol.mem _ _) hx h1)⟩

omit hw hr in
/-- **Theorem 6.** Let `0 < Re p`, that is `b < e^{π/2}` (`re_pos_of_lt`). If Paulsen's square systems with `N` equations
and `N` unknowns have solutions `q N` for `N ∈ S`, and if these are bounded in `H_β` for some `β > 3/2 - σ`, then they
converge along `S` to `q*`, coefficientwise, and the integrals `slogJ` converge to Kneser's superlogarithm. -/
theorem cond_J (h0 : 0 < p.re) (hβ : 3 / 2 - sig b p < β) {S : Set ℕ} {q : ℕ → ℕ → ℂ} {C : ℝ}
    (hq : ∀ N ∈ S, IsSol (LamJ (ex b) 0) (tc (RJ b) 0) N N (q N)) (hC : ∀ N ∈ S, nrm ‖p‖ β (q N) ≤ C) :
    (∀ m, Tendsto (fun N => q N m) (atTop ⊓ 𝓟 S) (𝓝 (xJ b p Φ m))) ∧
    TendstoLocallyUniformlyOn (fun N => ev (q N)) (ev (xJ b p Φ)) (atTop ⊓ 𝓟 S) (ball 0 ‖p‖) ∧
    TendstoLocallyUniformlyOn (fun N => slogJ b 0 (q N)) (fun z => PS b p Φ z - Φ 1) (atTop ⊓ 𝓟 S)
      (ball 0 ‖p‖) := by
  have hρ := rho_pos B
  have hσ := sig_pos B
  have hw : ‖(0 : ℂ)‖ < ‖p‖ := by simpa using hρ
  have hr : (0 : ℂ).re < p.re := by simpa using h0
  have h1 : 3 / 2 - sig b p < min β (3 / 2) := lt_min hβ (by linarith)
  have hx := mem_J B K (β := min β (3 / 2)) (by linarith [min_le_right β (3 / 2)])
  have hS : ∀ᶠ N in atTop ⊓ 𝓟 S, N ∈ S := mem_inf_of_right (mem_principal_self S)
  have hn : ∀ N ∈ S, nrm ‖p‖ (min β (3 / 2)) (q N) ≤ C := fun N hN =>
    (((hq N hN).mem ‖p‖ β).mono hρ (min_le_left _ _)).2.trans (hC N hN)
  have h2 := cond_abstract (pt_of B hw hr).sysJ (fun c hc h => unique_zeroJ B K hw hr h1 hc h) hx
    (l := atTop ⊓ 𝓟 S) (N := id) (tendsto_id.mono_left inf_le_left) (q := q)
    (hS.mono fun N hN => ⟨(hq N hN).mem _ _, fun n hn => by
      rw [xJ_solves B K hx hw hr]; exact (hq N hN).eqs n hn⟩)
    (hS.mono hn)
  have h3 := locUnif_of_coeff hρ (hS.mono fun N hN => ⟨(hq N hN).mem _ _, hn N hN⟩) hx h2
  exact ⟨h2, h3, (slogJ_tendsto B K hx hw hr (hS.mono fun N hN => (hq N hN).mem _ _) h3).2⟩

end core

end

/-! ### Statements for all bases -/

/-- **The method with minimal norm for Julia's equation converges to Kneser's superlogarithm for every base
`b > e^{1/e}`**, for every real `w₀` with `-ρ < w₀ < Re p` and `3/2 - σ < β < 3/2 + σ`. -/
theorem min_norm_method_julia {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) :
    ∃ p S, IsSlog b p S ∧ (∃ w₀ : ℝ, -‖p‖ < w₀ ∧ w₀ < p.re) ∧ 0 < sig b p ∧
      ∀ w₀ : ℝ, -‖p‖ < w₀ → w₀ < p.re → ∀ β : ℝ, 3 / 2 - sig b p < β → β < 3 / 2 + sig b p →
        ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ k, C * k ≤ M k) →
          (∀ k, ∃! q, IsMin (LamJ (ex b) w₀) ‖p‖ β (tc (RJ b) w₀) k (M k) q) ∧
          ∀ Q : ℕ → ℕ → ℂ, (∀ k, IsMin (LamJ (ex b) w₀) ‖p‖ β (tc (RJ b) w₀) k (M k) (Q k)) →
            (∀ r < ‖p‖, ∀ᶠ k in atTop, ∀ z, ‖z‖ ≤ r → 1 + ev (Q k) z ≠ 0) ∧
            TendstoLocallyUniformlyOn (fun k => slogJ b w₀ (Q k)) S atTop (ball 0 ‖p‖) := by
  obtain ⟨p, S, hS⟩ := exists_isSlog hb
  have B := hS.base
  obtain ⟨Φ, K, hΦ, -⟩ := hS.kneser
  refine ⟨p, S, hS, exists_between (re_gt B) |>.imp fun _ h => h, sig_pos B, fun w₀ h1 h2 β hβ hβ' => ?_⟩
  have hw : ‖(w₀ : ℂ)‖ < ‖p‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨h1, h2.trans_le (re_le_norm p)⟩
  have hr : (w₀ : ℂ).re < p.re := by simpa using h2
  obtain ⟨C, hC⟩ := conv_J B K hw hr hβ hβ'
  exact ⟨C, fun M hM => ⟨(hC M hM).1, fun Q hQ => ⟨((hC M hM).2 Q hQ).2.1,
    ((hC M hM).2 Q hQ).2.2.congr_right fun z hz => (hΦ z (by simpa using hz)).symm⟩⟩⟩

/-- **Paulsen's square systems give Kneser's superlogarithm if their solutions are bounded**, for
`e^{1/e} < b < e^{π/2}`, `w₀ = 0`. -/
theorem square_systems_julia {b : ℝ} (hb : Real.exp (Real.exp (-1)) < b) (hb' : b < Real.exp (π / 2)) :
    ∃ p S, IsSlog b p S ∧ ∀ β : ℝ, 3 / 2 - sig b p < β → ∀ (T : Set ℕ) (q : ℕ → ℕ → ℂ) (C : ℝ),
      (∀ N ∈ T, nrm ‖p‖ β (q N) ≤ C) →
        (∀ N ∈ T, IsSol (LamJ (ex b) 0) (tc (RJ b) 0) N N (q N)) →
          TendstoLocallyUniformlyOn (fun N => slogJ b 0 (q N)) S (atTop ⊓ 𝓟 T) (ball 0 ‖p‖) := by
  obtain ⟨p, S, hS⟩ := exists_isSlog hb
  have B := hS.base
  obtain ⟨Φ, K, hΦ, -⟩ := hS.kneser
  exact ⟨p, S, hS, fun β hβ T q C hC hq => (cond_J B K (re_pos_of_lt B hb') hβ hq hC).2.2.congr_right
    fun z hz => (hΦ z (by simpa using hz)).symm⟩

end InfMat
