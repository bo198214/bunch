import KneserLean.Defs
import LevensteinConvergence.Error

/-!
# Kneser's Abel function satisfies the equations of the algorithm exactly

`Kneser b p Φ` (defined in `KneserLean.Defs`) collects the properties of Kneser's Abel function which
are used. Here it is a hypothesis; `KneserLean.Main` proves that such a `Φ` exists.
-/

open Complex Set Metric Filter Topology
open scoped Real ComplexConjugate

namespace Levenstein

/-- If the circle `|y| = ρ` lies in an open set without holes, so does the disk. -/
lemma disk_sub {W : Set ℂ} (hW : IsOpen W)
    (hlog : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f W → (∀ y ∈ W, f y ≠ 0) →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ ∀ y ∈ W, cexp (g y) = f y)
    {ρ : ℝ} (hρ : 0 < ρ) (hc : sphere (0 : ℂ) ρ ⊆ W) : closedBall (0 : ℂ) ρ ⊆ W := by
  intro y1 hy1
  by_contra hn
  have hb : y1 ∈ ball (0 : ℂ) ρ := by
    rcases (mem_closedBall.1 hy1).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hc (mem_sphere.2 h)) hn
  have hne : ∀ y ∈ W, y - y1 ≠ 0 := by
    intro y hy h; rw [sub_eq_zero.1 h] at hy; exact hn hy
  obtain ⟨g, hg, hg2⟩ := hlog (fun y => y - y1) (by fun_prop) hne
  have hd : ∀ y ∈ sphere (0 : ℂ) ρ, HasDerivWithinAt g ((y - y1)⁻¹) (sphere (0 : ℂ) ρ) y := by
    intro y hy
    have hyW := hc hy
    have h1 := (hg.differentiableAt (hW.mem_nhds hyW)).hasDerivAt
    have h2 : HasDerivAt (fun y => cexp (g y)) (cexp (g y) * deriv g y) y := h1.cexp
    have h3 : HasDerivAt (fun y => cexp (g y)) 1 y := by
      refine ((hasDerivAt_id y).sub_const y1).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hyW] with x hx using hg2 x hx
    have h4 := h2.unique h3
    rw [hg2 y hyW] at h4
    rw [← eq_inv_of_mul_eq_one_right h4]
    exact h1.hasDerivWithinAt
  have h5 := circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ.le hd
  rw [circleIntegral.integral_sub_inv_of_mem_ball hb] at h5
  exact Complex.two_pi_I_ne_zero h5

/-- Taylor series on a ball, with geometric bound on a smaller one. Every rate above the quotient of the
radii is possible. -/
lemma taylor_geom {f : ℂ → ℂ} {c : ℂ} {ρ' ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ')
    (hf : DifferentiableOn ℂ f (ball c ρ')) :
    ∃ (a : ℕ → ℂ) (C σ : ℝ), 0 ≤ σ ∧ σ < 1 ∧ (∀ k, ‖a k‖ * ρ ^ k ≤ C * σ ^ k) ∧
      (∀ z ∈ closedBall c ρ, HasSum (fun k => a k * (z - c) ^ k) (f z)) ∧
      ∀ σ', ρ / ρ' < σ' → ∃ C', ∀ k, ‖a k‖ * ρ ^ k ≤ C' * σ' ^ k := by
  have key : ∀ t, 0 < t → t < ρ' → ∃ C, ∀ k : ℕ,
      ‖(k.factorial : ℂ)⁻¹ * iteratedDeriv k f c‖ * ρ ^ k ≤ C * (ρ / t) ^ k := by
    intro t ht0 ht2
    obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ sphere c t, ‖f z‖ ≤ C :=
      (isCompact_sphere c t).exists_bound_of_continuousOn
        (hf.continuousOn.mono fun z hz => by rw [mem_sphere] at hz; rw [mem_ball, hz]; exact ht2)
    have hcl : DiffContOnCl ℂ f (ball c t) :=
      (hf.mono (closedBall_subset_ball ht2)).diffContOnCl_ball subset_rfl
    refine ⟨C, fun k => ?_⟩
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k ht0 hcl hC
    have h2 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (k.factorial : ℝ)⁻¹ * ‖iteratedDeriv k f c‖ * ρ ^ k
        ≤ (k.factorial : ℝ)⁻¹ * (k.factorial * C / t ^ k) * ρ ^ k := by gcongr
      _ = C * (ρ / t) ^ k := by rw [div_pow]; field_simp
  obtain ⟨t, ht1, ht2⟩ := exists_between hρ'
  have ht0 : 0 < t := hρ.trans ht1
  obtain ⟨C, hC⟩ := key t ht0 ht2
  refine ⟨fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c, C, ρ / t, by positivity,
    (div_lt_one ht0).2 ht1, hC, fun z hz => ?_, fun σ' hσ' => ?_⟩
  · have h1 := Complex.hasSum_taylorSeries_on_ball hf (closedBall_subset_ball hρ' hz)
    convert h1 using 2 with k
    simp only [smul_eq_mul]; ring
  · have h0 : 0 < ρ' := hρ.trans hρ'
    have h1 : 0 < σ' := (div_pos hρ h0).trans hσ'
    obtain ⟨C', hC'⟩ := key (ρ / σ') (by positivity) (by
      rw [div_lt_iff₀ h1]; rwa [div_lt_iff₀ h0, mul_comm] at hσ')
    exact ⟨C', fun k => by simpa [div_div_cancel₀ hρ.ne'] using hC' k⟩

namespace Kneser
variable {b : ℝ} {p : ℂ} {Φ : ℂ → ℂ}

/-- Kneser's function is determined only up to a real constant -/
lemma sub_const (K : Kneser b p Φ) (t : ℝ) : Kneser b p (fun z => Φ z - t) where
  holo := K.holo.sub_const _
  symm z hz := by simp [K.symm z hz]
  abel z h1 h2 := by simp only [K.abel z h1 h2]; ring
  isOpen_W := K.isOpen_W
  log_W := K.log_W
  theta := by
    obtain ⟨u, hu, h⟩ := K.theta
    exact ⟨fun y => u y - t, hu.sub_const _, fun z hz => by simp only [h z hz]; ring⟩

end Kneser

namespace Data
variable {D : Data}

lemma im_lt_of_disk {z : ℂ} {d : ℝ} (h : ‖z - D.c‖ ≤ d) (hd : d < D.p.im) : |z.im| < D.p.im := by
  refine lt_of_le_of_lt ?_ hd
  have := (Complex.abs_im_le_norm (z - D.c)).trans h
  simpa using this

/-- the logarithmic part is holomorphic on the strip -/
lemma Lf_diff {z : ℂ} (hz : |z.im| < D.p.im) : DifferentiableAt ℂ D.Lf z := by
  have h := abs_lt.1 hz
  have h1 : z - D.p ∈ slitPlane := by right; simp; intro h'; linarith
  have h2 : z - conj D.p ∈ slitPlane := by right; simp; intro h'; linarith
  unfold Lf
  exact ((((differentiableAt_id).sub_const _).clog h1).div_const _).add
    ((((differentiableAt_id).sub_const _).clog h2).div_const _)

lemma Lf_symm (B : Base D.b D.p) {z : ℂ} (hz : |z.im| < D.p.im) :
    D.Lf (conj z) = conj (D.Lf z) := by
  have h := abs_lt.1 hz
  have e : ∀ w : ℂ, w ∈ slitPlane → Complex.log (conj w) = conj (Complex.log w) := fun w hw =>
    Complex.log_conj w (Complex.mem_slitPlane_iff_arg.1 hw).1
  have h1 : z - D.p ∈ slitPlane := by right; simp; intro h'; linarith
  have h2 : z - conj D.p ∈ slitPlane := by right; simp; intro h'; linarith
  have h3 : Complex.log (conj D.lam) = conj (Complex.log D.lam) := by
    refine Complex.log_conj _ ?_
    have := B.ll_im
    rw [ll, Complex.log_im] at this
    change (D.p * Real.log D.b).arg ≠ π
    rw [this]; exact B.im_lt.ne
  have e1 := e _ h1
  have e2 := e _ h2
  rw [map_sub] at e1 e2
  rw [Complex.conj_conj] at e2
  simp only [Lf, map_add, map_div₀, h3, Complex.conj_conj, e1, e2]
  ring

lemma ep_eq (k : ℕ) (t : ℝ) : ep k t = cexp (t * (2 * π * I)) ^ k := by
  rw [ep, ← Complex.exp_natCast_mul]; congr 1; ring

set_option maxHeartbeats 1000000 in
/-- **Lemma 4 of the article.** Kneser's function, normalized by `Φ(c) = L(c)`, satisfies the
equations of the algorithm exactly, with geometrically decreasing coefficients. -/
theorem exact_of_kneser (B : Base D.b D.p) (hα : D.αp = regularAbel D.b D.p) {Φ : ℂ → ℂ}
    (K : Kneser D.b D.p Φ) (h0 : Φ D.c = D.Lf D.c) (hr : 0 < D.r) (hR : D.R < 1)
    (hρ : D.ρ ≤ 1) (hw : ∀ t ∈ Icc (0 : ℝ) 1, D.w t ∈ Str D.p ∧ D.αp (D.w t) = D.a0 + t)
    (hη : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → ¬ D.CondE z → ¬ D.CondL z → ‖D.η z‖ ≤ 1) :
    ∃ (qs : ℕ → ℝ) (cs : ℕ → ℂ) (C R' σ : ℝ), Exact D Φ qs cs ∧ 0 ≤ R' ∧ R' < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧
      (∀ m, |qs m| ≤ C * R' ^ m) ∧ (∀ k, ‖cs k‖ ≤ C * σ ^ k) ∧
      ∀ R₁, D.R < R₁ → ∃ C₁, ∀ m, |qs m| ≤ C₁ * R₁ ^ m := by
  have hp := B.im_pos
  have hrp : D.r < D.p.im := by rw [r]; nlinarith
  have hr' : (D.r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  -- power series
  obtain ⟨a, C1, R', hR0, hR1, hab, has, hrate⟩ := taylor_geom (f := fun z => Φ z - D.Lf z)
    (c := (D.c : ℂ)) hr hrp (by
      intro z hz
      have hz' : |z.im| < D.p.im := by
        rw [mem_ball, dist_eq_norm] at hz
        exact im_lt_of_disk le_rfl hz
      have ho : IsOpen {z : ℂ | |z.im| < D.p.im} :=
        isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
      exact ((K.holo.differentiableAt (ho.mem_nhds hz')).sub (Lf_diff hz')).differentiableWithinAt)
  have hre : ∀ z ∈ closedBall (D.c : ℂ) D.r,
      HasSum (fun k => ((a k).re : ℂ) * (z - D.c) ^ k) (Φ z - D.Lf z) := by
    intro z hz
    have hz1 : |z.im| < D.p.im := im_lt_of_disk (by simpa [dist_eq_norm] using hz) hrp
    have hzc : conj z ∈ closedBall (D.c : ℂ) D.r := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have : conj z - (D.c : ℂ) = conj (z - D.c) := by simp
      rw [this, Complex.norm_conj]; exact hz
    have h1 := has z hz
    have h2 := (has _ hzc).map (starRingEnd ℂ) Complex.continuous_conj
    have h3 := (h1.add h2).div_const 2
    convert h3 using 1
    · ext k
      simp only [Function.comp, map_mul, map_pow, map_sub, Complex.conj_conj, Complex.conj_ofReal]
      have := Complex.add_conj (a k)
      push_cast at this
      linear_combination (-(z - D.c) ^ k / 2) * this
    · rw [K.symm z hz1, Lf_symm B hz1]; simp
  -- θ series
  obtain ⟨u, hu, hΘ⟩ := K.theta
  set E0 := cexp (2 * π * I * D.a0) with hE0
  have hE0n : 0 < ‖E0‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hηE : ∀ z, cexp (2 * π * I * regularAbel D.b D.p z) = E0 * D.η z := by
    intro z; rw [hE0, η, ← Complex.exp_add, hα]; congr 1; ring
  have hηw : ∀ t ∈ Icc (0 : ℝ) 1, D.η (D.w t) = cexp (t * (2 * π * I)) := by
    intro t ht; rw [η, (hw t ht).2]; congr 1; ring
  have hsph : sphere (0 : ℂ) ‖E0‖ ⊆ WW D.b D.p := by
    intro y hy
    have hy1 : ‖y / E0‖ = 1 := by
      rw [norm_div, mem_sphere_zero_iff_norm.1 hy, div_self hE0n.ne']
    obtain ⟨t, ht, hty⟩ : ∃ t ∈ Icc (0 : ℝ) 1, cexp (t * (2 * π * I)) = y / E0 := by
      have hπ := Real.pi_pos
      have e1 : cexp ((y / E0).arg * I) = y / E0 := by
        have := Complex.norm_mul_exp_arg_mul_I (y / E0); rwa [hy1, Complex.ofReal_one, one_mul] at this
      have b1 := Complex.neg_pi_lt_arg (y / E0)
      have b2 := Complex.arg_le_pi (y / E0)
      rcases le_or_gt 0 (y / E0).arg with h | h
      · refine ⟨(y / E0).arg / (2 * π), ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩, ?_⟩
        rw [← e1]; congr 1; push_cast; field_simp
        rw [e1]
      · refine ⟨(y / E0).arg / (2 * π) + 1, ⟨?_, ?_⟩, ?_⟩
        · have : -1 ≤ (y / E0).arg / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        · have : (y / E0).arg / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
          linarith
        · have : (((y / E0).arg / (2 * π) + 1 : ℝ) : ℂ) * (2 * π * I)
              = (y / E0).arg * I + 2 * π * I := by push_cast; field_simp
          rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, e1]
    refine mem_insert_of_mem _ ⟨D.w t, (hw t ht).1, ?_⟩
    simp only [hηE, hηw t ht, hty]
    exact mul_div_cancel₀ _ (Complex.exp_ne_zero _)
  have hdisk := disk_sub K.isOpen_W K.log_W hE0n hsph
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : ℂ) ‖E0‖).exists_thickening_subset_open
    K.isOpen_W hdisk
  rw [thickening_closedBall hδ (norm_nonneg _)] at hδW
  obtain ⟨v, C2, σ, hσ0, hσ1, hvb, hvs, -⟩ := taylor_geom hE0n (by linarith : ‖E0‖ < δ + ‖E0‖)
    (hu.mono hδW)
  have hser : ∀ y : ℂ, ‖y‖ ≤ 1 → HasSum (fun k => v k * E0 ^ k * y ^ k) (u (E0 * y)) := by
    intro y hy
    have := hvs (E0 * y) (by
      rw [mem_closedBall_zero_iff, norm_mul]; exact mul_le_of_le_one_right hE0n.le hy)
    simpa [mul_pow, mul_assoc] using this
  have hqb : ∀ m, |(a (m + 1)).re * D.r ^ (m + 1)| ≤ (|C1| + |C2|) * R' ^ m := by
    intro m
    rw [abs_mul, abs_of_pos (pow_pos hr _)]
    calc |(a (m + 1)).re| * D.r ^ (m + 1) ≤ ‖a (m + 1)‖ * D.r ^ (m + 1) := by
          gcongr; exact Complex.abs_re_le_norm _
      _ ≤ C1 * R' ^ (m + 1) := hab _
      _ ≤ |C1| * R' ^ (m + 1) := by gcongr; exact le_abs_self _
      _ ≤ (|C1| + |C2|) * R' ^ m := by
          refine mul_le_mul (by linarith [abs_nonneg C2]) ?_ (by positivity) (by positivity)
          exact pow_le_pow_of_le_one hR0 hR1.le (Nat.le_succ m)
  have hcb : ∀ k, ‖v k * E0 ^ k‖ ≤ (|C1| + |C2|) * σ ^ k := by
    intro k
    rw [norm_mul, norm_pow]
    refine (hvb k).trans ?_
    gcongr
    linarith [le_abs_self C2, abs_nonneg C1]
  have hrate' : ∀ R₁, D.R < R₁ → ∃ C₁, ∀ m, |(a (m + 1)).re * D.r ^ (m + 1)| ≤ C₁ * R₁ ^ m := by
    intro R₁ h1
    obtain ⟨C', hC'⟩ := hrate R₁ (by rw [r, mul_div_cancel_right₀ _ hp.ne']; exact h1)
    refine ⟨C' * R₁, fun m => ?_⟩
    rw [abs_mul, abs_of_pos (pow_pos hr _)]
    calc |(a (m + 1)).re| * D.r ^ (m + 1) ≤ ‖a (m + 1)‖ * D.r ^ (m + 1) := by
          gcongr; exact Complex.abs_re_le_norm _
      _ ≤ C' * R₁ ^ (m + 1) := hC' _
      _ = _ := by ring
  have hnode : ∀ z : ℂ, ‖z - D.c‖ = D.r → 0 < z.im → |z.im| < D.p.im ∧ z ∈ Str D.p := by
    intro z hz hz'
    have := im_lt_of_disk hz.le hrp
    exact ⟨this, hz', (le_abs_self _).trans_lt this⟩
  have hinner : D.ρ * D.r < D.p.im := (mul_le_of_le_one_left hr.le hρ).trans_lt hrp
  refine ⟨fun m => (a (m + 1)).re * D.r ^ (m + 1), fun k => v k * E0 ^ k, |C1| + |C2|, R', σ,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hR0, hR1, hσ0, hσ1, hqb, hcb, hrate'⟩
  · exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hqb
      ((summable_geometric_of_lt_one hR0 hR1).mul_left _)
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcb
      ((summable_geometric_of_lt_one hσ0 hσ1).mul_left _)
  · intro z hz
    have hz1 : z ∈ closedBall (D.c : ℂ) D.r := by
      rw [X, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_one hr] at hz
      rwa [mem_closedBall, dist_eq_norm]
    have h1 := hre z hz1
    have ha0 : (((a 0).re : ℝ) : ℂ) = 0 := by
      have h2 := hre D.c (mem_closedBall_self hr.le)
      have h3 := h2.unique (hasSum_single 0 fun k hk => by simp [hk])
      rw [h0, sub_self] at h3; simpa using h3.symm
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.range_one, Finset.sum_singleton, ha0, zero_mul, sub_zero] at h2
    have h3 : ∀ m : ℕ, (((a (m + 1)).re * D.r ^ (m + 1) : ℝ) : ℂ) * D.X z ^ (m + 1)
        = ((a (m + 1)).re : ℂ) * (z - D.c) ^ (m + 1) := by
      intro m; rw [X, div_pow]; push_cast; field_simp
    simp only [h3]
    rw [h2.tsum_eq]; ring
  · intro z hz hz' hE
    have := K.abel z (hnode z hz hz').1 (im_lt_of_disk hE hinner)
    change Φ z = Φ (ex D.b z) - 1
    rw [this]; ring
  · intro z hz hz' hL
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
    have e := B.ex_lg hz0
    have := K.abel (lg D.b z) (im_lt_of_disk hL hinner) (by rw [e]; exact (hnode z hz hz').1)
    rw [e] at this; exact this
  · intro z hz hz' h1 h2
    rw [(hser _ (hη z hz hz' h1 h2)).tsum_eq, ← hηE, hα]
    exact hΘ z (hnode z hz hz').2
  · intro t ht
    have h1 := hΘ _ (hw t ht).1
    rw [hηE, hηw t ht, ← hα, (hw t ht).2] at h1
    have h2 : ∀ k, v k * E0 ^ k * ep k t = v k * E0 ^ k * cexp (t * (2 * π * I)) ^ k := by
      intro k; rw [ep_eq]
    simp only [h2]
    rw [(hser _ (by rw [Complex.norm_exp]; simp)).tsum_eq]; exact h1

end Data

/-- **Theorem 5 of the article**, for given geometric estimates (`Geometry`, Lemma 3 of the article) and a
given Kneser function (`Kneser`). `D.approx q` is the approximation `L + q` of the program with `2n`
sample points on the full circle and `Q` points for the `θ` series.

* the equations of the program have exactly one solution, and the iteration converges to it from
  every start value, by a factor `κ < 1` in each step;
* the solutions converge to Kneser's function (up to the real constant `t`, which the program fixes by
  a normalization at the end), geometrically in `n` and `Q`, uniformly on `|x| ≤ δ` for each `δ < 1`. -/
theorem levenstein_convergence {D : Data} {κ : ℝ} (B : Base D.b D.p)
    (hα : D.αp = regularAbel D.b D.p) (hR : D.R < 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, D.w t ∈ Str D.p ∧ D.αp (D.w t) = D.a0 + t)
    (G : D.Geometry κ) {Φ : ℂ → ℂ} (K : Kneser D.b D.p Φ) :
    (∀ Q n : ℕ, 0 < Q → 0 < n → ∃ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q ∧
      (∀ q', D.IsSolution Q q' → q' = q) ∧
      ∀ (q₀ : EuclideanSpace ℝ (Fin (2 * n))) (k : ℕ),
        ‖(D.iter Q)^[k] q₀ - q‖ ≤ κ ^ k * ‖q₀ - q‖) ∧
    ∃ t R' σ : ℝ, 0 ≤ R' ∧ R' < 1 ∧ 0 ≤ σ ∧ σ < 1 ∧ ∀ δ < 1, ∃ C : ℝ,
      ∀ Q n : ℕ, 0 < Q → 0 < n → ∀ q : EuclideanSpace ℝ (Fin (2 * n)), D.IsSolution Q q →
        ∀ z, ‖D.X z‖ ≤ δ → ‖D.approx q z - (Φ z - t)‖ ≤ C * (R' ^ (2 * n) + σ ^ Q) := by
  refine ⟨fun Q n hQ hn => Data.exists_unique_solution G hQ hn, ?_⟩
  have h0 : |(D.c : ℂ).im| < D.p.im := by simpa using B.im_pos
  have hc : conj (D.c : ℂ) = D.c := Complex.conj_ofReal _
  have h1 : conj (Φ D.c - D.Lf D.c) = Φ D.c - D.Lf D.c := by
    rw [map_sub, ← K.symm _ h0, ← Data.Lf_symm B h0, hc]
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 h1
  obtain ⟨s, M, hs, hη, -, -⟩ := G.theta
  obtain ⟨qs, cs, C, R', σ, E, a1, a2, a3, a4, a5, a6, -⟩ := Data.exact_of_kneser B hα (K.sub_const t)
    (by rw [← ht]; ring) G.r_pos hR G.ρ_lt.le hw
    fun z b1 b2 b3 b4 => (hη z b1 b2 b3 b4).trans hs.le
  exact ⟨t, R', σ, a1, a2, a3, a4, fun δ hδ => Data.convergence G E a1 a2 a3 a4 a5 a6 hδ⟩

end Levenstein
