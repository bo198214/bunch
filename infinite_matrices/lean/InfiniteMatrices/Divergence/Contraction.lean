import Mathlib

/-!
# Iterates of a self map of a disc

`f` is analytic on the closed disc `|x| ≤ R` and maps it into the smaller disc `|x| ≤ r`.
Then the iterates converge to the fixed point `p` geometrically and uniformly on `|x| ≤ R`.
-/

open Metric Set Filter Topology Complex ComplexConjugate

namespace IntuitiveDivergence

/-- Schwarz lemma with an arbitrary centre `p`, in the simple form that is needed here. -/
theorem norm_sub_le_of_bound {g : ℂ → ℂ} {r B : ℝ} {p : ℂ} (hp : ‖p‖ < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r))
    (hB : ∀ x ∈ closedBall (0 : ℂ) r, ‖g x - g p‖ ≤ B) :
    ∀ x ∈ closedBall (0 : ℂ) r, ‖g x - g p‖ ≤ B / (r - ‖p‖) * ‖x - p‖ := by
  have hr : 0 < r := (norm_nonneg p).trans_lt hp
  have hpn : closedBall (0 : ℂ) r ∈ 𝓝 p :=
    mem_of_superset (isOpen_ball.mem_nhds (by simpa using hp)) ball_subset_closedBall
  have hd : DifferentiableOn ℂ (dslope g p) (closedBall 0 r) :=
    (differentiableOn_dslope hpn).2 hg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p (by simpa using hp.le))
  have key : ∀ x ∈ closedBall (0 : ℂ) r, ‖dslope g p x‖ ≤ B / (r - ‖p‖) := by
    intro x hx
    have hdc : DiffContOnCl ℂ (dslope g p) (ball 0 r) := by
      refine ⟨hd.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball _ hr.ne']; exact hd.continuousOn
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_
      (by rwa [closure_ball _ hr.ne'])
    intro z hz
    rw [frontier_ball _ hr.ne'] at hz
    have hz' : ‖z‖ = r := by simpa using hz
    have hne : z ≠ p := by rintro rfl; exact hp.ne hz'
    have h1 : r - ‖p‖ ≤ ‖z - p‖ := by rw [← hz']; exact norm_sub_norm_le z p
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    exact div_le_div₀ hB0 (hB z (sphere_subset_closedBall hz)) (by linarith) h1
  intro x hx
  have := sub_smul_dslope g p x
  rw [← this, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (key x hx) (norm_nonneg _)

/-- The assumptions on `f`, with the expansion point moved to `0`. -/
structure DiscMap (f : ℂ → ℂ) (r R : ℝ) (p : ℂ) : Prop where
  hrR : r < R
  ana : AnalyticOnNhd ℂ f (closedBall 0 R)
  maps : MapsTo f (closedBall 0 R) (closedBall 0 r)
  hp : ‖p‖ < r
  hp0 : p ≠ 0
  fix : f p = p

namespace DiscMap

variable {f : ℂ → ℂ} {r R : ℝ} {p : ℂ} (h : DiscMap f r R p)
include h

theorem r_pos : 0 < r := (norm_nonneg p).trans_lt h.hp
theorem R_pos : 0 < R := h.r_pos.trans h.hrR
theorem sub : closedBall (0 : ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall h.hrR.le
theorem p_mem : p ∈ closedBall (0 : ℂ) r := by simpa using h.hp.le
theorem p_mem_nhds : closedBall (0 : ℂ) r ∈ 𝓝 p :=
  mem_of_superset (isOpen_ball.mem_nhds (by simpa using h.hp)) ball_subset_closedBall

theorem iter_mem {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) r) (k : ℕ) :
    f^[k] x ∈ closedBall (0 : ℂ) r := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.maps (h.sub ih)

theorem iter_fix (k : ℕ) : f^[k] p = p := Function.iterate_fixed h.fix k

theorem iter_ana (k : ℕ) : AnalyticOnNhd ℂ f^[k] (closedBall 0 r) := by
  induction k with
  | zero => exact analyticOnNhd_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact h.ana.comp ih fun x hx => h.sub (h.iter_mem hx k)

/-- One step contracts the pseudo-hyperbolic distance to `p` by a fixed factor. -/
theorem exists_contraction : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x ∈ closedBall (0 : ℂ) R,
    ‖(f x - p) / (R ^ 2 - conj p * f x)‖ ≤ q * ‖(x - p) / (R ^ 2 - conj p * x)‖ := by
  have hR := h.R_pos
  have hr := h.r_pos
  have hpR : ‖p‖ < R := h.hp.trans h.hrR
  -- the denominator does not vanish
  have hden : ∀ z ∈ closedBall (0 : ℂ) R, (R : ℂ) ^ 2 - conj p * z ≠ 0 := by
    intro z hz h0
    have hz' : ‖z‖ ≤ R := by simpa using hz
    have h1 : ‖(R : ℂ) ^ 2‖ = ‖conj p * z‖ := by rw [sub_eq_zero.1 h0]
    rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at h1
    nlinarith [norm_nonneg p, norm_nonneg z]
  have hid : ∀ z : ℂ, ‖(R : ℂ) ^ 2 - conj p * z‖ ^ 2 - R ^ 2 * ‖z - p‖ ^ 2
      = (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖p‖ ^ 2) := by
    intro z
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
    ring
  set φ : ℂ → ℂ := fun z => (z - p) / (R ^ 2 - conj p * z) with hφ
  have hdiffφ : DifferentiableOn ℂ φ (closedBall 0 R) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => z - p) (closedBall 0 R) := by fun_prop
    have h2 : DifferentiableOn ℂ (fun z : ℂ => (R : ℂ) ^ 2 - conj p * z) (closedBall 0 R) := by
      fun_prop
    exact h1.div h2 hden
  -- bound for `φ` on the smaller disc
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ‖φ z‖ ≤ q / R := by
    have hcont : ContinuousOn (fun z => ‖φ z‖) (closedBall 0 r) :=
      (hdiffφ.continuousOn.mono h.sub).norm
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      ⟨p, h.p_mem⟩ hcont
    refine ⟨R * ‖φ z₀‖, by positivity, ?_, fun z hz => ?_⟩
    · have hd := norm_pos_iff.2 (hden z₀ (h.sub hz₀))
      have hz' : ‖z₀‖ ≤ r := by simpa using hz₀
      have h2 := hid z₀
      have h3 : 0 < (R ^ 2 - ‖z₀‖ ^ 2) * (R ^ 2 - ‖p‖ ^ 2) := by
        have a1 := pow_lt_pow_left₀ (hz'.trans_lt h.hrR) (norm_nonneg _) two_ne_zero
        have a2 := pow_lt_pow_left₀ hpR (norm_nonneg _) two_ne_zero
        exact mul_pos (by linarith) (by linarith)
      have h4 : R * ‖z₀ - p‖ < ‖(R : ℂ) ^ 2 - conj p * z₀‖ := by
        apply lt_of_pow_lt_pow_left₀ 2 hd.le
        rw [mul_pow]; linarith
      rw [hφ]; simp only [norm_div]
      rw [← mul_div_assoc, div_lt_one hd]; exact h4
    · rw [mul_div_cancel_left₀ _ hR.ne']; exact hmax hz
  refine ⟨q, hq0, hq1, ?_⟩
  have hφp : φ p = 0 := by simp [hφ]
  have hcomp : DifferentiableOn ℂ (φ ∘ f) (closedBall 0 R) :=
    hdiffφ.comp h.ana.differentiableOn fun z hz => h.sub (h.maps hz)
  have hpn : closedBall (0 : ℂ) R ∈ 𝓝 p := mem_of_superset h.p_mem_nhds h.sub
  set F : ℂ → ℂ := fun z => dslope (φ ∘ f) p z * (R ^ 2 - conj p * z) with hF
  have hFd : DifferentiableOn ℂ F (closedBall 0 R) :=
    ((differentiableOn_dslope hpn).2 hcomp).mul (by fun_prop)
  have hcp : (φ ∘ f) p = 0 := by simp [h.fix, hφp]
  have hFb : ∀ z ∈ closedBall (0 : ℂ) R, ‖F z‖ ≤ q := by
    intro z hz
    have hdc : DiffContOnCl ℂ F (ball 0 R) := by
      refine ⟨hFd.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball _ hR.ne']; exact hFd.continuousOn
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_
      (by rwa [closure_ball _ hR.ne'])
    intro z hz
    rw [frontier_ball _ hR.ne'] at hz
    have hz' : ‖z‖ = R := by simpa using hz
    have hne : z ≠ p := by rintro rfl; exact hpR.ne hz'
    have h2 := hid z
    rw [hz', sub_self, zero_mul, sub_eq_zero, ← mul_pow] at h2
    have h3 : ‖(R : ℂ) ^ 2 - conj p * z‖ = R * ‖z - p‖ :=
      (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    have h4 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    simp only [hF]
    rw [dslope_of_ne _ hne, slope_def_field, hcp, sub_zero, norm_mul, norm_div, h3]
    have h5 := hq _ (h.maps (sphere_subset_closedBall hz))
    rw [le_div_iff₀ hR] at h5
    calc ‖(φ ∘ f) z‖ / ‖z - p‖ * (R * ‖z - p‖) = ‖φ (f z)‖ * R := by
          simp only [Function.comp]; field_simp
      _ ≤ q := h5
  intro x hx
  have h6 : φ (f x) = F x * φ x := by
    have h8 := sub_smul_dslope (φ ∘ f) p x
    rw [hcp, sub_zero, smul_eq_mul] at h8
    have h7 := hden x hx
    have h9 : φ x * (R ^ 2 - conj p * x) = x - p := div_mul_cancel₀ _ h7
    calc φ (f x) = (x - p) * dslope (φ ∘ f) p x := h8.symm
      _ = F x * φ x := by rw [← h9]; simp only [hF]; ring
  change ‖φ (f x)‖ ≤ q * ‖φ x‖
  rw [h6, norm_mul]
  exact mul_le_mul_of_nonneg_right (hFb x hx) (norm_nonneg _)

/-- The iterates converge to `p` geometrically and uniformly. -/
theorem exists_geometric : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧
    ∀ x ∈ closedBall (0 : ℂ) r, ∀ k : ℕ, ‖f^[k] x - p‖ ≤ C * q ^ k := by
  obtain ⟨q, hq0, hq1, hq⟩ := h.exists_contraction
  have hR := h.R_pos
  have hpR : ‖p‖ < R := h.hp.trans h.hrR
  have hup : ∀ z ∈ closedBall (0 : ℂ) r, ‖(R : ℂ) ^ 2 - conj p * z‖ ≤ 2 * R ^ 2 := by
    intro z hz
    have hz' : ‖z‖ ≤ R := by simpa using h.sub hz
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith [norm_nonneg p, norm_nonneg z]
  have hlow : ∀ z ∈ closedBall (0 : ℂ) r, R * (R - ‖p‖) ≤ ‖(R : ℂ) ^ 2 - conj p * z‖ := by
    intro z hz
    have hz' : ‖z‖ ≤ R := by simpa using h.sub hz
    have := norm_sub_norm_le ((R : ℂ) ^ 2) (conj p * z)
    rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at this
    nlinarith [norm_nonneg p, norm_nonneg z]
  have hlp : 0 < R * (R - ‖p‖) := mul_pos hR (by linarith)
  set q' := max q (1 / 2) with hq'
  have hq'0 : 0 < q' := lt_max_of_lt_right (by norm_num)
  have hq'1 : q' < 1 := max_lt hq1 (by norm_num)
  refine ⟨2 * R ^ 2 * (2 * R / (R * (R - ‖p‖))), q', by positivity, hq'0, hq'1, fun x hx k => ?_⟩
  have h1 : ‖(f^[k] x - p) / (R ^ 2 - conj p * f^[k] x)‖
      ≤ q' ^ k * (2 * R / (R * (R - ‖p‖))) := by
    induction k with
    | zero =>
      have hx' : ‖x‖ ≤ R := by simpa using h.sub hx
      simp only [Function.iterate_zero, id, pow_zero, one_mul, norm_div]
      exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith)) hlp (hlow x hx)
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ' q' k]
      refine (hq _ (h.sub (h.iter_mem hx k))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hq'0.le
  have hm := h.iter_mem hx k
  have h2 : 0 < ‖(R : ℂ) ^ 2 - conj p * f^[k] x‖ := hlp.trans_le (hlow _ hm)
  rw [norm_div, div_le_iff₀ h2] at h1
  refine h1.trans ?_
  have h3 : 0 ≤ q' ^ k * (2 * R / (R * (R - ‖p‖))) := by positivity
  calc _ ≤ q' ^ k * (2 * R / (R * (R - ‖p‖))) * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (hup _ hm) h3
    _ = _ := by ring

end DiscMap

end IntuitiveDivergence
