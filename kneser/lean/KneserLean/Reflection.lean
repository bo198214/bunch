import Mathlib

/-!
# Schwarz reflection without any assumption on the real part

Let `Φ` be holomorphic with `0 < Im Φ` on `0 < Im z < d` and `Im Φ → 0` at every real point. Then `Φ`
continues to a holomorphic function on `|Im z| < d` which commutes with complex conjugation.

The real part of `Φ` is controlled as follows: by comparison with a harmonic function on a half disk we
get `Im Φ(z) ≤ C Im z`, the Borel-Carathéodory theorem then bounds `Φ'`, hence `Φ` has limits on the
real axis. Holomorphy across the real axis is Morera's theorem.
-/

open Complex Metric Set Filter Topology ComplexConjugate

namespace Kneser

/-- the open strip `0 < Im z < d` -/
def UStrip (d : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < d}

lemma isOpen_UStrip (d : ℝ) : IsOpen (UStrip d) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have h2 : IsOpen {z : ℂ | z.im < d} := isOpen_lt continuous_im continuous_const
  exact h1.inter h2

/-! ### A harmonic comparison function -/

/-- For `|w| < 1` in the upper half-plane this is the harmonic function
with value `0` on the diameter and `π/2` on the arc. -/
noncomputable def hm (w : ℂ) : ℝ := ((1 + w) / (1 - w)).arg

lemma one_sub_ne_zero {w : ℂ} (hw : 0 < w.im) : 1 - w ≠ 0 := by
  intro h
  have := congrArg im h
  simp at this
  linarith

lemma moeb_eq {w : ℂ} (hw : 0 < w.im) :
    ((1 + w) / (1 - w)).re = (1 - normSq w) / normSq (1 - w) ∧
      ((1 + w) / (1 - w)).im = 2 * w.im / normSq (1 - w) := by
  have := normSq_pos.2 (one_sub_ne_zero hw)
  constructor
  · rw [div_re]; field_simp; simp [normSq_apply]; ring
  · rw [div_im]; field_simp; simp; ring

lemma moeb_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < ((1 + w) / (1 - w)).im := by
  rw [(moeb_eq hw).2]
  have := normSq_pos.2 (one_sub_ne_zero hw)
  positivity

lemma hm_nonneg {w : ℂ} (hw : 0 < w.im) : 0 ≤ hm w := arg_nonneg_iff.2 (moeb_im_pos hw).le

lemma hm_arc {w : ℂ} (hw : 0 < w.im) (h1 : ‖w‖ = 1) : hm w = Real.pi / 2 := by
  rw [hm, arg_eq_pi_div_two_iff]
  refine ⟨?_, moeb_im_pos hw⟩
  rw [(moeb_eq hw).1, normSq_eq_norm_sq, h1]; simp

lemma hm_le {w : ℂ} (hw : 0 < w.im) (h1 : ‖w‖ ≤ 1 / 2) : hm w ≤ 4 * w.im := by
  have hn := normSq_pos.2 (one_sub_ne_zero hw)
  have h2 : normSq w ≤ 1 / 4 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hre : 0 < ((1 + w) / (1 - w)).re := by
    rw [(moeb_eq hw).1]; exact div_pos (by linarith) hn
  have h3 : |hm w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have h4 := Real.le_tan (hm_nonneg hw) (abs_lt.1 h3).2
  refine h4.trans ?_
  rw [hm, tan_arg, (moeb_eq hw).1, (moeb_eq hw).2]
  rw [div_div_div_cancel_right₀ hn.ne', div_le_iff₀ (by linarith)]
  nlinarith

/-! ### The estimate `Im Φ ≤ C Im z` -/

variable {d : ℝ} {Φ : ℂ → ℂ}

/-- `Im Φ` extended by zero -/
noncomputable def imExt (Φ : ℂ → ℂ) (z : ℂ) : ℝ := if 0 < z.im then (Φ z).im else 0

lemma continuousOn_imExt (hΦ : DifferentiableOn ℂ Φ (UStrip d)) (hpos : ∀ z ∈ UStrip d, 0 < (Φ z).im)
    (hlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ UStrip d, (Φ z).im < ε) :
    ContinuousOn (imExt Φ) {z | 0 ≤ z.im ∧ z.im < d} := by
  intro z hz
  rcases hz.1.eq_or_lt with h0 | h0
  · have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [← h0])
    have hval : imExt Φ z = 0 := by simp [imExt, ← h0]
    rw [ContinuousWithinAt, hval, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨V, hV, h⟩ := hlim z.re ε hε
    rw [hz'] at hV
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with w hw hw2
    rw [Real.dist_eq, sub_zero, imExt]
    split_ifs with h1
    · have h2 : w ∈ UStrip d := ⟨h1, hw2.2⟩
      rw [abs_of_pos (hpos w h2)]
      exact h w ⟨hw, h2⟩
    · simpa using hε
  · have h1 : z ∈ UStrip d := ⟨h0, hz.2⟩
    have h2 : ContinuousAt (fun z => (Φ z).im) z :=
      continuous_im.continuousAt.comp
        (hΦ.differentiableAt ((isOpen_UStrip d).mem_nhds h1)).continuousAt
    refine (h2.congr ?_).continuousWithinAt
    have h3 : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im := continuous_im.continuousAt.eventually_const_lt h0
    filter_upwards [h3] with w hw
    rw [imExt, ite_eq_left hw]

lemma im_le_hm (hd : 0 < d) (hΦ : DifferentiableOn ℂ Φ (UStrip d))
    (hpos : ∀ z ∈ UStrip d, 0 < (Φ z).im)
    (hlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ UStrip d, (Φ z).im < ε) (x : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ z : ℂ, 0 < z.im → ‖z - x‖ < d / 2 →
      (Φ z).im ≤ k * hm ((z - x) / (d / 2 : ℝ)) := by
  set ρ := d / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρc : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hcont := continuousOn_imExt hΦ hpos hlim
  set H : Set ℂ := closedBall (x : ℂ) ρ ∩ {z | 0 ≤ z.im} with hH
  have hHc : IsCompact H := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_im)
  have himle : ∀ z ∈ closedBall (x : ℂ) ρ, z.im ≤ ρ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have := (le_abs_self _).trans ((abs_im_le_norm (z - x)).trans hz)
    simpa using this
  have hHsub : H ⊆ {z | 0 ≤ z.im ∧ z.im < d} := fun z hz =>
    ⟨hz.2, (himle z hz.1).trans_lt (by rw [hρ]; linarith)⟩
  have hcH := hcont.mono hHsub
  obtain ⟨M, hM⟩ := hHc.exists_bound_of_continuousOn hcH
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨mem_closedBall_self hρ0.le, by simp⟩)
  refine ⟨2 * M / Real.pi, by positivity, fun z hz hzx => ?_⟩
  set k := 2 * M / Real.pi with hk
  have hkM : k * (Real.pi / 2) = M := by rw [hk]; field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- uniform smallness near the real axis
  have huc := hHc.uniformContinuousOn_of_continuous hcH
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  set ε := min (z.im / 2) (δ / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεz : ε < z.im := (min_le_left _ _).trans_lt (by linarith)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (by linarith)
  have hsmall : ∀ w ∈ closedBall (x : ℂ) ρ, w.im = ε → (Φ w).im ≤ η := by
    intro w hw hwε
    have h1 : w ∈ H := ⟨hw, by simp only [mem_ofPred_eq]; rw [hwε]; exact hε0.le⟩
    have h2 : ((w.re : ℝ) : ℂ) ∈ H := by
      refine ⟨?_, by simp⟩
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have : ((w.re : ℝ) : ℂ) - x = (((w - x).re : ℝ) : ℂ) := by simp
      rw [this, norm_real]
      exact (abs_re_le_norm _).trans hw
    have h3 : dist w (w.re : ℂ) < δ := by
      have : w - ((w.re : ℝ) : ℂ) = (ε : ℂ) * I := by
        apply Complex.ext <;> simp [hwε]
      rw [dist_eq_norm, this, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hε0.le]
      exact hεδ
    have h4 := hδ' w h1 _ h2 h3
    have e1 : imExt Φ w = (Φ w).im := by rw [imExt, ite_eq_left (by rw [hwε]; exact hε0)]
    have e2 : imExt Φ (w.re : ℂ) = 0 := by simp [imExt]
    rw [e1, e2, Real.dist_eq, sub_zero] at h4
    exact (le_abs_self _).trans h4.le
  set D : Set ℂ := ball (x : ℂ) ρ ∩ {w | ε < w.im} with hD
  have hDo : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hDcl : closure D ⊆ closedBall (x : ℂ) ρ ∩ {w | ε ≤ w.im} :=
    closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1, (show ε < w.im from hw.2).le⟩)
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
  let W : ℂ → ℂ := fun w => (w - x) / (ρ : ℝ)
  have hWim : ∀ w : ℂ, (W w).im = w.im / ρ := by intro w; simp [W, div_ofReal_im]
  let g : ℂ → ℂ := fun w => exp (-I * Φ w + I * (k * log ((1 + W w) / (1 - W w))))
  have hgn : ∀ w, ‖g w‖ = Real.exp ((Φ w).im - k * hm (W w)) := by
    intro w
    simp only [g]
    rw [norm_exp]
    congr 1
    have : (I * ((k : ℂ) * log ((1 + W w) / (1 - W w)))).re = -(k * hm (W w)) := by
      rw [I_mul_re, im_ofReal_mul, log_im]; rfl
    rw [add_re, this]; simp; ring
  have hgd : DiffContOnCl ℂ g D := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    have hw' := hDcl hw
    have h0 : 0 < w.im := hε0.trans_le hw'.2
    have h1 : w ∈ UStrip d := ⟨h0, (himle w hw'.1).trans_lt (by rw [hρ]; linarith)⟩
    have h2 : 0 < (W w).im := by rw [hWim]; positivity
    have hΦw := hΦ.differentiableAt ((isOpen_UStrip d).mem_nhds h1)
    have hWd : DifferentiableAt ℂ W w := (differentiableAt_id.sub_const _).div_const _
    have hl : DifferentiableAt ℂ (fun w => log ((1 + W w) / (1 - W w))) w :=
      ((hWd.const_add 1).div (hWd.const_sub 1) (one_sub_ne_zero h2)).clog
        (Or.inr (moeb_im_pos h2).ne')
    exact ((hΦw.const_mul _).add ((hl.const_mul _).const_mul _)).cexp.differentiableWithinAt
  have hmax := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left) hgd
    (C := Real.exp η) (fun w hw => by
      rw [hgn, Real.exp_le_exp]
      have hwc := hDcl hw.1
      have h0 : 0 < w.im := hε0.trans_le hwc.2
      have h2 : 0 < (W w).im := by rw [hWim]; positivity
      have hk0 : 0 ≤ k := by positivity
      have hnn := mul_nonneg hk0 (hm_nonneg h2)
      have hnD : w ∉ D := by have := hw.2; rwa [hDo.interior_eq] at this
      rcases (show ε ≤ w.im from hwc.2).eq_or_lt with h3 | h3
      · linarith [hsmall w hwc.1 h3.symm]
      · have h4 : ‖w - x‖ = ρ := by
          have h5 := hwc.1
          rw [mem_closedBall, dist_eq_norm] at h5
          refine le_antisymm h5 (not_lt.1 fun h6 => hnD ⟨?_, h3⟩)
          rwa [mem_ball, dist_eq_norm]
        have h5 : ‖W w‖ = 1 := by
          simp only [W]
          rw [norm_div, h4, norm_real, Real.norm_of_nonneg hρ0.le, div_self hρ0.ne']
        rw [hm_arc h2 h5, hkM]
        have h6 := hM w ⟨hwc.1, h0.le⟩
        rw [imExt, ite_eq_left h0] at h6
        linarith [(le_abs_self _).trans h6])
    (subset_closure (show z ∈ D from ⟨by rwa [mem_ball, dist_eq_norm], hεz⟩))
  rw [hgn, Real.exp_le_exp] at hmax
  change (Φ z).im ≤ k * hm (W z) + η
  linarith

/-- `Φ'` is bounded near every real point. -/
lemma deriv_bound (hd : 0 < d) (hΦ : DifferentiableOn ℂ Φ (UStrip d))
    (hpos : ∀ z ∈ UStrip d, 0 < (Φ z).im)
    (hlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ UStrip d, (Φ z).im < ε) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ ball (x : ℂ) (d / 8) ∩ {z | 0 < z.im}, ‖deriv Φ z‖ ≤ C := by
  obtain ⟨k, hk, h⟩ := im_le_hm hd hΦ hpos hlim x
  -- linear bound for the imaginary part
  have hlin : ∀ z : ℂ, 0 < z.im → ‖z - x‖ ≤ d / 4 → (Φ z).im ≤ 8 * k / d * z.im := by
    intro z hz hzx
    have h1 := h z hz (by linarith)
    have h2 : ((z - x) / ((d / 2 : ℝ) : ℂ)).im = z.im / (d / 2) := by rw [div_ofReal_im]; simp
    have h3 : 0 < ((z - x) / ((d / 2 : ℝ) : ℂ)).im := by rw [h2]; positivity
    have h4 : ‖(z - x) / ((d / 2 : ℝ) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
    have h5 := hm_le h3 h4
    rw [h2] at h5
    calc (Φ z).im ≤ k * (4 * (z.im / (d / 2))) := h1.trans (by gcongr)
      _ = _ := by field_simp; ring
  refine ⟨128 * (k + 1) / d, by positivity, fun z hz => ?_⟩
  obtain ⟨hzx, hz0⟩ := hz
  rw [mem_ball, dist_eq_norm] at hzx
  have hz0' : 0 < z.im := hz0
  have hzim : z.im ≤ ‖z - x‖ := by simpa using (le_abs_self _).trans (abs_im_le_norm (z - x))
  set y := z.im with hy
  have hnear : ∀ u : ℂ, ‖u‖ < y / 2 → 0 < (z + u).im ∧ (z + u).im ≤ 2 * y ∧
      ‖z + u - x‖ ≤ d / 4 := by
    intro u hu
    have h1 := abs_le.1 ((abs_im_le_norm u).trans hu.le)
    refine ⟨by rw [add_im]; linarith [h1.1], by rw [add_im]; linarith [h1.2], ?_⟩
    rw [show z + u - x = (z - x) + u by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hS : ∀ u : ℂ, ‖u‖ < y / 2 → z + u ∈ UStrip d := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hnear u hu
    exact ⟨h1, by linarith⟩
  let f : ℂ → ℂ := fun u => -I * (Φ (z + u) - Φ z)
  have hfd : DifferentiableOn ℂ f (ball 0 (y / 2)) := by
    intro u hu
    have h1 := hΦ.differentiableAt ((isOpen_UStrip d).mem_nhds (hS u (by simpa using hu)))
    have h2 : DifferentiableAt ℂ (fun u => Φ (z + u)) u :=
      DifferentiableAt.comp (g := Φ) u h1 (differentiableAt_id.const_add z)
    exact ((h2.sub_const _).const_mul _).differentiableWithinAt
  have hzS : z ∈ UStrip d := by simpa using hS 0 (by simpa using hz0')
  set M := 16 * (k + 1) / d * y with hM
  have hM0 : 0 < M := by positivity
  have hfre : MapsTo f (ball 0 (y / 2)) {z | z.re ≤ M} := by
    intro u hu
    obtain ⟨h1, h2, h3⟩ := hnear u (by simpa using hu)
    have h4 := hlin (z + u) h1 h3
    have h5 := hpos z hzS
    have h6 : (f u).re = (Φ (z + u)).im - (Φ z).im := by simp [f]
    simp only [mem_ofPred_eq]
    rw [h6]
    have h7 : 8 * k / d * (z + u).im ≤ 8 * (k + 1) / d * (2 * y) := by gcongr; linarith
    have h8 : 8 * (k + 1) / d * (2 * y) = M := by rw [hM]; ring
    linarith
  have hbd : ∀ u ∈ sphere (0 : ℂ) (y / 4), ‖f u‖ ≤ 2 * M := by
    intro u hu
    have hu' : ‖u‖ = y / 4 := by simpa using hu
    have := borelCaratheodory_zero hM0 hfd hfre (by positivity)
      (show u ∈ ball 0 (y / 2) by rw [mem_ball_zero_iff, hu']; linarith) (by simp [f])
    rw [hu'] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hcl : DiffContOnCl ℂ f (ball 0 (y / 4)) :=
    (hfd.mono (closedBall_subset_ball (by linarith))).diffContOnCl_ball subset_rfl
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hcl hbd
  have h2 : deriv f 0 = -I * deriv Φ z := by
    have h3 : HasDerivAt Φ (deriv Φ z) (z + 0) := by
      rw [add_zero]
      exact (hΦ.differentiableAt ((isOpen_UStrip d).mem_nhds hzS)).hasDerivAt
    have h4 : HasDerivAt (fun u => Φ (z + u)) (deriv Φ z * 1) 0 :=
      HasDerivAt.comp (h₂ := Φ) 0 h3 ((hasDerivAt_id (0 : ℂ)).const_add z)
    have := ((h4.sub_const (Φ z)).const_mul (-I)).deriv
    rw [mul_one] at this
    exact this
  rw [h2, norm_mul, norm_neg, norm_I, one_mul] at h1
  refine h1.trans ?_
  rw [hM]
  field_simp
  nlinarith

/-- `Φ` has a real limit at every real point. -/
lemma exists_limit_real (hd : 0 < d) (hΦ : DifferentiableOn ℂ Φ (UStrip d))
    (hpos : ∀ z ∈ UStrip d, 0 < (Φ z).im)
    (hlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ UStrip d, (Φ z).im < ε) (x : ℝ) :
    ∃ y : ℂ, y.im = 0 ∧ Tendsto Φ (𝓝[UStrip d] (x : ℂ)) (𝓝 y) := by
  obtain ⟨C, hC, h⟩ := deriv_bound hd hΦ hpos hlim x
  have hne : (𝓝[UStrip d] (x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (min (ε / 2) (d / 2) : ℝ) * I, ⟨?_, ?_⟩, ?_⟩
    · simp; exact ⟨hε, hd⟩
    · simp; right; linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
  set H : Set ℂ := ball (x : ℂ) (d / 8) ∩ {z | 0 < z.im} with hH
  have hHconv : Convex ℝ H := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hHS : H ⊆ UStrip d := by
    intro z hz
    have h1 := hz.1
    rw [mem_ball, dist_eq_norm] at h1
    have : z.im ≤ ‖z - x‖ := by simpa using (le_abs_self _).trans (abs_im_le_norm (z - x))
    exact ⟨hz.2, by linarith⟩
  have hLip : ∀ a ∈ H, ∀ b ∈ H, ‖Φ b - Φ a‖ ≤ C * ‖b - a‖ := fun a ha b hb =>
    hHconv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hΦ.differentiableAt ((isOpen_UStrip d).mem_nhds (hHS hz))) h ha hb
  have hC : Cauchy (map Φ (𝓝[UStrip d] (x : ℂ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨hne.map _, fun ε hε => ?_⟩
    set r := min (d / 8) (ε / (4 * (C + 1))) with hr
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨Φ '' (ball (x : ℂ) r ∩ UStrip d),
      image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr0))
        self_mem_nhdsWithin), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' : a ∈ H := ⟨ball_subset_ball (min_le_left _ _) ha.1, ha.2.1⟩
    have hb' : b ∈ H := ⟨ball_subset_ball (min_le_left _ _) hb.1, hb.2.1⟩
    rw [dist_eq_norm]
    have h1 : ‖a - b‖ < 2 * r := by
      rw [← dist_eq_norm]
      have := dist_triangle_right a b (x : ℂ)
      linarith [mem_ball.1 ha.1, mem_ball.1 hb.1]
    have h2 : r ≤ ε / (4 * (C + 1)) := min_le_right _ _
    calc ‖Φ a - Φ b‖ ≤ C * ‖a - b‖ := hLip b hb' a ha'
      _ ≤ (C + 1) * (2 * r) := by gcongr; linarith
      _ ≤ (C + 1) * (2 * (ε / (4 * (C + 1)))) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  obtain ⟨y, hy⟩ := cauchy_iff_exists_le_nhds.1 hC
  refine ⟨y, ?_, hy⟩
  have h1 : Tendsto (fun z => (Φ z).im) (𝓝[UStrip d] (x : ℂ)) (𝓝 y.im) :=
    (continuous_im.tendsto y).comp hy
  have h2 : Tendsto (fun z => (Φ z).im) (𝓝[UStrip d] (x : ℂ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨V, hV, h⟩ := hlim x ε hε
    filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with z hz hz2
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos z hz2)]
    exact h z ⟨hz, hz2⟩
  exact tendsto_nhds_unique h1 h2

/-! ### Morera's theorem across the real axis -/

/-- boundary integral of the rectangle `[a, b] × [c, e]` -/
noncomputable def bdry (f : ℂ → ℂ) (a b c e : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + e * I)) +
    I • (∫ y : ℝ in c..e, f (b + y * I)) - I • (∫ y : ℝ in c..e, f (a + y * I))

/-- A continuous function on `|Im z| < d` which is holomorphic off the real axis is holomorphic. -/
lemma differentiableOn_of_off_real {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | |z.im| < d})
    (hf : ∀ z : ℂ, |z.im| < d → z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f {z | |z.im| < d} := by
  have hopen : IsOpen {z : ℂ | |z.im| < d} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hopen).1 ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change bdry f z.re w.re z.im w.im = 0
  have hz : |z.im| < d := hzw (by simp [Rectangle, mem_reProdIm])
  have hw : |w.im| < d := hzw (by simp [Rectangle, mem_reProdIm])
  have hsub : ∀ c : ℝ, |c| < d → ∀ t ∈ uIcc c 0, |t| < d := by
    intro c hc t ht
    refine lt_of_le_of_lt ?_ hc
    rcases le_total c 0 with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg h]; exact ht.2
  have hrect : ∀ a b c : ℝ, |c| < d → bdry f a b c 0 = 0 := by
    intro a b c hcd
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
      (a + c * I) (b + (0 : ℝ) * I) (by
        refine hc.mono fun v hv => ?_
        have := hv.2
        simp only [mem_preimage] at this
        refine hsub c hcd _ (by simpa using this)) (by
        intro v hv
        have h2 := hv.2
        simp only [mem_preimage] at h2
        have h3 : v.im ∈ Ioo (min c 0) (max c 0) := by simpa using h2
        refine (hf v (hsub c hcd _ (Ioo_subset_Icc_self h3)) ?_).differentiableWithinAt
        intro h0
        rw [h0] at h3
        rcases le_total c 0 with h | h
        · rw [max_eq_right h] at h3; exact lt_irrefl _ h3.2
        · rw [min_eq_right h] at h3; exact lt_irrefl _ h3.1)
    simpa [bdry] using this
  have hvi : ∀ a c : ℝ, |c| < d → IntervalIntegrable (fun y : ℝ => f (a + y * I))
      MeasureTheory.volume c 0 := by
    intro a c hcd
    refine ContinuousOn.intervalIntegrable ?_
    refine hc.comp (by fun_prop) fun t ht => ?_
    simpa using hsub c hcd t ht
  have key : bdry f z.re w.re z.im w.im
      = bdry f z.re w.re z.im 0 - bdry f z.re w.re w.im 0 := by
    have e : ∀ a : ℝ, (∫ y : ℝ in z.im..w.im, f (a + y * I))
        = (∫ y : ℝ in z.im..0, f (a + y * I)) - ∫ y : ℝ in w.im..0, f (a + y * I) := by
      intro a
      rw [← intervalIntegral.integral_add_adjacent_intervals (hvi a _ hz) (hvi a _ hw).symm,
        intervalIntegral.integral_symm w.im 0]
      ring
    simp only [bdry, e, smul_eq_mul]
    ring
  rw [key, hrect _ _ _ hz, hrect _ _ _ hw, sub_zero]

/-- **Schwarz reflection.** -/
theorem reflection (hd : 0 < d) (hΦ : DifferentiableOn ℂ Φ (UStrip d))
    (hpos : ∀ z ∈ UStrip d, 0 < (Φ z).im)
    (hlim : ∀ x : ℝ, ∀ ε > 0, ∃ V ∈ 𝓝 (x : ℂ), ∀ z ∈ V ∩ UStrip d, (Φ z).im < ε) :
    ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ {z | |z.im| < d} ∧ (∀ z ∈ UStrip d, Ψ z = Φ z) ∧
      ∀ z, Ψ (conj z) = conj (Ψ z) := by
  let E := extendFrom (UStrip d) Φ
  have hcl : {z : ℂ | 0 ≤ z.im ∧ z.im < d} ⊆ closure (UStrip d) := by
    intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hz2 : 0 < d - z.im := by linarith [hz.2]
    refine ⟨z + (min (ε / 2) ((d - z.im) / 2) : ℝ) * I, ⟨?_, ?_⟩, ?_⟩
    · have : 0 < min (ε / 2) ((d - z.im) / 2) := lt_min (by positivity) (by positivity)
      simp only [add_im, im_ofReal_mul, I_im, mul_one]
      linarith [hz.1]
    · have := min_le_right (ε / 2) ((d - z.im) / 2)
      simp only [add_im, im_ofReal_mul, I_im, mul_one]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
  have hEin : ∀ z ∈ UStrip d, Tendsto Φ (𝓝[UStrip d] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ z hz).continuousWithinAt
  have hEr : ∀ x : ℝ, (E x).im = 0 := by
    intro x
    obtain ⟨y, hy, hy2⟩ := exists_limit_real hd hΦ hpos hlim x
    have : E x = y := extendFrom_eq (hcl ⟨by simp, by simpa using hd⟩) hy2
    rw [this, hy]
  have hEΦ : ∀ z ∈ UStrip d, E z = Φ z := fun z hz =>
    extendFrom_eq (hcl ⟨hz.1.le, hz.2⟩) (hEin z hz)
  have hEc : ContinuousOn E {z : ℂ | 0 ≤ z.im ∧ z.im < d} := by
    refine continuousOn_extendFrom hcl fun z hz => ?_
    rcases hz.1.eq_or_lt with h0 | h0
    · obtain ⟨y, -, hy⟩ := exists_limit_real hd hΦ hpos hlim z.re
      have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [← h0])
      rw [hz'] at hy
      exact ⟨y, hy⟩
    · exact ⟨_, hEin z ⟨h0, hz.2⟩⟩
  have hreal : ∀ z : ℂ, z.im = 0 → conj (E (conj z)) = E z := by
    intro z hz
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz])
    rw [← hz', conj_ofReal]
    exact conj_eq_iff_im.2 (hEr z.re)
  classical
  let Ψ : ℂ → ℂ := fun z => if 0 ≤ z.im then E z else conj (E (conj z))
  have hΨc : ContinuousOn Ψ {z | |z.im| < d} := by
    refine ContinuousOn.if (p := fun z : ℂ => 0 ≤ z.im) ?_ ?_ ?_
    · intro z hz
      have : z.im = 0 := by
        have h1 := frontier_le_subset_eq (continuous_const (y := (0 : ℝ))) continuous_im hz.2
        exact Eq.symm h1
      exact (hreal z this).symm
    · refine hEc.mono fun z hz => ?_
      have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
      have h2 : z ∈ {z : ℂ | 0 ≤ z.im} := by
        have := hz.2; rwa [h1.closure_eq] at this
      exact ⟨h2, (le_abs_self _).trans_lt hz.1⟩
    · refine continuous_conj.comp_continuousOn
        (hEc.comp continuous_conj.continuousOn fun z hz => ?_)
      have h1 : IsClosed {z : ℂ | z.im ≤ 0} := isClosed_le continuous_im continuous_const
      have h2 : z ∈ {z : ℂ | z.im ≤ 0} :=
        closure_minimal (fun w hw => (not_le.1 hw).le) h1 hz.2
      have h3 : z.im ≤ 0 := h2
      have h4 := (abs_lt.1 (show |z.im| < d from hz.1)).1
      exact ⟨by simpa using h3, by simp; linarith⟩
  have hΨs : ∀ z, Ψ (conj z) = conj (Ψ z) := by
    intro z
    simp only [Ψ, conj_im, conj_conj]
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), conj_conj]
    · rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ← hreal z h, conj_conj]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
  have hΨup : ∀ z ∈ UStrip d, Ψ z = Φ z := by
    intro z hz
    simp only [Ψ]
    rw [ite_eq_left hz.1.le, hEΦ z hz]
  have hΨd : ∀ z ∈ UStrip d, DifferentiableAt ℂ Ψ z := by
    intro z hz
    have h1 := (isOpen_UStrip d).mem_nhds hz
    exact (hΦ.differentiableAt h1).congr_of_eventuallyEq
      (eventually_of_mem h1 fun w hw => hΨup w hw)
  refine ⟨Ψ, differentiableOn_of_off_real hΨc fun z hz hz0 => ?_, hΨup, hΨs⟩
  rcases lt_or_gt_of_ne hz0 with h | h
  · have h1 : conj z ∈ UStrip d :=
      ⟨by simpa using h, by have := (abs_lt.1 hz).1; simp; linarith⟩
    have h2 := (hΨd _ h1).conj_conj
    rw [conj_conj] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp [Function.comp, hΨs]
  · exact hΨd z ⟨h, (le_abs_self _).trans_lt hz⟩

#print axioms reflection
end Kneser
