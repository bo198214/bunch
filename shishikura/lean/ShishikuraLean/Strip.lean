import ShishikuraLean.Basic
import Mathlib

/-!
# Functions close to the translation by `1`

The region `Q b₁ b₂` and the assumptions of Shishikura's Proposition 2.5.2. A function that
satisfies them is injective on `Q b₁ b₂`.
-/

open Complex Metric Set Filter Topology

namespace Shishikura

/-- The plane without a cone to the left and a cone to the right. -/
def Q (b₁ b₂ : ℂ) : Set ℂ :=
  {w | -|(w - b₁).im| < (w - b₁).re ∧ (w - b₂).re < |(w - b₂).im|}

/-- The assumptions of Shishikura's Proposition 2.5.2. -/
structure Near (F : ℂ → ℂ) (b₁ b₂ : ℂ) : Prop where
  wide : b₁.re + 2 < b₂.re
  hol : DifferentiableOn ℂ F (Q b₁ b₂)
  est : ∀ w ∈ Q b₁ b₂, ‖F w - (w + 1)‖ < 1 / 4
  der : ∀ w ∈ Q b₁ b₂, ‖deriv F w - 1‖ < 1 / 4

variable {F : ℂ → ℂ} {b₁ b₂ : ℂ}

lemma isOpen_Q : IsOpen (Q b₁ b₂) :=
  IsOpen.inter (s := {w : ℂ | -|(w - b₁).im| < (w - b₁).re})
    (t := {w : ℂ | (w - b₂).re < |(w - b₂).im|})
    (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))

lemma strip_Q {w : ℂ} (h1 : b₁.re < w.re) (h2 : w.re < b₂.re) : w ∈ Q b₁ b₂ := by
  refine ⟨?_, ?_⟩
  · rw [sub_re]; linarith [abs_nonneg (w - b₁).im]
  · rw [sub_re]; linarith [abs_nonneg (w - b₂).im]

namespace Near

variable (N : Near F b₁ b₂)
include N

lemma diffAt {w : ℂ} (hw : w ∈ Q b₁ b₂) : DifferentiableAt ℂ F w :=
  N.hol.differentiableAt (isOpen_Q.mem_nhds hw)

/-- Lipschitz estimate on a convex subset. -/
lemma lip {s : Set ℂ} (hs : Convex ℝ s) (hsQ : s ⊆ Q b₁ b₂) {z z' : ℂ} (hz : z ∈ s)
    (hz' : z' ∈ s) : ‖(F z' - z') - (F z - z)‖ ≤ 1 / 4 * ‖z' - z‖ := by
  refine hs.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := fun w => F w - w)
    (f' := fun w => deriv F w - 1) (fun w hw => ?_) (fun w hw => (N.der w (hsQ hw)).le) hz hz'
  exact ((N.diffAt (hsQ hw)).hasDerivAt.sub (hasDerivAt_id w)).hasDerivWithinAt

lemma lip_seg {z z' : ℂ} (h : segment ℝ z z' ⊆ Q b₁ b₂) :
    ‖(F z' - z') - (F z - z)‖ ≤ 1 / 4 * ‖z' - z‖ :=
  N.lip (convex_segment z z') h (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')

lemma re_im {w : ℂ} (hw : w ∈ Q b₁ b₂) :
    |(F w).re - (w.re + 1)| < 1 / 4 ∧ |(F w).im - w.im| < 1 / 4 := by
  have h1 := (abs_re_le_norm _).trans_lt (N.est w hw)
  have h2 := (abs_im_le_norm _).trans_lt (N.est w hw)
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- `F` moves points to the right; it only can leave the region on the right side. -/
lemma forward {w : ℂ} (hw : w ∈ Q b₁ b₂) (h : (F w).re < b₂.re) : F w ∈ Q b₁ b₂ := by
  obtain ⟨h1, h2⟩ := N.re_im hw
  have h3 := hw.1
  rw [abs_lt] at h1
  refine ⟨?_, ?_⟩
  · simp only [sub_re, sub_im] at h3 ⊢
    have h4 := abs_sub_abs_le_abs_sub (w.im - b₁.im) ((F w).im - b₁.im)
    have h5 : |w.im - b₁.im - ((F w).im - b₁.im)| = |(F w).im - w.im| := by
      rw [abs_sub_comm]; congr 1; ring
    linarith [h1.1]
  · rw [sub_re]; linarith [abs_nonneg (F w - b₂).im]

/-- **Injectivity of `F`.** -/
theorem injOn : InjOn F (Q b₁ b₂) := by
  intro z hz z' hz' heq
  by_contra hne
  set d := ‖z' - z‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hd1 : d < 1 / 2 := by
    calc d = ‖(F z - (z + 1)) - (F z' - (z' + 1))‖ := by rw [hd, heq]; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < 1 / 2 := by linarith [N.est z hz, N.est z' hz']
  -- a path from `z` to `z'` around the cone
  obtain ⟨s, hs, h1, h2, h3⟩ : ∃ s : ℝ, |s| = 3 / 4 * d ∧ segment ℝ z (z + s) ⊆ Q b₁ b₂ ∧
      segment ℝ z' (z' + s) ⊆ Q b₁ b₂ ∧ segment ℝ (z + s) (z' + s) ⊆ Q b₁ b₂ := by
    have hre : |z'.re - z.re| ≤ d := by simpa using abs_re_le_norm (z' - z)
    have him : |z'.im - z.im| ≤ d := by simpa using abs_im_le_norm (z' - z)
    have hsq : (z'.re - z.re) ^ 2 + (z'.im - z.im) ^ 2 = d ^ 2 := by
      rw [hd, ← normSq_eq_norm_sq, normSq_apply]; simp; ring
    have hsum : |z'.re - z.re| + |z'.im - z.im| ≤ 3 / 2 * d := by
      rw [← sq_abs (z'.re - z.re), ← sq_abs (z'.im - z.im)] at hsq
      nlinarith [sq_nonneg (|z'.re - z.re| - |z'.im - z.im|), abs_nonneg (z'.re - z.re),
        abs_nonneg (z'.im - z.im)]
    have W := N.wide
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hz1', hz2'⟩ := hz'
    simp only [sub_re, sub_im] at hz1 hz2 hz1' hz2'
    rw [abs_le] at hre
    rcases le_total z.re ((b₁.re + b₂.re) / 2) with hm | hm
    · refine ⟨3 / 4 * d, abs_of_pos (by linarith), ?_, ?_, ?_⟩
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        have t1 : 0 ≤ β * (3 / 4 * d) := by positivity
        have t2 : β * (3 / 4 * d) ≤ 3 / 4 * d := by nlinarith
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          have e : (1 - β) * z.im + β * z.im - b₁.im = z.im - b₁.im := by ring
          rw [e]; nlinarith
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_lt_of_le ?_ (abs_nonneg _)
          nlinarith
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        have t1 : 0 ≤ β * (3 / 4 * d) := by positivity
        have t2 : β * (3 / 4 * d) ≤ 3 / 4 * d := by nlinarith
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          have e : (1 - β) * z'.im + β * z'.im - b₁.im = z'.im - b₁.im := by ring
          rw [e]; nlinarith
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_lt_of_le ?_ (abs_nonneg _)
          nlinarith
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          rcases le_total β (1 / 2) with hb | hb
          · have a1 := abs_sub_abs_le_abs_sub (z.im - b₁.im)
              ((1 - β) * z.im + β * z'.im - b₁.im)
            have a2 : |z.im - b₁.im - ((1 - β) * z.im + β * z'.im - b₁.im)| =
                β * |z'.im - z.im| := by
              rw [abs_sub_comm, ← abs_of_nonneg hβ, ← abs_mul, abs_of_nonneg hβ]; congr 1; ring
            have a3 := neg_abs_le (z'.re - z.re)
            nlinarith [abs_nonneg (z'.re - z.re), abs_nonneg (z'.im - z.im)]
          · have a1 := abs_sub_abs_le_abs_sub (z'.im - b₁.im)
              ((1 - β) * z.im + β * z'.im - b₁.im)
            have a2 : |z'.im - b₁.im - ((1 - β) * z.im + β * z'.im - b₁.im)| =
                (1 - β) * |z'.im - z.im| := by
              rw [← abs_of_nonneg hα, ← abs_mul, abs_of_nonneg hα]; congr 1; ring
            have a3 := le_abs_self (z'.re - z.re)
            nlinarith [abs_nonneg (z'.re - z.re), abs_nonneg (z'.im - z.im)]
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_lt_of_le ?_ (abs_nonneg _)
          nlinarith
    · refine ⟨-(3 / 4 * d), by rw [abs_neg]; exact abs_of_pos (by linarith), ?_, ?_, ?_⟩
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        have t1 : 0 ≤ β * (3 / 4 * d) := by positivity
        have t2 : β * (3 / 4 * d) ≤ 3 / 4 * d := by nlinarith
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_le_of_lt (neg_nonpos.2 (abs_nonneg _)) ?_
          nlinarith
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          have e : (1 - β) * z.im + β * z.im - b₂.im = z.im - b₂.im := by ring
          rw [e]; nlinarith
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        have t1 : 0 ≤ β * (3 / 4 * d) := by positivity
        have t2 : β * (3 / 4 * d) ≤ 3 / 4 * d := by nlinarith
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_le_of_lt (neg_nonpos.2 (abs_nonneg _)) ?_
          nlinarith
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          have e : (1 - β) * z'.im + β * z'.im - b₂.im = z'.im - b₂.im := by ring
          rw [e]; nlinarith
      · rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα' : α = 1 - β := by linarith
        subst hα'
        refine ⟨?_, ?_⟩
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          refine lt_of_le_of_lt (neg_nonpos.2 (abs_nonneg _)) ?_
          nlinarith
        · simp only [real_smul, sub_re, add_re, mul_re, ofReal_re, ofReal_im, sub_im, add_im, mul_im,
            zero_mul, add_zero, sub_zero]
          rcases le_total β (1 / 2) with hb | hb
          · have a1 := abs_sub_abs_le_abs_sub (z.im - b₂.im)
              ((1 - β) * z.im + β * z'.im - b₂.im)
            have a2 : |z.im - b₂.im - ((1 - β) * z.im + β * z'.im - b₂.im)| =
                β * |z'.im - z.im| := by
              rw [abs_sub_comm, ← abs_of_nonneg hβ, ← abs_mul, abs_of_nonneg hβ]; congr 1; ring
            have a3 := le_abs_self (z'.re - z.re)
            nlinarith [abs_nonneg (z'.re - z.re), abs_nonneg (z'.im - z.im)]
          · have a1 := abs_sub_abs_le_abs_sub (z'.im - b₂.im)
              ((1 - β) * z.im + β * z'.im - b₂.im)
            have a2 : |z'.im - b₂.im - ((1 - β) * z.im + β * z'.im - b₂.im)| =
                (1 - β) * |z'.im - z.im| := by
              rw [← abs_of_nonneg hα, ← abs_mul, abs_of_nonneg hα]; congr 1; ring
            have a3 := neg_abs_le (z'.re - z.re)
            nlinarith [abs_nonneg (z'.re - z.re), abs_nonneg (z'.im - z.im)]
  have l1 := N.lip_seg h1
  have l2 := N.lip_seg h2
  have l3 := N.lip_seg h3
  rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, hs] at l1 l2
  rw [add_sub_add_right_eq_sub, ← hd] at l3
  have : d ≤ 1 / 4 * (3 / 4 * d) + 1 / 4 * d + 1 / 4 * (3 / 4 * d) := by
    calc d = ‖((F (z + s) - (z + s)) - (F z - z)) +
          ((F (z' + s) - (z' + s)) - (F (z + s) - (z + s))) -
          ((F (z' + s) - (z' + s)) - (F z' - z'))‖ := by rw [hd, heq, norm_sub_rev]; congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add l1 l3)) l2)
  linarith

/-- Points that are not too far to the left have a preimage. -/
lemma exists_preimage {z : ℂ} (hz : z ∈ Q b₁ b₂) (h : b₁.re + 5 / 4 < z.re) :
    ∃ y ∈ Q b₁ b₂, F y = z := by
  have hsub : closedBall (z - 1) (1 / 4) ⊆ Q b₁ b₂ := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := abs_le.1 ((abs_re_le_norm _).trans hy)
    have h2 := (abs_im_le_norm _).trans hy
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [sub_re]; linarith [abs_nonneg (y - b₁).im, h1.1]
    · have h3 := hz.2
      simp only [sub_re, sub_im] at h3 ⊢
      have h4 := abs_sub_abs_le_abs_sub (z.im - b₂.im) (y.im - b₂.im)
      have h5 : |z.im - b₂.im - (y.im - b₂.im)| = |y.im - z.im| := by
        rw [abs_sub_comm]; congr 1; ring
      linarith [h1.2]
  set T : ℂ → ℂ := fun y => z - (F y - y) with hT
  have hmaps : MapsTo T (closedBall (z - 1) (1 / 4)) (closedBall (z - 1) (1 / 4)) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    have : T y - (z - 1) = -(F y - (y + 1)) := by simp only [hT]; ring
    rw [this, norm_neg]; exact (N.est y (hsub hy)).le
  have hc : ContractingWith (1 / 4 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := N.lip (convex_closedBall (z - 1) (1 / 4)) hsub x.2 y.2
    have h2 : T x - T y = (F y - y) - (F x - x) := by simp only [hT]; ring
    simp only [MapsTo.val_restrict_apply]
    rw [h2, norm_sub_rev (x : ℂ)]
    simpa using h1
  obtain ⟨y, hy, hfix, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self (by norm_num)) (edist_ne_top _ _)
  refine ⟨y, hsub hy, ?_⟩
  have : z - (F y - y) = y := hfix
  linear_combination -this

lemma deriv_ne {w : ℂ} (hw : w ∈ Q b₁ b₂) : deriv F w ≠ 0 := by
  intro h
  have := N.der w hw
  rw [h] at this; norm_num at this

end Near

/-- A smooth step with slope at most `5/2`. -/
lemma exists_step : ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, x ≤ 13 / 50 → χ x = 0) ∧
    (∀ x, 37 / 50 ≤ x → χ x = 1) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x, |deriv χ x| ≤ 5 / 2 := by
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 5, 6 / 25, by norm_num, by norm_num⟩
  set f := φ.normed MeasureTheory.volume with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := φ.contDiff_normed
  have hfc := hfs.continuous
  have hf0 : ∀ x, 0 ≤ f x := φ.nonneg_normed
  have hsupp : Function.support f = ball (1 / 2 : ℝ) (6 / 25) := φ.support_normed_eq
  have hz : ∀ x, x ∉ Ioo (13 / 50 : ℝ) (37 / 50) → f x = 0 := by
    intro x hx
    by_contra h
    have h1 : x ∈ Function.support f := h
    rw [hsupp, Real.ball_eq_Ioo] at h1
    exact hx ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hle : ∀ x, f x ≤ 5 / 2 := by
    intro x
    refine (φ.normed_le_div_measure_closedBall_rIn _ x).trans ?_
    have : φ.rIn = 1 / 5 := rfl
    rw [this, Real.closedBall_eq_Icc, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  set χ : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, f t with hχ
  have hd : ∀ x, HasDerivAt χ (f x) x := fun x => hfc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hdf : deriv χ = f := funext fun x => (hd x).deriv
  have hm : Monotone χ := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    fun x => by rw [hdf]; exact hf0 x
  have h0 : ∀ x, x ≤ 13 / 50 → χ x = 0 := by
    intro x hx
    have : ∫ t in (0:ℝ)..x, f t = ∫ t in (0:ℝ)..x, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => hz t fun h => ?_
      have h1 : t ≤ max 0 x := ht.2
      have h2 := h.1
      rcases le_max_iff.1 h1 with h3 | h3 <;> linarith
    simp only [hχ, this]; simp
  have h1 : ∀ x, 37 / 50 ≤ x → χ x = 1 := by
    intro x hx
    have : χ x = ∫ t, f t := by
      refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
      by_contra h
      refine ht (hz t fun h2 => h ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    rw [this]; exact φ.integral_normed
  refine ⟨χ, contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, hdf ▸ hfs⟩, h0, h1,
    fun x => ⟨?_, ?_⟩, fun x => ?_⟩
  · rcases le_total x 0 with h | h
    · exact (h0 x (by linarith)).ge
    · rw [← h0 0 (by norm_num)]; exact hm h
  · rcases le_total x 1 with h | h
    · rw [← h1 1 (by norm_num)]; exact hm h
    · exact (h1 x (by linarith)).le
  · rw [hdf, abs_of_nonneg (hf0 x)]; exact hle x

end Shishikura
