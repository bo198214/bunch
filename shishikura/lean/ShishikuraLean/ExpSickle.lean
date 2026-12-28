import ShishikuraLean.Sickle
import ShishikuraLean.KneserInj

/-!
# The sickle of `b^z`

For `b > e^{1/e}` let `p` be the fixed point in the upper half-plane. The region between the straight
line from `p̄` to `p` and its image, an arc of the circle `|z| = |p|`, is a sickle for `z ↦ b^z`.
Kneser's Abel function is an Abel function on it.
-/

open Complex Set Metric Filter Topology Levenstein
open scoped Real ComplexConjugate

namespace Shishikura

variable {b : ℝ} {p : ℂ}

/-- The region between the line and the arc, without `p` and `p̄`. -/
def HE (p : ℂ) : Set ℂ := {z | p.re ≤ z.re ∧ ‖z‖ ≤ ‖p‖ ∧ z ≠ p ∧ z ≠ conj p}
/-- The open segment from `p̄` to `p`. -/
def GE (p : ℂ) : Set ℂ := {z | z.re = p.re ∧ |z.im| < p.im}

lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

lemma conj_mem_HE {z : ℂ} (h : z ∈ HE p) : conj z ∈ HE p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun h => h4 ?_, fun h => h3 ?_⟩
  · rw [← h, conj_conj]
  · exact (starRingEnd ℂ).injective h

section
variable (B : Base b p)
include B

lemma im_abs_of_re {z : ℂ} (hz : z ∈ HE p) (h : z.re = p.re) : |z.im| < p.im := by
  obtain ⟨-, h2, h3, h4⟩ := hz
  have h5 : |z.im| ≤ |p.im| := by
    rw [← sq_le_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [norm_sq_eq, norm_sq_eq, h] at this; linarith
  rw [abs_of_pos B.im_pos] at h5
  refine lt_of_le_of_ne h5 fun h6 => ?_
  rcases abs_cases z.im with ⟨h7, -⟩ | ⟨h7, -⟩
  · exact h3 (Complex.ext h (by linarith))
  · exact h4 (Complex.ext (by simpa using h) (by simp; linarith))

lemma GE_sub : GE p ⊆ HE p := by
  rintro z ⟨h1, h2⟩
  refine ⟨h1.ge, ?_, fun h => ?_, fun h => ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, norm_sq_eq, h1]
    have := sq_lt_sq.2 (h2.trans_le (le_abs_self _)); linarith
  · rw [h, abs_of_pos B.im_pos] at h2; exact lt_irrefl _ h2
  · rw [h, conj_im, abs_neg, abs_of_pos B.im_pos] at h2; exact lt_irrefl _ h2

lemma norm_lt_of_GE {z : ℂ} (h : z ∈ GE p) : ‖z‖ < ‖p‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_eq, norm_sq_eq, h.1]
  have := sq_lt_sq.2 (h.2.trans_le (le_abs_self _)); linarith

lemma norm_p : ‖p‖ = Real.exp (p.re * Real.log b) := by
  rw [← B.norm_ex, B.ex_p]

lemma ex_re_gt {z : ℂ} (h : z ∈ GE p) : p.re < (ex b z).re := by
  rw [B.ex_re, h.1, ← norm_p B]
  have h1 : p.re = ‖p‖ * Real.cos (p.im * Real.log b) := by
    rw [norm_p B]; exact B.re_p
  have h2 : Real.cos (p.im * Real.log b) < Real.cos (z.im * Real.log b) := by
    rw [← Real.cos_abs (z.im * _), abs_mul, abs_of_pos B.L_pos]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) B.L_pos.le) B.im_lt.le
      (mul_lt_mul_of_pos_right h.2 B.L_pos)
  have h3 : 0 < ‖p‖ := norm_pos_iff.2 B.p_ne
  calc p.re = ‖p‖ * Real.cos (p.im * Real.log b) := h1
    _ < _ := mul_lt_mul_of_pos_left h2 h3

lemma abs_re_lt : |p.re| < ‖p‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_eq, sq_abs]; nlinarith [B.im_pos]

/-- The open region is dense in the closed one. -/
lemma mem_closure_open {z : ℂ} (h1 : p.re ≤ z.re) (h2 : ‖z‖ ≤ ‖p‖) :
    z ∈ closure {z : ℂ | p.re < z.re ∧ ‖z‖ < ‖p‖} := by
  set c : ℝ := (p.re + ‖p‖) / 2 with hc
  have ha := abs_lt.1 (abs_re_lt B)
  have hc1 : p.re < c := by linarith [ha.2]
  have hc2 : |c| < ‖p‖ := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ht : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * c := by fun_prop
    have h := this.tendsto 0
    simp only [sub_zero, ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  refine ⟨?_, ?_⟩
  · simp only [add_re, re_ofReal_mul, ofReal_re]
    nlinarith [ht.1, ht.2]
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos (by linarith [ht.2])]
    nlinarith [ht.1, ht.2]

lemma open_sub : {z : ℂ | p.re < z.re ∧ ‖z‖ < ‖p‖} ⊆ HE p := fun z hz =>
  ⟨hz.1.le, hz.2.le, fun h => by rw [h] at hz; exact lt_irrefl _ hz.2,
    fun h => by
      have h1 := hz.2
      rw [h, RCLike.norm_conj] at h1; exact lt_irrefl _ h1⟩

/-- `b^z` has a sickle between its two fixed points. -/
theorem sickle_ex : Sickle (ex b) p (conj p) (HE p) (GE p) where
  conn := by
    have h1 : Convex ℝ {z : ℂ | p.re < z.re ∧ ‖z‖ < ‖p‖} := by
      have h2 : Convex ℝ {z : ℂ | p.re < z.re} := convex_halfSpace_re_gt _
      have h3 := convex_ball (0:ℂ) ‖p‖
      convert h2.inter h3 using 1
      ext z; simp
    exact h1.isPreconnected.subset_closure (open_sub B) fun z hz =>
      mem_closure_open B hz.1 hz.2.1
  compact := by
    have h : insert p (insert (conj p) (HE p)) = closedBall 0 ‖p‖ ∩ {z : ℂ | p.re ≤ z.re} := by
      ext z
      simp only [HE, mem_insert_iff, mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff]
      constructor
      · rintro (rfl | rfl | h)
        · simp
        · simp
        · exact ⟨h.2.1, h.1⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : z = p
        · exact Or.inl h3
        by_cases h4 : z = conj p
        · exact Or.inr (Or.inl h4)
        exact Or.inr (Or.inr ⟨h2, h1, h3, h4⟩)
    rw [h]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_re)
  p_notMem h := h.2.2.1 rfl
  q_notMem h := h.2.2.2 rfl
  p_end := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono (open_sub B) (mem_closure_open B le_rfl le_rfl))
  q_end := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono (open_sub B) (mem_closure_open B (by simp) (by simp)))
  sub := GE_sub B
  bdry z hz := by
    rcases hz.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl ⟨h1.symm, im_abs_of_re B hz h1.symm⟩)
    rcases hz.2.1.eq_or_lt with h2 | h2
    · right; right
      have h0 : z ≠ 0 := norm_pos_iff.1 (h2 ▸ norm_pos_iff.2 B.p_ne)
      refine ⟨lg b z, ⟨?_, ?_⟩, B.ex_lg h0⟩
      · rw [B.lg_re, h2, norm_p B, Real.log_exp, mul_div_cancel_right₀ _ B.L_pos.ne']
      · rw [B.lg_im, abs_div, abs_of_pos B.L_pos, div_lt_iff₀ B.L_pos]
        by_contra h3
        rw [not_lt] at h3
        have h4 := Real.cos_le_cos_of_nonneg_of_le_pi B.y_pos.le (abs_arg_le_pi z) h3
        rw [Real.cos_abs] at h4
        have h5 : z.re = ‖z‖ * Real.cos z.arg := (norm_mul_cos_arg z).symm
        have h6 : p.re = ‖p‖ * Real.cos (p.im * Real.log b) := by rw [norm_p B]; exact B.re_p
        rw [h2] at h5
        have := mul_le_mul_of_nonneg_left h4 (norm_nonneg p)
        linarith
    · left
      have h3 : IsOpen {z : ℂ | p.re < z.re ∧ ‖z‖ < ‖p‖} :=
        IsOpen.inter (s := {z : ℂ | p.re < z.re}) (t := {z : ℂ | ‖z‖ < ‖p‖})
          (isOpen_lt continuous_const continuous_re) (isOpen_lt continuous_norm continuous_const)
      exact mem_of_superset (h3.mem_nhds ⟨h1, h2⟩) (open_sub B)
  maps g hg := by
    have h1 := ex_re_gt B hg
    refine ⟨h1.le, ?_, fun h => ?_, fun h => ?_⟩
    · rw [B.norm_ex, hg.1, norm_p B]
    · rw [h] at h1; exact lt_irrefl _ h1
    · rw [h, conj_re] at h1; exact lt_irrefl _ h1
  glue g hg := by
    have h1 : ∀ᶠ z in 𝓝 g, ‖z‖ < ‖p‖ :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (norm_lt_of_GE B hg))
    have h2 : ∀ᶠ z in 𝓝 g, p.re < (ex b z).re :=
      (continuous_re.comp (continuous_ex b)).continuousAt.eventually
        (lt_mem_nhds (ex_re_gt B hg))
    filter_upwards [h1, h2] with z a c
    rcases le_or_gt p.re z.re with h | h
    · refine Or.inl ⟨h, a.le, fun h => ?_, fun h => ?_⟩
      · rw [h] at a; exact lt_irrefl _ a
      · rw [h, RCLike.norm_conj] at a; exact lt_irrefl _ a
    · refine Or.inr (open_sub B ⟨c, ?_⟩)
      rw [B.norm_ex, norm_p B]
      exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right h B.L_pos)

/-! ### Kneser's function on the sickle -/

lemma lg_mem_Str {z : ℂ} (hz : z ∈ HE p) (h : p.im ≤ z.im) : lg b z ∈ Str p := by
  have hd := B.im_pos
  have h1 : p.re < z.re := lt_of_le_of_ne hz.1 fun h1 => by
    have := im_abs_of_re B hz h1.symm
    linarith [le_abs_self z.im]
  refine B.lg_Sec ⟨hd.trans_le h, ?_⟩
  rcases le_or_gt p.re 0 with h2 | h2
  · nlinarith
  · exfalso
    have := pow_le_pow_left₀ (norm_nonneg _) hz.2.1 2
    rw [norm_sq_eq, norm_sq_eq] at this
    nlinarith

omit B in
lemma lg_conj {z : ℂ} (hz : z ∈ slitPlane) : lg b (conj z) = conj (lg b z) := by
  rw [lg, lg, log_conj _ (slitPlane_arg_ne_pi hz), map_div₀, conj_ofReal]

omit B in
lemma ex_conj (z : ℂ) : ex b (conj z) = conj (ex b z) := by
  rw [ex, ex, ← exp_conj, map_mul, conj_ofReal]

/-- The points where the Abel equation is used once. -/
def EE (b : ℝ) (p : ℂ) : Set ℂ := {z | z ∈ slitPlane ∧ |(lg b z).im| < p.im}

lemma isOpen_EE : IsOpen (EE b p) := by
  have h : ContinuousOn (fun z => |(lg b z).im|) slitPlane := fun z hz =>
    (continuous_abs.comp continuous_im).continuousAt.comp_continuousWithinAt
      (B.lg_diff hz).continuousAt.continuousWithinAt
  exact h.isOpen_inter_preimage isOpen_slitPlane isOpen_Iio

lemma HE_cases {z : ℂ} (hz : z ∈ HE p) : |z.im| < p.im ∨ z ∈ EE b p := by
  rcases lt_or_ge |z.im| p.im with h | h
  · exact Or.inl h
  right
  have hd := B.im_pos
  rcases le_abs.1 h with h1 | h1
  · have h2 := lg_mem_Str B hz h1
    exact ⟨slit_of_HH (hd.trans_le h1), by rw [abs_of_pos h2.1]; exact h2.2⟩
  · have h2 := lg_mem_Str B (conj_mem_HE hz) (by simpa using h1)
    have h3 : z ∈ slitPlane := Or.inr (by linarith)
    rw [lg_conj h3] at h2
    refine ⟨h3, ?_⟩
    have a := h2.1
    have c := h2.2
    rw [conj_im] at a c
    rw [abs_of_neg (by linarith)]; exact c

/-- Kneser's function, continued to the sickle. -/
noncomputable def PH (b : ℝ) (p : ℂ) (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if |z.im| < p.im then Φ z else Φ (lg b z) + 1

omit B in
lemma PH_eq {Φ : ℂ → ℂ} {z : ℂ} (h : |z.im| < p.im) : PH b p Φ z = Φ z := ite_eq_left h

lemma PH_eq' {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (h : z ∈ EE b p) :
    PH b p Φ z = Φ (lg b z) + 1 := by
  by_cases h1 : |z.im| < p.im
  · rw [PH_eq h1]
    have h2 := K.abel (lg b z) h.2 (by rwa [B.ex_lg (slitPlane_ne_zero h.1)])
    rwa [B.ex_lg (slitPlane_ne_zero h.1)] at h2
  · exact ite_eq_right h1

omit B in
lemma isOpen_TT : IsOpen {z : ℂ | |z.im| < p.im} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

lemma PH_an {Φ : ℂ → ℂ} (K : Kneser b p Φ) : AnalyticOnNhd ℂ (PH b p Φ) (HE p) := by
  intro z hz
  rcases HE_cases B hz with h | h
  · refine (K.holo.analyticAt (isOpen_TT.mem_nhds h)).congr ?_
    filter_upwards [isOpen_TT.mem_nhds h] with w hw using (PH_eq hw).symm
  · have h1 : DifferentiableOn ℂ (fun z => Φ (lg b z) + 1) (EE b p) := fun w hw =>
      (((K.holo.differentiableAt (isOpen_TT.mem_nhds hw.2)).comp w
        (B.lg_diff hw.1)).add_const 1).differentiableWithinAt
    refine (h1.analyticAt ((isOpen_EE B).mem_nhds h)).congr ?_
    filter_upwards [(isOpen_EE B).mem_nhds h] with w hw using (PH_eq' B K hw).symm

lemma PH_abel {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : |z.im| < p.im) :
    PH b p Φ (ex b z) = PH b p Φ z + 1 := by
  have h1 : |z.im * Real.log b| < π := by
    rw [abs_mul, abs_of_pos B.L_pos]
    exact (mul_lt_mul_of_pos_right hz B.L_pos).trans B.im_lt
  have h2 : lg b (ex b z) = z := B.lg_ex (abs_lt.1 h1).1 (abs_lt.1 h1).2.le
  have h3 : (ex b z).arg = z.im * Real.log b := by
    have := B.lg_im (ex b z)
    rw [h2] at this
    rw [this, div_mul_cancel₀ _ B.L_pos.ne']
  have h4 : ex b z ∈ EE b p := by
    refine ⟨mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩, by rwa [h2]⟩
    rw [h3]; exact (abs_lt.1 h1).2.ne
  rw [PH_eq' B K h4, h2, PH_eq hz]

lemma PH_conj {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ HE p) :
    PH b p Φ (conj z) = conj (PH b p Φ z) := by
  rcases HE_cases B hz with h | h
  · rw [PH_eq h, PH_eq (by simpa using h), K.symm z h]
  · have h1 : conj z ∈ EE b p := by
      refine ⟨?_, by rw [lg_conj h.1]; simpa using h.2⟩
      rcases h.1 with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    rw [PH_eq' B K h, PH_eq' B K h1, lg_conj h.1, K.symm _ h.2]; simp

/-! ### Behavior at the ends -/

lemma Phi_near {Φ : ℂ → ℂ} (K : Kneser b p Φ) : ∃ C, ∃ ε > 0, ∀ z ∈ Str p, ‖z - p‖ < ε →
    ‖Φ z - log (z - p) / ll b p‖ ≤ C := by
  obtain ⟨u, hu, hue⟩ := K.theta
  have hu0 : ContinuousAt u 0 :=
    (hu.differentiableAt (K.isOpen_W.mem_nhds (mem_insert _ _))).continuousAt
  obtain ⟨η, hη, hηu⟩ := Metric.eventually_nhds_iff.1
    (hu0.norm.eventually (gt_mem_nhds (lt_add_one ‖u 0‖)))
  obtain ⟨ε₁, hε₁, hq⟩ := B.qq_small hη
  have hG : ContinuousAt (GG b p) p :=
    (B.GG_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
  obtain ⟨ε₂, hε₂, hGG⟩ := Metric.eventually_nhds_iff.1
    (hG.norm.eventually (gt_mem_nhds (lt_add_one ‖GG b p p‖)))
  refine ⟨(‖GG b p p‖ + 1) / ‖ll b p‖ + (‖u 0‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz h => ?_⟩
  have h1 : Φ z - log (z - p) / ll b p = GG b p z / ll b p + u (qq b p z) := by
    have e : cexp (2 * π * I * regularAbel b p z) = qq b p z := rfl
    rw [hue z hz, e, regularAbel, add_div]; ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]
    have := hGG (show dist z p < ε₂ by rw [dist_eq_norm]; exact h.trans_le (min_le_right _ _))
    gcongr
  · exact (hηu (by rw [dist_zero_right]; exact hq z hz (h.trans_le (min_le_left _ _)))).le

lemma PH_near {Φ : ℂ → ℂ} (K : Kneser b p Φ) :
    ∃ C, ∀ᶠ z in 𝓝[HE p] p, ‖PH b p Φ z - log (z - p) / ll b p‖ ≤ C := by
  obtain ⟨C, ε, hε, hC⟩ := Phi_near B K
  have hd := B.im_pos
  have hgk : ContinuousAt (gk p) p :=
    (B.gk_diffOn.differentiableAt (isOpen_HH.mem_nhds B.p_mem)).continuousAt
  have hlg : ContinuousAt (lg b) p := (B.lg_diff (slit_of_HH B.p_mem)).continuousAt
  have hll : 0 < ‖ll b p‖ := norm_pos_iff.2 B.ll_ne
  refine ⟨C + (‖gk p p‖ + 1 + |Real.log ‖p * (Real.log b : ℂ)‖| + 2 * π) / ‖ll b p‖ + 1, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 p, ‖z - p‖ < ε := by
    filter_upwards [ball_mem_nhds p hε] with z hz using by simpa [dist_eq_norm] using hz
  have e2 : ∀ᶠ z in 𝓝 p, ‖lg b z - p‖ < ε := by
    rw [ContinuousAt, B.lg_p] at hlg
    filter_upwards [hlg.eventually (ball_mem_nhds p hε)] with z hz
      using by simpa [dist_eq_norm] using hz
  have e3 := hgk.norm.eventually (gt_mem_nhds (lt_add_one ‖gk p p‖))
  have e4 : ∀ᶠ z : ℂ in 𝓝 p, 0 < z.im := isOpen_HH.mem_nhds B.p_mem
  have hK0 : 0 ≤ (‖gk p p‖ + 1 + |Real.log ‖p * (Real.log b : ℂ)‖| + 2 * π) / ‖ll b p‖ := by
    have := Real.pi_pos; positivity
  filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds,
    e3.filter_mono nhdsWithin_le_nhds, e4.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with z a1 a2 a3 a4 hz
  rcases lt_or_ge z.im p.im with h | h
  · rw [PH_eq (by rwa [abs_of_pos a4])]
    linarith [hC z ⟨a4, h⟩ a1]
  · have hw := lg_mem_Str B hz h
    have hzE : z ∈ EE b p := ⟨slit_of_HH a4, by rw [abs_of_pos hw.1]; exact hw.2⟩
    have hzp : z - p ≠ 0 := sub_ne_zero.2 hz.2.2.1
    have hwp : lg b z - p ≠ 0 := fun h0 => by
      have := hw.2; rw [sub_eq_zero.1 h0] at this; exact lt_irrefl _ this
    have hkey := B.gk_key (mem_HH.2 a4)
    have hre : |Real.log ‖lg b z - p‖ - Real.log ‖z - p‖| ≤
        ‖gk p p‖ + 1 + |Real.log ‖p * (Real.log b : ℂ)‖| := by
      have h1 := congrArg (fun z => Real.log ‖z‖) hkey
      simp only [norm_mul] at h1
      rw [Real.log_mul (norm_ne_zero_iff.2 hzp) (norm_ne_zero_iff.2 (exp_ne_zero _)), norm_exp,
        Real.log_exp, ← norm_mul, Real.log_mul (norm_ne_zero_iff.2 B.lam_ne)
        (norm_ne_zero_iff.2 hwp)] at h1
      have h2 : Real.log ‖lg b z - p‖ - Real.log ‖z - p‖ =
        (gk p z).re - Real.log ‖p * (Real.log b : ℂ)‖ := by linarith
      rw [h2]
      have h3 := abs_sub (gk p z).re (Real.log ‖p * (Real.log b : ℂ)‖)
      linarith [abs_re_le_norm (gk p z)]
    have him : |(log (lg b z - p)).im - (log (z - p)).im| ≤ 2 * π := by
      rw [log_im, log_im]
      have := abs_sub (lg b z - p).arg (z - p).arg
      linarith [abs_arg_le_pi (lg b z - p), abs_arg_le_pi (z - p)]
    have hlog : ‖log (lg b z - p) - log (z - p)‖ ≤
        ‖gk p p‖ + 1 + |Real.log ‖p * (Real.log b : ℂ)‖| + 2 * π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re, sub_im, log_re, log_re]
      exact add_le_add hre him
    rw [PH_eq' B K hzE]
    have e : Φ (lg b z) + 1 - log (z - p) / ll b p = (Φ (lg b z) - log (lg b z - p) / ll b p) +
        (log (lg b z - p) - log (z - p)) / ll b p + 1 := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hC _ hw a2) ?_)) norm_one.le)
    rw [norm_div]; gcongr

omit B in
lemma tendsto_conj_HE : Tendsto (fun z : ℂ => conj z) (𝓝[HE p] (conj p)) (𝓝[HE p] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun z : ℂ => conj z) (𝓝 (conj p)) (𝓝 (conj (conj p))) :=
      continuous_conj.tendsto _
    rw [conj_conj] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz using conj_mem_HE hz

lemma PH_near' {Φ : ℂ → ℂ} (K : Kneser b p Φ) :
    ∃ C, ∀ᶠ z in 𝓝[HE p] (conj p), ‖PH b p Φ z - log (z - conj p) / conj (ll b p)‖ ≤ C := by
  obtain ⟨C, hC⟩ := PH_near B K
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_conj_HE.eventually hC, self_mem_nhdsWithin] with z h hz
  have h1 : z - conj p ∈ slitPlane := by
    have h2 : 0 ≤ (z - conj p).re := by simpa using hz.1
    rcases h2.eq_or_lt with h2 | h2
    · refine Or.inr fun h3 => hz.2.2.2 (sub_eq_zero.1 (Complex.ext h2.symm h3))
    · exact Or.inl h2
  have h2 : log (conj z - p) = conj (log (z - conj p)) := by
    rw [← log_conj _ (slitPlane_arg_ne_pi h1)]; simp
  rw [PH_conj B K hz, h2, ← RCLike.norm_conj] at h
  simpa using h

lemma im_log_top : Tendsto (fun z => (log (z - p) / ll b p).im) (𝓝[HE p] p) atTop := by
  have hy : 0 < (ll b p).im := by rw [B.ll_im]; exact B.y_pos
  have hN : 0 < normSq (ll b p) := normSq_pos.2 B.ll_ne
  have h1 : Tendsto (fun z : ℂ => Real.log ‖z - p‖) (𝓝[HE p] p) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun z : ℂ => ‖z - p‖) (𝓝 p) (𝓝 ‖p - p‖) :=
        (by fun_prop : Continuous fun z : ℂ => ‖z - p‖).tendsto _
      rw [sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
        using norm_pos_iff.2 (sub_ne_zero.2 hz.2.2.1)
  have h2 : Tendsto (fun z : ℂ => -(Real.log ‖z - p‖ * ((ll b p).im / normSq (ll b p))) -
      π * |(ll b p).re| / normSq (ll b p)) (𝓝[HE p] p) atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_neg_atBot_atTop.comp (h1.atBot_mul_const (div_pos hy hN)))
  refine tendsto_atTop_mono (fun z => ?_) h2
  rw [div_im, log_re, log_im]
  have h3 : -(π * |(ll b p).re|) ≤ (z - p).arg * (ll b p).re := by
    have h4 := neg_abs_le ((z - p).arg * (ll b p).re)
    rw [abs_mul] at h4
    have := mul_le_mul_of_nonneg_right (abs_arg_le_pi (z - p)) (abs_nonneg (ll b p).re)
    linarith
  have h5 := div_le_div_of_nonneg_right h3 hN.le
  have e : Real.log ‖z - p‖ * (ll b p).im / normSq (ll b p) =
    Real.log ‖z - p‖ * ((ll b p).im / normSq (ll b p)) := by ring
  rw [e]; rw [neg_div] at h5; linarith

omit B in
lemma tendsto_im_of_near {l : Filter ℂ} {f g : ℂ → ℂ} {C : ℝ} (h : ∀ᶠ z in l, ‖f z - g z‖ ≤ C)
    (hg : Tendsto (fun z => (g z).im) l atTop) : Tendsto (fun z => (f z).im) l atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-C) hg)
  filter_upwards [h] with z hz
  have := abs_le.1 ((abs_im_le_norm _).trans hz)
  rw [sub_im] at this; linarith [this.1]

/-- Kneser's function is an Abel function on the sickle. -/
theorem PH_isAbel {Φ : ℂ → ℂ} (K : Kneser b p Φ) :
    IsAbel (ex b) p (conj p) (HE p) (GE p) (PH b p Φ) := by
  obtain ⟨C, hC⟩ := PH_near B K
  have ht := tendsto_im_of_near hC (im_log_top B)
  refine ⟨PH_an B K, fun g hg => ?_, ht, ?_⟩
  · filter_upwards [isOpen_TT.mem_nhds hg.2] with z hz using PH_abel B K hz
  · refine (tendsto_neg_atTop_atBot.comp (ht.comp tendsto_conj_HE)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Function.comp_apply, PH_conj B K hz]; simp

/-! ### Injectivity -/

/-- A point of the upper half of the sickle is in the strip, or its logarithm is. -/
lemma upper {Φ : ℂ → ℂ} (K : Kneser b p Φ) {z : ℂ} (hz : z ∈ HE p) (h : 0 < z.im) :
    (z ∈ Str p ∧ PH b p Φ z = Φ z) ∨ (lg b z ∈ Str p ∧ PH b p Φ z = Φ (lg b z) + 1) := by
  rcases lt_or_ge z.im p.im with h1 | h1
  · exact Or.inl ⟨⟨h, h1⟩, PH_eq (by rwa [abs_of_pos h])⟩
  · have hw := lg_mem_Str B hz h1
    exact Or.inr ⟨hw, PH_eq' B K ⟨slit_of_HH h, by rw [abs_of_pos hw.1]; exact hw.2⟩⟩

lemma Phi_orbit {Φ : ℂ → ℂ} (K : Kneser b p Φ)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) {z w : ℂ} (hz : z ∈ Str p) (hw : w ∈ Str p) {m : ℤ}
    (h : Φ w = Φ z + m) (hm : 0 ≤ m) : w = (ex b)^[m.toNat] z := by
  have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h1 : qq b p z = qq b p w := hq z hz w hw (by
    rw [exp_eq_exp_iff_exists_int]; exact ⟨-m, by rw [h]; push_cast; ring⟩)
  obtain ⟨u, -, hue⟩ := K.theta
  have horb : ∀ {z w : ℂ} {n : ℕ}, z ∈ Str p → w ∈ Str p → Orb b p n z w →
      w = (ex b)^[n] z ∧ Φ w = Φ z + n := by
    intro z w n hz hw ho
    have e1 : (ex b)^[n] z = w := ho.1
    have e2 := B.AA_iter (w := z) (n := n) fun j hj => ho.2 j hj.le
    rw [e1] at e2
    refine ⟨e1.symm, ?_⟩
    have e3 : regularAbel b p w = regularAbel b p z + n := by
      change AA b p w / ll b p = AA b p z / ll b p + n
      rw [e2, add_div, mul_div_cancel_right₀ _ B.ll_ne]
    rw [hue z hz, hue w hw, e3]
    have e4 : cexp (2 * π * I * (regularAbel b p z + n)) = cexp (2 * π * I * regularAbel b p z) := by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    rw [e4]; ring
  obtain ⟨n, ho | ho⟩ := B.orb_of_qq hz hw h1
  · obtain ⟨e1, e2⟩ := horb hz hw ho
    have : (m : ℂ) = ((n : ℤ) : ℂ) := by push_cast; linear_combination e2 - h
    have : m = n := by exact_mod_cast this
    rw [this]; exact e1
  · obtain ⟨e1, e2⟩ := horb hw hz ho
    have : (m : ℂ) = ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; linear_combination -e2 - h
    have : m = -(n : ℤ) := by exact_mod_cast this
    have h0 : n = 0 := by omega
    subst h0
    have h2 : m = 0 := by simpa using this
    rw [h2]; exact e1.symm

lemma inj_upper {Φ : ℂ → ℂ} (K : Kneser b p Φ)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) {z w : ℂ} (hz : z ∈ HE p) (hw : w ∈ HE p) (hz0 : 0 < z.im)
    (hw0 : 0 < w.im) (h : PH b p Φ z = PH b p Φ w) : z = w := by
  have ne : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h1 => by rw [h1] at h; simp at h
  rcases upper B K hz hz0 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases upper B K hw hw0 with ⟨c, c'⟩ | ⟨c, c'⟩
  · have := Phi_orbit B K hq a c (m := 0) (by rw [← c', ← h, a']; simp) le_rfl
    simpa using this.symm
  · have := Phi_orbit B K hq c a (m := 1) (by rw [← a', h, c']; simp) zero_le_one
    simpa [B.ex_lg (ne hw0)] using this
  · have := Phi_orbit B K hq a c (m := 1) (by rw [← c', ← h, a']; simp) zero_le_one
    simpa [B.ex_lg (ne hz0)] using this.symm
  · have := Phi_orbit B K hq a c (m := 0) (by
      rw [a', c'] at h; rw [← add_right_cancel h]; simp) le_rfl
    exact B.lg_inj (ne hz0) (ne hw0) (by simpa using this.symm)

theorem PH_injOn {Φ : ℂ → ℂ} (K : Kneser b p Φ) (hpos : ∀ z ∈ Str p, 0 < (Φ z).im)
    (hder : ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) : InjOn (PH b p Φ) (HE p) := by
  have hd := B.im_pos
  have s1 : ∀ z ∈ HE p, 0 < z.im → 0 < (PH b p Φ z).im := by
    intro z hz h
    rcases upper B K hz h with ⟨a, a'⟩ | ⟨a, a'⟩
    · rw [a']; exact hpos z a
    · rw [a']; simpa using hpos _ a
  have s2 : ∀ z ∈ HE p, z.im < 0 → (PH b p Φ z).im < 0 := by
    intro z hz h
    have := s1 _ (conj_mem_HE hz) (by simpa using h)
    rw [PH_conj B K hz] at this; simpa using this
  have s3 : ∀ z ∈ HE p, z.im = 0 → (PH b p Φ z).im = 0 := by
    intro z hz h
    have h1 := PH_conj B K hz
    rw [conj_eq_iff_im.2 h] at h1
    exact conj_eq_iff_im.1 h1.symm
  have hmono : StrictMono fun x : ℝ => (Φ x).re := by
    refine strictMono_of_deriv_pos fun x => ?_
    have h1 : HasDerivAt (fun x : ℝ => (Φ x).re) (deriv Φ x).re x :=
      (K.holo.differentiableAt (isOpen_TT.mem_nhds (by simpa using hd))).hasDerivAt.real_of_complex
    rw [h1.deriv]; exact (hder x).2
  intro z hz w hw h
  have him := congrArg im h
  rcases lt_trichotomy z.im 0 with a | a | a <;> rcases lt_trichotomy w.im 0 with c | c | c
  · have := inj_upper B K hq (conj_mem_HE hz) (conj_mem_HE hw) (by simpa using a)
      (by simpa using c) (by rw [PH_conj B K hz, PH_conj B K hw, h])
    exact (starRingEnd ℂ).injective this
  · linarith [s2 z hz a, s3 w hw c]
  · linarith [s2 z hz a, s1 w hw c]
  · linarith [s3 z hz a, s2 w hw c]
  · rw [PH_eq (by rw [a]; simpa using hd), PH_eq (by rw [c]; simpa using hd)] at h
    have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using a)
    have ew : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using c)
    rw [ez, ew] at h ⊢
    rw [hmono.injective (congrArg re h)]
  · linarith [s3 z hz a, s1 w hw c]
  · linarith [s1 z hz a, s2 w hw c]
  · linarith [s1 z hz a, s3 w hw c]
  · exact inj_upper B K hq hz hw a c h

end

/-- **Existence and uniqueness of the Abel function between the fixed points of `b^z`**, for every
`b > e^{1/e}`. The function is Kneser's Abel function. -/
theorem exists_unique_abel (B : Base b p) :
    ∃ Φ : ℂ → ℂ, ∃ Φ₀ : ℂ → ℂ, Kneser b p Φ₀ ∧ (∀ z : ℂ, |z.im| < p.im → Φ z = Φ₀ z) ∧
      AnalyticOnNhd ℂ Φ (HE p) ∧ (∀ z ∈ GE p, Φ (ex b z) = Φ z + 1) ∧ InjOn Φ (HE p) ∧
      (∀ ζ, ∃ z ∈ HE p, ∃ n : ℤ, Φ z = ζ + n) ∧ (∀ z ∈ HE p, Φ (conj z) = conj (Φ z)) ∧
      (∃ C, ∀ᶠ z in 𝓝[HE p] p, ‖Φ z - log (z - p) / ll b p‖ ≤ C) ∧
      (∃ C, ∀ᶠ z in 𝓝[HE p] (conj p), ‖Φ z - log (z - conj p) / conj (ll b p)‖ ≤ C) ∧
      ∀ α : ℂ → ℂ, AnalyticOnNhd ℂ α (HE p) → (∀ z ∈ GE p, α (ex b z) = α z + 1) →
        (∃ C, ∀ᶠ z in 𝓝[HE p] p, ‖α z - log (z - p) / ll b p‖ ≤ C) →
        (∃ C, ∀ᶠ z in 𝓝[HE p] (conj p), ‖α z - log (z - conj p) / conj (ll b p)‖ ≤ C) →
        ∃ c, ∀ z ∈ HE p, α z = Φ z + c := by
  obtain ⟨Φ, K, hpos, hder, hq⟩ := exists_kneser_inj B
  have S := sickle_ex B
  have A := PH_isAbel B K
  obtain ⟨C, hC⟩ := PH_near B K
  obtain ⟨C', hC'⟩ := PH_near' B K
  refine ⟨PH b p Φ, Φ, K, fun z hz => PH_eq hz, A.an, fun z hz => PH_abel B K hz.2,
    PH_injOn B K hpos hder hq, S.cover A, fun z hz => PH_conj B K hz, ⟨C, hC⟩, ⟨C', hC'⟩, ?_⟩
  rintro α hα hαe ⟨D, hD⟩ ⟨D', hD'⟩
  refine S.unique A hα (fun g hg => ?_) (C := max (D + C) (D' + C')) ?_ ?_
  · -- the equation holds on the segment, hence in a neighborhood
    have h1 : AnalyticAt ℂ (fun z => α (ex b z) - α z - 1) g := by
      have e : AnalyticAt ℂ (ex b) g := by
        have : Differentiable ℂ (ex b) := by unfold ex; fun_prop
        exact this.analyticAt g
      exact (((hα _ (S.maps g hg)).comp e).sub (hα g (S.sub hg))).sub analyticAt_const
    have h2 : ∃ᶠ z in 𝓝[≠] g, α (ex b z) - α z - 1 = 0 := by
      have ht : Tendsto (fun t : ℝ => g + t * I) (𝓝[≠] 0) (𝓝[≠] g) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h := (by fun_prop : Continuous fun t : ℝ => g + t * I).tendsto 0
          simp only [ofReal_zero, zero_mul, add_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht h
          have h3 : (t : ℂ) * I = 0 := by simpa using h
          exact ht (by simpa using h3)
      refine ht.frequently (Eventually.frequently ?_)
      have h3 : ∀ᶠ z : ℂ in 𝓝 g, |z.im| < p.im := isOpen_TT.mem_nhds hg.2
      filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually h3] with t ht
      rw [hαe _ ⟨by simp [hg.1], ht⟩]; ring
    filter_upwards [h1.frequently_zero_iff_eventually_zero.1 h2] with z hz
    linear_combination hz
  · filter_upwards [hC, hD] with z a c
    refine le_trans ?_ (le_max_left _ _)
    have : α z - PH b p Φ z = (α z - log (z - p) / ll b p) - (PH b p Φ z - log (z - p) / ll b p) := by
      ring
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add c a)
  · filter_upwards [hC', hD'] with z a c
    refine le_trans ?_ (le_max_right _ _)
    have : α z - PH b p Φ z = (α z - log (z - conj p) / conj (ll b p)) -
        (PH b p Φ z - log (z - conj p) / conj (ll b p)) := by ring
    rw [this]; exact (norm_sub_le _ _).trans (add_le_add c a)

end Shishikura
