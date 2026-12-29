import InfiniteMatrices.MinimalNorm.NearP

/-!
# The gluing of the sickle

* `factor`: if `G ∘ Y` and `Y` are holomorphic and `Y` is not constant, then `G` is holomorphic.
* `eq_or_step`: two points of `HE p` whose values under Kneser's function differ by an integer are
  equal, or one is the image of the other under `b^z` (fact (K1) of the article).
* `near_of_im`: if the imaginary part of `Φ(z)` is big, then `z` is near `p`.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

lemma factor_reg {Y G E : ℂ → ℂ} {z₀ : ℂ} (hY : AnalyticAt ℂ Y z₀) (hE : AnalyticAt ℂ E z₀)
    (hG : ∀ᶠ z in 𝓝 z₀, G (Y z) = E z) (hd : deriv Y z₀ ≠ 0) : DifferentiableAt ℂ G (Y z₀) := by
  have hs := hY.hasStrictDerivAt
  set L := hs.localInverse Y (deriv Y z₀) z₀ hd with hL
  have h1 : HasStrictDerivAt L (deriv Y z₀)⁻¹ (Y z₀) := hs.to_localInverse hd
  have h2 : ∀ᶠ y in 𝓝 (Y z₀), Y (L y) = y := hs.eventually_right_inverse hd
  have h0 : L (Y z₀) = z₀ := (hs.eventually_left_inverse hd).self_of_nhds
  have h3 : ∀ᶠ y in 𝓝 (Y z₀), G (Y (L y)) = E (L y) := by
    have := h1.hasDerivAt.continuousAt.tendsto
    rw [h0] at this
    exact this.eventually hG
  have h4 : DifferentiableAt ℂ (fun y => E (L y)) (Y z₀) := by
    refine DifferentiableAt.comp (Y z₀) (g := E) ?_ h1.hasDerivAt.differentiableAt
    rw [h0]; exact hE.differentiableAt
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [h2, h3] with y a c
  rw [← c, a]

theorem factor {Y G E : ℂ → ℂ} {z₀ : ℂ} (hY : AnalyticAt ℂ Y z₀) (hE : AnalyticAt ℂ E z₀)
    (hG : ∀ᶠ z in 𝓝 z₀, G (Y z) = E z) (hn : ¬ ∀ᶠ z in 𝓝 z₀, Y z = Y z₀) :
    DifferentiableAt ℂ G (Y z₀) := by
  have hopen := hY.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  have hcont : ContinuousAt G (Y z₀) := by
    intro V hV
    refine hopen ?_
    rw [hG.self_of_nhds] at hV
    have := hE.continuousAt hV
    rw [mem_map] at this ⊢
    filter_upwards [this, hG] with z a c
    change G (Y z) ∈ V
    rw [c]; exact a
  have hd : ∀ᶠ z in 𝓝[≠] z₀, deriv Y z ≠ 0 := by
    refine hY.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => hn ?_
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hY.eventually_analyticAt)
    filter_upwards [ball_mem_nhds z₀ hε] with z hz
    exact (convex_ball z₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (h1 w hw).2.differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        ext; simpa using (h1 w hw).1) hz (mem_ball_self hε)
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hcont).differentiableAt
  rw [eventually_nhdsWithin_iff] at hd ⊢
  have h2 := (hd.and hY.eventually_analyticAt).and
    (hE.eventually_analyticAt.and hG.eventually_nhds)
  have h3 : Y '' {z | (z ∈ ({z₀}ᶜ : Set ℂ) → deriv Y z ≠ 0) ∧ AnalyticAt ℂ Y z ∧ AnalyticAt ℂ E z ∧
      ∀ᶠ w in 𝓝 z, G (Y w) = E w} ∈ 𝓝 (Y z₀) := by
    refine hopen (image_mem_map ?_)
    filter_upwards [h2] with z hz using ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
  filter_upwards [h3] with y ⟨z, ⟨a1, a2, a3, a4⟩, hzy⟩ hy
  subst hzy
  exact factor_reg a2 a3 a4 (a1 fun h => hy (by rw [show z = z₀ from h]; rfl))

variable {b : ℝ} {p : ℂ}

section
variable (B : Base b p)
include B

lemma ex_mem_EE {z : ℂ} (hz : |z.im| < p.im) : ex b z ∈ EE b p ∧ lg b (ex b z) = z := by
  have h1 : |z.im * Real.log b| < π := by
    rw [abs_mul, abs_of_pos B.L_pos]
    exact (mul_lt_mul_of_pos_right hz B.L_pos).trans B.im_lt
  have h2 : lg b (ex b z) = z := B.lg_ex (abs_lt.1 h1).1 (abs_lt.1 h1).2.le
  have h3 : (ex b z).arg = z.im * Real.log b := by
    have := B.lg_im (ex b z)
    rw [h2] at this
    rw [this, div_mul_cancel₀ _ B.L_pos.ne']
  refine ⟨⟨mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩, by rwa [h2]⟩, h2⟩
  rw [h3]; exact (abs_lt.1 h1).2.ne

/-- an orbit in the strip that starts to the right of the line stays there -/
lemma re_gt_of_step {u : ℂ} (hu : u ∈ Str p) (hr : p.re ≤ u.re) (hf : ex b u ∈ Str p) :
    p.re < (ex b u).re := by
  have h1 := (B.ex_Str hu).2
  have hn : ‖p‖ ≤ ‖ex b u‖ := by
    by_contra hc
    exact absurd ((norm_ex_lt B).1 (not_le.1 hc)) (not_lt.2 hr)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [norm_sq_eq, norm_sq_eq] at h2
  have h3 := hf.1
  have h4 := hf.2
  have hd := B.im_pos
  rcases le_or_gt 0 p.re with ha | ha
  · have h5 : 0 < (ex b u).re := by
      have : 0 < p.im * (ex b u).re := by nlinarith
      exact (pos_iff_pos_of_mul_pos this).1 hd
    nlinarith
  · have : p.im * p.re < p.im * (ex b u).re := by nlinarith
    exact lt_of_mul_lt_mul_left this hd.le

lemma Phi_orb {Φ : ℂ → ℂ} (K : Kneser b p Φ)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) {z w : ℂ} (hz : z ∈ Str p) (hw : w ∈ Str p) {m : ℕ}
    (h : Φ w = Φ z + m) : Orb b p m z w := by
  have h1 : qq b p z = qq b p w := hq z hz w hw (by
    rw [exp_eq_exp_iff_exists_int]; exact ⟨-m, by rw [h]; push_cast; ring⟩)
  have horb : ∀ {z w : ℂ} {n : ℕ}, z ∈ Str p → w ∈ Str p → Orb b p n z w → Φ w = Φ z + n := by
    intro z w n hz hw ho
    obtain ⟨u, -, hue⟩ := K.theta
    have e1 : (ex b)^[n] z = w := ho.1
    have e2 := B.AA_iter (w := z) (n := n) fun j hj => ho.2 j hj.le
    rw [e1] at e2
    have e3 : regularAbel b p w = regularAbel b p z + n := by
      change AA b p w / ll b p = AA b p z / ll b p + n
      rw [e2, add_div, mul_div_cancel_right₀ _ B.ll_ne]
    rw [hue z hz, hue w hw, e3]
    have e4 : cexp (2 * π * I * (regularAbel b p z + n)) = cexp (2 * π * I * regularAbel b p z) := by
      rw [exp_eq_exp_iff_exists_int]; exact ⟨n, by push_cast; ring⟩
    rw [e4]; ring
  obtain ⟨n, ho | ho⟩ := B.orb_of_qq hz hw h1
  · have e2 := horb hz hw ho
    have : (m : ℂ) = n := by linear_combination e2 - h
    have : m = n := by exact_mod_cast this
    rw [this]; exact ho
  · have e2 := horb hw hz ho
    have : ((m + n : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by push_cast; linear_combination -e2 - h
    have : m + n = 0 := by exact_mod_cast this
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    have e1 : w = z := ho.1
    rw [e1]; exact ⟨rfl, fun j hj => by obtain rfl : j = 0 := by omega
                                        exact hz⟩

/-- the case of points in the upper half plane -/
lemma step_upper {Φ : ℂ → ℂ} (K : Kneser b p Φ)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) {z w : ℂ} (hz : z ∈ HE p) (hw : w ∈ HE p) (hz0 : 0 < z.im)
    (hw0 : 0 < w.im) {n : ℕ} (h : PH b p Φ w = PH b p Φ z + (n + 1)) :
    z ∈ GE p ∧ w = ex b z := by
  have ne : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 := fun h h1 => by rw [h1] at h; simp at h
  -- the orbit
  obtain ⟨hpath, hend⟩ : (∀ j ≤ n, (ex b)^[j] z ∈ Str p) ∧ (ex b)^[n + 1] z = w := by
    rcases lt_or_ge z.im p.im with hs | hs
    · have a : z ∈ Str p := ⟨hz0, hs⟩
      have a' : PH b p Φ z = Φ z := PH_eq (by rwa [abs_of_pos hz0])
      rcases upper B K hw hw0 with ⟨c, c'⟩ | ⟨c, c'⟩
      · have ho := Phi_orb B K hq a c (m := n + 1) (by rw [← c', h, a']; push_cast; ring)
        exact ⟨fun j hj => ho.2 j (by omega), ho.1⟩
      · have ho := Phi_orb B K hq a c (m := n) (by
          rw [a', c'] at h; linear_combination h)
        refine ⟨ho.2, ?_⟩
        have e : (ex b)^[n] z = lg b w := ho.1
        rw [Function.iterate_succ_apply', e, B.ex_lg (ne hw0)]
    · exfalso
      have a := lg_mem_Str B hz hs
      have a' : PH b p Φ z = Φ (lg b z) + 1 :=
        PH_eq' B K ⟨slit_of_HH hz0, by rw [abs_of_pos a.1]; exact a.2⟩
      have key : z ∈ Str p := by
        rcases upper B K hw hw0 with ⟨c, c'⟩ | ⟨c, c'⟩
        · have ho := Phi_orb B K hq a c (m := n + 2) (by rw [← c', h, a']; push_cast; ring)
          have := ho.2 1 (by omega)
          simpa [B.ex_lg (ne hz0)] using this
        · have ho := Phi_orb B K hq a c (m := n + 1) (by
            rw [a', c'] at h; push_cast; linear_combination h)
          have := ho.2 1 (by omega)
          simpa [B.ex_lg (ne hz0)] using this
      linarith [key.2]
  have hre : ∀ j ≤ n, p.re ≤ ((ex b)^[j] z).re ∧ (0 < j → p.re < ((ex b)^[j] z).re) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hz.1, fun h => absurd h (lt_irrefl _)⟩
    | succ j ih =>
      intro hj
      have h1 := hpath (j + 1) hj
      rw [Function.iterate_succ_apply'] at h1 ⊢
      have h2 := re_gt_of_step B (hpath j (by omega)) (ih (by omega)).1 h1
      exact ⟨h2.le, fun _ => h2⟩
  have hle : ((ex b)^[n] z).re ≤ p.re := by
    refine (norm_ex_le B).1 ?_
    rw [← Function.iterate_succ_apply' (ex b) n z, hend]; exact hw.2.1
  have hn : n = 0 := by
    by_contra hc
    linarith [(hre n le_rfl).2 (Nat.pos_of_ne_zero hc)]
  subst hn
  have h1 : z.re = p.re := le_antisymm hle hz.1
  exact ⟨⟨h1, im_abs_of_re B hz h1⟩, by simpa using hend.symm⟩

/-- **(K1) of the article**: values that differ by a positive integer belong to a point of the line and its
image on the arc. -/
theorem step {Φ : ℂ → ℂ} (K : Kneser b p Φ) (hpos : ∀ z ∈ Str p, 0 < (Φ z).im)
    (hder : ∀ x : ℝ, (deriv Φ x).im = 0 ∧ 0 < (deriv Φ x).re)
    (hq : ∀ z ∈ Str p, ∀ w ∈ Str p, cexp (2 * π * I * Φ z) = cexp (2 * π * I * Φ w) →
      qq b p z = qq b p w) {z w : ℂ} (hz : z ∈ HE p) (hw : w ∈ HE p) {n : ℕ}
    (h : PH b p Φ w = PH b p Φ z + (n + 1)) : z ∈ GE p ∧ w = ex b z := by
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
  have him : (PH b p Φ w).im = (PH b p Φ z).im := by rw [h]; simp
  rcases lt_trichotomy z.im 0 with a | a | a <;> rcases lt_trichotomy w.im 0 with c | c | c
  · obtain ⟨h1, h2⟩ := step_upper B K hq (conj_mem_HE hz) (conj_mem_HE hw) (by simpa using a)
      (by simpa using c) (n := n) (by rw [PH_conj B K hz, PH_conj B K hw, h]; simp)
    refine ⟨⟨by simpa using h1.1, by simpa using h1.2⟩, ?_⟩
    rw [ex_conj] at h2
    exact (starRingEnd ℂ).injective h2
  · linarith [s2 z hz a, s3 w hw c]
  · linarith [s2 z hz a, s1 w hw c]
  · linarith [s3 z hz a, s2 w hw c]
  · have ez : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using a)
    have ew : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using c)
    rw [PH_eq (by rw [c]; simpa using hd), PH_eq (by rw [a]; simpa using hd)] at h
    have e : ex b z = ((Real.exp (z.re * Real.log b) : ℝ) : ℂ) := by
      conv_lhs => rw [ez, ex_ofReal]
    have h1 : Φ (ex b z) = Φ z + 1 :=
      K.abel z (by rw [a]; simpa using hd) (by rw [e, ofReal_im, abs_zero]; exact hd)
    have h2 : Real.exp (z.re * Real.log b) ≤ w.re := by
      have h3 : (Φ (ex b z)).re ≤ (Φ w).re := by
        rw [h1, h]; simp
      rw [e, ew] at h3
      exact hmono.le_iff_le.1 h3
    have h4 : w.re ≤ ‖p‖ := (re_le_norm w).trans hw.2.1
    have h5 : ‖p‖ ≤ Real.exp (z.re * Real.log b) := by
      rw [norm_p B, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right hz.1 B.L_pos.le
    have h6 : Real.exp (z.re * Real.log b) = ‖p‖ := by linarith
    have h7 : z.re = p.re := by
      rw [norm_p B, Real.exp_eq_exp] at h6
      exact mul_right_cancel₀ B.L_pos.ne' h6
    refine ⟨⟨h7, by rw [a]; simpa using hd⟩, ?_⟩
    calc w = (w.re : ℂ) := ew
      _ = ((Real.exp (z.re * Real.log b) : ℝ) : ℂ) := by
        rw [show w.re = Real.exp (z.re * Real.log b) by linarith]
      _ = ex b z := e.symm
  · linarith [s3 z hz a, s1 w hw c]
  · linarith [s1 z hz a, s2 w hw c]
  · linarith [s1 z hz a, s3 w hw c]
  · exact step_upper B K hq hz hw a c h

/-- If `Im Φ(z)` is big, `z ∈ HE p` is near `p`. -/
lemma near_of_im {Φ : ℂ → ℂ} (K : Kneser b p Φ) {Q : ℂ → Prop} (hQ : ∀ᶠ z in 𝓝[HE p] p, Q z) :
    ∃ M, ∀ z ∈ HE p, M ≤ (PH b p Φ z).im → Q z := by
  have S := sickle_ex B
  have A := PH_isAbel B K
  set l : Filter ℂ := comap (fun z => (PH b p Φ z).im) atTop ⊓ 𝓟 (HE p) with hl
  have h1 : l ≤ 𝓝 p := by
    refine S.compact.le_nhds_of_unique_clusterPt ?_ ?_
    · exact mem_inf_of_right (mem_principal.2 fun z hz => Or.inr (Or.inr hz))
    · intro x hx hcl
      by_contra hne
      have key : ∀ᶠ z in 𝓝[HE p] x, (PH b p Φ z).im < (PH b p Φ x).im + 1 ∨ (PH b p Φ z).im < 0 := by
        rcases hx with h | h | h
        · exact absurd h hne
        · rw [h]
          filter_upwards [A.bot.eventually_lt_atBot 0] with z hz using Or.inr hz
        · have := (continuous_im.continuousAt.comp (A.an x h).continuousAt).eventually
            (gt_mem_nhds (lt_add_one _))
          exact (this.filter_mono nhdsWithin_le_nhds).mono fun z hz => Or.inl hz
      rw [eventually_nhdsWithin_iff] at key
      have h2 : ∀ᶠ z in l, max ((PH b p Φ x).im + 1) 0 ≤ (PH b p Φ z).im ∧ z ∈ HE p :=
        Filter.Eventually.and ((tendsto_comap.eventually_ge_atTop _).filter_mono inf_le_left)
          (mem_inf_of_right (mem_principal_self _))
      obtain ⟨z, c3, c1, c2⟩ := ((hcl.frequently key).and_eventually h2).exists
      rcases c3 c2 with c4 | c4
      · linarith [le_max_left ((PH b p Φ x).im + 1) 0]
      · linarith [le_max_right ((PH b p Φ x).im + 1) 0]
  have h2 : ∀ᶠ z in l, Q z := by
    have : l ≤ 𝓝[HE p] p := le_inf h1 inf_le_right
    exact this hQ
  rw [hl, eventually_inf_principal, eventually_comap] at h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  exact ⟨M, fun z hz h => hM _ h z rfl hz⟩

end
end InfMat
