import ShishikuraLean.Inj
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# The global solution

For each Beltrami coefficient `μ` on the cylinder there is a homeomorphism `Ψ : ℂ → ℂ` that solves
the Beltrami equation and satisfies `Ψ (w + 1) = Ψ w + 1`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory Bornology
open scoped ContDiff Real

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

/-! ### Topology on the cylinder -/

lemma closed_aux {G : ℂ → ℂ} (hG : Continuous G) (hp : ∀ w, G (w + 1) = G w) {c : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 c) (h1 : ∀ᶠ w in endTop, G w ∉ U) (h2 : ∀ᶠ w in endBot, G w ∉ U)
    (hc : c ∈ closure (range G)) : c ∈ range G := by
  obtain ⟨Y, hY⟩ := eventually_endTop.1 h1
  obtain ⟨Z, hZ⟩ := eventually_endBot.1 h2
  set T := G '' (Icc (0:ℝ) 1 ×ℂ Icc Z Y) with hT
  have hTc : IsClosed T :=
    ((isCompact_Icc.reProdIm isCompact_Icc).image hG).isClosed
  have h3 : c ∈ T := by
    rw [← hTc.closure_eq]
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨_, ⟨hv, hu⟩, w, rfl⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem hV hU)
    refine ⟨G w, hv, fold w, ?_, per_fold hp w⟩
    rw [mem_reProdIm, fold_im]
    refine ⟨⟨(fold_mem w).1, (fold_mem w).2.le⟩, ?_, ?_⟩
    · by_contra h; exact hZ w (not_le.1 h).le hu
    · by_contra h; exact hY w (not_le.1 h).le hu
  exact image_subset_range _ _ h3

lemma Beltrami.isOpenMap (B : Beltrami μ k) {G : ℂ → ℂ} (hs : IsSol μ G univ)
    (hn : ¬ ∃ c, ∀ w, G w = c) : IsOpenMap G := by
  refine IsOpenMap.of_nhds_le fun z => ?_
  refine (B.open_or_const hs isOpen_univ (mem_univ z)).resolve_left fun h => hn ⟨G z, fun w => ?_⟩
  exact B.identity hs isOpen_univ isPreconnected_univ (mem_univ z) h w (mem_univ w)

lemma compl_zero_preconnected : IsPreconnected ({0}ᶜ : Set ℂ) :=
  isPreconnected_compl_countable (countable_singleton 0)

/-- A nonvanishing solution that tends to `0` and `∞` at the ends takes each value `≠ 0`. -/
lemma Beltrami.surj_punctured (B : Beltrami μ k) {G : ℂ → ℂ} (hs : IsSol μ G univ)
    (hp : ∀ w, G (w + 1) = G w) (h0 : ∀ w, G w ≠ 0) (ht : Tendsto G endTop (𝓝 0))
    (hb : Tendsto G endBot (cobounded ℂ)) {c : ℂ} (hc : c ≠ 0) : ∃ w, G w = c := by
  have hG : Continuous G := (contDiffOn_univ.1 hs.smooth).continuous
  have hn : ¬ ∃ c, ∀ w, G w = c := by
    rintro ⟨c, h⟩
    have h1 : Tendsto G endTop (𝓝 c) := by
      exact tendsto_const_nhds.congr fun w => (h w).symm
    exact h0 0 ((h 0).trans (tendsto_nhds_unique h1 ht))
  have ho := (B.isOpenMap hs hn).isOpen_range
  have h1 : ({0}ᶜ : Set ℂ) ⊆ range G := by
    refine compl_zero_preconnected.subset_of_closure_inter_subset ho
      ⟨G 0, h0 0, mem_range_self 0⟩ fun d hd => ?_
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd.2
    have hU : ball d (‖d‖ / 2) ∈ 𝓝 d := ball_mem_nhds _ (by linarith)
    refine closed_aux hG hp hU ?_ ?_ hd.1
    · filter_upwards [ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; linarith :
        ‖(0:ℂ)‖ < ‖d‖ / 2))] with w hw hw'
      rw [mem_ball, dist_comm, dist_eq_norm] at hw'
      have := norm_sub_norm_le d (G w)
      linarith
    · filter_upwards [(tendsto_norm_cobounded_atTop.comp hb).eventually_gt_atTop (2 * ‖d‖)]
        with w hw hw'
      rw [mem_ball, dist_eq_norm] at hw'
      have := norm_sub_norm_le (G w) d
      simp only [Function.comp_apply] at hw
      linarith
  exact h1 hc

/-- A nonconstant solution that tends to `∞` at both ends takes each value. -/
lemma Beltrami.surj_plane (B : Beltrami μ k) {G : ℂ → ℂ} (hs : IsSol μ G univ)
    (hp : ∀ w, G (w + 1) = G w) (hn : ¬ ∃ c, ∀ w, G w = c) (ht : Tendsto G endTop (cobounded ℂ))
    (hb : Tendsto G endBot (cobounded ℂ)) (c : ℂ) : ∃ w, G w = c := by
  have hG : Continuous G := (contDiffOn_univ.1 hs.smooth).continuous
  have ho := (B.isOpenMap hs hn).isOpen_range
  have h1 : (univ : Set ℂ) ⊆ range G := by
    refine isPreconnected_univ.subset_of_closure_inter_subset ho
      ⟨G 0, mem_univ _, mem_range_self 0⟩ fun d hd => ?_
    have key : ∀ l : Filter ℂ, Tendsto G l (cobounded ℂ) → ∀ᶠ w in l, G w ∉ ball d 1 := by
      intro l hl
      filter_upwards [(tendsto_norm_cobounded_atTop.comp hl).eventually_gt_atTop (‖d‖ + 1)]
        with w hw hw'
      rw [mem_ball, dist_eq_norm] at hw'
      have := norm_sub_norm_le (G w) d
      simp only [Function.comp_apply] at hw
      linarith
    exact closed_aux hG hp (ball_mem_nhds d one_pos) (key _ ht) (key _ hb) hd.1
  exact h1 (mem_univ c)

lemma isSimplyConnected_plane : IsSimplyConnected (univ : Set ℂ) := by
  have : ContractibleSpace (univ : Set ℂ) :=
    (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
  exact (inferInstance : SimplyConnectedSpace (univ : Set ℂ))

/-- A continuous logarithm on the plane. -/
lemma exists_log {J : ℂ → ℂ} (hJ : Continuous J) (h0 : ∀ z, J z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, exp (L z) = J z := by
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℂ))
    isSimplyConnected_plane isOpen_univ hJ.continuousOn (by simp [h0])
  exact ⟨L, continuousOn_univ.1 hL, fun z => he (mem_univ z)⟩

/-- Continuous integer-valued functions on the plane are constant. -/
lemma const_int {g : ℂ → ℂ} (hg : Continuous g) (h : ∀ w, ∃ n : ℤ, g w = n) (w : ℂ) :
    g w = g 0 := by
  choose n hn using h
  have h1 : Continuous n := by
    rw [isClosedEmbedding_intCast.isInducing.continuous_iff]
    exact hg.congr hn
  have h2 : n w = n 0 := h1.isConst_of_preconnectedSpace w 0
  rw [hn, hn 0, h2]

/-! ### The limits are omitted and different -/

/-- The limit at an end is not a value. -/
lemma IsPole.omit {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) (B : Beltrami μ k) {l : Filter ℂ}
    [NeBot l] (hl : ∀ R : ℝ, ∀ᶠ w in l, R < |w.im|) (hO : ∀ᶠ w in l, w ∈ Off w₀) {A : ℂ}
    (hA : Tendsto P l (𝓝 A)) {w₁ : ℂ} (hw : w₁ ∈ Off w₀) : P w₁ ≠ A := by
  intro heq
  rcases B.open_or_const h.sol (isOpen_Off _) hw with h1 | h1
  · exact h.not_const (B.identity h.sol (isOpen_Off _) (isPreconnected_Off _) hw h1)
  · have h2 : IsOpen {w : ℂ | |w.im| < |w₁.im| + 1} := isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : P '' (Off w₀ ∩ {w : ℂ | |w.im| < |w₁.im| + 1}) ∈ 𝓝 A := by
      rw [← heq]
      exact h1 (image_mem_map (inter_mem ((isOpen_Off _).mem_nhds hw)
        (h2.mem_nhds (by simp))))
    obtain ⟨w, ⟨⟨z, ⟨hz, hz'⟩, hzw⟩, hw1⟩, hw2⟩ :=
      ((hA.eventually h3).and (hl (|w₁.im| + 1)) |>.and hO).exists
    refine h.ne B hz hw2 (fun n hn => ?_) hzw.symm
    rw [hn] at hw1
    simp only [add_im, intCast_im, add_zero] at hw1
    exact absurd hz' (not_lt.2 hw1.le)

lemma endTop_im (R : ℝ) : ∀ᶠ w in endTop, R < |w.im| :=
  eventually_endTop.2 ⟨R + 1, fun w hw => by linarith [le_abs_self w.im]⟩

lemma endBot_im (R : ℝ) : ∀ᶠ w in endBot, R < |w.im| :=
  eventually_endBot.2 ⟨-(R + 1), fun w hw => by linarith [neg_abs_le w.im]⟩

lemma not_Off {w w' : ℂ} (h : w ∉ Off w') : ∃ n : ℤ, w = w' + n := by simpa [Off] using h

/-- No periodic solution is injective on the cylinder and tends to `∞` at both ends:
the cylinder is not simply connected. -/
lemma Beltrami.no_plane (B : Beltrami μ k) {Q : ℂ → ℂ} (hs : IsSol μ Q univ)
    (hp : ∀ w, Q (w + 1) = Q w) (hi : ∀ w w', Q w = Q w' → ∃ n : ℤ, w = w' + n)
    (ht : Tendsto Q endTop (cobounded ℂ)) (hb : Tendsto Q endBot (cobounded ℂ)) : False := by
  have hQ : Continuous Q := (contDiffOn_univ.1 hs.smooth).continuous
  have hn : ¬ ∃ c, ∀ w, Q w = c := by
    rintro ⟨c, h⟩
    obtain ⟨n, hn⟩ := hi I 0 (by rw [h, h])
    have := congrArg im hn
    simp at this
  have hsurj : Function.Surjective Q := B.surj_plane hs hp hn ht hb
  have hq := (B.isOpenMap hs hn).isQuotientMap hQ hsurj
  choose R hR using hsurj
  have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hJ : ∀ w, exp (2 * π * I * R (Q w)) = exp (2 * π * I * w) := by
    intro w
    obtain ⟨n, hn⟩ := hi _ _ (hR (Q w))
    rw [hn, exp_eq_exp_iff_exists_int]
    exact ⟨n, by ring⟩
  have hJc : Continuous fun z => exp (2 * π * I * R z) := by
    rw [hq.continuous_iff]
    exact (by fun_prop : Continuous fun w : ℂ => exp (2 * π * I * w)).congr fun w => (hJ w).symm
  obtain ⟨L, hL, hLe⟩ := exists_log hJc fun z => exp_ne_zero _
  have h1 := const_int (g := fun w => L (Q w) / (2 * π * I) - w)
    (((hL.comp hQ).div_const _).sub continuous_id) (fun w => by
      have h2 := (hLe (Q w)).trans (hJ w)
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
      refine ⟨n, ?_⟩
      rw [hn]; field_simp; ring) 1
  have h2 : Q 1 = Q 0 := by simpa using hp 0
  simp only [h2] at h1
  have h3 : (1:ℂ) = 0 := by linear_combination -h1
  exact one_ne_zero h3

open Classical in
/-- A Möbius transform of a solution with a pole, as a solution on the plane. -/
lemma IsPole.moebius {w₀ : ℂ} {P : ℂ → ℂ} (h : IsPole μ w₀ P) (B : Beltrami μ k) {C : ℂ}
    (hC : ∀ w ∈ Off w₀, P w ≠ C) (a b : ℂ) (hb : b ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ w, G (w + 1) = G w) ∧ IsSol μ G univ ∧
      (∀ w ∈ Off w₀, G w = a + b * (P w - C)⁻¹) ∧ (∀ w, w ∉ Off w₀ → G w = a) ∧
      ∀ w w', G w = G w' → ∃ n : ℤ, w = w' + n := by
  set g : ℂ → ℂ := fun w => a + b * (P w - C)⁻¹ with hg
  have hs : IsSol μ g (univ ∩ Off w₀) := by
    rw [univ_inter]
    exact (isSol_const a _).add ((isSol_const b _).mul
      ((h.sol.sub_const (isOpen_Off _) C).inv (isOpen_Off _) fun w hw => sub_ne_zero.2 (hC w hw))
      (isOpen_Off _)) (isOpen_Off _)
  have hd : Tendsto g (𝓝[≠] w₀) (𝓝 a) := by
    have h1 : Tendsto (fun w => P w - C) (𝓝[≠] w₀) (cobounded ℂ) := by
      exact (tendsto_sub_const_cobounded C).comp h.tendsto_pole
    have h2 := (tendsto_inv₀_cobounded.comp h1).const_mul b |>.const_add a
    simpa using h2
  obtain ⟨p, s⟩ := B.fill isOpen_univ (fun w => by simp) (mem_univ w₀)
    (fun w => by simp only [hg, h.per]) hs hd
  set G : ℂ → ℂ := fun w => if w ∈ Off w₀ then g w else a with hG
  have e1 : ∀ w ∈ Off w₀, G w = g w := fun w hw => ite_eq_left hw
  have e2 : ∀ w, w ∉ Off w₀ → G w = a := fun w hw => ite_eq_right hw
  refine ⟨G, p, s, e1, e2, fun w w' heq => ?_⟩
  have h0 : ∀ w ∈ Off w₀, b * (P w - C)⁻¹ ≠ 0 := fun w hw =>
    mul_ne_zero hb (inv_ne_zero (sub_ne_zero.2 (hC w hw)))
  by_cases hw : w ∈ Off w₀ <;> by_cases hw' : w' ∈ Off w₀
  · simp only [e1 w hw, e1 w' hw', hg, add_right_inj] at heq
    have h3 := sub_left_inj.1 (inv_injective (mul_left_cancel₀ hb heq))
    by_contra hne
    exact h.ne B hw' hw (not_not.1 fun h4 => hne (not_Off h4)) h3
  · simp only [e1 w hw, e2 w' hw', hg, add_eq_left] at heq
    exact absurd heq (h0 w hw)
  · simp only [e2 w hw, e1 w' hw', hg] at heq
    exact absurd (by linear_combination -heq) (h0 w' hw')
  · obtain ⟨n, hn⟩ := not_Off hw
    obtain ⟨m, hm⟩ := not_Off hw'
    exact ⟨n - m, by rw [hn, hm]; push_cast; ring⟩

/-- An isomorphism of the cylinder with `ℂ \ {0}`. -/
theorem Beltrami.exists_punctured (B : Beltrami μ k) :
    ∃ Y : ℂ → ℂ, (∀ w, Y (w + 1) = Y w) ∧ IsSol μ Y univ ∧ (∀ w, Y w ≠ 0) ∧
      (∀ w w', Y w = Y w' → ∃ n : ℤ, w = w' + n) ∧ Tendsto Y endTop (𝓝 0) ∧
      Tendsto Y endBot (cobounded ℂ) := by
  obtain ⟨P, h⟩ := B.exists_pole 0
  obtain ⟨A, hA⟩ := h.tendsto_top
  obtain ⟨C, hC⟩ := h.tendsto_bot
  have oA : ∀ w ∈ Off 0, P w ≠ A := fun w hw => h.omit B endTop_im (endTop_Off 0) hA hw
  have oC : ∀ w ∈ Off 0, P w ≠ C := fun w hw => h.omit B endBot_im (endBot_Off 0) hC hw
  have hinf : ∀ (l : Filter ℂ) (D a b : ℂ), b ≠ 0 → Tendsto P l (𝓝 D) → (∀ᶠ w in l, w ∈ Off 0) →
      (∀ w ∈ Off 0, P w ≠ D) → Tendsto (fun w => a + b * (P w - D)⁻¹) l (cobounded ℂ) := by
    intro l D a b hb hl hO hD
    have h1 : Tendsto (fun w => P w - D) l (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hl.sub_const D, ?_⟩
      filter_upwards [hO] with w hw using sub_ne_zero.2 (hD w hw)
    exact (tendsto_const_add_cobounded a).comp
      ((tendsto_mul_left_cobounded hb).comp (tendsto_inv₀_nhdsNE_zero.comp h1))
  have hAC : A ≠ C := by
    rintro rfl
    obtain ⟨G, g1, g2, g3, -, g5⟩ := h.moebius B oA 0 1 one_ne_zero
    refine B.no_plane g2 g1 g5 ?_ ?_
    · refine (hinf _ A 0 1 one_ne_zero hA (endTop_Off 0) oA).congr' ?_
      filter_upwards [endTop_Off 0] with w hw using (g3 w hw).symm
    · refine (hinf _ A 0 1 one_ne_zero hC (endBot_Off 0) oA).congr' ?_
      filter_upwards [endBot_Off 0] with w hw using (g3 w hw).symm
  have hCA : C - A ≠ 0 := sub_ne_zero.2 hAC.symm
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := h.moebius B oC 1 (C - A) hCA
  have hv : ∀ w, P w ≠ C → 1 + (C - A) * (P w - C)⁻¹ = (P w - A) * (P w - C)⁻¹ := by
    intro w hw
    have := sub_ne_zero.2 hw
    field_simp; ring
  refine ⟨G, g1, g2, fun w => ?_, g5, ?_, ?_⟩
  · by_cases hw : w ∈ Off 0
    · rw [g3 w hw, hv w (oC w hw)]
      exact mul_ne_zero (sub_ne_zero.2 (oA w hw)) (inv_ne_zero (sub_ne_zero.2 (oC w hw)))
    · rw [g4 w hw]; exact one_ne_zero
  · have h1 : Tendsto (fun w => (P w - A) * (P w - C)⁻¹) endTop (𝓝 ((A - A) * (A - C)⁻¹)) :=
      (hA.sub_const A).mul ((hA.sub_const C).inv₀ (sub_ne_zero.2 hAC))
    rw [sub_self, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [endTop_Off 0] with w hw
    rw [g3 w hw, hv w (oC w hw)]
  · refine (hinf _ C 1 (C - A) hCA hC (endBot_Off 0) oC).congr' ?_
    filter_upwards [endBot_Off 0] with w hw using (g3 w hw).symm

/-- A continuous logarithm of a solution is a solution. -/
lemma isSol_log {Y L : ℂ → ℂ} (hY : IsSol μ Y univ) (hL : Continuous L)
    (h : ∀ w, exp (L w) = Y w) : IsSol μ L univ := by
  refine isSol_of_local fun z _ => ?_
  have h0 : Y z ≠ 0 := by rw [← h]; exact exp_ne_zero _
  set T : Set ℂ := (fun y => y / Y z) ⁻¹' slitPlane with hT
  have hTo : IsOpen T := isOpen_slitPlane.preimage (by fun_prop)
  have hV : DifferentiableOn ℂ (fun y => Complex.log (y / Y z) + L z) T := fun y hy =>
    (((differentiableAt_id.div_const _).clog hy).add_const _).differentiableWithinAt
  have hs := hY.comp isOpen_univ hTo hV
  set N : Set ℂ := {w | ‖L w - L z‖ < 1} with hN
  have hNo : IsOpen N := isOpen_lt (by fun_prop) (by fun_prop)
  have hYc : Continuous Y := (contDiffOn_univ.1 hY.smooth).continuous
  have hO : IsOpen (univ ∩ Y ⁻¹' T ∩ N) := (isOpen_univ.inter (hTo.preimage hYc)).inter hNo
  refine ⟨_, hO, ⟨⟨mem_univ _, ?_⟩, by simp [hN]⟩,
    (hs.mono inter_subset_left).congr hO fun w hw => ?_⟩
  · simp [hT, h0]
  · have h1 : Y w / Y z = exp (L w - L z) := by rw [exp_sub, h, h]
    have h2 := abs_lt.1 ((abs_im_le_norm (L w - L z)).trans_lt (show ‖L w - L z‖ < (1:ℝ) from hw.2))
    have h3 := Real.pi_gt_three
    simp only [Function.comp_apply, h1]
    rw [Complex.log_exp (by linarith) (by linarith)]; ring

/-- **The global solution of the Beltrami equation on the cylinder.** -/
theorem Beltrami.exists_solution (B : Beltrami μ k) :
    ∃ Ψ : ℂ → ℂ, IsSol μ Ψ univ ∧ Function.Bijective Ψ ∧ IsOpenMap Ψ ∧
      ∀ w, Ψ (w + 1) = Ψ w + 1 := by
  obtain ⟨Y, y1, y2, y3, y4, y5, y6⟩ := B.exists_punctured
  have hYc : Continuous Y := (contDiffOn_univ.1 y2.smooth).continuous
  obtain ⟨L, hL, hLe⟩ := exists_log hYc y3
  have hLs := isSol_log y2 hL hLe
  have hpi : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- the period of the logarithm
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ w, L (w + 1) = L w + m * (2 * π * I) := by
    have h1 : ∀ w, ∃ n : ℤ, (L (w + 1) - L w) / (2 * π * I) = n := fun w => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
        ((hLe (w + 1)).trans ((y1 w).trans (hLe w).symm))
      exact ⟨n, by rw [hn]; field_simp; ring⟩
    obtain ⟨m, hm⟩ := h1 0
    refine ⟨m, fun w => ?_⟩
    have h2 : (L (w + 1) - L w) / (2 * π * I) = (L (0 + 1) - L 0) / (2 * π * I) := const_int (((hL.comp (continuous_id.add continuous_const)).sub hL).div_const
      (2 * π * I)) h1 w
    rw [hm, div_eq_iff hpi] at h2
    linear_combination h2
  have hmi : ∀ (n : ℤ) w, L (w + n) = L w + n * m * (2 * π * I) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro w
      have := hm (w + n)
      push_cast at ih ⊢
      rw [← add_assoc, this, ih]; ring
    | pred n ih =>
      intro w
      have := hm (w + (-(n:ℤ) - 1 : ℤ))
      have e : w + (-(n:ℤ) - 1 : ℤ) + 1 = w + (-(n:ℤ) : ℤ) := by push_cast; ring
      rw [e, ih w] at this
      push_cast at this ⊢
      linear_combination -this
  -- no root of `Y` is periodic
  have hroot : ∀ n : ℕ, 2 ≤ n → ¬ (n : ℤ) ∣ m := by
    rintro n hn ⟨j, hj⟩
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    set Z : ℂ → ℂ := fun w => exp (L w / n) with hZ
    have hZn : ∀ w, Z w ^ n = Y w := fun w => by
      rw [hZ, ← exp_natCast_mul, ← hLe w]; congr 1; field_simp
    have z1 : ∀ w, Z (w + 1) = Z w := fun w => by
      simp only [hZ, hm w]
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨j, by rw [hj]; push_cast; field_simp⟩
    have z2 : IsSol μ Z univ := by
      have := hLs.comp isOpen_univ isOpen_univ (V := fun y => exp (y / n))
        (by fun_prop : Differentiable ℂ fun y : ℂ => exp (y / n)).differentiableOn
      rw [preimage_univ, univ_inter] at this
      exact this
    have hZZ : ∀ w, ‖Z w‖ ^ n = ‖Y w‖ := fun w => by rw [← norm_pow, hZn]
    have z3 : Tendsto Z endTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun δ hδ => ?_
      filter_upwards [y5.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity :
        ‖(0:ℂ)‖ < δ ^ n))] with w hw
      rw [dist_zero_right]
      rw [← hZZ] at hw
      exact lt_of_pow_lt_pow_left₀ n hδ.le hw
    have z4 : Tendsto Z endBot (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_norm_cobounded_atTop.comp y6).eventually_ge_atTop (|b| ^ n)]
        with w hw
      simp only [Function.comp_apply, ← hZZ] at hw
      exact (le_abs_self b).trans (le_of_pow_le_pow_left₀ (by omega) (norm_nonneg _) hw)
    set ζ : ℂ := exp (2 * π * I / n) with hζ
    have hprim := Complex.isPrimitiveRoot_exp n (by omega)
    obtain ⟨w, hw⟩ := B.surj_punctured z2 z1 (fun w => exp_ne_zero _) z3 z4
      (mul_ne_zero (exp_ne_zero (2 * π * I / n)) (exp_ne_zero (L 0 / n)) : ζ * Z 0 ≠ 0)
    have h1 : Y w = Y 0 := by
      rw [← hZn, ← hZn, hw, mul_pow, hζ, hprim.pow_eq_one, one_mul]
    obtain ⟨i, hi⟩ := y4 _ _ h1
    have h2 : Z w = Z 0 := by rw [hi]; exact per_int z1 0 i
    rw [h2] at hw
    have h3 : ζ = 1 := mul_right_cancel₀ (exp_ne_zero _ : Z 0 ≠ 0) (by rw [← hw, one_mul])
    exact hprim.ne_one (by omega) h3
  have hm1 : (m : ℂ) * m = 1 := by
    have h1 : m.natAbs = 1 := by
      by_contra h
      rcases Nat.lt_or_ge 1 m.natAbs with h2 | h2
      · exact hroot _ h2 (Int.natAbs_dvd.2 dvd_rfl)
      · have h3 : m = 0 := by omega
        exact hroot 2 le_rfl (by rw [h3]; exact dvd_zero _)
    have h2 : m * m = 1 := by
      rcases Int.natAbs_eq m with h3 | h3 <;> rw [h3, h1] <;> norm_num
    exact_mod_cast h2
  have hm0 : (m : ℂ) ≠ 0 := fun h => by rw [h] at hm1; simp at hm1
  set Ψ : ℂ → ℂ := fun w => (m / (2 * π * I)) * L w with hΨ
  have hΨs : IsSol μ Ψ univ := (isSol_const _ _).mul hLs isOpen_univ
  have hΨ1 : ∀ w, Ψ (w + 1) = Ψ w + 1 := fun w => by
    simp only [hΨ, hm w]
    have : (m : ℂ) / (2 * π * I) * (L w + m * (2 * π * I)) = m / (2 * π * I) * L w + m * m := by
      field_simp
    rw [this, hm1]
  refine ⟨Ψ, hΨs, ⟨fun w w' h => ?_, fun z => ?_⟩, B.isOpenMap hΨs ?_, hΨ1⟩
  · have h1 : L w = L w' := mul_left_cancel₀ (div_ne_zero hm0 hpi) h
    obtain ⟨n, hn⟩ := y4 w w' (by rw [← hLe, ← hLe, h1])
    rw [hn, hmi] at h1
    have h2 : (n : ℂ) * m * (2 * π * I) = 0 := by linear_combination h1
    have h3 : (n : ℂ) = 0 := by simpa [hm0, hpi] using h2
    rw [hn, h3, add_zero]
  · obtain ⟨w, hw⟩ := B.surj_punctured y2 y1 y3 y5 y6
      (exp_ne_zero (m * (2 * π * I) * z))
    rw [← hLe] at hw
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hw
    refine ⟨w + ((-(n * m) : ℤ) : ℂ), ?_⟩
    simp only [hΨ, hmi, hn]
    push_cast
    field_simp
    linear_combination (z - n * m) * hm1
  · rintro ⟨c, hc⟩
    have := hΨ1 0
    rw [hc, hc] at this
    simp at this

end Shishikura
