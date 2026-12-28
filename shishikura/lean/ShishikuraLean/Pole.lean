import ShishikuraLean.Ends

/-!
# A solution with one simple pole

For each `w₀` there is a solution of the Beltrami equation with period `1` on the complement of
`w₀ + ℤ` that has a simple pole at `w₀` and limits at both ends of the cylinder.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

variable {μ : ℂ → ℂ} {k : ℝ}

/-- The complement of `w₀ + ℤ`. -/
def Off (w₀ : ℂ) : Set ℂ := {w | ∀ n : ℤ, w ≠ w₀ + n}

lemma isOpen_Off (w₀ : ℂ) : IsOpen (Off w₀) := by
  have : Off w₀ = (fun w => w - w₀) ⁻¹' (Set.range ((↑) : ℤ → ℂ))ᶜ := by
    ext w
    simp only [Off, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_range, not_exists]
    exact forall_congr' fun n => not_congr ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [this]
  exact isOpen_compl_range_intCast.preimage (by fun_prop)

lemma Off_add_int {w₀ w : ℂ} (m : ℤ) : w + m ∈ Off w₀ ↔ w ∈ Off w₀ := by
  constructor
  · intro h n hn; apply h (n + m); rw [hn]; push_cast; ring
  · intro h n hn; apply h (n - m); push_cast; linear_combination hn

lemma Off_add_one {w₀ w : ℂ} : w + 1 ∈ Off w₀ ↔ w ∈ Off w₀ := by
  simpa using Off_add_int (w₀ := w₀) (w := w) 1

lemma Off_symm {w₀ w : ℂ} (h : w ∈ Off w₀) : w₀ ∈ Off w := fun n hn => by
  apply h (-n); rw [hn]; push_cast; ring

lemma isPreconnected_compl_countable {s : Set ℂ} (hs : s.Countable) : IsPreconnected sᶜ :=
  (hs.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected

lemma isPreconnected_Off (w₀ : ℂ) : IsPreconnected (Off w₀) := by
  have : Off w₀ = (Set.range fun n : ℤ => w₀ + n)ᶜ := by
    ext w; simp [Off, eq_comm]
  rw [this]
  exact isPreconnected_compl_countable (Set.countable_range _)

lemma continuousOn_wirtinger {q : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q O) :
    ContinuousOn (Dw q) O ∧ ContinuousOn (Db q) O := by
  have h := hq.continuousOn_fderiv_of_isOpen hO (by simp)
  have h1 := fun v : ℂ => h.clm_apply (continuousOn_const (c := v))
  exact ⟨((h1 1).sub (continuousOn_const.mul (h1 I))).div_const 2,
    ((h1 1).add (continuousOn_const.mul (h1 I))).div_const 2⟩

lemma weight_cosh {ε : ℝ} (hε : 0 ≤ ε) : Weight ε (fun y => Real.cosh (ε * y)) := by
  refine ⟨by fun_prop, fun y => Real.cosh_pos _, fun y => ?_⟩
  have h : HasDerivAt (fun y => Real.cosh (ε * y)) (Real.sinh (ε * y) * (ε * 1)) y :=
    ((hasDerivAt_id y).const_mul ε).cosh
  rw [h.deriv, abs_mul, mul_one, abs_of_nonneg hε, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hε
  exact abs_le.2 ⟨by have := Real.neg_sinh_lt_cosh (ε * y); linarith, (Real.sinh_lt_cosh _).le⟩

lemma exists_consts (h0 : 0 ≤ k) (h1 : k < 1) : ∃ κ ε : ℝ, 0 ≤ κ ∧ 0 < ε ∧ ε < 1 ∧
    1 + ε ≤ κ ^ 2 * (1 - ε) ∧ k * κ < 1 := by
  have hp : 0 < 1 + k := by linarith
  have hκ : 1 < 2 / (1 + k) := by rw [lt_div_iff₀ hp]; linarith
  set κ := 2 / (1 + k) with hκd
  have h2 : 0 < κ ^ 2 + 1 := by positivity
  refine ⟨κ, (κ ^ 2 - 1) / (κ ^ 2 + 1), by linarith, div_pos (by nlinarith) h2, ?_, ?_, ?_⟩
  · rw [div_lt_one h2]; linarith
  · apply le_of_eq; field_simp; ring
  · rw [hκd, mul_div_assoc', div_lt_one hp]; linarith

lemma periodize_add_one (χ : ℂ → ℂ) (w : ℂ) : periodize χ (w + 1) = periodize χ w := by
  unfold periodize
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun n : ℤ => χ (w + n))]
  congr 1; ext n
  simp only [Equiv.coe_addRight]; push_cast; congr 1; ring

/-- The singular part. -/
lemma Beltrami.exists_sing (B : Beltrami μ k) (w₀ : ℂ) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (σ : ℂ → ℂ) (V : Set ℂ) (N : ℝ), IsChart μ e ∧
      IsOpen V ∧ w₀ ∈ V ∧ V ⊆ e.source ∧ (∀ w, σ (w + 1) = σ w) ∧
      ContDiffOn ℝ ∞ σ (Off w₀) ∧ (∀ w ∈ V, σ w = (e w - e w₀)⁻¹) ∧
      (∀ w ∈ V, w ≠ w₀ → w ∈ Off w₀) ∧ ∀ w : ℂ, N < |w.im| → σ w = 0 := by
  obtain ⟨e, he, hz, hsub⟩ := B.exists_chart w₀ (ball_mem_nhds w₀ (by norm_num : (0:ℝ) < 1 / 4))
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (e.open_source.mem_nhds hz)
  let θ : ContDiffBump w₀ := ⟨r / 2, r, by linarith, by linarith⟩
  set s : ℂ → ℂ := fun w => (θ w : ℂ) * (e w - e w₀)⁻¹ with hs
  have hs0 : ∀ w, w ∉ closedBall w₀ r → s w = 0 := by
    intro w hw
    have : θ w = 0 := by
      by_contra h
      have h1 := subset_tsupport _ (Function.mem_support.2 h)
      rw [θ.tsupport_eq] at h1
      exact hw h1
    simp [hs, this]
  have hs4 : ∀ w, s w ≠ 0 → ‖w - w₀‖ < 1 / 4 := fun w hw => by
    by_contra h
    exact hw (hs0 w fun h1 => h (by simpa [dist_eq_norm] using hsub (hrs h1)))
  have hssm : ∀ w, w ≠ w₀ → ContDiffAt ℝ ∞ s w := by
    intro w hw
    by_cases h : w ∈ closedBall w₀ r
    · have h1 : e w - e w₀ ≠ 0 := sub_ne_zero.2 fun h2 => hw (e.injOn (hrs h) hz h2)
      exact (ofRealCLM.contDiff.contDiffAt.comp w θ.contDiff.contDiffAt).mul
        (((he.isSol.contDiffAt e.open_source (hrs h)).sub contDiffAt_const).inv h1)
    · have : s =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz using hs0 z hz
      exact contDiffAt_const.congr_of_eventuallyEq this
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ w : ℂ, s w ≠ 0 → |w.re| < M := by
    refine ⟨⌈‖w₀‖ + 1⌉, fun w hw => ?_⟩
    have h1 := hs4 w hw
    have h2 := Int.le_ceil (‖w₀‖ + 1)
    have h3 := abs_re_le_norm w
    have h4 := norm_le_norm_add_norm_sub' w w₀
    linarith
  have hint : ∀ n : ℤ, n ≠ 0 → (1:ℝ) ≤ ‖(n : ℂ)‖ := fun n hn => by
    rw [norm_intCast]; exact_mod_cast Int.one_le_abs hn
  have hrr : ∀ w ∈ ball w₀ (r / 2), ‖w - w₀‖ < 1 / 4 := fun w hw => by
    simpa [dist_eq_norm] using hsub (hrs (ball_subset_closedBall
      (ball_subset_ball (by linarith) hw)))
  refine ⟨e, periodize s, ball w₀ (r / 2), |w₀.im| + 1, he, isOpen_ball,
    mem_ball_self (by linarith), fun w hw => hrs (ball_subset_closedBall
      (ball_subset_ball (by linarith) hw)), periodize_add_one s, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hK : |w.re| < ((⌈|w.re|⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [Int.le_ceil |w.re|]
    refine (ContDiffAt.congr_of_eventuallyEq ?_ (eventually_periodize hM _ hK)).contDiffWithinAt
    refine ContDiffAt.sum fun n _ => ?_
    refine ContDiffAt.comp w (hssm _ fun h => hw (-n) ?_)
      (contDiff_id.add contDiff_const).contDiffAt
    rw [← h]; push_cast; ring
  · intro w hw
    have h1 : periodize s w = s (w + (0:ℤ)) := by
      refine finsum_eq_single _ 0 fun n hn => ?_
      by_contra h
      have h2 := hs4 _ h
      have h3 := hrr w hw
      have h4 := hint n hn
      have h5 : ‖(n : ℂ)‖ ≤ ‖w + n - w₀‖ + ‖w - w₀‖ := by
        calc ‖(n : ℂ)‖ = ‖(w + n - w₀) - (w - w₀)‖ := by congr 1; ring
          _ ≤ _ := norm_sub_le _ _
      linarith
    have h2 : θ w = 1 := θ.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [h1]; simp [hs, h2]
  · intro w hw hne n hn
    have h3 := hrr w hw
    rw [hn, add_sub_cancel_left] at h3
    have h0 : n ≠ 0 := fun h => hne (by rw [hn, h]; simp)
    linarith [hint n h0]
  · intro w hw
    unfold periodize
    rw [← finsum_zero (α := ℤ)]
    congr 1; ext n
    by_contra h
    have h1 := (abs_im_le_norm _).trans_lt (hs4 _ h)
    have h2 : (w + n - w₀).im = w.im - w₀.im := by simp
    rw [h2] at h1
    have := abs_sub_abs_le_abs_sub w.im w₀.im
    linarith

/-- A solution with a simple pole at `w₀` and limits at both ends. -/
structure IsPole (μ : ℂ → ℂ) (w₀ : ℂ) (P : ℂ → ℂ) : Prop where
  per : ∀ w, P (w + 1) = P w
  sol : IsSol μ P (Off w₀)
  pole : ∃ (e : OpenPartialHomeomorph ℂ ℂ) (V : Set ℂ) (u : ℂ → ℂ), IsChart μ e ∧ IsOpen V ∧
    w₀ ∈ V ∧ V ⊆ e.source ∧ IsSol μ u V ∧ (∀ w ∈ V, w ≠ w₀ → w ∈ Off w₀) ∧
    ∀ w ∈ V, P w = (e w - e w₀)⁻¹ + u w
  top : ∃ A, ∀ δ > 0, ∃ Y : ℝ, ∀ w : ℂ, Y ≤ w.im → ‖P w - A‖ < δ
  bot : ∃ A, ∀ δ > 0, ∃ Y : ℝ, ∀ w : ℂ, w.im ≤ -Y → ‖P w - A‖ < δ

theorem Beltrami.exists_pole (B : Beltrami μ k) (w₀ : ℂ) : ∃ P, IsPole μ w₀ P := by
  classical
  obtain ⟨e, σ, V, N, he, hV, hwV, hVe, hσp, hσs, hσV, hVO, hσN⟩ := B.exists_sing w₀
  obtain ⟨κ, ε, hκ, hε0, hε1, hκε, hkκ⟩ := exists_consts B.k_nonneg B.k_lt
  have hD : ∀ w, Dw σ (w + 1) = Dw σ w ∧ Db σ (w + 1) = Db σ w := per_D hσp
  set f : ℂ → ℂ := fun w => if w ∈ Off w₀ then -(Db σ w - μ w * Dw σ w) else 0 with hf
  have hfp : ∀ w, f (w + 1) = f w := by
    intro w
    simp only [hf, Off_add_one, (hD w).1, (hD w).2, B.per]
  -- `f` vanishes near `w₀`
  have hfV : ∀ w ∈ V, f w = 0 := by
    intro w hw
    by_cases h : w ∈ Off w₀
    · have hne : w ≠ w₀ := fun h1 => h 0 (by simp [h1])
      have h1 : e w - e w₀ ≠ 0 := sub_ne_zero.2 fun h2 => hne (e.injOn (hVe hw) (hVe hwV) h2)
      have h2 : IsSol μ (fun w => (e w - e w₀)⁻¹) (V \ {w₀}) :=
        ((he.isSol.sub_const e.open_source (e w₀)).mono (diff_subset.trans hVe)).inv
          (hV.sdiff isClosed_singleton) fun z hz =>
          sub_ne_zero.2 fun h3 => hz.2 (e.injOn (hVe hz.1) (hVe hwV) h3)
      have h3 : σ =ᶠ[𝓝 w] fun w => (e w - e w₀)⁻¹ := by
        filter_upwards [hV.mem_nhds hw] with z hz using hσV z hz
      simp only [hf, ite_eq_left h]
      rw [Dw_congr h3, Db_congr h3, h2.eq w ⟨hw, hne⟩]; ring
    · simp only [hf, ite_eq_right h]
  have hfl : ∀ z, ∃ O, IsOpen O ∧ z ∈ O ∧ ∃ q : ℂ → ℂ, ContDiffOn ℝ ∞ q O ∧
      ∀ w ∈ O, Db q w - μ w * Dw q w = f w := by
    intro z
    by_cases hz : z ∈ Off w₀
    · refine ⟨Off w₀, isOpen_Off w₀, hz, fun w => (-1) * σ w, contDiffOn_const.mul hσs,
        fun w hw => ?_⟩
      have h1 := wirtinger_const_mul (-1)
        ((hσs.contDiffAt ((isOpen_Off w₀).mem_nhds hw)).differentiableAt (by simp))
      rw [h1.1, h1.2]
      simp only [hf, ite_eq_left hw]; ring
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, z = w₀ + n := by
        simpa [Off] using hz
      refine ⟨(fun w => w + ((-n : ℤ) : ℂ)) ⁻¹' V, hV.preimage (by fun_prop), ?_, fun _ => 0,
        contDiffOn_const, fun w hw => ?_⟩
      · rw [mem_preimage, hn]; push_cast; simpa using hwV
      · rw [(wirtinger_const 0 w).1, (wirtinger_const 0 w).2, ← per_int hfp w (-n), hfV _ hw]
        simp
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨O, hO, hz, q, hq, hqe⟩ := hfl z
    obtain ⟨c1, c2⟩ := continuousOn_wirtinger hO hq
    exact ((c2.sub (B.cont.continuousOn.mul c1)).congr fun w hw => (hqe w hw).symm).continuousAt
      (hO.mem_nhds hz)
  have hσ0 : ∀ w : ℂ, N < |w.im| → σ =ᶠ[𝓝 w] fun _ => 0 := by
    intro w hw
    have : IsOpen {w : ℂ | N < |w.im|} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [this.mem_nhds hw] with z hz using hσN z hz
  have hfN : ∀ w : ℂ, N < |w.im| → f w = 0 := by
    intro w hw
    simp only [hf, Dw_congr (hσ0 w hw), Db_congr (hσ0 w hw), (wirtinger_const 0 w).1,
      (wirtinger_const 0 w).2]
    simp
  have W := weight_cosh hε0.le
  obtain ⟨u, hu, hup, hue, huE⟩ := regular B W hκ hε1 hκε hkκ hfp (memLp_nu W hfc hfN) hfl
  have hud := hu.differentiable (by simp)
  refine ⟨fun w => σ w + u w, fun w => by simp only [hσp, hup], ⟨hσs.add hu.contDiffOn, ?_⟩,
    ⟨e, V, u, he, hV, hwV, hVe, ⟨hu.contDiffOn, fun w hw => ?_⟩, hVO, fun w hw => ?_⟩, ?_, ?_⟩
  · intro w hw
    have h1 := wirtinger_add
      ((hσs.contDiffAt ((isOpen_Off w₀).mem_nhds hw)).differentiableAt (by simp)) (hud w)
    rw [h1.1, h1.2, hue w]
    simp only [hf, ite_eq_left hw]; ring
  · rw [hue w, hfV w hw, add_zero]
  · simp only [hσV w hw]
  · obtain ⟨A, hA⟩ := B.limit_top hu hup (N := N) (fun w hw => by
      rw [hue w, hfN w (hw.trans_le (le_abs_self _)), add_zero]) hε0 huE
    refine ⟨A, fun δ hδ => ?_⟩
    obtain ⟨Y, hY⟩ := hA δ hδ
    refine ⟨max Y (N + 1), fun w hw => ?_⟩
    have h1 : N < w.im := by linarith [(le_max_right Y (N + 1)).trans hw]
    simp only [hσN w (h1.trans_le (le_abs_self _)), zero_add]
    exact hY w ((le_max_left _ _).trans hw)
  · obtain ⟨A, hA⟩ := B.limit_bot hu hup (N := N) (fun w hw => by
      rw [hue w, hfN w (by linarith [neg_abs_le w.im]), add_zero]) hε0 huE
    refine ⟨A, fun δ hδ => ?_⟩
    obtain ⟨Y, hY⟩ := hA δ hδ
    refine ⟨max Y (N + 1), fun w hw => ?_⟩
    have h1 : N < -w.im := by linarith [le_max_right Y (N + 1)]
    simp only [hσN w (h1.trans_le (neg_le_abs _)), zero_add]
    exact hY w (by linarith [le_max_left Y (N + 1)])

end Shishikura
