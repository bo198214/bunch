import ShishikuraLean.Surf
import ShishikuraLean.Periodic

/-!
# Integration by parts and Weyl's lemma on the glued surface
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff

namespace Shishikura

/-- A cutoff function: `1` near a compact set, with compact support in an open set. -/
lemma exists_cutoff_near {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : ℂ → ℂ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      ∀ z ∈ K, ∀ᶠ w in 𝓝 z, θ w = 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨M, hM, hLM, hMU⟩ := exists_compact_between hL hU hLU
  obtain ⟨f, hf, -, h0, h1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (isOpen_interior (s := M)).isClosed_compl hL.isClosed
    (disjoint_left.2 fun z a b => a (hLM b))
  have hs : tsupport (fun z => ((f z : ℝ) : ℂ)) ⊆ M := by
    refine closure_minimal (fun z hz => ?_) hM.isClosed
    by_contra h
    exact hz (by simp [(h0 z).1 fun h' => h (interior_subset h')])
  refine ⟨fun z => (f z : ℂ), ofRealCLM.contDiff.comp hf,
    hM.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hMU, fun z hz => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKL hz)] with w hw
  simp [(h1 w).1 (interior_subset hw)]

/-- A function that is smooth on an open set is, on a compact part, a smooth function. -/
lemma exists_extend {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {φ : ℂ → ℂ}
    (h : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z) :
    ∃ Q : ℂ → ℂ, ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧ tsupport Q ⊆ U ∧
      (∀ z ∈ K, Q =ᶠ[𝓝 z] φ) ∧ ∀ z, φ z = 0 → Q z = 0 := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_cutoff_near hK hU hKU
  refine ⟨fun z => θ z * φ z, contDiff_iff_contDiffAt.2 fun z => ?_, h2.mul_right,
    (tsupport_mul_subset_left).trans h3, fun z hz => ?_, fun z hz => by simp [hz]⟩
  · by_cases hz : z ∈ tsupport θ
    · exact h1.contDiffAt.mul (h z (h3 hz))
    · have : (fun z => θ z * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
        rw [hw]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [h4 z hz] with w hw
    rw [hw, one_mul]

/-- The exterior product `dφ ∧ dψ`. -/
noncomputable def wed (φ ψ : ℂ → ℂ) (z : ℂ) : ℂ := Dw φ z * Db ψ z - Db φ z * Dw ψ z

lemma wed_symm (φ ψ : ℂ → ℂ) (z : ℂ) : wed φ ψ z = - wed ψ φ z := by simp only [wed]; ring

lemma wed_congr {φ φ' ψ ψ' : ℂ → ℂ} {z : ℂ} (h : φ =ᶠ[𝓝 z] φ') (h' : ψ =ᶠ[𝓝 z] ψ') :
    wed φ ψ z = wed φ' ψ' z := by
  simp only [wed, Dw_congr h, Db_congr h, Dw_congr h', Db_congr h']

lemma wed_zero {φ ψ : ℂ → ℂ} {z c : ℂ} (h : ψ =ᶠ[𝓝 z] fun _ => c) : wed φ ψ z = 0 := by
  simp [wed, Dw_congr h, Db_congr h, wirtinger_const]

lemma wed_zero' {φ ψ : ℂ → ℂ} {z c : ℂ} (h : φ =ᶠ[𝓝 z] fun _ => c) : wed φ ψ z = 0 := by
  rw [wed_symm, wed_zero h, neg_zero]

/-- Integration by parts for a function that is smooth on an open set. -/
lemma ibp_open {φ ψ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hφ : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    ∫ z in U, wed φ ψ z = 0 := by
  obtain ⟨Q, h1, -, -, h4, -⟩ := exists_extend hc.isCompact hU hs hφ
  have h5 : ∀ z, z ∉ tsupport ψ → ∀ f, wed f ψ z = 0 := fun z hz f =>
    wed_zero (notMem_tsupport_iff_eventuallyEq.1 hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => h5 z (fun h => hz (hs h)) φ,
    ← ibp h1 hψ hc]
  congr 1; ext z
  by_cases hz : z ∈ tsupport ψ
  · exact (wed_congr (h4 z hz) EventuallyEq.rfl).symm
  · rw [h5 z hz]; exact (h5 z hz Q).symm

namespace Surf

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ} (S : Surf F p q H V)
include S

lemma vol_lt : volume H < ⊤ :=
  (measure_mono fun _ hz => Or.inr (Or.inr hz)).trans_lt S.compact.measure_lt_top

omit S in
lemma continuousAt_D {φ : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ φ z) :
    ContinuousAt (Dw φ) z ∧ ContinuousAt (Db φ) z := by
  have h1 : ContinuousAt (fderiv ℝ φ) z := h.continuousAt_fderiv (by simp)
  constructor
  · unfold Dw; fun_prop
  · unfold Db; fun_prop

/-- A function that is continuous on `H` and vanishes near `p` and `q` is integrable. -/
lemma memLp_of_cont {f : ℂ → ℂ} (hf : ∀ z ∈ H, ContinuousAt f z) (hp : ∀ᶠ z in 𝓝 p, f z = 0)
    (hq : ∀ᶠ z in 𝓝 q, f z = 0) (r : ENNReal) : MemLp f r (volume.restrict H) := by
  have hc : ContinuousOn f (insert p (insert q H)) := by
    rintro z (rfl | rfl | h)
    · exact (continuousAt_const.congr (hp.mono fun _ h => h.symm)).continuousWithinAt
    · exact (continuousAt_const.congr (hq.mono fun _ h => h.symm)).continuousWithinAt
    · exact (hf z h).continuousWithinAt
  obtain ⟨C, hC⟩ := S.compact.exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict H) := ⟨by simpa using S.vol_lt⟩
  refine MemLp.of_bound ((hc.mono fun _ hz => Or.inr (Or.inr hz)).aestronglyMeasurable S.measH) C ?_
  filter_upwards [ae_restrict_mem S.measH] with z hz using hC z (Or.inr (Or.inr hz))

omit S in
lemma const_D {φ : ℂ → ℂ} {x : ℂ} (h : ∃ c, ∀ᶠ z in 𝓝 x, φ z = c) :
    ∀ᶠ z in 𝓝 x, Dw φ z = 0 ∧ Db φ z = 0 := by
  obtain ⟨c, h⟩ := h
  filter_upwards [h.eventually_nhds] with z hz
  have h1 : φ =ᶠ[𝓝 z] fun _ => c := hz
  rw [Dw_congr h1, Db_congr h1]; exact wirtinger_const c z

lemma memLp_D {φ : ℂ → ℂ} (h : TS F p q H V φ) (r : ENNReal) :
    MemLp (Dw φ) r (volume.restrict H) ∧ MemLp (Db φ) r (volume.restrict H) :=
  ⟨S.memLp_of_cont (fun z hz => (continuousAt_D (h.smooth z hz)).1)
    ((const_D h.cp).mono fun _ h => h.1) ((const_D h.cq).mono fun _ h => h.1) r,
   S.memLp_of_cont (fun z hz => (continuousAt_D (h.smooth z hz)).2)
    ((const_D h.cp).mono fun _ h => h.2) ((const_D h.cq).mono fun _ h => h.2) r⟩

lemma integrable_wed {φ ψ : ℂ → ℂ} {c : ℂ} (h : CS F H V φ c) (h' : TS F p q H V ψ) :
    IntegrableOn (wed φ ψ) H := by
  refine memLp_one_iff_integrable.1 (S.memLp_of_cont (fun z hz => ?_) ?_ ?_ 1)
  · have h1 := continuousAt_D (h.smooth z hz)
    have h2 := continuousAt_D (h'.smooth z hz)
    exact (h1.1.mul h2.2).sub (h1.2.mul h2.1)
  · filter_upwards [const_D h'.cp] with z hz; simp [wed, hz]
  · filter_upwards [const_D h'.cq] with z hz; simp [wed, hz]

/-- A form `k dz` in the chart `V`. -/
lemma chart_mul {k : ℂ → ℂ} {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) {z : ℂ} (hz : z ∈ V) :
    ((‖deriv F z‖ ^ 2 : ℝ) : ℂ) * (k (F z) * Db (push' F V φ) (F z)) =
      k (F z) * deriv F z * Db φ z ∧
    ((‖deriv F z‖ ^ 2 : ℝ) : ℂ) * (k (F z) * Dw (push' F V φ) (F z)) =
      k (F z) * conj (deriv F z) * Dw φ z := by
  have h1 : (fun w => push' F V φ (F w)) =ᶠ[𝓝 z] φ := by
    filter_upwards [S.opn.mem_nhds hz] with w hw using S.push_F hw
  have h2 := S.Db_F hz ((S.push_smooth h hc hs (F z)).differentiableAt (by simp))
  rw [Dw_congr h1, Db_congr h1] at h2
  rw [h2.1, h2.2]
  have h3 : ((‖deriv F z‖ ^ 2 : ℝ) : ℂ) = deriv F z * conj (deriv F z) := by
    rw [Complex.mul_conj']; push_cast; rfl
  rw [h3]; constructor <;> ring

/-- Integration by parts in the chart `V`. -/
lemma ibp_V {φ ψ : ℂ → ℂ} {c : ℂ} (h : CS F H V φ c) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ V) : ∫ z in H, wed φ (push' F V ψ) z = 0 := by
  have hT := S.push_TS hψ hc hs
  rw [(S.integral_V (S.integrable_wed h hT) (g := wed (hat F H φ c) ψ) ?_ ?_ ?_).2]
  · exact ibp_open S.opn (fun z hz => S.hat_smooth h hz) hψ hc hs
  · intro z _ h1 h2
    exact wed_zero (S.push_zero hc hs (fun h => h1 (hs h)) fun h => h2 (image_mono hs h))
  · intro z hz hzH
    exact wed_congr ((S.hat_eq h.inv hz).1 hzH) (S.push_V hz).symm
  · intro z hz hzH
    have hFz := (S.side z hz).resolve_left hzH
    have e1 := (S.hat_eq h.inv hz).2 hFz
    have hd : DifferentiableAt ℝ φ (F z) := (h.smooth _ hFz).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (fun w => φ (F w)) z :=
      hd.comp z ((S.smoothF hz).differentiableAt (by simp))
    have e2 := S.Db_F hz hd
    have e3 := wirtinger_sub hd' (differentiableAt_const (𝕜 := ℝ) c)
    rw [(wirtinger_const c z).1, (wirtinger_const c z).2, sub_zero, sub_zero, e2.1, e2.2] at e3
    have a := (S.chart_mul (k := Dw φ) hψ hc hs hz).1
    have b := (S.chart_mul (k := Db φ) hψ hc hs hz).2
    rw [wed, wed, Dw_congr e1, Db_congr e1, e3.1, e3.2, mul_sub, a, b]

lemma ibp_I {φ ψ : ℂ → ℂ} {c : ℂ} (h : CS F H V φ c) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ interior H) : ∫ z in H, wed φ ψ z = 0 := by
  rw [← ibp_open isOpen_interior (fun z hz => h.smooth z (interior_subset hz)) hψ hc hs]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero S.measH interior_subset fun z hz => ?_
  exact wed_zero (notMem_tsupport_iff_eventuallyEq.1 fun h => hz.2 (hs h))

/-- **Integration by parts on the surface.** -/
lemma ibp_G {φ ψ : ℂ → ℂ} (h : TS F p q H V φ) (h' : TS F p q H V ψ) :
    ∫ z in H, wed φ ψ z = 0 := by
  -- outside the open set `O` the function `ψ` is not locally constant
  set O : Set ℂ := {z | ∀ᶠ w in 𝓝 z, Dw ψ w = 0 ∧ Db ψ w = 0} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hO0 : ∀ z ∈ O, ∀ f, wed f ψ z = 0 := fun z hz f => by
    have := Eventually.self_of_nhds hz
    simp [wed, this]
  have hpO : p ∈ O := const_D h'.cp
  have hqO : q ∈ O := const_D h'.cq
  set K₀ := insert p (insert q H) \ O with hK₀
  have hK₀c : IsCompact K₀ := S.compact.diff hOo
  have hGH : closure (GG F H V) ⊆ insert p (insert q H) :=
    closure_minimal (fun z hz => Or.inr (Or.inr hz.2.1)) S.compact.isClosed
  have hGH' : closure (F '' GG F H V) ⊆ insert p (insert q H) :=
    closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact Or.inr (Or.inr hz.2.2)) S.compact.isClosed
  set K₁ := closure (GG F H V) \ O with hK₁
  set K₂ := closure (F '' GG F H V) \ O with hK₂
  have hK₁c : IsCompact K₁ := (S.compact.of_isClosed_subset isClosed_closure hGH).diff hOo
  have hK₂c : IsCompact K₂ := (S.compact.of_isClosed_subset isClosed_closure hGH').diff hOo
  have hK₁V : K₁ ⊆ V := by
    rintro z ⟨h1, h2⟩
    rcases S.cl h1 with rfl | rfl | h3
    exacts [absurd hpO h2, absurd hqO h2, h3]
  have hK₂V : K₂ ⊆ F '' V := by
    rintro z ⟨h1, h2⟩
    rcases S.clF h1 with rfl | rfl | h3
    exacts [absurd hpO h2, absurd hqO h2, h3]
  have hJc : ContinuousOn (JJ F V) K₂ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hK₂V hz
    exact (S.J_an hw).continuousAt.continuousWithinAt
  have hKV : K₁ ∪ JJ F V '' K₂ ⊆ V := by
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact hK₁V hz
    · obtain ⟨w, hw, rfl⟩ := hK₂V hy
      rwa [S.J_F hw]
  obtain ⟨θ, h1, h2, h3, h4⟩ :=
    exists_cutoff_near (hK₁c.union (hK₂c.image_of_continuousOn hJc)) S.opn hKV
  have hθT := S.push_TS h1 h2 h3
  -- the first part of `φ`
  obtain ⟨Q, hQ, hQc, hQV, hQe, -⟩ := exists_extend h2.isCompact S.opn h3
    (fun z hz => S.hat_smooth h.toCS hz)
  set χ : ℂ → ℂ := fun z => θ z * Q z with hχ
  have hχs : ContDiff ℝ ∞ χ := h1.mul hQ
  have hχc : HasCompactSupport χ := h2.mul_right
  have hχV : tsupport χ ⊆ V := (tsupport_mul_subset_left).trans h3
  have hχe : ∀ z, χ z = θ z * hat F H φ 0 z := by
    intro z
    by_cases hz : z ∈ tsupport θ
    · rw [hχ]; simp only; rw [(hQe z hz).self_of_nhds]
    · rw [hχ]; simp [image_eq_zero_of_notMem_tsupport hz]
  set φ₁ := push' F V χ with hφ₁
  have hφ₁T : TS F p q H V φ₁ := S.push_TS hχs hχc hχV
  have hφ₁e : ∀ z ∈ H, φ₁ =ᶠ[𝓝 z] fun w => push' F V θ w * φ w := by
    intro z hz
    by_cases hzV : z ∈ V
    · filter_upwards [S.push_V (φ := χ) hzV, S.push_V (φ := θ) hzV,
        (S.hat_eq h.inv hzV).1 hz] with w a b c
      rw [hφ₁, a, b, hχe, c]
    by_cases hzF : z ∈ F '' V
    · obtain ⟨x, hx, rfl⟩ := hzF
      rw [← (S.an hx).hasStrictDerivAt.map_nhds_eq (S.ne x hx)]
      change ∀ᶠ w in 𝓝 x, φ₁ (F w) = push' F V θ (F w) * φ (F w)
      filter_upwards [S.opn.mem_nhds hx, (S.hat_eq h.inv hx).2 hz] with w a b
      rw [hφ₁, S.push_F a, S.push_F a, hχe, b, sub_zero]
    · filter_upwards [S.push_zero hχc hχV (fun h => hzV (hχV h)) (fun h => hzF (image_mono hχV h)),
        S.push_zero h2 h3 (fun h => hzV (h3 h)) (fun h => hzF (image_mono h3 h))] with w a b
      rw [hφ₁, a, b, zero_mul]
  set φ₂ : ℂ → ℂ := fun w => (1 - push' F V θ w) * φ w with hφ₂
  have hφ₂s : ∀ z ∈ H, ContDiffAt ℝ ∞ φ₂ z := fun z hz =>
    (contDiffAt_const.sub (hθT.smooth z hz)).mul (h.smooth z hz)
  have hsum : ∀ z ∈ H, wed φ ψ z = wed φ₁ ψ z + wed φ₂ ψ z := by
    intro z hz
    have e1 : φ =ᶠ[𝓝 z] fun w => φ₁ w + φ₂ w := by
      filter_upwards [hφ₁e z hz] with w hw
      rw [hw, hφ₂]; ring
    have e2 := wirtinger_add ((hφ₁T.smooth z hz).differentiableAt (by simp))
      ((hφ₂s z hz).differentiableAt (by simp))
    simp only [wed, Dw_congr e1, Db_congr e1, e2.1, e2.2]; ring
  have hI1 : ∫ z in H, wed φ₁ ψ z = 0 := by
    have := S.ibp_V h'.toCS hχs hχc hχV
    have e : wed φ₁ ψ = fun z => - wed ψ φ₁ z := funext (wed_symm _ _)
    rw [e, integral_neg, this, neg_zero]
  -- the second part is supported in the interior
  have hφ₂0 : ∀ z ∈ K₁ ∪ K₂, φ₂ =ᶠ[𝓝 z] fun _ => 0 := by
    rintro z (hz | hz)
    · filter_upwards [h4 z (Or.inl hz), S.push_V (φ := θ) (hK₁V hz)] with w a b
      simp only [hφ₂, a, b]; ring
    · obtain ⟨x, hx, rfl⟩ := hK₂V hz
      rw [← (S.an hx).hasStrictDerivAt.map_nhds_eq (S.ne x hx)]
      change ∀ᶠ w in 𝓝 x, φ₂ (F w) = 0
      have : x ∈ JJ F V '' K₂ := ⟨F x, hz, S.J_F hx⟩
      filter_upwards [h4 x (Or.inr this), S.opn.mem_nhds hx] with w a b
      simp only [hφ₂, S.push_F b, a]; ring
  set Z : Set ℂ := K₀ \ {z | ∀ᶠ w in 𝓝 z, φ₂ w = 0} with hZ
  have hZc : IsCompact Z := hK₀c.diff isOpen_setOfPred_eventually_nhds
  have hZi : Z ⊆ interior H := by
    rintro z ⟨⟨hz, hzO⟩, hz2⟩
    have hzH : z ∈ H := by
      rcases hz with rfl | rfl | h
      exacts [absurd hpO hzO, absurd hqO hzO, h]
    rw [mem_interior_iff_mem_nhds]
    rcases S.bdry z hzH with h | h | ⟨x, hx, rfl⟩
    · exact h
    · refine S.nhds_of_left h fun hF => hz2 (hφ₂0 z (Or.inl ⟨subset_closure ⟨h, hzH, hF⟩, hzO⟩))
    · refine S.nhds_of_right hx fun hF => hz2 (hφ₂0 _ (Or.inr
        ⟨subset_closure ⟨x, ⟨hx, hF, hzH⟩, rfl⟩, hzO⟩))
  obtain ⟨R, hR, hRc, hRi, hRe, hR0⟩ := exists_extend hZc isOpen_interior hZi
    (fun z hz => hφ₂s z (interior_subset hz))
  have hI2 : ∫ z in H, wed φ₂ ψ z = 0 := by
    have e : ∫ z in H, wed φ₂ ψ z = ∫ z in H, wed R ψ z := by
      refine setIntegral_congr_fun S.measH fun z hz => ?_
      by_cases hzO : z ∈ O
      · simp only [hO0 z hzO]
      by_cases hz2 : ∀ᶠ w in 𝓝 z, φ₂ w = 0
      · have h5 : φ₂ =ᶠ[𝓝 z] fun _ => 0 := hz2
        have h6 : R =ᶠ[𝓝 z] fun _ => 0 := hz2.mono fun w hw => hR0 w hw
        simp only [wed_zero' h5, wed_zero' h6]
      · exact (wed_congr (hRe z ⟨⟨Or.inr (Or.inr hz), hzO⟩, hz2⟩) EventuallyEq.rfl).symm
    rw [e]
    have := S.ibp_I h'.toCS hR hRc hRi
    have e : wed R ψ = fun z => - wed ψ R z := funext (wed_symm _ _)
    rw [e, integral_neg, this, neg_zero]
  rw [setIntegral_congr_fun S.measH hsum, integral_add, hI1, hI2, add_zero]
  · exact S.integrable_wed hφ₁T.toCS h'
  · refine ((S.integrable_wed h.toCS h').sub (S.integrable_wed hφ₁T.toCS h')).congr ?_
    filter_upwards [ae_restrict_mem S.measH] with z hz
    rw [Pi.sub_apply, hsum z hz]; ring

/-! ### Weyl's lemma -/

omit S in
/-- Local holomorphic representatives fit together. -/
lemma patchOn {g : ℂ → ℂ} {N : Set ℂ} (h : ∀ z ∈ N, ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H U ∧ ∀ᵐ t, t ∈ U → g t = H t) :
    ∃ G : ℂ → ℂ, (∀ᵐ t, t ∈ N → g t = G t) ∧ (IsOpen N → DifferentiableOn ℂ G N) ∧ ∀ (U : Set ℂ) (H : ℂ → ℂ), IsOpen U → U ⊆ N →
      DifferentiableOn ℂ H U → (∀ᵐ t, t ∈ U → g t = H t) → EqOn G H U := by
  classical
  choose! U hUo hzU H hHc hH using h
  have key : ∀ (W : Set ℂ) (K : ℂ → ℂ), IsOpen W → W ⊆ N → DifferentiableOn ℂ K W →
      (∀ᵐ t, t ∈ W → g t = K t) → EqOn (fun z => H z z) K W := by
    intro W K hW hWN hK hgK z hz
    have hzN := hWN hz
    have ho := (hUo z hzN).inter hW
    have : EqOn (H z) K (U z ∩ W) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ ho
        ((hHc z hzN).continuousOn.mono inter_subset_left) (hK.continuousOn.mono inter_subset_right)
      rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
      filter_upwards [hH z hzN, hgK] with t h1 h2 ht
      rw [← h1 ht.1, h2 ht.2]
    exact this ⟨hzU z hzN, hz⟩
  refine ⟨fun z => H z z, ?_, fun hN z hz => ?_, key⟩
  swap
  · have ho := (hUo z hz).inter hN
    have h1 := key _ (H z) ho inter_subset_right ((hHc z hz).mono inter_subset_left)
      ((hH z hz).mono fun t ht h => ht h.1)
    exact (((hHc z hz).mono inter_subset_left).congr h1 |>.differentiableAt
      (ho.mem_nhds ⟨hzU z hz, hz⟩)).differentiableWithinAt
  obtain ⟨T, hTN, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := N) (f := U)
    fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hzU z hz))
  have := (ae_ball_iff hTc).2 fun z hz => hH z (hTN hz)
  filter_upwards [this] with t ht htN
  obtain ⟨z, hz, htz⟩ := mem_iUnion₂.1 (hT htN)
  have h1 : H t t = H z t := by
    have ho := (hUo t htN).inter (hUo z (hTN hz))
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := H t) (g := H z) ?_ ho
      ((hHc t htN).continuousOn.mono inter_subset_left)
      ((hHc z (hTN hz)).continuousOn.mono inter_subset_right) ⟨hzU t htN, htz⟩
    rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
    filter_upwards [hH t htN, hH z (hTN hz)] with w a b hw
    rw [← a hw.1, b hw.2]
  exact (ht z hz htz).trans h1.symm

omit S in
/-- Integrability away from `p` and `q`. -/
def LI (p q : ℂ) (H : Set ℂ) (k : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → p ∉ K → q ∉ K → IntegrableOn k (H ∩ K)

lemma weyl_V {k : ℂ → ℂ} (hk : LI p q H k)
    (hV : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ z in H, k z * Db (push' F V ψ) z = 0) {kh : ℂ → ℂ} (h1 : ∀ z ∈ H, kh z = k z)
    (h2 : ∀ z, z ∉ H → kh z = k (F z) * deriv F z) {x : ℂ} (hx : x ∈ V) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ᵐ t, t ∈ U → kh t = g t := by
  obtain ⟨R, hR, hRV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (S.opn.mem_nhds hx)
  have hcd : ContinuousOn (deriv F) V := (S.hol.deriv S.opn).continuousOn
  set B := closedBall x R \ H with hB
  have hBm : MeasurableSet B := measurableSet_closedBall.diff S.measH
  have hD : ∀ z ∈ B, HasFDerivWithinAt F (lin (deriv F z) 0) B z := fun z hz =>
    (S.hasDeriv (hRV hz.1)).lin.hasFDerivWithinAt
  have hinj : InjOn F B := S.inj.mono fun z hz => hRV hz.1
  have hFB : F '' B ⊆ H := by
    rintro _ ⟨z, hz, rfl⟩; exact (S.side z (hRV hz.1)).resolve_left hz.2
  have hk1 : IntegrableOn k (H ∩ closedBall x R) := hk _ (isCompact_closedBall x R)
    (fun h => S.pV (hRV h)) fun h => S.qV (hRV h)
  have hk2 : IntegrableOn k (H ∩ F '' closedBall x R) := hk _
    ((isCompact_closedBall x R).image_of_continuousOn (S.hol.continuousOn.mono hRV))
    (fun h => S.pFV (image_mono hRV h)) fun h => S.qFV (image_mono hRV h)
  have i1 : IntegrableOn kh (closedBall x R ∩ H) :=
    (hk1.mono_set (s := closedBall x R ∩ H) fun z hz => ⟨hz.2, hz.1⟩).congr_fun (fun z hz => (h1 z hz.2).symm)
      (measurableSet_closedBall.inter S.measH)
  have i2 : IntegrableOn kh B := by
    have a := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hBm hD hinj k).1
      (hk2.mono_set (s := F '' B) fun z hz => ⟨hFB hz, image_mono sdiff_subset hz⟩)
    have hc : ContinuousOn (fun z => deriv F z / ((‖deriv F z‖ ^ 2 : ℝ) : ℂ)) (closedBall x R) := by
      have h3 := hcd.mono hRV
      refine h3.div₀ (continuous_ofReal.comp_continuousOn (h3.norm.pow 2)) fun z hz => ?_
      have := norm_pos_iff.2 (S.ne z (hRV hz))
      exact_mod_cast (pow_pos this 2).ne'
    refine (a.mul_continuousOn_of_subset hc hBm (isCompact_closedBall x R)
      sdiff_subset).congr_fun (fun z hz => ?_) hBm
    have := norm_pos_iff.2 (S.ne z (hRV hz.1))
    have h4 : ((‖deriv F z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos this 2).ne'
    simp only [h2 z hz.2, det_lin, real_smul]
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (by positivity)]
    field_simp
  have i3 : IntegrableOn kh (closedBall x R) := by
    have := i1.union i2
    rwa [hB, inter_union_sdiff] at this
  have i4 : Integrable ((closedBall x R).indicator kh) :=
    (integrable_indicator_iff measurableSet_closedBall).2 i3
  have hw : WeakHol ((closedBall x R).indicator kh) (ball x R) := by
    intro φ hφ hc hs
    have hsV : tsupport φ ⊆ V := hs.trans (ball_subset_closedBall.trans hRV)
    have i5 : IntegrableOn (fun z => k z * Db (push' F V φ) z) H := by
      set T := tsupport φ ∪ F '' tsupport φ with hT
      have hTc : IsCompact T := hc.isCompact.union
        (hc.isCompact.image_of_continuousOn (S.hol.continuousOn.mono hsV))
      have h6 : IntegrableOn (fun z => k z * Db (push' F V φ) z) (H ∩ T) := by
        refine (hk T hTc ?_ ?_).mul_continuousOn_of_subset (fun z _ => ?_)
          (S.measH.inter hTc.measurableSet) S.compact fun z hz => Or.inr (Or.inr hz.1)
        · rintro (h | h)
          exacts [S.pV (hsV h), S.pFV (image_mono hsV h)]
        · rintro (h | h)
          exacts [S.qV (hsV h), S.qFV (image_mono hsV h)]
        · exact (continuousAt_D (S.push_smooth hφ hc hsV z)).2.continuousWithinAt
      refine h6.of_forall_sdiff_eq_zero S.measH fun z hz => ?_
      have h7 : z ∉ T := fun h => hz.2 ⟨hz.1, h⟩
      rw [Db_congr (S.push_zero hc hsV (fun h => h7 (Or.inl h)) fun h => h7 (Or.inr h)),
        (wirtinger_const 0 z).2, mul_zero]
    have h3 := (S.integral_V i5 (g := fun z => kh z * Db φ z) ?_ ?_ ?_).2
    · rw [hV φ hφ hc hsV] at h3
      rw [h3, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
      · refine setIntegral_congr_fun S.opn.measurableSet fun z _ => ?_
        by_cases hz : z ∈ closedBall x R
        · simp only [indicator_of_mem hz]
        · have : Db φ z = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun h => hz ?_
            exact ball_subset_closedBall (hs (tsupport_Db φ h))
          simp only [this, mul_zero]
      · intro z hz
        have : Db φ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hz (hsV (tsupport_Db φ h))
        rw [this, mul_zero]
    · intro z _ a b
      rw [Db_congr (S.push_zero hc hsV (fun h => a (hsV h)) fun h => b (image_mono hsV h)),
        (wirtinger_const 0 z).2, mul_zero]
    · intro z hz hzH
      simp only [h1 z hzH, Db_congr (S.push_V hz)]
    · intro z hz hzH
      simp only [h2 z hzH, (S.chart_mul (k := k) hφ hc hsV hz).1]
  obtain ⟨g, hg, hgk⟩ := weyl i4.locallyIntegrable hR hw
  refine ⟨ball x (R / 4), isOpen_ball, mem_ball_self (by linarith), ?_, g, hg, ?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hRV
  · filter_upwards [hgk] with t ht htU
    rw [← ht htU, indicator_of_mem]
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall htU)

/-- **Weyl's lemma on the surface.** -/
theorem weyl_S {k : ℂ → ℂ} (hk : LI p q H k)
    (hV : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ z in H, k z * Db (push' F V ψ) z = 0)
    (hI : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior H \ (closure (GG F H V) ∪ closure (F '' GG F H V)) →
      ∫ z in H, k z * Db ψ z = 0) :
    ∃ b : ℂ → ℂ, (∀ z ∈ H, AnalyticAt ℂ b z) ∧ (∀ᵐ z, z ∈ H → k z = b z) ∧
      ∀ z ∈ GG F H V, ∀ᶠ w in 𝓝 z, b (F w) * deriv F w = b w := by
  classical
  set kh : ℂ → ℂ := fun z => if z ∈ H then k z else k (F z) * deriv F z with hkh
  have hk1 : ∀ z ∈ H, kh z = k z := fun z hz => by rw [hkh]; simp only [hz, ite_true]
  have hk2 : ∀ z, z ∉ H → kh z = k (F z) * deriv F z := fun z hz => by
    rw [hkh]; simp only [hz, ite_false]
  set K : ℂ → ℂ := fun z => if z ∈ V then kh z else
    if z ∈ F '' V then kh (JJ F V z) / deriv F (JJ F V z) else k z with hK
  have hKV : ∀ z ∈ V, K z = kh z := fun z hz => by simp only [hK, hz, ite_true]
  have hKF : ∀ z ∈ V, K (F z) = kh z / deriv F z := fun z hz => by
    simp only [hK, S.disj z hz, mem_image_of_mem F hz, ite_true, ite_false, S.J_F hz]
  have hVV := fun x (hx : x ∈ V) => S.weyl_V hk hV hk1 hk2 hx
  -- transport to the image
  have hFV : ∀ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U → U ⊆ V → DifferentiableOn ℂ g U →
      (∀ᵐ t, t ∈ U → kh t = g t) → IsOpen (F '' U) ∧
      DifferentiableOn ℂ (fun z => g (JJ F V z) / deriv F (JJ F V z)) (F '' U) ∧
      ∀ᵐ t, t ∈ F '' U → K t = g (JJ F V t) / deriv F (JJ F V t) := by
    intro U g hU hUV hg hgk
    refine ⟨S.open_image hU hUV, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have a := (S.J_an (hUV hz)).differentiableAt
      have b1 : DifferentiableAt ℂ g (JJ F V (F z)) := by
        rw [S.J_F (hUV hz)]; exact hg.differentiableAt (hU.mem_nhds hz)
      have b2 : DifferentiableAt ℂ (deriv F) (JJ F V (F z)) := by
        rw [S.J_F (hUV hz)]; exact (S.an (hUV hz)).deriv.differentiableAt
      refine ((b1.comp _ a).div (b2.comp _ a) ?_).differentiableWithinAt
      simp only [Function.comp_apply, S.J_F (hUV hz)]; exact S.ne z (hUV hz)
    · have hn : volume (F '' {t | t ∈ U ∧ kh t ≠ g t}) = 0 := by
        apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        · exact (S.hol.restrictScalars ℝ).mono fun z hz => hUV hz.1
        · have : {t | t ∈ U ∧ kh t ≠ g t} = {t | ¬ (t ∈ U → kh t = g t)} := by ext; simp
          rw [this]; exact hgk
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn]
      rintro _ ht ⟨z, hz, rfl⟩
      rw [hKF z (hUV hz), S.J_F (hUV hz)]
      by_cases h : kh z = g z
      · rw [h]
      · exact absurd ⟨z, ⟨hz, h⟩, rfl⟩ ht
  set N : Set ℂ := V ∪ F '' V ∪ (interior H \ (closure (GG F H V) ∪ closure (F '' GG F H V)))
    with hN
  have hNo : IsOpen N := (S.opn.union S.FV_open).union
    (isOpen_interior.sdiff (isClosed_closure.union isClosed_closure))
  have hHN : H ⊆ N := by
    intro z hz
    by_cases h1 : z ∈ V
    · exact Or.inl (Or.inl h1)
    by_cases h2 : z ∈ F '' V
    · exact Or.inl (Or.inr h2)
    refine Or.inr ⟨?_, ?_⟩
    · rcases S.bdry z hz with h | h | h
      exacts [mem_interior_iff_mem_nhds.2 h, absurd h h1, absurd h h2]
    · rintro (h | h)
      · rcases S.cl h with rfl | rfl | h
        exacts [S.p_notMem hz, S.q_notMem hz, h1 h]
      · rcases S.clF h with rfl | rfl | h
        exacts [S.p_notMem hz, S.q_notMem hz, h2 h]
  have hKk : ∀ᵐ z, z ∈ H → K z = k z := by
    have hn : volume (F '' GG F H V) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((S.hol.restrictScalars ℝ).mono fun z hz => hz.1) S.null
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz hzH
    by_cases h1 : z ∈ V
    · rw [hKV z h1, hk1 z hzH]
    by_cases h2 : z ∈ F '' V
    · obtain ⟨x, hx, rfl⟩ := h2
      have hxH : x ∉ H := fun h => hz ⟨x, ⟨hx, h, hzH⟩, rfl⟩
      rw [hKF x hx, hk2 x hxH, mul_div_cancel_right₀ _ (S.ne x hx)]
    · simp only [hK, h1, h2, ite_false]
  obtain ⟨b, hb, hbd, hbu⟩ := patchOn (g := K) (N := N) (by
    rintro z ((hz | ⟨x, hx, rfl⟩) | hz)
    · obtain ⟨U, a1, a2, a3, g, a4, a5⟩ := hVV z hz
      refine ⟨U, a1, a2, g, a4, ?_⟩
      filter_upwards [a5] with t ht htU
      rw [hKV t (a3 htU), ht htU]
    · obtain ⟨U, a1, a2, a3, g, a4, a5⟩ := hVV x hx
      obtain ⟨b1, b2, b3⟩ := hFV U g a1 a3 a4 a5
      exact ⟨F '' U, b1, mem_image_of_mem F a2, _, b2, b3⟩
    · have ho : IsOpen (interior H \ (closure (GG F H V) ∪ closure (F '' GG F H V))) :=
        isOpen_interior.sdiff (isClosed_closure.union isClosed_closure)
      obtain ⟨R, hR, hRo⟩ := Metric.isOpen_iff.1 ho z hz
      have hRH : ball z R ⊆ H := fun w hw => interior_subset (hRo hw).1
      obtain ⟨R', hR', hRR⟩ := exists_between hR
      have hcl : closedBall z R' ⊆ ball z R := closedBall_subset_ball hRR
      have i1 : Integrable ((H ∩ closedBall z R').indicator k) :=
        (integrable_indicator_iff (S.measH.inter measurableSet_closedBall)).2
          (hk _ (isCompact_closedBall z R') (fun h => S.p_notMem (hRH (hcl h)))
            fun h => S.q_notMem (hRH (hcl h)))
      obtain ⟨g, a1, a2⟩ := weyl i1.locallyIntegrable hR' (z₀ := z) (by
        intro φ hφ hc hs
        have hs' := hs.trans (ball_subset_closedBall (x := z) (ε := R'))
        rw [← hI φ hφ hc ((hs'.trans hcl).trans hRo), ← integral_indicator S.measH]
        congr 1; ext t
        by_cases ht : t ∈ closedBall z R'
        · by_cases ht' : t ∈ H <;> simp only [indicator, mem_inter_iff, ht, ht', and_true,
            ite_true, ite_false, zero_mul]
        · have h0 : Db φ t = 0 := image_eq_zero_of_notMem_tsupport fun h =>
            ht (hs' (tsupport_Db φ h))
          simp [indicator, h0])
      refine ⟨ball z (R' / 4), isOpen_ball, mem_ball_self (by linarith), g, a1, ?_⟩
      filter_upwards [a2, hKk] with t b1 b2 ht
      have ht' : t ∈ closedBall z R' := ball_subset_closedBall (ball_subset_ball (by linarith) ht)
      have htH := hRH (hcl ht')
      rw [b2 htH, ← b1 ht, indicator_of_mem (show t ∈ H ∩ closedBall z R' from ⟨htH, ht'⟩)])
  refine ⟨b, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · exact (hbd hNo).analyticAt (hNo.mem_nhds (hHN hz))
  · filter_upwards [hb, hKk] with t h1 h2 ht
    rw [← h2 ht, h1 (hHN ht)]
  · obtain ⟨U, a1, a2, a3, g, a4, a5⟩ := hVV z hz.1
    obtain ⟨b1, b2, b3⟩ := hFV U g a1 a3 a4 a5
    have e1 := hbu U g a1 (fun w hw => Or.inl (Or.inl (a3 hw))) a4 (by
      filter_upwards [a5] with t ht htU
      rw [hKV t (a3 htU), ht htU])
    have e2 := hbu _ _ b1 (fun w hw => Or.inl (Or.inr (image_mono a3 hw))) b2 b3
    filter_upwards [a1.mem_nhds a2] with w hw
    rw [e1 hw, e2 (mem_image_of_mem F hw)]
    simp only [S.J_F (a3 hw)]
    exact div_mul_cancel₀ _ (S.ne w (a3 hw))

end Surf

end Shishikura
