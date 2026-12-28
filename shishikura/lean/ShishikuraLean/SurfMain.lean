import ShishikuraLean.SurfAbel

/-!
# Existence of the Abel function on the glued surface, second part
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real InnerProductSpace

namespace Shishikura

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ}

/-- The space of square integrable functions on `H`. -/
noncomputable abbrev LH (H : Set ℂ) := Lp ℂ 2 (volume.restrict H)

lemma inner_toLp {f g : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict H))
    (hg : MemLp g 2 (volume.restrict H)) :
    ⟪hf.toLp, hg.toLp⟫_ℂ = ∫ z in H, conj (f z) * g z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z a b
  rw [a, b]; simp [mul_comm]

lemma memLp_conj {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict H)) :
    MemLp (fun z => conj (f z)) 2 (volume.restrict H) :=
  hf.of_le (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable) (by simp)

namespace Surf
variable (S : Surf F p q H V)
include S

lemma interior_TS {φ : ℂ → ℂ} (h : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior H \ (closure (GG F H V) ∪ closure (F '' GG F H V))) :
    TS F p q H V φ where
  smooth z _ := h.contDiffAt
  inv g hg := by
    have h1 : g ∉ tsupport φ := fun h => (hs h).2 (Or.inl (subset_closure hg))
    have h2 : F g ∉ tsupport φ := fun h =>
      (hs h).2 (Or.inr (subset_closure (mem_image_of_mem F hg)))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1,
      (S.contF hg.1).eventually (notMem_tsupport_iff_eventuallyEq.1 h2)] with w a b
    rw [a, b]; simp
  cp := ⟨0, notMem_tsupport_iff_eventuallyEq.1 fun h => S.p_notMem (interior_subset (hs h).1)⟩
  cq := ⟨0, notMem_tsupport_iff_eventuallyEq.1 fun h => S.q_notMem (interior_subset (hs h).1)⟩

/-- Weyl's lemma, with test functions on the surface. -/
lemma weyl_T {k : ℂ → ℂ} (hk : LI p q H k)
    (h : ∀ ψ, TS F p q H V ψ → (∀ φ c, CS F H V φ c → ∫ z in H, wed φ ψ z = 0) →
      ∫ z in H, k z * Db ψ z = 0) :
    ∃ b : ℂ → ℂ, (∀ z ∈ H, AnalyticAt ℂ b z) ∧ (∀ᵐ z, z ∈ H → k z = b z) ∧
      ∀ z ∈ GG F H V, ∀ᶠ w in 𝓝 z, b (F w) * deriv F w = b w :=
  S.weyl_S hk (fun _ h1 h2 h3 => h _ (S.push_TS h1 h2 h3) fun _ _ h4 => S.ibp_V h4 h1 h2 h3)
    fun _ h1 h2 h3 => h _ (S.interior_TS h1 h3) fun _ _ h4 =>
      S.ibp_I h4 h1 h2 (h3.trans sdiff_subset)

lemma LI_of_L2 {f : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict H)) : LI p q H f := by
  intro K _ _ _
  have : IsFiniteMeasure (volume.restrict H) := ⟨by simpa using S.vol_lt⟩
  exact IntegrableOn.mono_set (memLp_one_iff_integrable.1 (hf.mono_exponent (by norm_num)))
    inter_subset_left

lemma LI_of_cont {f : ℂ → ℂ} (hf : ∀ z ∈ H, ContinuousAt f z) : LI p q H f := by
  intro K hK hp hq
  have e : H ∩ K = insert p (insert q H) ∩ K := by
    ext z; constructor
    · exact fun h => ⟨Or.inr (Or.inr h.1), h.2⟩
    · rintro ⟨rfl | rfl | h, h2⟩
      exacts [absurd h2 hp, absurd h2 hq, ⟨h, h2⟩]
  have hc : IsCompact (H ∩ K) := by rw [e]; exact S.compact.inter hK
  exact ContinuousOn.integrableOn_compact hc fun z hz => (hf z hz.1).continuousWithinAt

/-- The norms of `∂φ` and `∂̄φ` are equal. -/
lemma norm_D {φ : ℂ → ℂ} (h : TS F p q H V φ) :
    ‖(S.memLp_D h 2).1.toLp‖ = ‖(S.memLp_D h 2).2.toLp‖ := by
  have hc : TS F p q H V (fun z => conj (φ z)) := by
    refine ⟨⟨fun z hz => conjCLE.contDiff.contDiffAt.comp z (h.smooth z hz), fun g hg => ?_⟩, ?_, ?_⟩
    · filter_upwards [h.inv g hg] with w hw; rw [hw]; simp
    · obtain ⟨c, hc⟩ := h.cp; exact ⟨conj c, hc.mono fun w hw => by rw [hw]⟩
    · obtain ⟨c, hc⟩ := h.cq; exact ⟨conj c, hc.mono fun w hw => by rw [hw]⟩
  have h1 := S.ibp_G h hc
  have hw : ∀ z ∈ H, wed φ (fun z => conj (φ z)) z =
      conj (Dw φ z) * Dw φ z - conj (Db φ z) * Db φ z := by
    intro z hz
    have hd := (h.smooth z hz).differentiableAt (by simp)
    have h2 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hasFDerivAt_lin hd)
    have h3 : (conjCLE : ℂ →L[ℝ] ℂ).comp (lin (Dw φ z) (Db φ z)) =
        lin (conj (Db φ z)) (conj (Dw φ z)) := by ext v; simp [add_comm]
    rw [h3] at h2
    have h4 := h2.wirtinger
    have h5 : (fun z => conj (φ z)) = (conjCLE : ℂ →L[ℝ] ℂ) ∘ φ := rfl
    rw [wed, h5, h4.1, h4.2]; ring
  have a1 := inner_toLp (S.memLp_D h 2).1 (S.memLp_D h 2).1
  have a2 := inner_toLp (S.memLp_D h 2).2 (S.memLp_D h 2).2
  rw [setIntegral_congr_fun S.measH hw, integral_sub] at h1
  · rw [← a1, ← a2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, sub_eq_zero] at h1
    have h6 : ‖(S.memLp_D h 2).1.toLp‖ ^ 2 = ‖(S.memLp_D h 2).2.toLp‖ ^ 2 := by exact_mod_cast h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h6
  · exact (memLp_conj (S.memLp_D h 2).1).integrable_mul (S.memLp_D h 2).1
  · exact (memLp_conj (S.memLp_D h 2).2).integrable_mul (S.memLp_D h 2).2

end Surf

namespace Cyl

variable {E₁ E₂ : Set ℂ} {α₁ α₂ : ℂ → ℂ} {R₁ R₂ : ℝ} {m₁ m₂ : ℤ}
  (C : Cyl F p q H V E₁ E₂ α₁ α₂ R₁ R₂ m₁ m₂)
include C

/-- **The differentials `∂̄φ` are dense in `L²`.** -/
theorem dense {ν : ℂ → ℂ} (hν : MemLp ν 2 (volume.restrict H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, ∃ h : TS F p q H V φ, ‖(C.S.memLp_D h 2).2.toLp - hν.toLp‖ < ε := by
  have hD : ∀ {φ ψ : ℂ → ℂ}, TS F p q H V φ → TS F p q H V ψ → ∀ z ∈ H,
      Db (fun w => φ w + ψ w) z = Db φ z + Db ψ z := fun h h' z hz =>
    (wirtinger_add ((h.smooth z hz).differentiableAt (by simp))
      ((h'.smooth z hz).differentiableAt (by simp))).2
  have hc : ∀ {φ : ℂ → ℂ} (c : ℂ), TS F p q H V φ → ∀ z ∈ H,
      Db (fun w => c * φ w) z = c * Db φ z := fun c h z hz => by
    rw [(wirtinger_mul (differentiableAt_const (𝕜 := ℝ) c)
      ((h.smooth z hz).differentiableAt (by simp))).2, (wirtinger_const c z).2]; ring
  let W : Submodule ℂ (LH H) :=
    { carrier := {x | ∃ φ, ∃ h : TS F p q H V φ, x = (C.S.memLp_D h 2).2.toLp}
      add_mem' := by
        rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩
        refine ⟨_, h.add h', ?_⟩
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [ae_restrict_mem C.S.measH] with z hz using (hD h h' z hz).symm
      zero_mem' := by
        refine ⟨fun _ => 0, ⟨CS.const 0, ⟨0, by simp⟩, ⟨0, by simp⟩⟩, ?_⟩
        rw [← MemLp.toLp_zero (MemLp.zero' (ε := ℂ)), MemLp.toLp_eq_toLp_iff]
        filter_upwards with z using ((wirtinger_const 0 z).2).symm
      smul_mem' := by
        rintro c _ ⟨φ, h, rfl⟩
        refine ⟨_, h.smul c, ?_⟩
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [ae_restrict_mem C.S.measH] with z hz using (hc c h z hz).symm }
  have hW : W.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro η hη
    have hηm : MemLp η 2 (volume.restrict H) := Lp.memLp η
    obtain ⟨b, h1, h2, h3⟩ := C.S.weyl_T (C.S.LI_of_L2 (memLp_conj hηm)) (by
      intro ψ hψ _
      have h4 := (Submodule.mem_orthogonal' W η).1 hη _ ⟨ψ, hψ, rfl⟩
      have h5 := inner_toLp hηm (C.S.memLp_D hψ 2).2
      rw [Lp.toLp_coeFn] at h5
      rw [← h5, h4])
    have h4 : ∫⁻ z in H, ‖b z‖ₑ ^ 2 ≠ ⊤ := by
      have e : ∫⁻ z in H, ‖b z‖ₑ ^ 2 = ∫⁻ z in H, ‖η z‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' C.S.measH).2 h2] with z hz
        rw [← hz]; simp
      rw [e]
      have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hηm.aestronglyMeasurable).1 hηm.eLpNorm_lt_top
      simpa using this.ne
    have h5 := C.liouville h1 h3 h4
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [(ae_restrict_iff' C.S.measH).2 h2, ae_restrict_mem C.S.measH] with z a b
    rw [h5 z b] at a; simpa using a
  have h1 : hν.toLp ∈ closure (W : Set (LH H)) := by
    rw [← Submodule.topologicalClosure_coe, hW]; trivial
  obtain ⟨_, ⟨φ, h, rfl⟩, h2⟩ := Metric.mem_closure_iff.1 h1 ε hε
  exact ⟨φ, h, by rwa [← dist_eq_norm, dist_comm]⟩

/-- Continuous functions that vanish near the ends are square integrable. -/
lemma memLp_ends {f : ℂ → ℂ} (hf : ∀ z ∈ H, ContinuousAt f z) {r₁ r₂ : ℝ}
    (h1 : ∀ z ∈ E₁, r₁ < (α₁ z).im → f z = 0) (h2 : ∀ z ∈ E₂, r₂ < (α₂ z).im → f z = 0) :
    MemLp f 2 (volume.restrict H) := by
  classical
  have e1 : ∀ᶠ z in 𝓝[H] p, f z = 0 := by
    filter_upwards [C.N₁.nhd, C.N₁.top.eventually_gt_atTop r₁] with z a b using h1 z a b
  have e2 : ∀ᶠ z in 𝓝[H] q, f z = 0 := by
    filter_upwards [C.N₂.nhd, C.N₂.top.eventually_gt_atTop r₂] with z a b using h2 z a b
  have hc : ContinuousOn (H.indicator f) (insert p (insert q H)) := by
    have key : ∀ x, x ∉ H → (∀ᶠ z in 𝓝[H] x, f z = 0) → ContinuousAt (H.indicator f) x := by
      intro x hx h
      refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
      by_cases hzH : z ∈ H
      · rw [indicator_of_mem hzH, hz hzH]
      · rw [indicator_of_notMem hzH]
    rintro z (rfl | rfl | h)
    · exact (key _ C.S.p_notMem e1).continuousWithinAt
    · exact (key _ C.S.q_notMem e2).continuousWithinAt
    · have h3 : ContinuousWithinAt (H.indicator f) H z :=
        (hf z h).continuousWithinAt.congr (fun w hw => indicator_of_mem hw f)
          (indicator_of_mem h f)
      rw [continuousWithinAt_insert, continuousWithinAt_insert]; exact h3
  obtain ⟨K, hK⟩ := C.S.compact.exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict H) := ⟨by simpa using C.S.vol_lt⟩
  have hc' : ContinuousOn f H := fun z hz => (hf z hz).continuousWithinAt
  refine MemLp.of_bound (hc'.aestronglyMeasurable C.S.measH) K ?_
  filter_upwards [ae_restrict_mem C.S.measH] with z hz
  have := hK z (Or.inr (Or.inr hz))
  rwa [indicator_of_mem hz] at this

/-- A smooth Abel function on the surface. -/
lemma model (h1 : m₁ = 1) (h2 : m₂ = -1) : ∃ A : ℂ → ℂ, CS F H V A 1 ∧ ∃ r₁ ≥ R₁, ∃ r₂ ≥ R₂,
    (∀ z ∈ E₁, r₁ < (α₁ z).im → A =ᶠ[𝓝 z] α₁) ∧
    ∀ z ∈ E₂, r₂ < (α₂ z).im → A =ᶠ[𝓝 z] fun w => - α₂ w := by
  obtain ⟨c₁, a1, a2, a3, a4, a5⟩ := C.N₁.cut C.S (r := R₁ + 1) (by linarith)
  obtain ⟨c₂, b1, b2, b3, b4, b5⟩ := C.N₂.cut C.S.symm (r := R₂ + 1) (by linarith)
  set O₁ : Set ℂ := {z | ∀ᶠ w in 𝓝 z, c₁ w = 1} with hO₁
  set O₂ : Set ℂ := {z | ∀ᶠ w in 𝓝 z, c₂ w = 1} with hO₂
  have hO : IsOpen (O₁ ∪ O₂) :=
    isOpen_setOfPred_eventually_nhds.union isOpen_setOfPred_eventually_nhds
  set K := closure (GG F H V) \ (O₁ ∪ O₂) with hK
  have hKc : IsCompact K := (C.S.compact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun z (hz : z ∈ GG F H V) => Or.inr (Or.inr hz.2.1))
      C.S.compact.isClosed)).diff hO
  have hKV : K ⊆ V := by
    rintro z ⟨h, h'⟩
    rcases C.S.cl h with rfl | rfl | h
    exacts [absurd (Or.inl a4) h', absurd (Or.inr b4) h', h]
  have hFK : IsCompact (F '' K) := hKc.image_of_continuousOn (C.S.hol.continuousOn.mono hKV)
  obtain ⟨κ, k1, -, k3, k4⟩ := exists_cutoff_near hFK hKc.isClosed.isOpen_compl (by
    rintro _ ⟨z, hz, rfl⟩ h; exact C.S.disj z (hKV hz) (hKV h))
  have hκ : ∀ g ∈ K, ∀ᶠ w in 𝓝 g, κ (F w) = 1 ∧ κ w = 0 := by
    intro g hg
    filter_upwards [(C.S.contF (hKV hg)).eventually (k4 _ (mem_image_of_mem F hg)),
      notMem_tsupport_iff_eventuallyEq.1 fun h => k3 h hg] with w a b using ⟨a, b⟩
  have him₁ : ∀ z ∈ E₁, ContinuousAt (fun z => (α₁ z).im) z := fun z hz =>
    continuous_im.continuousAt.comp (C.N₁.an z hz).continuousAt
  have him₂ : ∀ z ∈ E₂, ContinuousAt (fun z => (α₂ z).im) z := fun z hz =>
    continuous_im.continuousAt.comp (C.N₂.an z hz).continuousAt
  have s1 : ∀ z ∈ H, ContDiffAt ℝ ∞ (fun w => c₁ w * α₁ w) z := by
    intro z hz
    by_cases hzE : z ∈ E₁
    · exact (a1.smooth z hz).mul (((C.N₁.an z hzE).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [a3 z hz hzE] with w a; rw [a, zero_mul]
  have s2 : ∀ z ∈ H, ContDiffAt ℝ ∞ (fun w => c₂ w * α₂ w) z := by
    intro z hz
    by_cases hzE : z ∈ E₂
    · exact (b1.smooth z hz).mul (((C.N₂.an z hzE).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [b3 z hz hzE] with w a; rw [a, zero_mul]
  refine ⟨fun w => c₁ w * α₁ w - c₂ w * α₂ w + (1 - c₁ w - c₂ w) * κ w, ⟨fun z hz => ?_, ?_⟩,
    R₁ + 2, by linarith, R₂ + 2, by linarith, ?_, ?_⟩
  · exact ((s1 z hz).sub (s2 z hz)).add
      (((contDiffAt_const.sub (a1.smooth z hz)).sub (b1.smooth z hz)).mul k1.contDiffAt)
  · intro g hg
    have hFc := C.S.contF hg.1
    by_cases g1 : g ∈ E₁
    · have g2 : g ∉ E₂ := disjoint_left.1 C.dis g1
      have e2 := b3 g hg.2.1 g2
      by_cases gO : g ∈ O₁
      · have gO' : ∀ᶠ w in 𝓝 g, c₁ w = 1 := gO
        filter_upwards [e2, gO', a1.inv g hg, b1.inv g hg, C.N₁.inv g hg g1] with w u v x y z
        rw [x, y, z, u, v, h1]; push_cast; ring
      · have gK : g ∈ K := ⟨subset_closure hg, by
          rintro (h | h)
          · exact gO h
          · have := (e2.and h).self_of_nhds
            rw [this.1] at this; exact zero_ne_one this.2⟩
        filter_upwards [e2, hκ g gK, a1.inv g hg, b1.inv g hg, C.N₁.inv g hg g1] with w u v x y z
        rw [x, y, z, u, v.1, v.2, h1]; push_cast; ring
    · have e1 := a3 g hg.2.1 g1
      by_cases g2 : g ∈ E₂
      · by_cases gO : g ∈ O₂
        · have gO' : ∀ᶠ w in 𝓝 g, c₂ w = 1 := gO
          filter_upwards [e1, gO', a1.inv g hg, b1.inv g hg, C.N₂.inv g hg g2] with w u v x y z
          rw [x, y, z, u, v, h2]; push_cast; ring
        · have gK : g ∈ K := ⟨subset_closure hg, by
            rintro (h | h)
            · have := (e1.and h).self_of_nhds
              rw [this.1] at this; exact zero_ne_one this.2
            · exact gO h⟩
          filter_upwards [e1, hκ g gK, a1.inv g hg, b1.inv g hg, C.N₂.inv g hg g2] with w u v x y z
          rw [x, y, z, u, v.1, v.2, h2]; push_cast; ring
      · have e2 := b3 g hg.2.1 g2
        have gK : g ∈ K := ⟨subset_closure hg, by
          rintro (h | h)
          · have := (e1.and h).self_of_nhds
            rw [this.1] at this; exact zero_ne_one this.2
          · have := (e2.and h).self_of_nhds
            rw [this.1] at this; exact zero_ne_one this.2⟩
        filter_upwards [e1, e2, hκ g gK, a1.inv g hg, b1.inv g hg] with w u u' v x y
        rw [x, y, u, u', v.1, v.2]; ring
  · intro z hz hr
    filter_upwards [a2 z hz, (him₁ z hz).eventually (lt_mem_nhds hr),
      b3 z (C.N₁.sub hz) (disjoint_left.1 C.dis hz)] with w u v x
    rw [u, x, Real.smoothTransition.one_of_one_le (by linarith)]; simp
  · intro z hz hr
    filter_upwards [b2 z hz, (him₂ z hz).eventually (lt_mem_nhds hr),
      a3 z (C.N₂.sub hz) (disjoint_right.1 C.dis hz)] with w u v x
    rw [u, x, Real.smoothTransition.one_of_one_le (by linarith)]; simp

/-- **Existence of the Abel function on the surface**, with its behavior at the ends. -/
theorem exists_abel (h1 : m₁ = 1) (h2 : m₂ = -1) : ∃ Φ : ℂ → ℂ, (∀ z ∈ H, AnalyticAt ℂ Φ z) ∧
    (∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, Φ (F w) = Φ w + 1) ∧
    (∃ r₁ ≥ R₁, ∃ G₁ : ℂ → ℂ, ∃ c₁ : ℂ, (∀ ζ : ℂ, r₁ < ζ.im → AnalyticAt ℂ G₁ ζ) ∧
      (∀ ζ, G₁ (ζ + 1) = G₁ ζ) ∧ Tendsto G₁ (comap Complex.im atTop) (𝓝 0) ∧
      Tendsto (deriv G₁) (comap Complex.im atTop) (𝓝 0) ∧
      ∀ z ∈ E₁, r₁ < (α₁ z).im → Φ z = α₁ z + G₁ (α₁ z) + c₁) ∧
    ∃ r₂ ≥ R₂, ∃ G₂ : ℂ → ℂ, ∃ c₂ : ℂ, (∀ ζ : ℂ, r₂ < ζ.im → AnalyticAt ℂ G₂ ζ) ∧
      (∀ ζ, G₂ (ζ + 1) = G₂ ζ) ∧ Tendsto G₂ (comap Complex.im atTop) (𝓝 0) ∧
      Tendsto (deriv G₂) (comap Complex.im atTop) (𝓝 0) ∧
      ∀ z ∈ E₂, r₂ < (α₂ z).im → Φ z = - α₂ z + G₂ (α₂ z) + c₂ := by
  obtain ⟨A, hA, s₁, hs₁, s₂, hs₂, hA₁, hA₂⟩ := C.model h1 h2
  -- `∂̄A` is square integrable
  have hAD : ∀ z ∈ H, ContinuousAt (Dw A) z ∧ ContinuousAt (Db A) z := fun z hz =>
    Surf.continuousAt_D (hA.smooth z hz)
  have hν : MemLp (fun z => - Db A z) 2 (volume.restrict H) := by
    refine C.memLp_ends (r₁ := s₁) (r₂ := s₂) (fun z hz => (hAD z hz).2.neg) ?_ ?_
    · intro z hz hr
      rw [Db_congr (hA₁ z hz hr),
        (hol_wirtinger (C.N₁.an z hz).differentiableAt.hasDerivAt).2, neg_zero]
    · intro z hz hr
      rw [Db_congr (hA₂ z hz hr),
        (hol_wirtinger (C.N₂.an z hz).differentiableAt.hasDerivAt.fun_neg).2, neg_zero]
  -- the minimizing sequence
  have hseq := fun n : ℕ => C.dense hν (show (0:ℝ) < 1 / (n + 1) by positivity)
  choose φ hφ hφn using hseq
  set x : ℕ → LH H := fun n => (C.S.memLp_D (hφ n) 2).2.toLp with hx
  set y : ℕ → LH H := fun n => (C.S.memLp_D (hφ n) 2).1.toLp with hy
  have hxt : Tendsto x atTop (𝓝 hν.toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hφn n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hxy : ∀ n m, ‖y n - y m‖ = ‖x n - x m‖ := by
    intro n m
    have hT := (hφ n).add ((hφ m).smul (-1))
    have e : ∀ z ∈ H, Dw (fun w => φ n w + -1 * φ m w) z = Dw (φ n) z - Dw (φ m) z ∧
        Db (fun w => φ n w + -1 * φ m w) z = Db (φ n) z - Db (φ m) z := by
      intro z hz
      have d1 := ((hφ n).smooth z hz).differentiableAt (by simp)
      have d2 := ((hφ m).smooth z hz).differentiableAt (by simp)
      have e1 := wirtinger_mul (differentiableAt_const (𝕜 := ℝ) (-1:ℂ)) d2
      have e2 := wirtinger_add d1 (d2.const_mul (-1:ℂ))
      rw [e2.1, e2.2, e1.1, e1.2, (wirtinger_const _ z).1, (wirtinger_const _ z).2]
      constructor <;> ring
    have := C.S.norm_D hT
    have f1 : (C.S.memLp_D hT 2).1.toLp = y n - y m := by
      rw [hy]; simp only
      rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
      filter_upwards [ae_restrict_mem C.S.measH] with z hz using (e z hz).1
    have f2 : (C.S.memLp_D hT 2).2.toLp = x n - x m := by
      rw [hx]; simp only
      rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
      filter_upwards [ae_restrict_mem C.S.measH] with z hz using (e z hz).2
    rw [← f1, ← f2, this]
  have hyc : CauchySeq y := by
    have := hxt.cauchySeq
    rw [Metric.cauchySeq_iff'] at this ⊢
    intro ε hε
    obtain ⟨n₀, h⟩ := this ε hε
    exact ⟨n₀, fun n hn => by rw [dist_eq_norm, hxy, ← dist_eq_norm]; exact h n hn⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hyc
  have ham : MemLp a 2 (volume.restrict H) := Lp.memLp a
  -- pairings
  have pair : ∀ {f g : ℂ → ℂ} (hf : MemLp f 2 (volume.restrict H))
      (hg : MemLp g 2 (volume.restrict H)),
      ⟪(memLp_conj hg).toLp, hf.toLp⟫_ℂ = ∫ z in H, f z * g z := by
    intro f g hf hg
    rw [inner_toLp]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  have hweak : ∀ ψ, TS F p q H V ψ → (∀ φ c, CS F H V φ c → ∫ z in H, wed φ ψ z = 0) →
      ∫ z in H, (a z * Db ψ z - (- Db A z) * Dw ψ z) = 0 := by
    intro ψ hψ h
    have g1 := (C.S.memLp_D hψ 2).2
    have g2 := (C.S.memLp_D hψ 2).1
    have l1 : Tendsto (fun n => ⟪(memLp_conj g1).toLp, y n⟫_ℂ) atTop
        (𝓝 (⟪(memLp_conj g1).toLp, a⟫_ℂ)) := tendsto_const_nhds.inner ha
    have l2 : Tendsto (fun n => ⟪(memLp_conj g2).toLp, x n⟫_ℂ) atTop
        (𝓝 (⟪(memLp_conj g2).toLp, hν.toLp⟫_ℂ)) := tendsto_const_nhds.inner hxt
    have l3 : ∀ n, ⟪(memLp_conj g1).toLp, y n⟫_ℂ = ⟪(memLp_conj g2).toLp, x n⟫_ℂ := by
      intro n
      have h3 := h (φ n) 0 (hφ n).toCS
      rw [hx, hy]; simp only
      have h4 : ∫ z in H, wed (φ n) ψ z =
          (∫ z in H, Dw (φ n) z * Db ψ z) - ∫ z in H, Db (φ n) z * Dw ψ z :=
        integral_sub ((C.S.memLp_D (hφ n) 2).1.integrable_mul g1)
          ((C.S.memLp_D (hφ n) 2).2.integrable_mul g2)
      rw [pair (C.S.memLp_D (hφ n) 2).1 g1, pair (C.S.memLp_D (hφ n) 2).2 g2, ← sub_eq_zero,
        ← h4, h3]
    have l4 := tendsto_nhds_unique (l1.congr l3) l2
    have l5 := pair ham g1
    rw [Lp.toLp_coeFn] at l5
    have l6 : ∫ z in H, (a z * Db ψ z - (- Db A z) * Dw ψ z) =
        (∫ z in H, a z * Db ψ z) - ∫ z in H, (- Db A z) * Dw ψ z :=
      integral_sub (ham.integrable_mul g1) (hν.integrable_mul g2)
    rw [l6, ← l5, ← pair hν g2, l4,
      sub_self]
  -- the holomorphic differential
  obtain ⟨b, hb1, hb2, hb3⟩ := C.S.weyl_T (k := fun z => Dw A z + a z)
    (fun K h1 h2 h3 => ((C.S.LI_of_cont fun z hz => (hAD z hz).1) K h1 h2 h3).add
      (C.S.LI_of_L2 ham K h1 h2 h3)) (by
    intro ψ hψ h
    have h3 := h A 1 hA
    have h4 := hweak ψ hψ h
    have g1 := (C.S.memLp_D hψ 2).2
    have g2 := (C.S.memLp_D hψ 2).1
    have h5 := integral_add (C.S.integrable_wed hA hψ)
      ((ham.integrable_mul g1).sub (hν.integrable_mul g2))
    simp only [Pi.sub_apply, Pi.mul_apply] at h5
    rw [h3, h4, add_zero] at h5
    rw [← h5]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [wed]; ring)
  have fin : ∀ {E X : Set ℂ} {f : ℂ → ℂ}, X ⊆ H → MeasurableSet X →
      (∀ᵐ z, z ∈ X → f z = a z) → ∫⁻ z in X, ‖f z‖ₑ ^ 2 ≠ ⊤ := by
    intro E X f hX hXm hf
    have h3 : ∫⁻ z in X, ‖f z‖ₑ ^ 2 = ∫⁻ z in X, ‖a z‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hXm).2 hf] with z hz; rw [hz]
    rw [h3]
    refine ((lintegral_mono_set hX).trans_lt ?_).ne
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        ham.aestronglyMeasurable).1 ham.eLpNorm_lt_top
    simpa using this
  -- the ends
  have N₁' := C.N₁.restrict hs₁
  have N₂' := C.N₂.restrict hs₂
  set X₁ := {z | z ∈ E₁ ∧ s₁ < (α₁ z).im} with hX₁
  set X₂ := {z | z ∈ E₂ ∧ s₂ < (α₂ z).im} with hX₂
  have kF₁ : ∀ z ∈ GG F H V, z ∈ X₁ → ∀ᶠ w in 𝓝 z,
      (b (F w) - deriv α₁ (F w)) * deriv F w = b w - deriv α₁ w := by
    intro z hz hzX
    filter_upwards [hb3 z hz, (N₁'.inv z hz hzX).eventually_nhds, C.S.opn.mem_nhds hz.1,
      (C.S.contF hz.1).eventually (N₁'.an _ ((N₁'.glueE z hz).1 hzX)).eventually_analyticAt]
      with w u v x y
    rw [sub_mul, u, End.deriv_F C.S x v y.differentiableAt]
  have kF₂ : ∀ z ∈ GG F H V, z ∈ X₂ → ∀ᶠ w in 𝓝 z,
      (b (F w) + deriv α₂ (F w)) * deriv F w = b w + deriv α₂ w := by
    intro z hz hzX
    filter_upwards [hb3 z hz, (N₂'.inv z hz hzX).eventually_nhds, C.S.opn.mem_nhds hz.1,
      (C.S.contF hz.1).eventually (N₂'.an _ ((N₂'.glueE z hz).1 hzX)).eventually_analyticAt]
      with w u v x y
    rw [add_mul, u, End.deriv_F C.S x v y.differentiableAt]
  obtain ⟨r₁, hr₁, G₁, a1, a2, a3, a4, a5⟩ := N₁'.primitive C.S
    (k := fun z => b z - deriv α₁ z)
    (fun z hz => (hb1 z (N₁'.sub hz)).sub (N₁'.an z hz).deriv) kF₁
    (fin (E := E₁) N₁'.sub (N₁'.measE C.S) (by
      filter_upwards [hb2] with z hz hzX
      rw [← hz (N₁'.sub hzX), Dw_congr (hA₁ z hzX.1 hzX.2),
        (hol_wirtinger (C.N₁.an z hzX.1).differentiableAt.hasDerivAt).1]; ring))
  obtain ⟨r₂, hr₂, G₂, b1, b2, b3, b4, b5⟩ := N₂'.primitive C.S.symm
    (k := fun z => b z + deriv α₂ z)
    (fun z hz => (hb1 z (N₂'.sub hz)).add (N₂'.an z hz).deriv) kF₂
    (fin (E := E₂) N₂'.sub (N₂'.measE C.S.symm) (by
      filter_upwards [hb2] with z hz hzX
      rw [← hz (N₂'.sub hzX), Dw_congr (hA₂ z hzX.1 hzX.2),
        (hol_wirtinger (C.N₂.an z hzX.1).differentiableAt.hasDerivAt.fun_neg).1]; ring))
  obtain ⟨M₁, c1, c2, c3⟩ := C.N₁.lift C.S (hs₁.le.trans hr₁) a1 a2
  obtain ⟨M₂, d1, d2, d3⟩ := C.N₂.lift C.S.symm (hs₂.le.trans hr₂) b1 b2
  have e1 : ∀ z ∈ E₁, r₁ + 2 < (α₁ z).im →
      (fun w => A w + (M₁ w + M₂ w)) =ᶠ[𝓝 z] fun w => α₁ w + G₁ (α₁ w) := by
    intro z hz hr
    filter_upwards [hA₁ z hz (by linarith [hr₁.le]), c2 z hz hr,
      d3 z (C.N₁.sub hz) (disjoint_left.1 C.dis hz)] with w t u v
    rw [t, u, v, add_zero]
  have e2 : ∀ z ∈ E₂, r₂ + 2 < (α₂ z).im →
      (fun w => A w + (M₁ w + M₂ w)) =ᶠ[𝓝 z] fun w => - α₂ w + G₂ (α₂ w) := by
    intro z hz hr
    filter_upwards [hA₂ z hz (by linarith [hr₂.le]), d2 z hz hr,
      c3 z (C.N₂.sub hz) (disjoint_right.1 C.dis hz)] with w t u v
    rw [t, u, v, zero_add]
  have n1 := N₁'.near_deriv C.S hr₁ a1 a2 kF₁ a5
  have n2 := N₂'.near_deriv C.S.symm hr₂ b1 b2 kF₂ b5
  obtain ⟨χ, h3, h4, h5⟩ := C.primC hb1 hb3 (hA.add (c1.add d1)) (r₁ := r₁ + 2) (r₂ := r₂ + 2)
    (fun z hz hr => by
      filter_upwards [n1 z ⟨hz, by linarith [hr₁.le]⟩ (by linarith), (e1 z hz hr).eventually_nhds,
        (C.N₁.an z hz).eventually_analyticAt] with w u v x
      have := (x.differentiableAt.hasDerivAt.add u).congr_of_eventuallyEq v
      exact this.congr_deriv (by ring))
    (fun z hz hr => by
      filter_upwards [n2 z ⟨hz, by linarith [hr₂.le]⟩ (by linarith), (e2 z hz hr).eventually_nhds,
        (C.N₂.an z hz).eventually_analyticAt] with w u v x
      have := (x.differentiableAt.hasDerivAt.fun_neg.add u).congr_of_eventuallyEq v
      exact this.congr_deriv (by ring))
  obtain ⟨cp, hcp⟩ := h3.cp
  obtain ⟨cq, hcq⟩ := h3.cq
  obtain ⟨t₁, ht₁⟩ := C.N₁.small C.S hcp
  obtain ⟨t₂, ht₂⟩ := C.N₂.small C.S.symm hcq
  refine ⟨_, h4, fun g hg => ?_, ⟨max (r₁ + 2) t₁, ?_, G₁, cp, fun ζ hζ => a1 ζ ?_, a2, a3, a4,
    fun z hz hr => ?_⟩, ⟨max (r₂ + 2) t₂, ?_, G₂, cq, fun ζ hζ => b1 ζ ?_, b2, b3, b4,
    fun z hz hr => ?_⟩⟩
  · filter_upwards [((hA.add (c1.add d1)).add h3.toCS).inv g hg] with w hw
    rw [hw]; ring
  · linarith [le_max_left (r₁ + 2) t₁, hr₁.le]
  · linarith [le_max_left (r₁ + 2) t₁]
  · have u := (e1 z hz ((le_max_left _ _).trans_lt hr)).self_of_nhds
    have v : χ z = cp := ht₁ z hz ((le_max_right _ _).trans_lt hr)
    simp only at u ⊢
    rw [u, v]
  · linarith [le_max_left (r₂ + 2) t₂, hr₂.le]
  · linarith [le_max_left (r₂ + 2) t₂]
  · have u := (e2 z hz ((le_max_left _ _).trans_lt hr)).self_of_nhds
    have v : χ z = cq := ht₂ z hz ((le_max_right _ _).trans_lt hr)
    simp only at u ⊢
    rw [u, v]

end Cyl

end Shishikura
