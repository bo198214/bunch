import ShishikuraLean.CurveSurf

/-!
# The other fixed point

Complex conjugation exchanges the two fixed points: it turns the end at `q` into an end at `p`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- The conjugate function. -/
def cj (F : ℂ → ℂ) : ℂ → ℂ := fun z => conj (F (conj z))

/-- The conjugate set. -/
def cS (H : Set ℂ) : Set ℂ := {z | conj z ∈ H}

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O D H V : Set ℂ}

lemma cj_cj (F : ℂ → ℂ) : cj (cj F) = F := by ext z; simp [cj]
lemma cS_cS (H : Set ℂ) : cS (cS H) = H := by ext z; simp [cS]
lemma mem_cS {z : ℂ} : z ∈ cS H ↔ conj z ∈ H := Iff.rfl

lemma tendsto_conj (z : ℂ) : Tendsto (fun w : ℂ => conj w) (𝓝 z) (𝓝 (conj z)) :=
  Complex.continuous_conj.tendsto z

lemma cS_nhds {z : ℂ} (h : H ∈ 𝓝 z) : cS H ∈ 𝓝 (conj z) := by
  have := tendsto_conj (conj z)
  rw [conj_conj] at this
  exact this h

lemma cS_open (h : IsOpen H) : IsOpen (cS H) := h.preimage Complex.continuous_conj

lemma hasDerivAt_cj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasDerivAt (cj f) (conj f') (conj z) := h.conj_conj

lemma deriv_cj (f : ℂ → ℂ) (z : ℂ) : deriv (cj f) (conj z) = conj (deriv f z) := by
  have key : ∀ (f : ℂ → ℂ) z, DifferentiableAt ℂ f z → deriv (cj f) (conj z) = conj (deriv f z) :=
    fun f z h => (hasDerivAt_cj h.hasDerivAt).deriv
  by_cases h : DifferentiableAt ℂ f z
  · exact key f z h
  · rw [deriv_zero_of_not_differentiableAt h, map_zero]
    refine deriv_zero_of_not_differentiableAt fun h2 => h ?_
    have := (hasDerivAt_cj h2.hasDerivAt).differentiableAt
    rwa [cj_cj, conj_conj] at this

lemma analyticAt_cj {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (cj f) (conj z) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at h ⊢
  have h1 := tendsto_conj (conj z)
  rw [conj_conj] at h1
  filter_upwards [h1.eventually h] with w hw
  have := (hasDerivAt_cj hw.hasDerivAt).differentiableAt
  rwa [conj_conj] at this

lemma tendsto_conj_within (z : ℂ) (H : Set ℂ) :
    Tendsto (fun w : ℂ => conj w) (𝓝[H] z) (𝓝[cS H] (conj z)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_conj z).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [mem_cS, conj_conj]; exact hw

lemma GG_cj : GG (cj F) (cS H) (cS V) = cS (GG F H V) := by
  ext z
  simp only [GG, cS, cj, mem_ofPred_eq, conj_conj]

/-- The end of the conjugate picture. -/
lemma End.conj {E : Set ℂ} {α : ℂ → ℂ} {r : ℝ}
    (N : End (cj F) (conj q) (cS H) (cS V) E α r 1) :
    End F q H V (cS E) (fun z => - cj α z) r (-1) := by
  have hGG : ∀ g, g ∈ GG F H V ↔ conj g ∈ GG (cj F) (cS H) (cS V) := by
    intro g; rw [GG_cj, mem_cS, conj_conj]
  have hF : ∀ g, conj (F g) = cj F (conj g) := fun g => by simp [cj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have := N.sub hz
    rwa [mem_cS, conj_conj] at this
  · exact (tendsto_conj_within q H).eventually N.nhd
  · intro z hz
    filter_upwards [(tendsto_conj z).eventually (N.opn _ hz)] with w hw h
    exact hw (by rw [mem_cS, conj_conj]; exact h)
  · intro g hg
    rw [mem_cS, mem_cS, hF]; exact N.glueE _ ((hGG g).1 hg)
  · intro z hz
    have := analyticAt_cj (N.an _ hz)
    rw [conj_conj] at this; exact this.neg
  · intro z hz
    have h1 := deriv_cj α (conj z)
    rw [conj_conj] at h1
    have h2 : deriv (fun z => - cj α z) z = - deriv (cj α) z := deriv.fun_neg
    rw [h2, h1, neg_ne_zero, Ne, map_eq_zero]
    exact N.ne _ hz
  · intro g hg hgE
    filter_upwards [(tendsto_conj g).eventually (N.inv _ ((hGG g).1 hg) hgE)] with w hw
    simp only [cj] at hw ⊢
    rw [conj_conj] at hw
    rw [hw]; simp; ring
  · intro z hz
    simpa [cj] using N.im _ hz
  · intro ζ hζ
    obtain ⟨z, hz, n, hn⟩ := N.surj (-conj ζ) (by simpa using hζ)
    refine ⟨conj z, by rw [mem_cS, conj_conj]; exact hz, -n, ?_⟩
    simp only [cj, conj_conj]
    rw [hn]; simp; ring
  · intro z hz w hw n h
    have h1 : α (conj z) = α (conj w) + (-n : ℤ) := by
      have := congrArg conj h
      simp only [cj, map_neg, map_add, conj_conj, map_intCast] at this
      push_cast; linear_combination -this
    rcases N.uniq _ hz _ hw (-n) h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by omega, (starRingEnd ℂ).injective b⟩
    · refine Or.inr (Or.inl ⟨(hGG z).2 a, (starRingEnd ℂ).injective ?_⟩)
      rw [b, hF]
    · refine Or.inr (Or.inr ⟨(hGG w).2 a, (starRingEnd ℂ).injective ?_⟩)
      rw [b, hF]
  · intro r' hr'
    have h1 := (N.closed r' hr').preimage Complex.continuous_conj
    convert h1 using 1
    ext z
    simp only [mem_insert_iff, mem_ofPred_eq, mem_preimage, mem_cS, cj, neg_im, conj_im, neg_neg]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ((starRingEnd ℂ).injective h)
      · exact Or.inr h
  · refine (N.top.comp (tendsto_conj_within q H)).congr fun z => ?_
    simp [cj]

lemma Adm.conj (A : Adm F p q γ γ' O) : Adm (cj F) (conj q) (conj p) (fun t => conj (γ (1 - t)))
    (fun t => - conj (γ' (1 - t))) (cS O) := by
  have h01 : ∀ t ∈ Icc (0:ℝ) 1, 1 - t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, by simp [A.at1], by simp [A.at0], cS_open A.opn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : HasDerivWithinAt (fun t : ℝ => 1 - t) (-1) (Icc 0 1) t :=
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
    have h2 := (A.deriv (1 - t) (h01 t ht)).scomp t h1 (fun s hs => h01 s hs)
    have h3 := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt t h2
    have h4 : HasDerivWithinAt (fun t : ℝ => conj (γ (1 - t))) (conj ((-1:ℝ) • γ' (1 - t)))
      (Icc 0 1) t := h3
    exact h4.congr_deriv (by simp)
  · exact (Complex.continuous_conj.comp_continuousOn (A.cont'.comp hc h01)).neg
  · intro t ht
    simpa using A.ne' _ (h01 t ht)
  · intro s hs t ht h
    have := A.inj (h01 s hs) (h01 t ht) ((starRingEnd ℂ).injective h)
    linarith
  · intro t ht
    rw [mem_cS, conj_conj]; exact A.sub (h01 t ht)
  · intro z hz
    have h1 := (A.hol.differentiableAt (A.opn.mem_nhds hz)).hasDerivAt
    have h2 := (hasDerivAt_cj h1).differentiableAt
    rw [conj_conj] at h2; exact h2.differentiableWithinAt
  · intro z hz w hw h
    exact (starRingEnd ℂ).injective (A.injF hz hw ((starRingEnd ℂ).injective h))
  · simp [cj, A.fq]
  · simp [cj, A.fp]
  · intro s hs t ht h
    have h1 : γ (1 - s) = F (γ (1 - t)) := by
      have := (starRingEnd ℂ).injective h
      rwa [conj_conj] at this
    rcases A.meet _ (h01 s hs) _ (h01 t ht) h1 with h2 | h2
    · right; rw [h2]
    · left; rw [h2]

lemma JC_conj : JC (cj F) (fun t => conj (γ (1 - t))) = cS (JC F γ) := by
  have h01 : ∀ t ∈ Icc (0:ℝ) 1, 1 - t ∈ Icc (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ext z
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl ⟨1 - t, h01 t ht, by simp⟩
    · exact Or.inr ⟨1 - t, h01 t ht, by simp [cj]⟩
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact Or.inl ⟨1 - t, h01 t ht, by simp [h]⟩
    · refine Or.inr ⟨1 - t, h01 t ht, ?_⟩
      rw [Function.comp_apply] at h
      simp [cj, h]

lemma closure_cS (D : Set ℂ) : closure (cS D) = cS (closure D) :=
  (Complex.conjCLE.toHomeomorph.preimage_closure D).symm

lemma cS_eq_image (D : Set ℂ) : cS D = (fun z : ℂ => conj z) '' D := by
  ext z
  constructor
  · intro h; exact ⟨conj z, h, by simp⟩
  · rintro ⟨w, hw, rfl⟩; rw [mem_cS]; simpa using hw

lemma Rgn.conj (R : Rgn F γ D) : Rgn (cj F) (fun t => conj (γ (1 - t))) (cS D) := by
  refine ⟨cS_open R.opn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cS_eq_image]; exact R.conn.image _ Complex.continuous_conj.continuousOn
  · rw [cS_eq_image]; exact R.ne.image _
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 R.bdd
    exact isBounded_iff_forall_norm_le.2 ⟨C, fun z hz => by simpa using hC _ hz⟩
  · rw [JC_conj, disjoint_left]
    exact fun z h1 h2 => disjoint_left.1 R.disj h1 h2
  · rw [JC_conj, closure_cS]
    exact fun z hz => R.cl hz

lemma OnSide.conj {t : ℝ} (h : OnSide γ γ' D (-1) t) :
    OnSide (fun t => conj (γ (1 - t))) (fun t => - conj (γ' (1 - t))) (cS D) (-1) (1 - t) := by
  refine h.mono fun ε hε => ?_
  rw [mem_cS]
  convert hε using 1
  simp

end Shishikura
