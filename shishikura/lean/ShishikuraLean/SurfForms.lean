import ShishikuraLean.SurfEnd

/-!
# Differentials on the glued surface

The only topological property of the surface that we need is `Exact`: each closed differential
that vanishes near `p` and `q` is the differential of a function. We conclude that holomorphic
differentials have primitives, and that there are no square integrable ones except `0`.
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- Closed differentials that vanish near `p` and `q` are exact on the glued surface. -/
def Exact (F : ℂ → ℂ) (p q : ℂ) (H V : Set ℂ) : Prop :=
  ∀ a b : ℂ → ℂ, (∀ z ∈ H, ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z) →
    (∀ z ∈ H, ∀ᶠ w in 𝓝 z, Db a w = Dw b w) →
    (∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, a (F w) * deriv F w = a w ∧ b (F w) * conj (deriv F w) = b w) →
    (∀ᶠ z in 𝓝 p, a z = 0 ∧ b z = 0) → (∀ᶠ z in 𝓝 q, a z = 0 ∧ b z = 0) →
    ∃ φ, TS F p q H V φ ∧ ∀ z ∈ H, Dw φ z = a z ∧ Db φ z = b z

lemma contDiffAt_D {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (Dw f) z ∧ ContDiffAt ℝ ∞ (Db f) z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) z := h.fderiv_right (m := ∞) (by simp)
  have h2 : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w v) z := fun v =>
    h1.clm_apply contDiffAt_const
  constructor
  · unfold Dw; exact ((h2 1).sub (contDiffAt_const.mul (h2 I))).div_const _
  · unfold Db; exact ((h2 1).add (contDiffAt_const.mul (h2 I))).div_const _

lemma D_comm {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ 2 f z) : Db (Dw f) z = Dw (Db f) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : ∀ v : ℂ, HasFDerivAt (fun w => fderiv ℝ f w v)
      ((fderiv ℝ (fderiv ℝ f) z).flip v) z := by
    intro v
    have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using this
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ (fderiv ℝ f) z v u :=
    (h.isSymmSndFDerivAt (by simp))
  have e1 : HasFDerivAt (Dw f) (((2:ℂ)⁻¹) • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
      I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
    have := ((h2 1).sub ((h2 I).const_mul I)).mul_const ((2:ℂ)⁻¹)
    exact this
  have e2 : HasFDerivAt (Db f) (((2:ℂ)⁻¹) • ((fderiv ℝ (fderiv ℝ f) z).flip 1 +
      I • (fderiv ℝ (fderiv ℝ f) z).flip I)) z := by
    have := ((h2 1).add ((h2 I).const_mul I)).mul_const ((2:ℂ)⁻¹)
    exact this
  rw [Db, Dw, e1.fderiv, e2.fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hs I 1]; ring

lemma two_le_inf : (2:WithTop ℕ∞) ≤ ∞ := by
  have : ((2:ℕ∞) : WithTop ℕ∞) ≤ ((⊤:ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  exact this

lemma D_comm' {f : ℂ → ℂ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ w in 𝓝 z, Db (Dw f) w = Dw (Db f) w :=
  ((h.of_le two_le_inf).eventually (by simp)).mono
    fun _ h => D_comm h

lemma hol_wirtinger {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) : Dw f z = d ∧ Db f z = 0 :=
  h.lin.wirtinger

variable {F : ℂ → ℂ} {p q : ℂ} {H V : Set ℂ}

lemma CS.add {φ ψ : ℂ → ℂ} {c d : ℂ} (h : CS F H V φ c) (h' : CS F H V ψ d) :
    CS F H V (fun z => φ z + ψ z) (c + d) where
  smooth z hz := (h.smooth z hz).add (h'.smooth z hz)
  inv z hz := by
    filter_upwards [h.inv z hz, h'.inv z hz] with w a b
    rw [a, b]; ring

lemma CS.mul {φ ψ : ℂ → ℂ} (h : CS F H V φ 0) (h' : CS F H V ψ 0) :
    CS F H V (fun z => φ z * ψ z) 0 where
  smooth z hz := (h.smooth z hz).mul (h'.smooth z hz)
  inv z hz := by
    filter_upwards [h.inv z hz, h'.inv z hz] with w a b
    rw [a, b]; ring

lemma CS.const (c : ℂ) : CS F H V (fun _ => c) 0 where
  smooth z hz := contDiffAt_const
  inv z hz := by simp

lemma TS.add {φ ψ : ℂ → ℂ} (h : TS F p q H V φ) (h' : TS F p q H V ψ) :
    TS F p q H V (fun z => φ z + ψ z) where
  toCS := by simpa using h.toCS.add h'.toCS
  cp := by
    obtain ⟨c, hc⟩ := h.cp; obtain ⟨d, hd⟩ := h'.cp
    exact ⟨c + d, by filter_upwards [hc, hd] with z a b; rw [a, b]⟩
  cq := by
    obtain ⟨c, hc⟩ := h.cq; obtain ⟨d, hd⟩ := h'.cq
    exact ⟨c + d, by filter_upwards [hc, hd] with z a b; rw [a, b]⟩

lemma TS.smul {φ : ℂ → ℂ} (h : TS F p q H V φ) (c : ℂ) : TS F p q H V (fun z => c * φ z) where
  toCS := (CS.const c).mul h.toCS
  cp := by
    obtain ⟨d, hd⟩ := h.cp; exact ⟨c * d, by filter_upwards [hd] with z a; rw [a]⟩
  cq := by
    obtain ⟨d, hd⟩ := h.cq; exact ⟨c * d, by filter_upwards [hd] with z a; rw [a]⟩

lemma Surf.symm (S : Surf F p q H V) : Surf F q p H V where
  pq := S.pq.symm
  compact := by rw [insert_comm]; exact S.compact
  p_notMem := S.q_notMem
  q_notMem := S.p_notMem
  opn := S.opn
  hol := S.hol
  ne := S.ne
  inj := S.inj
  disj := S.disj
  side := S.side
  bdry := S.bdry
  null := S.null
  pV := S.qV
  qV := S.pV
  pFV := S.qFV
  qFV := S.pFV
  cl := by rw [insert_comm]; exact S.cl
  clF := by rw [insert_comm]; exact S.clF

/-- The differential of a function on the surface is a differential on the surface. -/
lemma CS.D_inv (S : Surf F p q H V) {φ : ℂ → ℂ} {c : ℂ} (h : CS F H V φ c) {g : ℂ}
    (hg : g ∈ GG F H V) : ∀ᶠ w in 𝓝 g, Dw φ (F w) * deriv F w = Dw φ w ∧
      Db φ (F w) * conj (deriv F w) = Db φ w := by
  have h1 := (S.contF hg.1).eventually (((h.smooth _ hg.2.2).of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  filter_upwards [(h.inv g hg).eventually_nhds, S.opn.mem_nhds hg.1, h1,
    ((h.smooth _ hg.2.1).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with w a b d e
  have h2 := S.Db_F b (d.differentiableAt (by simp))
  have h3 := wirtinger_add (e.differentiableAt (by simp)) (differentiableAt_const (𝕜 := ℝ) c)
  rw [(wirtinger_const c w).1, (wirtinger_const c w).2, add_zero, add_zero] at h3
  have h4 : (fun w => φ (F w)) =ᶠ[𝓝 w] fun w => φ w + c := a
  rw [← h2.1, ← h2.2, Dw_congr h4, Db_congr h4, h3.1, h3.2]
  exact ⟨rfl, rfl⟩

/-! ### Cutoff functions at an end -/

lemma End.cut {E : Set ℂ} {α : ℂ → ℂ} {R : ℝ} {m : ℤ} (S : Surf F p q H V)
    (N : End F p H V E α R m) {r : ℝ} (hr : R < r) : ∃ c : ℂ → ℂ, CS F H V c 0 ∧
      (∀ z ∈ E, c =ᶠ[𝓝 z] fun w => ((Real.smoothTransition ((α w).im - r) : ℝ) : ℂ)) ∧
      (∀ z ∈ H, z ∉ E → c =ᶠ[𝓝 z] fun _ => 0) ∧ (∀ᶠ z in 𝓝 p, c z = 1) ∧
      ∀ᶠ z in 𝓝 q, c z = 0 := by
  classical
  have him : ∀ z ∈ E, ContinuousAt (fun z => (α z).im) z := fun z hz =>
    continuous_im.continuousAt.comp (N.an z hz).continuousAt
  set A : ℝ → Set ℂ := fun s => insert p {z | z ∈ E ∧ s ≤ (α z).im} with hA
  set B : ℝ → Set ℂ := fun s => insert q {z | z ∈ H ∧ (z ∈ E → (α z).im ≤ s)} with hB
  have hBc : ∀ s, IsClosed (B s) := by
    intro s
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hzq : z ≠ q := fun h => hz (Or.inl h)
    by_cases hzp : z = p
    · subst hzp
      filter_upwards [eventually_nhdsWithin_iff.1 (N.nhd.and (N.top.eventually_gt_atTop s)),
        isOpen_ne.mem_nhds hzq] with w h1 h2 h3
      rcases h3 with h3 | h3
      · exact h2 h3
      · have := h1 h3.1
        exact absurd (h3.2 this.1) (not_le.2 this.2)
    by_cases hzH : z ∈ H
    · have h1 : z ∈ E ∧ s < (α z).im := by
        by_contra h
        exact hz (Or.inr ⟨hzH, fun h2 => not_lt.1 fun h3 => h ⟨h2, h3⟩⟩)
      filter_upwards [N.opn z h1.1, (him z h1.1).eventually (lt_mem_nhds h1.2),
        isOpen_ne.mem_nhds hzq] with w a b c h3
      rcases h3 with h3 | h3
      · exact c h3
      · exact absurd (h3.2 (a h3.1)) (not_le.2 b)
    · filter_upwards [S.notMem_near hzH hzp hzq, isOpen_ne.mem_nhds hzq] with w a b h3
      rcases h3 with h3 | h3
      exacts [b h3, a h3.1]
  have hd : ∀ s t, s < t → Disjoint (A t) (B s) := by
    intro s t hst
    refine disjoint_left.2 ?_
    rintro z (rfl | h1) (h2 | h2)
    · exact S.pq h2
    · exact S.p_notMem h2.1
    · subst h2; exact S.q_notMem (N.sub h1.1)
    · linarith [h1.2, h2.2 h1.1]
  obtain ⟨r', hr1, hr2⟩ := exists_between hr
  obtain ⟨U₁, W₁, hU₁, hW₁, hAU₁, hBW₁, hUW₁⟩ :=
    normal_separation (N.closed r hr) (hBc r') (hd r' r hr2)
  obtain ⟨U₂, W₂, hU₂, hW₂, hAU₂, hBW₂, hUW₂⟩ :=
    normal_separation (N.closed (r + 2) (by linarith)) (hBc (r + 1))
      (hd (r + 1) (r + 2) (by linarith))
  set f : ℂ → ℂ := fun w => ((Real.smoothTransition ((α w).im - r) : ℝ) : ℂ) with hf
  set c : ℂ → ℂ := fun w => if w ∈ U₂ then 1 else if w ∈ U₁ then f w else 0 with hc
  have h1 : ∀ z ∈ E, c =ᶠ[𝓝 z] f := by
    intro z hz
    rcases lt_or_ge (r + 1) (α z).im with h | h
    · filter_upwards [hU₁.mem_nhds (hAU₁ (Or.inr ⟨hz, by linarith⟩)),
        (him z hz).eventually (lt_mem_nhds h)] with w a b
      have : f w = 1 := by
        rw [hf]; simp only; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp
      simp only [hc, a, this, ite_true, ite_self]
    · have hz2 : z ∈ W₂ := hBW₂ (Or.inr ⟨N.sub hz, fun _ => h⟩)
      have e2 : ∀ᶠ w in 𝓝 z, w ∉ U₂ := by
        filter_upwards [hW₂.mem_nhds hz2] with w a b using disjoint_left.1 hUW₂ b a
      rcases lt_or_ge (α z).im r with h' | h'
      · filter_upwards [e2, (him z hz).eventually (gt_mem_nhds h')] with w a b
        have : f w = 0 := by
          rw [hf]; simp only; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
        simp only [hc, a, this, ite_self, ite_false]
      · filter_upwards [e2, hU₁.mem_nhds (hAU₁ (Or.inr ⟨hz, h'⟩))] with w a b
        simp only [hc, a, b, ite_true, ite_false]
  have h0 : ∀ z ∈ W₁ ∩ W₂, c =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    filter_upwards [hW₁.mem_nhds hz.1, hW₂.mem_nhds hz.2] with w a b
    have a' : w ∉ U₁ := fun h => disjoint_left.1 hUW₁ h a
    have b' : w ∉ U₂ := fun h => disjoint_left.1 hUW₂ h b
    simp only [hc, a', b', ite_false]
  have h2 : ∀ z ∈ H, z ∉ E → c =ᶠ[𝓝 z] fun _ => 0 := fun z hz hzE =>
    h0 z ⟨hBW₁ (Or.inr ⟨hz, fun h => absurd h hzE⟩), hBW₂ (Or.inr ⟨hz, fun h => absurd h hzE⟩)⟩
  refine ⟨c, ⟨fun z hz => ?_, fun g hg => ?_⟩, h1, h2, ?_, h0 q ⟨hBW₁ (Or.inl rfl), hBW₂ (Or.inl rfl)⟩⟩
  · by_cases hzE : z ∈ E
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (h1 z hzE)
      have a : ContDiffAt ℝ ∞ α z := ((N.an z hzE).contDiffAt (n := ∞)).restrict_scalars ℝ
      have b : ContDiffAt ℝ ∞ (fun w => (α w).im - r) z :=
        (imCLM.contDiff.contDiffAt.comp z a).sub contDiffAt_const
      exact ofRealCLM.contDiff.contDiffAt.comp z
        ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z b)
    · exact contDiffAt_const.congr_of_eventuallyEq (h2 z hz hzE)
  · by_cases hgE : g ∈ E
    · filter_upwards [h1 g hgE, (S.contF hg.1).eventually (h1 _ ((N.glueE g hg).1 hgE)),
        N.inv g hg hgE] with w a b d
      rw [a, b, hf]; simp only; rw [d]; simp
    · filter_upwards [h2 g hg.2.1 hgE,
        (S.contF hg.1).eventually (h2 _ hg.2.2 fun h => hgE ((N.glueE g hg).2 h))] with w a b
      rw [a, b, add_zero]
  · filter_upwards [hU₂.mem_nhds (hAU₂ (Or.inl rfl))] with w a
    simp only [hc, a, ite_true]

/-! ### The surface with its two ends -/

/-- The glued surface as a cylinder: connected, closed differentials are exact, two ends. -/
structure Cyl (F : ℂ → ℂ) (p q : ℂ) (H V E₁ E₂ : Set ℂ) (α₁ α₂ : ℂ → ℂ) (R₁ R₂ : ℝ)
    (m₁ m₂ : ℤ) : Prop where
  S : Surf F p q H V
  conn : IsPreconnected H
  exact' : Exact F p q H V
  N₁ : End F p H V E₁ α₁ R₁ m₁
  N₂ : End F q H V E₂ α₂ R₂ m₂
  dis : Disjoint E₁ E₂
  p_end : NeBot (𝓝[H] p)
  q_end : NeBot (𝓝[H] q)

namespace Cyl

variable {E₁ E₂ : Set ℂ} {α₁ α₂ : ℂ → ℂ} {R₁ R₂ : ℝ} {m₁ m₂ : ℤ}
  (C : Cyl F p q H V E₁ E₂ α₁ α₂ R₁ R₂ m₁ m₂)
include C

lemma sickle : Sickle F p q H (GG F H V) where
  conn := C.conn
  compact := C.S.compact
  p_notMem := C.S.p_notMem
  q_notMem := C.S.q_notMem
  p_end := C.p_end
  q_end := C.q_end
  sub z hz := hz.2.1
  maps z hz := hz.2.2
  bdry z hz := by
    rcases C.S.bdry z hz with h | h | ⟨x, hx, rfl⟩
    · exact Or.inl h
    · by_cases hF : F z ∈ H
      · exact Or.inr (Or.inl ⟨h, hz, hF⟩)
      · exact Or.inl (C.S.nhds_of_left h hF)
    · by_cases hF : x ∈ H
      · exact Or.inr (Or.inr ⟨x, ⟨hx, hF, hz⟩, rfl⟩)
      · exact Or.inl (C.S.nhds_of_right hx hF)
  glue z hz := by filter_upwards [C.S.opn.mem_nhds hz.1] with w hw using C.S.side w hw

/-- Closed differentials that vanish at the ends are exact. -/
lemma exactC {a b : ℂ → ℂ} (hs : ∀ z ∈ H, ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z)
    (hc : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, Db a w = Dw b w)
    (hF : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, a (F w) * deriv F w = a w ∧
      b (F w) * conj (deriv F w) = b w) {r₁ r₂ : ℝ}
    (h1 : ∀ z ∈ E₁, r₁ < (α₁ z).im → ∀ᶠ w in 𝓝 z, a w = 0 ∧ b w = 0)
    (h2 : ∀ z ∈ E₂, r₂ < (α₂ z).im → ∀ᶠ w in 𝓝 z, a w = 0 ∧ b w = 0) :
    ∃ φ, TS F p q H V φ ∧ ∀ z ∈ H, Dw φ z = a z ∧ Db φ z = b z := by
  obtain ⟨c₁, a1, a2, a3, a4, a5⟩ := C.N₁.cut C.S (r := max r₁ R₁ + 1) (by
    linarith [le_max_right r₁ R₁])
  obtain ⟨c₂, b1, b2, b3, b4, b5⟩ := C.N₂.cut C.S.symm (r := max r₂ R₂ + 1) (by
    linarith [le_max_right r₂ R₂])
  -- the cutoff functions vanish where `a` and `b` do not
  have k1 : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, c₁ w = 0 ∨ (a w = 0 ∧ b w = 0) := by
    intro z hz
    by_cases hzE : z ∈ E₁
    · rcases lt_or_ge r₁ (α₁ z).im with h | h
      · filter_upwards [h1 z hzE h] with w hw using Or.inr hw
      · have := (continuous_im.continuousAt.comp (C.N₁.an z hzE).continuousAt).eventually
          (gt_mem_nhds (show (α₁ z).im < max r₁ R₁ + 1 by linarith [le_max_left r₁ R₁]))
        filter_upwards [a2 z hzE, this] with w u v
        left; rw [u, Real.smoothTransition.zero_of_nonpos (by simpa using v.le)]; simp
    · filter_upwards [a3 z hz hzE] with w hw using Or.inl hw
  have k2 : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, c₂ w = 0 ∨ (a w = 0 ∧ b w = 0) := by
    intro z hz
    by_cases hzE : z ∈ E₂
    · rcases lt_or_ge r₂ (α₂ z).im with h | h
      · filter_upwards [h2 z hzE h] with w hw using Or.inr hw
      · have := (continuous_im.continuousAt.comp (C.N₂.an z hzE).continuousAt).eventually
          (gt_mem_nhds (show (α₂ z).im < max r₂ R₂ + 1 by linarith [le_max_left r₂ R₂]))
        filter_upwards [b2 z hzE, this] with w u v
        left; rw [u, Real.smoothTransition.zero_of_nonpos (by simpa using v.le)]; simp
    · filter_upwards [b3 z hz hzE] with w hw using Or.inl hw
  set t : ℂ → ℂ := fun z => (1 - c₁ z) * (1 - c₂ z) with ht
  have e : ∀ z ∈ H, (fun w => t w * a w) =ᶠ[𝓝 z] a ∧ (fun w => t w * b w) =ᶠ[𝓝 z] b := by
    intro z hz
    constructor
    · filter_upwards [k1 z hz, k2 z hz] with w u v
      rcases u with u | u
      · rcases v with v | v
        · simp [ht, u, v]
        · simp [v.1]
      · simp [u.1]
    · filter_upwards [k1 z hz, k2 z hz] with w u v
      rcases u with u | u
      · rcases v with v | v
        · simp [ht, u, v]
        · simp [v.2]
      · simp [u.2]
  have g1 : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, Db (fun w => t w * a w) w = Dw (fun w => t w * b w) w := by
    intro z hz
    filter_upwards [hc z hz, (e z hz).1.eventually_nhds, (e z hz).2.eventually_nhds] with w u v x
    exact (Db_congr v).trans (u.trans (Dw_congr x).symm)
  have g2 : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, t (F w) * a (F w) * deriv F w = t w * a w ∧
      t (F w) * b (F w) * conj (deriv F w) = t w * b w := by
    intro g hg
    filter_upwards [hF g hg, (e g hg.2.1).1, (e g hg.2.1).2,
      (C.S.contF hg.1).eventually (e _ hg.2.2).1, (C.S.contF hg.1).eventually (e _ hg.2.2).2]
      with w u v x y z
    rw [v, x, y, z]; exact u
  have g3 : ∀ᶠ z in 𝓝 p, t z * a z = 0 ∧ t z * b z = 0 := by
    filter_upwards [a4] with w hw; simp [ht, hw]
  have g4 : ∀ᶠ z in 𝓝 q, t z * a z = 0 ∧ t z * b z = 0 := by
    filter_upwards [b4] with w hw; simp [ht, hw]
  obtain ⟨φ, h3, h4⟩ := C.exact' (fun w => t w * a w) (fun w => t w * b w)
    (fun z hz => ⟨(hs z hz).1.congr_of_eventuallyEq (e z hz).1,
      (hs z hz).2.congr_of_eventuallyEq (e z hz).2⟩) g1 g2 g3 g4
  refine ⟨φ, h3, fun z hz => ?_⟩
  rw [(h4 z hz).1, (h4 z hz).2]
  exact ⟨(e z hz).1.self_of_nhds, (e z hz).2.self_of_nhds⟩

lemma analytic_of_Db {Φ : ℂ → ℂ} {c : ℂ} (h : CS F H V Φ c) (h0 : ∀ z ∈ H, Db Φ z = 0) :
    ∀ z ∈ H, AnalyticAt ℂ Φ z := by
  have hd : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ Φ w := fun z hz =>
    (((h.smooth z hz).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun w hw => hw.differentiableAt (by simp)
  have key : ∀ z ∈ H, ∀ᶠ w in 𝓝 z, Db Φ w = 0 := by
    have hG : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, Db Φ w = 0 ∧ Db Φ (F w) = 0 := by
      intro g hg
      filter_upwards [h.D_inv C.S hg, C.S.opn.mem_nhds hg.1] with w a b
      have hne : conj (deriv F w) ≠ 0 := by simpa using C.S.ne w b
      rcases C.S.side w b with h1 | h1
      · have h2 := h0 w h1
        refine ⟨h2, ?_⟩
        rw [h2] at a; exact (mul_eq_zero.1 a.2).resolve_right hne
      · have h2 := h0 _ h1
        exact ⟨by rw [← a.2, h2, zero_mul], h2⟩
    intro z hz
    rcases C.S.bdry z hz with h1 | h1 | ⟨x, hx, rfl⟩
    · filter_upwards [h1] with w hw using h0 w hw
    · by_cases hF : F z ∈ H
      · exact (hG z ⟨h1, hz, hF⟩).mono fun _ h => h.1
      · filter_upwards [C.S.nhds_of_left h1 hF] with w hw using h0 w hw
    · by_cases hF : x ∈ H
      · rw [← (C.S.an hx).hasStrictDerivAt.map_nhds_eq (C.S.ne x hx)]
        exact (hG x ⟨hx, hF, hz⟩).mono fun _ h => h.2
      · filter_upwards [C.S.nhds_of_right hx hF] with w hw using h0 w hw
  intro z hz
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hd z hz, key z hz] with w a b using (differentiableAt_iff_Db a).2 b

/-- **Primitives of holomorphic differentials.** `M` is a primitive near the ends. -/
lemma primC {k M : ℂ → ℂ} {c : ℂ} (hk : ∀ z ∈ H, AnalyticAt ℂ k z)
    (hkF : ∀ g ∈ GG F H V, ∀ᶠ w in 𝓝 g, k (F w) * deriv F w = k w) (hM : CS F H V M c)
    {r₁ r₂ : ℝ} (h1 : ∀ z ∈ E₁, r₁ < (α₁ z).im → ∀ᶠ w in 𝓝 z, HasDerivAt M (k w) w)
    (h2 : ∀ z ∈ E₂, r₂ < (α₂ z).im → ∀ᶠ w in 𝓝 z, HasDerivAt M (k w) w) :
    ∃ φ, TS F p q H V φ ∧ (∀ z ∈ H, AnalyticAt ℂ (fun w => M w + φ w) z) ∧
      ∀ z ∈ H, HasDerivAt (fun w => M w + φ w) (k z) z := by
  have hks : ∀ z ∈ H, ContDiffAt ℝ ∞ k z := fun z hz =>
    ((hk z hz).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hd1 : ∀ {f : ℂ → ℂ} {z}, ContDiffAt ℝ ∞ f z → ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    fun h => ((h.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun w hw => hw.differentiableAt (by simp)
  obtain ⟨φ, h3, h4⟩ := C.exactC (a := fun w => k w - Dw M w) (b := fun w => 0 - Db M w)
    (r₁ := r₁) (r₂ := r₂)
    (fun z hz => ⟨(hks z hz).sub (contDiffAt_D (hM.smooth z hz)).1,
      contDiffAt_const.sub (contDiffAt_D (hM.smooth z hz)).2⟩)
    (fun z hz => by
      have hD := contDiffAt_D (hM.smooth z hz)
      filter_upwards [D_comm' (hM.smooth z hz), hd1 hD.1, hd1 hD.2, hd1 (hks z hz),
        (hk z hz).eventually_analyticAt] with w a b d e f
      rw [(wirtinger_sub e b).2, (wirtinger_sub (differentiableAt_const (𝕜 := ℝ) 0) d).1,
        (wirtinger_const 0 w).1, a, (hol_wirtinger f.differentiableAt.hasDerivAt).2])
    (fun g hg => by
      filter_upwards [hkF g hg, hM.D_inv C.S hg] with w a b
      refine ⟨by rw [sub_mul, a, b.1], by rw [sub_mul, b.2, zero_mul]⟩)
    (fun z hz hr => (h1 z hz hr).mono fun w hw => by
      have := hol_wirtinger hw; rw [this.1, this.2]; simp)
    (fun z hz hr => (h2 z hz hr).mono fun w hw => by
      have := hol_wirtinger hw; rw [this.1, this.2]; simp)
  have h5 : CS F H V (fun w => M w + φ w) (c + 0) := hM.add h3.toCS
  have h6 : ∀ z ∈ H, Dw (fun w => M w + φ w) z = k z ∧ Db (fun w => M w + φ w) z = 0 := by
    intro z hz
    have := wirtinger_add ((hM.smooth z hz).differentiableAt (by simp))
      ((h3.smooth z hz).differentiableAt (by simp))
    rw [this.1, this.2, (h4 z hz).1, (h4 z hz).2]
    constructor <;> ring
  have h7 := C.analytic_of_Db h5 fun z hz => (h6 z hz).2
  refine ⟨φ, h3, h7, fun z hz => ?_⟩
  have h8 := (h7 z hz).differentiableAt.hasDerivAt
  rwa [← (hol_wirtinger h8).1, (h6 z hz).1] at h8

end Cyl

end Shishikura
