import ShishikuraLean.EndChart

/-!
# The region is the part between the curves
-/

open Complex Metric Set Filter Topology ComplexConjugate MeasureTheory
open scoped ContDiff Real

namespace Shishikura

/-- The position of the region relative to the two curves. -/
structure Sides (F : ℂ → ℂ) (γ γ' : ℝ → ℂ) (D : Set ℂ) : Prop where
  r : ∀ t ∈ Ioo (0:ℝ) 1, OnSide γ γ' D (-1) t
  l : ∀ t ∈ Ioo (0:ℝ) 1, ¬ OnSide γ γ' D 1 t
  lF : ∀ t ∈ Ioo (0:ℝ) 1, OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D 1 t
  rF : ∀ t ∈ Ioo (0:ℝ) 1, ¬ OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D (-1) t

lemma Rgn.sub_or {F : ℂ → ℂ} {γ : ℝ → ℂ} {D s : Set ℂ} (R : Rgn F γ D) (hs : IsPreconnected s)
    (h : Disjoint s (JC F γ)) : s ⊆ D ∨ Disjoint s D := by
  by_cases h1 : (s ∩ D).Nonempty
  · left
    refine hs.subset_of_closure_inter_subset R.opn h1 ?_
    rintro z ⟨h2, h3⟩
    exact (R.cl h2).resolve_right (disjoint_left.1 h h3)
  · right
    rw [disjoint_iff_inter_eq_empty]; exact not_nonempty_iff_eq_empty.1 h1

namespace EC

variable {F : ℂ → ℂ} {p q : ℂ} {γ γ' : ℝ → ℂ} {O D : Set ℂ} {χ : ℂ → ℂ} {κ θ a₀ η M : ℝ}
  {ψ : ℂ → ℂ} {g T : ℝ → ℝ} (E : EC F p γ γ' χ κ θ a₀ η M ψ g T) (A : Adm F p q γ γ' O)
include E A

/-- Points of the two curves near `p` lie on the two graphs. -/
lemma onJ (N : ℝ) : ∃ N', ∀ ζ : ℂ, ζ.re < N' → ψ (exp ζ) ∈ JC F γ →
    (∃ X < N, X < M ∧ ψ (exp ζ) = γ (T X)) ∨ ∃ X < N, X < M ∧ ψ (exp ζ) = F (γ (T X)) := by
  obtain ⟨t₁, h1, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (E.late N)
  have h1' : t₁ < 1 := h1
  have h3 := Adm.near_param A.contγ A.inj Adm.mem01.2 (Ioi_mem_nhds h1')
  have h4 := Adm.near_param A.contFγ A.injFγ Adm.mem01.2 (Ioi_mem_nhds h1')
  rw [A.at1] at h3; rw [A.Fat1] at h4
  obtain ⟨N', h5⟩ := E.near (h3.and h4)
  refine ⟨min N' M, fun ζ hζ hJ => ?_⟩
  obtain ⟨h6, h7⟩ := h5 ζ (hζ.trans_le (min_le_left _ _))
  have hne := E.ne_p (hζ.trans_le (min_le_right _ _))
  rcases hJ with ⟨t, ht, h8⟩ | ⟨t, ht, h8⟩
  · left
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; exact hne (h8 ▸ A.at1))
    obtain ⟨X, a, b, c⟩ := h2 ⟨h6 t ht h8, ht1⟩
    exact ⟨X, a, b, by rw [c, h8]⟩
  · right
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by rintro rfl; exact hne (h8 ▸ A.Fat1))
    obtain ⟨X, a, b, c⟩ := h2 ⟨h7 t ht h8, ht1⟩
    exact ⟨X, a, b, by rw [c, ← h8]; rfl⟩

/-- The same in terms of the coordinate. -/
lemma onJ' : ∃ N', ∀ ζ : ℂ, ζ.re < N' → ψ (exp ζ) ∈ JC F γ →
    ∃ n : ℤ, ζ.im = g ζ.re + n * (2 * π) ∨ ζ.im = g (ζ.re - κ) + θ + n * (2 * π) := by
  obtain ⟨N', h⟩ := E.onJ A (M - |κ|)
  refine ⟨min N' M, fun ζ hζ hJ => ?_⟩
  have hM := hζ.trans_le (min_le_right _ _)
  rcases h ζ (hζ.trans_le (min_le_left _ _)) hJ with ⟨X, a, b, c⟩ | ⟨X, a, b, c⟩
  · rw [(E.cur X b).2.1] at c
    obtain ⟨h1, n, h2⟩ := E.eq_iff hM (by simpa using b) c
    simp at h1 h2
    exact ⟨n, Or.inl (by rw [h1]; exact h2)⟩
  · rw [E.curF b] at c
    have h3 : X + κ < M := by linarith [le_abs_self κ]
    obtain ⟨h1, n, h2⟩ := E.eq_iff hM (by simpa using h3) c
    simp at h1 h2
    exact ⟨n, Or.inr (by rw [h1, add_sub_cancel_right]; exact h2)⟩

omit E A in
lemma int_aux {a b x : ℝ} {n : ℤ} (h1 : a < x) (h2 : x < b) (h : b ≤ a + 2 * π)
    (h3 : x = a + n * (2 * π)) : False := by
  have hp := Real.two_pi_pos
  have h4 : 0 < (n:ℝ) := by by_contra h5; rw [not_lt] at h5; nlinarith
  have h5 : (n:ℝ) < 1 := by by_contra h6; rw [not_lt] at h6; nlinarith
  have h6 : 0 < n := by exact_mod_cast h4
  have h7 : n < 1 := by exact_mod_cast h5
  omega

omit E A in
lemma int_aux' {a b x : ℝ} {n : ℤ} (h1 : a < x) (h2 : x < b) (h : b ≤ a + 2 * π)
    (h3 : x = b + n * (2 * π)) : False := by
  have hp := Real.two_pi_pos
  have h4 : (n:ℝ) < 0 := by by_contra h5; rw [not_lt] at h5; nlinarith
  have h5 : (-1:ℝ) < n := by by_contra h6; rw [not_lt] at h6; nlinarith
  have h6 : n < 0 := by exact_mod_cast h4
  have h7 : -1 < n := by exact_mod_cast h5
  omega

lemma parts_disj : ∃ N₀, N₀ ≤ M ∧ ∀ N ≤ N₀,
    Disjoint ((fun ζ => ψ (exp ζ)) '' Btw g (fun X => g (X - κ) + θ) N) (JC F γ) ∧
    Disjoint ((fun ζ => ψ (exp ζ)) '' Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N)
      (JC F γ) := by
  obtain ⟨N', h⟩ := E.onJ' A
  refine ⟨min N' M, min_le_right _ _, fun N hN => ⟨?_, ?_⟩⟩ <;> rw [disjoint_left] <;>
    rintro _ ⟨ζ, ⟨h1, h2, h3⟩, rfl⟩ hJ <;>
    obtain ⟨n, h4 | h4⟩ := h ζ ((h1.trans_le hN).trans_le (min_le_left _ _)) hJ <;>
    have hg := E.gap ζ.re (ζ.re - κ) <;> have hη := E.η0
  · exact int_aux h2 h3 (by simp only; linarith) h4
  · exact int_aux' h2 h3 (by simp only; linarith) h4
  · refine int_aux' (n := n - 1) h2 h3 (by simp only; linarith) ?_
    push_cast; linarith
  · exact int_aux h2 h3 (by simp only; linarith) h4

/-- The connection between the sides of the curves and the two parts near `p`. -/
lemma side_parts (R : Rgn F γ D) (hne : ∀ z ∈ O, deriv F z ≠ 0) (N : ℝ) :
    ∃ X, X < M ∧ (∃ ζ₁ ∈ Btw g (fun X => g (X - κ) + θ) N,
      ∃ ζ₂ ∈ Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N, ∃ ζ₃ ∈ Btw g
      (fun X => g (X - κ) + θ) N, ∃ ζ₄ ∈ Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N,
      (OnSide γ γ' D (-1) (T X) ↔ ψ (exp ζ₁) ∈ D) ∧ (OnSide γ γ' D 1 (T X) ↔ ψ (exp ζ₂) ∈ D) ∧
      (OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D 1 (T X) ↔ ψ (exp ζ₃) ∈ D) ∧
      (OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D (-1) (T X) ↔ ψ (exp ζ₄) ∈ D)) := by
  obtain ⟨a1, a2⟩ := A.arc₁ hne
  obtain ⟨X, hX⟩ : ∃ X, X < min (N - |κ|) M := ⟨min (N - |κ|) M - 1, by linarith⟩
  have hXM := hX.trans_le (min_le_right _ _)
  have hXN := hX.trans_le (min_le_left _ _)
  have hk1 := neg_abs_le κ
  have hk2 := le_abs_self κ
  obtain ⟨hT, hγ, -⟩ := E.cur X hXM
  have hη := E.η0
  have hsm : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < η := Ioo_mem_nhdsGT hη
  have h1 : ∀ s : ℝ, s ≠ 0 → ∃ e : ℝ → ℂ, ∃ v, HasDerivAt e v 0 ∧ e 0 = γ (T X) ∧
      0 < (-s) * (v / γ' (T X)).im ∧ (∀ ε, e ε = ψ (exp (X + (g X + s * ε : ℝ) * I))) := by
    intro s hs
    obtain ⟨v, h2, h3⟩ := E.cross hXM s hs
    exact ⟨_, v, h2, by rw [hγ]; simp, h3, fun ε => rfl⟩
  -- the curve
  have key : ∀ s : ℝ, s ≠ 0 → ∃ ε, 0 < ε ∧ ε < η ∧
      (OnSide γ γ' D (-s) (T X) ↔ ψ (exp (X + (g X + s * ε : ℝ) * I)) ∈ D) := by
    intro s hs
    obtain ⟨e, v, h2, h3, h4, h5⟩ := h1 s hs
    have h6 := a1.robust R.opn R.cl A.locJ'.1 (neg_ne_zero.2 hs) hT h2 h3 h4
    by_cases h7 : OnSide γ γ' D (-s) (T X)
    · obtain ⟨ε, h8, h9⟩ := ((h6.1 h7).and hsm).exists
      exact ⟨ε, h9.1, h9.2, by rw [← h5]; exact iff_of_true h7 h8⟩
    · obtain ⟨ε, h8, h9⟩ := ((h6.2 h7).and hsm).exists
      exact ⟨ε, h9.1, h9.2, by rw [← h5]; exact iff_of_false h7 h8⟩
  have keyF : ∀ s : ℝ, s ≠ 0 → ∃ ε, 0 < ε ∧ ε < η ∧
      (OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D (-s) (T X) ↔
        ψ (exp ((X + κ : ℝ) + (g X + s * ε + θ : ℝ) * I)) ∈ D) := by
    intro s hs
    obtain ⟨e, v, h2, h3, h4, h5⟩ := h1 s hs
    have hO := A.sub (Ioo_subset_Icc_self hT)
    have hF0 : deriv F (γ (T X)) ≠ 0 := hne _ hO
    have h2' : HasDerivAt (fun ε => F (e ε)) (deriv F (γ (T X)) * v) 0 := by
      have e1 := A.hasDerivF (Ioo_subset_Icc_self hT)
      rw [← h3] at e1
      have := e1.comp (0:ℝ) h2
      rwa [h3] at this
    have h6 := a2.robust R.opn R.cl A.locJ'.2 (neg_ne_zero.2 hs) hT h2'
      (by simp only [Function.comp_apply]; rw [h3]) (by
        rw [mul_div_mul_left _ _ hF0]; exact h4)
    have h5' : ∀ ε, F (e ε) = ψ (exp ((X + κ : ℝ) + (g X + s * ε + θ : ℝ) * I)) := by
      intro ε
      rw [h5, (E.zχ _ (by simpa using hXM)).2.1]
      congr 2; push_cast; ring
    by_cases h7 : OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D (-s) (T X)
    · obtain ⟨ε, h8, h9⟩ := ((h6.1 h7).and hsm).exists
      exact ⟨ε, h9.1, h9.2, by rw [← h5']; exact iff_of_true h7 h8⟩
    · obtain ⟨ε, h8, h9⟩ := ((h6.2 h7).and hsm).exists
      exact ⟨ε, h9.1, h9.2, by rw [← h5']; exact iff_of_false h7 h8⟩
  have hg := E.gap X (X - κ)
  have hg' := E.gap (X + κ) X
  obtain ⟨ε₁, b1, c1, d1⟩ := key 1 one_ne_zero
  obtain ⟨ε₂, b2, c2, d2⟩ := key (-1) (by norm_num)
  obtain ⟨ε₃, b3, c3, d3⟩ := keyF (-1) (by norm_num)
  obtain ⟨ε₄, b4, c4, d4⟩ := keyF 1 one_ne_zero
  rw [neg_neg] at d2 d3
  refine ⟨X, hXM, _, ⟨?_, ?_, ?_⟩, ((X:ℂ) + (g X + -1 * ε₂ + 2 * π : ℝ) * I), ⟨?_, ?_, ?_⟩,
    _, ⟨?_, ?_, ?_⟩, _, ⟨?_, ?_, ?_⟩, d1, ?_, d3, d4⟩
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · rw [d2]
    have : ((X:ℂ) + (g X + -1 * ε₂ + 2 * π : ℝ) * I) = (X + (g X + -1 * ε₂ : ℝ) * I) + 2 * π * I := by
      push_cast; ring
    rw [this, Complex.exp_periodic]

/-- **The region is the part between the two curves**, along the whole curves and near `p`. -/
theorem sides (R : Rgn F γ D) (hne : ∀ z ∈ O, deriv F z ≠ 0)
    (hr : ∃ t ∈ Ioo (0:ℝ) 1, OnSide γ γ' D (-1) t) :
    Sides F γ γ' D ∧ ∃ N₀, N₀ ≤ M ∧ ∀ ζ : ℂ, ζ.re < N₀ → g ζ.re ≤ ζ.im → ζ.im < g ζ.re + 2 * π →
      (ψ (exp ζ) ∈ D ∪ JC F γ ↔ ζ.im ≤ g (ζ.re - κ) + θ) := by
  obtain ⟨a1, a2⟩ := A.arc₁ hne
  obtain ⟨N₀, hN₀, hdis⟩ := E.parts_disj A
  have hc : ∀ N ≤ N₀, IsPreconnected ((fun ζ => ψ (exp ζ)) '' Btw g (fun X => g (X - κ) + θ) N) ∧
      IsPreconnected ((fun ζ => ψ (exp ζ)) ''
        Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N) := by
    intro N hN
    have hcs : ContinuousOn (fun ζ => ψ (exp ζ)) {ζ : ℂ | ζ.re < M} := fun ζ hζ =>
      ((E.zχ ζ hζ).2.2.2.continuousAt.comp Complex.continuous_exp.continuousAt).continuousWithinAt
    have hg1 : Continuous fun X => g (X - κ) + θ :=
      (E.gc.comp (continuous_sub_right κ)).add continuous_const
    constructor
    · refine (Btw_preconn E.gc hg1 (fun x => ?_) N).image _
        (hcs.mono fun ζ hζ => hζ.1.trans_le (hN.trans hN₀))
      linarith [E.gap x (x - κ), E.η0]
    · refine (Btw_preconn hg1 (E.gc.add continuous_const) (fun x => ?_) N).image _
        (hcs.mono fun ζ hζ => hζ.1.trans_le (hN.trans hN₀))
      show g (x - κ) + θ < g x + 2 * π; linarith [E.gap x (x - κ), E.η0]
  obtain ⟨X, hX, ζ₁, m1, ζ₂, m2, ζ₃, m3, ζ₄, m4, i1, i2, i3, i4⟩ := E.side_parts A R hne N₀
  have hT := (E.cur X hX).1
  have s1 := fun {t} (ht : t ∈ Ioo (0:ℝ) 1) =>
    a1.side_iff R.opn R.cl A.locJ'.1 (σ := -1) (by norm_num) hT ht
  have s2 := fun {t} (ht : t ∈ Ioo (0:ℝ) 1) =>
    a1.side_iff R.opn R.cl A.locJ'.1 (σ := 1) (by norm_num) hT ht
  have s3 := fun {t} (ht : t ∈ Ioo (0:ℝ) 1) =>
    a2.side_iff R.opn R.cl A.locJ'.2 (σ := 1) (by norm_num) hT ht
  have s4 := fun {t} (ht : t ∈ Ioo (0:ℝ) 1) =>
    a2.side_iff R.opn R.cl A.locJ'.2 (σ := -1) (by norm_num) hT ht
  -- the part between the curves belongs to the region
  have hP1 : (fun ζ => ψ (exp ζ)) '' Btw g (fun X => g (X - κ) + θ) N₀ ⊆ D := by
    obtain ⟨t, ht, h⟩ := hr
    refine (R.sub_or (hc N₀ le_rfl).1 (hdis N₀ le_rfl).1).resolve_right fun h2 => ?_
    exact disjoint_left.1 h2 (mem_image_of_mem _ m1) (i1.1 ((s1 ht).2 h))
  -- the other part does not
  have hP2 : Disjoint ((fun ζ => ψ (exp ζ)) ''
      Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N₀) D := by
    refine (R.sub_or (hc N₀ le_rfl).2 (hdis N₀ le_rfl).2).resolve_left fun h2 => ?_
    have hall1 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OnSide γ γ' D σ t := by
      rintro t ht σ (rfl | rfl)
      · exact (s2 ht).1 (i2.2 (h2 (mem_image_of_mem _ m2)))
      · exact (s1 ht).1 (i1.2 (hP1 (mem_image_of_mem _ m1)))
    have hall2 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        OnSide (F ∘ γ) (fun t => deriv F (γ t) * γ' t) D σ t := by
      rintro t ht σ (rfl | rfl)
      · exact (s3 ht).1 (i3.2 (hP1 (mem_image_of_mem _ m3)))
      · exact (s4 ht).1 (i4.2 (h2 (mem_image_of_mem _ m4)))
    have hnhd : ∀ z ∈ D ∪ JC F γ, z ≠ p → z ≠ q → D ∪ JC F γ ∈ 𝓝 z := by
      have hgen : ∀ {c c' : ℝ → ℂ}, Arc c c' → (∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ z in 𝓝 (c t),
          z ∈ JC F γ → z ∈ c '' Icc 0 1) → c '' Icc 0 1 ⊆ JC F γ →
          (∀ t ∈ Ioo (0:ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OnSide c c' D σ t) →
          ∀ t ∈ Ioo (0:ℝ) 1, D ∪ JC F γ ∈ 𝓝 (c t) := by
        intro c c' a hl hsub hs t ht
        obtain ⟨N, -, -, -, b4, -, b6⟩ := a.box' R.opn R.cl hl ht univ_mem
        refine mem_of_superset b4 (union_subset (union_subset ?_ ?_) ?_)
        · exact ((image_mono Ioo_subset_Icc_self).trans hsub).trans subset_union_right
        · exact ((b6.self_of_nhds 1 (by norm_num)).1 (hs t ht 1 (Or.inl rfl))).trans
            subset_union_left
        · exact ((b6.self_of_nhds (-1) (by norm_num)).1 (hs t ht (-1) (Or.inr rfl))).trans
            subset_union_left
      have h01 : ∀ t ∈ Icc (0:ℝ) 1, t ≠ 0 → t ≠ 1 → t ∈ Ioo (0:ℝ) 1 := fun t ht h0 h1 =>
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
      rintro z (hz | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hzp hzq
      · exact mem_of_superset (R.opn.mem_nhds hz) subset_union_left
      · exact hgen a1 A.locJ'.1 subset_union_left hall1 t
          (h01 t ht (by rintro rfl; exact hzq A.at0) (by rintro rfl; exact hzp A.at1))
      · exact hgen a2 A.locJ'.2 subset_union_right hall2 t
          (h01 t ht (by rintro rfl; exact hzq A.Fat0) (by rintro rfl; exact hzp A.Fat1))
    have hcl : IsClosed (D ∪ JC F γ) := by
      refine isClosed_of_closure_subset ?_
      rw [closure_union, A.compact.isClosed.closure_eq]
      exact union_subset R.cl subset_union_right
    have hsub : ({p, q} : Set ℂ)ᶜ ⊆ interior (D ∪ JC F γ) := by
      refine (isPreconnected_compl_countable (Set.toFinite _).countable).subset_of_closure_inter_subset
        isOpen_interior ?_ ?_
      · obtain ⟨z, hz⟩ := R.ne
        refine ⟨z, ?_, mem_interior_iff_mem_nhds.2
          (mem_of_superset (R.opn.mem_nhds hz) subset_union_left)⟩
        rintro (rfl | h)
        · exact disjoint_left.1 R.disj hz A.pJ
        · rw [mem_singleton_iff] at h
          exact disjoint_left.1 R.disj hz (h ▸ A.qJ)
      · rintro z ⟨h3, h4⟩
        have h5 := (closure_minimal interior_subset hcl) h3
        rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h4
        exact mem_interior_iff_mem_nhds.2 (hnhd z h5 h4.1 h4.2)
    have hbd : Bornology.IsBounded (univ : Set ℂ) := by
      refine ((R.bdd.union A.compact.isBounded).union (Set.toFinite {p, q}).isBounded).subset ?_
      intro z _
      by_cases h3 : z ∈ ({p, q} : Set ℂ)
      · exact Or.inr h3
      · exact Or.inl (interior_subset (hsub h3))
    exact NormedSpace.unbounded_univ ℝ ℂ hbd
  refine ⟨⟨fun t ht => (s1 ht).1 (i1.2 (hP1 (mem_image_of_mem _ m1))), fun t ht h =>
    disjoint_left.1 hP2 (mem_image_of_mem _ m2) (i2.1 ((s2 ht).2 h)),
    fun t ht => (s3 ht).1 (i3.2 (hP1 (mem_image_of_mem _ m3))), fun t ht h =>
    disjoint_left.1 hP2 (mem_image_of_mem _ m4) (i4.1 ((s4 ht).2 h))⟩, min N₀ (M - |κ|),
    (min_le_left _ _).trans hN₀, fun ζ h1 h2 h3 => ?_⟩
  have h1' := h1.trans_le (min_le_left _ _)
  have h1M := h1'.trans_le hN₀
  have h1κ : ζ.re - κ < M := by linarith [h1.trans_le (min_le_right _ _), neg_abs_le κ]
  constructor
  · intro h
    by_contra h4
    rw [not_le] at h4
    have h5 : ψ (exp ζ) ∈ (fun ζ => ψ (exp ζ)) ''
      Btw (fun X => g (X - κ) + θ) (fun X => g X + 2 * π) N₀ := ⟨ζ, ⟨h1', h4, h3⟩, rfl⟩
    exact h.elim (disjoint_left.1 hP2 h5) (disjoint_left.1 (hdis N₀ le_rfl).2 h5)
  · intro h4
    rcases h2.eq_or_lt with h5 | h5
    · refine Or.inr (Or.inl ⟨T ζ.re, Ioo_subset_Icc_self (E.cur _ h1M).1, ?_⟩)
      rw [(E.cur _ h1M).2.1, h5, re_add_im]
    rcases h4.eq_or_lt with h6 | h6
    · refine Or.inr (Or.inr ⟨T (ζ.re - κ), Ioo_subset_Icc_self (E.cur _ h1κ).1, ?_⟩)
      rw [Function.comp_apply, E.curF h1κ, ← h6, sub_add_cancel, re_add_im]
    · exact Or.inl (hP1 ⟨ζ, ⟨h1', h5, h6⟩, rfl⟩)

end EC

end Shishikura
