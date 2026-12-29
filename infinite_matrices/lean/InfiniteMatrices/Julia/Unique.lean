import InfiniteMatrices.Julia.NearP
import InfiniteMatrices.Julia.System
import InfiniteMatrices.MinimalNorm.Liouville

/-!
# Uniqueness

Theorem 2 of the article: a solution `j` of Julia's equation on the disc with `j - j(0) ∈ H_β`, `β > 3/2 - σ`, is a
constant multiple of `J = 1/Φ'`.

The quotient `j/J` is invariant under `b^z`, so it is constant by `const_of_inv` if it grows slower than
`(ρ - |z|)^{-σ}`. For `σ > 1` this follows from the growth of `j`. For `σ ≤ 1` we have `β > 1/2`, so `j` is
continuous on the closed disc, even Hölder continuous (`ev_holder`), and `j(p) = 0` by Julia's equation.
-/

open Complex Set Metric Filter Topology Levenstein Shishikura
open scoped Real ComplexConjugate

namespace InfMat

/-! ### Hölder continuity up to the boundary -/

lemma norm_pow_sub_le {ρ : ℝ} {z P : ℂ} (hz : ‖z‖ ≤ ρ) (hP : ‖P‖ ≤ ρ) (m : ℕ) :
    ρ * ‖z ^ m - P ^ m‖ ≤ m * ρ ^ m * ‖z - P‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hz
  induction m with
  | zero => simp
  | succ m ih =>
    have e : z ^ (m + 1) - P ^ (m + 1) = z * (z ^ m - P ^ m) + (z - P) * P ^ m := by ring
    calc ρ * ‖z ^ (m + 1) - P ^ (m + 1)‖ ≤ ρ * (‖z‖ * ‖z ^ m - P ^ m‖ + ‖z - P‖ * ‖P‖ ^ m) := by
          rw [e, ← norm_pow, ← norm_mul, ← norm_mul]; gcongr; exact norm_add_le _ _
      _ ≤ ρ * (ρ * ‖z ^ m - P ^ m‖ + ‖z - P‖ * ρ ^ m) := by gcongr
      _ = ρ * (ρ * ‖z ^ m - P ^ m‖) + ρ * ‖z - P‖ * ρ ^ m := by ring
      _ ≤ ρ * (m * ρ ^ m * ‖z - P‖) + ρ * ‖z - P‖ * ρ ^ m := by gcongr
      _ = _ := by push_cast; ring

/-- `|z^m - P^m| ≤ 2 ρ^m (m |z - P| / ρ)^s` for `0 ≤ s ≤ 1` -/
lemma norm_pow_sub_le_rpow {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hs1 : s ≤ 1) {z P : ℂ} (hz : ‖z‖ ≤ ρ)
    (hP : ‖P‖ ≤ ρ) (m : ℕ) : ‖z ^ m - P ^ m‖ ≤ 2 * ρ ^ m * (m * (‖z - P‖ / ρ)) ^ s := by
  set x : ℝ := m * (‖z - P‖ / ρ) with hx
  have hx0 : 0 ≤ x := by positivity
  rcases le_total x 1 with h | h
  · have h1 : ‖z ^ m - P ^ m‖ ≤ ρ ^ m * x := by
      have := norm_pow_sub_le hz hP m
      rw [← le_div_iff₀' hρ] at this
      refine this.trans (le_of_eq ?_)
      rw [hx]; ring
    have h2 : x ≤ x ^ s := by
      rcases hx0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · simpa using Real.rpow_le_rpow_of_exponent_ge h0 h hs1
    calc _ ≤ ρ ^ m * x := h1
      _ ≤ ρ ^ m * x ^ s := by gcongr
      _ ≤ _ := by have : 0 ≤ ρ ^ m * x ^ s := by positivity
                  linarith
  · have h1 : ‖z ^ m - P ^ m‖ ≤ 2 * ρ ^ m := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow]
      have a1 := pow_le_pow_left₀ (norm_nonneg _) hz m
      have a2 := pow_le_pow_left₀ (norm_nonneg _) hP m
      linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h hs))

/-- For `0 ≤ s ≤ 1`, `s < β - 1/2` the functions of `H_β` are Hölder continuous with exponent `s` up to the boundary. -/
theorem ev_holder {ρ β s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hβ : s < β - 1 / 2) {c : ℕ → ℂ}
    (hc : MemH ρ β c) : ∃ C, 0 ≤ C ∧ ∀ z P : ℂ, ‖z‖ < ρ → ‖P‖ = ρ → ‖ev c z - ev c P‖ ≤ C * ‖z - P‖ ^ s := by
  -- `∑ |c_m| ρ^m m^s < ∞`
  have hsum : Summable fun m : ℕ => ‖c m‖ * ρ ^ m * (m : ℝ) ^ s := by
    have h1 : Summable fun m : ℕ => ((m : ℝ) ^ (s - β)) ^ (2 : ℝ) := by
      have : ∀ m : ℕ, ((m : ℝ) ^ (s - β)) ^ (2 : ℝ) = (m : ℝ) ^ (2 * (s - β)) := fun m => by
        rw [← Real.rpow_mul (Nat.cast_nonneg m)]; congr 1; ring
      simp_rw [this]
      exact Real.summable_nat_rpow.2 (by linarith)
    have h2 : Summable fun m : ℕ => (‖c m‖ * wt ρ β m) ^ (2 : ℝ) := by
      have := hc.2
      simp_rw [term_eq] at this
      exact_mod_cast this
    refine (Real.summable_mul_of_Lp_Lq_of_nonneg Real.HolderConjugate.two_two
      (fun m => mul_nonneg (norm_nonneg (c m)) (wt_nonneg hρ m)) (fun m : ℕ => by positivity) h2 h1).congr
      fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hc.1]
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have : (m : ℝ) ^ s = (m : ℝ) ^ β * (m : ℝ) ^ (s - β) := by rw [← Real.rpow_add hm0]; congr 1; ring
      rw [this, wt]; ring
  have hsum0 : Summable fun m : ℕ => ‖c m‖ * ρ ^ m := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hsum
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hc.1]
    · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by exact_mod_cast hm) hs)
  refine ⟨2 * (∑' m : ℕ, ‖c m‖ * ρ ^ m * (m : ℝ) ^ s) * (ρ⁻¹) ^ s, by positivity, fun z P hz hP => ?_⟩
  have e1 := hasSum_ev hρ hc hz
  have e2 : HasSum (fun m => c m * P ^ m) (ev c P) := by
    refine (Summable.of_norm ?_).hasSum
    simpa [norm_mul, norm_pow, hP] using hsum0
  have hle : ∀ m : ℕ, ‖c m * z ^ m - c m * P ^ m‖ ≤
      ‖c m‖ * ρ ^ m * (m : ℝ) ^ s * (2 * (‖z - P‖ * ρ⁻¹) ^ s) := fun m => by
    rw [← mul_sub, norm_mul]
    calc _ ≤ ‖c m‖ * (2 * ρ ^ m * (m * (‖z - P‖ / ρ)) ^ s) := by
          gcongr; exact norm_pow_sub_le_rpow hρ hs hs1 hz.le hP.le m
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), div_eq_mul_inv]; ring
  have hs2 := hsum.mul_right (2 * (‖z - P‖ * ρ⁻¹) ^ s)
  rw [← (e1.sub e2).tsum_eq]
  refine (tsum_of_norm_bounded hs2.hasSum hle).trans (le_of_eq ?_)
  rw [tsum_mul_right, Real.mul_rpow (norm_nonneg _) (by positivity)]; ring

/-! ### The theorem -/

variable {b : ℝ} {p : ℂ}

section
variable (B : Base b p)
include B

lemma deriv_ex (z : ℂ) : deriv (ex b) z = ex b z * Real.log b := by
  have h1 : HasDerivAt (ex b) (cexp (z * Real.log b) * (1 * Real.log b)) z :=
    ((hasDerivAt_id z).mul_const _).cexp
  rw [h1.deriv, one_mul]; rfl

/-- If `j` is Hölder continuous at a fixed point on the circle, Julia's equation gives the value `0` there. -/
lemma julia_zero {j : ℂ → ℂ} (hj : ∀ z, ‖z‖ < ‖p‖ → z.re < p.re → j (ex b z) = deriv (ex b) z * j z)
    {P l : ℂ} (hP : ‖P‖ = ‖p‖) (hPr : P.re = p.re) (hPi : P.im ≠ 0) (hPf : ex b P = P) {C s : ℝ} (hs : 0 < s)
    (hC : ∀ z, ‖z‖ < ‖p‖ → ‖j z - l‖ ≤ C * ‖z - P‖ ^ s) : l = 0 := by
  have hρ := rho_pos B
  obtain ⟨x, hx1, hx2⟩ := exists_between (show -‖p‖ < p.re from (abs_lt.1 (abs_re_lt B)).1)
  -- a path to `P` in the left part of the disc
  set γ : ℝ → ℂ := fun t => P + t * (x - P) with hγ
  have hγc : Tendsto γ (𝓝[>] 0) (𝓝 P) := by
    have : Continuous γ := by rw [hγ]; fun_prop
    have h := this.tendsto 0
    simp only [hγ, ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hxn : ‖(x : ℂ)‖ < ‖p‖ := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx1, hx2.trans_le (re_le_norm p)⟩
  have hγD : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t‖ < ‖p‖ ∧ (γ t).re < p.re := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    constructor
    · have e : γ t = ((1 - t : ℝ) : ℂ) * P + (t : ℂ) * x := by simp only [hγ]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1.le, hP]
      nlinarith [ht.1]
    · simp only [hγ, add_re, mul_re, ofReal_re, ofReal_im, sub_re, zero_mul, sub_zero, hPr]
      nlinarith [ht.1]
  have key : ∀ v : ℝ → ℂ, Tendsto v (𝓝[>] 0) (𝓝 P) → (∀ᶠ t in 𝓝[>] (0 : ℝ), ‖v t‖ < ‖p‖) →
      Tendsto (fun t => j (v t)) (𝓝[>] 0) (𝓝 l) := by
    intro v hv hvD
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun t => C * ‖v t - P‖ ^ s) (𝓝[>] 0) (𝓝 (C * 0 ^ s)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.1 hv).rpow_const (Or.inr hs.le)).const_mul C
    rw [Real.zero_rpow hs.ne', mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
    filter_upwards [hvD] with t ht using hC _ ht
  have h1 := key γ hγc (hγD.mono fun t h => h.1)
  have h2 := key (fun t => ex b (γ t)) (by
      have := (ex_an (b := b) P).continuousAt.tendsto.comp hγc
      rwa [hPf] at this) (hγD.mono fun t h => (norm_ex_lt B).2 h.2)
  have h3 : Tendsto (fun t => deriv (ex b) (γ t) * j (γ t)) (𝓝[>] 0) (𝓝 (deriv (ex b) P * l)) :=
    ((ex_an (b := b) P).deriv.continuousAt.tendsto.comp hγc).mul h1
  have h4 : l = deriv (ex b) P * l := tendsto_nhds_unique h2 (h3.congr' (by
    filter_upwards [hγD] with t ht using (hj _ ht.1 ht.2).symm))
  rw [deriv_ex B, hPf] at h4
  have h5 : (P * Real.log b - 1) * l = 0 := by linear_combination -h4
  refine (mul_eq_zero.1 h5).resolve_left fun h => ?_
  have h6 := congrArg im h
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, add_zero, one_im, sub_zero, zero_im] at h6
  exact (mul_ne_zero hPi B.L_pos.ne') h6

/-- **Theorem 2 of the article.** A solution `j` of Julia's equation with `j - j(0) ∈ H_β`, `β > 3/2 - σ`, is a
constant multiple of `J = 1/Φ'`. -/
theorem julia_unique {Φ : ℂ → ℂ} (K : Kneser b p Φ) {β : ℝ} (hβ : 3 / 2 - sig b p < β) {c : ℕ → ℂ}
    (hc : MemH ‖p‖ β c) (j₀ : ℂ) (hj : ∀ z, ‖z‖ < ‖p‖ → z.re < p.re →
      j₀ + ev c (ex b z) = deriv (ex b) z * (j₀ + ev c z)) :
    ∃ a, ∀ z, ‖z‖ < ‖p‖ → j₀ + ev c z = a * JJ b p Φ z := by
  have hρ := rho_pos B
  have hσ := sig_pos B
  have hd := B.im_pos
  obtain ⟨k, hk, hkJ⟩ := JJ_lower B K
  set e : ℂ → ℂ := fun z => (j₀ + ev c z) * (JJ b p Φ z)⁻¹ with he
  have E : Inv b p e := by
    refine ⟨fun z hz => (analyticAt_const.add (ev_an hρ hc hz)).mul
      ((JJ_an B K z (mem_DD_of_lt hz)).inv (JJ_ne B K (mem_DD_of_lt hz))), fun z hz hr => ?_⟩
    have h1 := JJ_ne B K (mem_DD_of_lt hz)
    have h2 := JJ_ne B K (ex_mem_DD B hr)
    have h3 := JJ_julia B K (mem_DD_of_lt hz) hr
    have h4 : deriv (ex b) z ≠ 0 := fun h => h2 (by rw [h3, h, zero_mul])
    simp only [he]
    rw [hj z hz hr, h3]; field_simp
  -- one of the fixed points is far away
  have hfar : ∀ z : ℂ, p.im ≤ ‖z - p‖ ∨ p.im ≤ ‖z - conj p‖ := by
    intro z
    by_contra h
    push Not at h
    have h1 := (abs_im_le_norm (z - p)).trans_lt h.1
    have h2 := (abs_im_le_norm (z - conj p)).trans_lt h.2
    rw [sub_im, abs_lt] at h1 h2
    rw [conj_im] at h2
    linarith [h1.1, h2.2]
  have hgap : ∀ P : ℂ, ‖P‖ = ‖p‖ → ∀ z : ℂ, ‖p‖ * (1 - ‖z‖ / ‖p‖) ≤ ‖z - P‖ := by
    intro P hP z
    have : ‖p‖ * (1 - ‖z‖ / ‖p‖) = ‖p‖ - ‖z‖ := by field_simp
    rw [this, ← hP, norm_sub_rev]; exact norm_sub_norm_le _ _
  have hx0 : ∀ z : ℂ, ‖z‖ < ‖p‖ → 0 < 1 - ‖z‖ / ‖p‖ := fun z hz => by
    rw [sub_pos, div_lt_one hρ]; exact hz
  -- the growth of the quotient
  obtain ⟨τ, C, hτ, hτσ, hC, hb⟩ : ∃ τ C : ℝ, 0 < τ ∧ τ < sig b p ∧ 0 ≤ C ∧
      ∀ z, ‖z‖ < ‖p‖ → ‖e z‖ ≤ C * (1 - ‖z‖ / ‖p‖) ^ (-τ) := by
    rcases lt_or_ge 1 (sig b p) with h1 | h1
    · -- the growth of `j` is enough
      obtain ⟨τ, hτ, hτσ⟩ : ∃ τ, max (1 / 2 - β) 0 < τ ∧ τ < sig b p - 1 :=
        exists_between (max_lt (by linarith) (by linarith))
      have hτ0 := (le_max_right _ _).trans_lt hτ
      obtain ⟨C, hC, hb⟩ := ev_bound (β := β) hρ hτ0 ((le_max_left _ _).trans_lt hτ)
      have hn := nrm_nonneg ‖p‖ β c
      refine ⟨τ + 1, (‖j₀‖ + C * nrm ‖p‖ β c) * (k * (p.im * ‖p‖))⁻¹, by linarith, by linarith, by positivity,
        fun z hz => ?_⟩
      set x := 1 - ‖z‖ / ‖p‖ with hx
      have hx1 := hx0 z hz
      obtain ⟨a1, a2⟩ := hb c hc ‖z‖ (norm_nonneg z) hz
      have h2 : 1 ≤ x ^ (-τ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx1
        (by rw [hx]; linarith [div_nonneg (norm_nonneg z) hρ.le]) (by linarith)
      have h3 : ‖j₀ + ev c z‖ ≤ (‖j₀‖ + C * nrm ‖p‖ β c) * x ^ (-τ) := by
        refine (norm_add_le _ _).trans ?_
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) h2) ((norm_ev_le a1).trans a2)
      have h4 : k * (p.im * ‖p‖) * x ≤ ‖JJ b p Φ z‖ := by
        refine le_trans ?_ (hkJ z hz)
        have g1 := hgap p rfl z
        have g2 := hgap (conj p) (by simp) z
        rcases hfar z with h | h
        · calc _ = k * (p.im * (‖p‖ * x)) := by ring
            _ ≤ _ := by gcongr
        · calc _ = k * ((‖p‖ * x) * p.im) := by ring
            _ ≤ _ := by gcongr
      have h5 : ‖(JJ b p Φ z)⁻¹‖ ≤ (k * (p.im * ‖p‖))⁻¹ * x⁻¹ := by
        rw [norm_inv, ← mul_inv]; gcongr
      simp only [he]
      rw [norm_mul]
      calc _ ≤ (‖j₀‖ + C * nrm ‖p‖ β c) * x ^ (-τ) * ((k * (p.im * ‖p‖))⁻¹ * x⁻¹) := by gcongr
        _ = _ := by rw [neg_add, Real.rpow_add hx1, Real.rpow_neg_one]; ring
    · -- `j` is continuous and vanishes at the fixed points
      obtain ⟨s, hs, hs2⟩ : ∃ s, 1 - sig b p < s ∧ s < min (β - 1 / 2) 1 :=
        exists_between (lt_min (by linarith) (by linarith))
      have hs0 : 0 < s := by linarith
      have hs1 : s < 1 := hs2.trans_le (min_le_right _ _)
      obtain ⟨C, hC, hb⟩ := ev_holder hρ hs0.le hs1.le (hs2.trans_le (min_le_left _ _)) hc
      have hz : ∀ P : ℂ, ‖P‖ = ‖p‖ → P.re = p.re → P.im ≠ 0 → ex b P = P →
          ∀ z, ‖z‖ < ‖p‖ → ‖j₀ + ev c z‖ ≤ C * ‖z - P‖ ^ s := by
        intro P h1 h2 h3 h4
        have h5 : ∀ z, ‖z‖ < ‖p‖ → ‖(j₀ + ev c z) - (j₀ + ev c P)‖ ≤ C * ‖z - P‖ ^ s := fun z hz => by
          rw [add_sub_add_left_eq_sub]; exact hb z P hz h1
        have h6 := julia_zero B (j := fun z => j₀ + ev c z) hj h1 h2 h3 h4 hs0 h5
        intro z hz
        have := h5 z hz
        rwa [h6, sub_zero] at this
      have hzp := hz p rfl rfl hd.ne' B.fix
      have hzq := hz (conj p) (by simp) (by simp) (by simpa using hd.ne') (by rw [ex_conj]; congr 1; exact B.fix)
      refine ⟨1 - s, C * (k * p.im)⁻¹ * ‖p‖ ^ (-(1 - s)), by linarith, by linarith, by positivity,
        fun z hz => ?_⟩
      set x := 1 - ‖z‖ / ‖p‖ with hx
      have hx1 := hx0 z hz
      have key : ∀ d d' : ℝ, 0 < d → ‖p‖ * x ≤ d → p.im ≤ d' → k * (d * d') ≤ ‖JJ b p Φ z‖ →
          ‖j₀ + ev c z‖ ≤ C * d ^ s → ‖e z‖ ≤ C * (k * p.im)⁻¹ * ‖p‖ ^ (-(1 - s)) * x ^ (-(1 - s)) := by
        intro d d' hd0 g1 g2 g3 g4
        have h5 : ‖(JJ b p Φ z)⁻¹‖ ≤ (k * p.im)⁻¹ * d⁻¹ := by
          rw [norm_inv, ← mul_inv]
          gcongr
          refine le_trans ?_ g3
          calc k * p.im * d = k * (d * p.im) := by ring
            _ ≤ _ := by gcongr
        simp only [he]
        rw [norm_mul]
        calc _ ≤ C * d ^ s * ((k * p.im)⁻¹ * d⁻¹) := by gcongr
          _ = C * (k * p.im)⁻¹ * d ^ (-(1 - s)) := by
            rw [neg_sub, sub_eq_add_neg, Real.rpow_add hd0, Real.rpow_neg_one]; ring
          _ ≤ C * (k * p.im)⁻¹ * (‖p‖ * x) ^ (-(1 - s)) := by
            gcongr ?_ * ?_
            exact Real.rpow_le_rpow_of_nonpos (by positivity) g1 (by linarith)
          _ = _ := by rw [Real.mul_rpow hρ.le hx1.le]; ring
      have g1 := hgap p rfl z
      have g2 := hgap (conj p) (by simp) z
      have hpos : 0 < ‖p‖ * x := by positivity
      rcases hfar z with h | h
      · exact key _ _ (hpos.trans_le g2) g2 h (by rw [mul_comm ‖z - conj p‖]; exact hkJ z hz) (hzq z hz)
      · exact key _ _ (hpos.trans_le g1) g1 h (hkJ z hz) (hzp z hz)
  obtain ⟨a, ha⟩ := const_of_inv B E hτ hτσ hC hb
  refine ⟨a, fun z hz => ?_⟩
  have h1 := JJ_ne B K (mem_DD_of_lt hz)
  rw [← ha z hz]; simp only [he]; field_simp

end
end InfMat
