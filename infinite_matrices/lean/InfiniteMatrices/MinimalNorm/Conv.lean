import InfiniteMatrices.MinimalNorm.Hilbert
import InfiniteMatrices.MinimalNorm.RightInverse

/-!
# The method with minimal norm

The results of this file hold for every function `f` that is holomorphic at `w₀` with `f(w₀) ≠ w₀`, `f'(w₀) ≠ 0`, if
the homogeneous system `Λ_n(q) = 0`, `n ≥ 0`, has only the solution `0` in `H_β`.

* `IsSol f w₀ R K M q`: `q` is a polynomial of degree at most `M`, `q(0) = 0`, that satisfies the first `K` equations.
* `IsMin f ρ β w₀ R K M q`: it has the smallest norm of all these.
* `conv_abstract`: convergence for `M ≥ C K`.
* `cond_abstract`: convergence of bounded solutions, for any number of unknowns.
-/

open Complex Set Metric Filter Topology
open scoped Real InnerProductSpace

namespace InfMat

/-- `q` is a polynomial of degree `≤ M` with `q(0) = 0` and `Λ_n(q) = R_n` for `n < K`. -/
structure IsSol (f : ℂ → ℂ) (w₀ : ℂ) (R : ℕ → ℂ) (K M : ℕ) (q : ℕ → ℂ) : Prop where
  zero : q 0 = 0
  deg : ∀ m, M < m → q m = 0
  eqs : ∀ n < K, Lam f w₀ q n = R n

/-- `q` has the smallest norm of all solutions of the first `K` equations of degree `≤ M`. -/
structure IsMin (f : ℂ → ℂ) (ρ β : ℝ) (w₀ : ℂ) (R : ℕ → ℂ) (K M : ℕ) (q : ℕ → ℂ) : Prop where
  sol : IsSol f w₀ R K M q
  min : ∀ q', IsSol f w₀ R K M q' → nrm ρ β q ≤ nrm ρ β q'

lemma memH_of_fin {ρ β : ℝ} {c : ℕ → ℂ} (h0 : c 0 = 0) {M : ℕ} (h : ∀ m, M < m → c m = 0) :
    MemH ρ β c := by
  refine ⟨h0, summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun m hm => ?_⟩
  rw [h m (by simpa using hm)]; simp

lemma IsSol.mem {f : ℂ → ℂ} {w₀ : ℂ} {R : ℕ → ℂ} {K M : ℕ} {q : ℕ → ℂ} (h : IsSol f w₀ R K M q)
    (ρ β : ℝ) : MemH ρ β q := memH_of_fin h.zero h.deg

lemma norm_ofC {ρ β : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ} (hc : MemH ρ β c) : ‖ofC hc‖ = nrm ρ β c := by
  rw [← nrm_toC (β := β) hρ, toC_ofC hρ]

lemma MemH.add {ρ β : ℝ} (hρ : 0 < ρ) {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β d) :
    MemH ρ β (c + d) ∧ nrm ρ β (c + d) ≤ nrm ρ β c + nrm ρ β d := by
  have e : toC ρ β (ofC hc + ofC hd) = c + d := by rw [toC_add, toC_ofC hρ, toC_ofC hρ]
  rw [← e, nrm_toC hρ, ← norm_ofC hρ hc, ← norm_ofC hρ hd]
  exact ⟨toC_mem hρ _, norm_add_le _ _⟩

lemma MemH.sub {ρ β : ℝ} (hρ : 0 < ρ) {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β d) :
    MemH ρ β (c - d) ∧ nrm ρ β (c - d) = ‖ofC hc - ofC hd‖ := by
  have e : toC ρ β (ofC hc - ofC hd) = c - d := by rw [toC_sub, toC_ofC hρ, toC_ofC hρ]
  rw [← e, nrm_toC hρ]
  exact ⟨toC_mem hρ _, rfl⟩

lemma ev_sub {ρ β : ℝ} (hρ : 0 < ρ) {c d : ℕ → ℂ} (hc : MemH ρ β c) (hd : MemH ρ β d) {z : ℂ}
    (hz : ‖z‖ < ρ) : ev (c - d) z = ev c z - ev d z :=
  HasSum.tsum_eq (by simpa [sub_mul] using (hasSum_ev hρ hc hz).sub (hasSum_ev hρ hd hz))

lemma ev_zero {c : ℕ → ℂ} (h : c 0 = 0) : ev c 0 = 0 := by
  rw [ev]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  cases m with
  | zero => simp [h]
  | succ m => simp

section
variable {f : ℂ → ℂ} {ρ : ℝ} {w₀ : ℂ} (P : Pt f ρ w₀) {β : ℝ}
include P

/-- Existence and uniqueness of the solution with minimal norm, if there is a solution at all. -/
theorem existsUnique_isMin {R : ℕ → ℂ} {K M : ℕ} (h : ∃ q, IsSol f w₀ R K M q) :
    ∃! q, IsMin f ρ β w₀ R K M q := by
  have hρ := P.pos
  choose L hL using P.exists_LamH β
  have hcoord : ∀ m : ℕ, Continuous fun x : HS => x m := fun m => by
    have : LipschitzWith 1 fun x : HS => x m := ?_
    · exact this.continuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact lp.norm_apply_le_norm two_ne_zero (x - y) m
  have hcont : ∀ m : ℕ, Continuous fun x : HS => toC ρ β x m := fun m => by
    cases m with
    | zero => exact continuous_const
    | succ m => exact (hcoord m).div_const _
  set S : Set HS := {x | IsSol f w₀ R K M (toC ρ β x)} with hS
  have hSe : S = {x | (∀ m, M < m → toC ρ β x m = 0) ∧ ∀ n, n < K → L n x = R n} := by
    ext x; constructor
    · exact fun h => ⟨h.deg, fun n hn => by rw [hL]; exact h.eqs n hn⟩
    · exact fun h => ⟨rfl, h.1, fun n hn => by rw [← hL]; exact h.2 n hn⟩
  have hclosed : IsClosed S := by
    rw [hSe, setOf_and]
    refine IsClosed.inter ?_ ?_
    · simp only [setOf_forall]
      exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_eq (hcont m) continuous_const
    · simp only [setOf_forall]
      exact isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_eq (L n).continuous continuous_const
  have hconv : Convex ℝ S := by
    rw [hSe]
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t - - hst
    have e : s • x + t • y = (s : ℂ) • x + (t : ℂ) • y := by simp
    have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    refine ⟨fun m hm => ?_, fun n hn => ?_⟩
    · rw [e, toC_add, toC_smul, toC_smul]; simp [hx1 m hm, hy1 m hm]
    · rw [e, map_add, map_smul, map_smul, hx2 n hn, hy2 n hn, ← add_smul, hst', one_smul]
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := h
    refine ⟨ofC (hq.mem ρ β), ?_⟩
    change IsSol _ _ _ _ _ _
    rwa [toC_ofC hρ]
  have hiff : ∀ x, (x ∈ S ∧ ∀ y ∈ S, ‖x‖ ≤ ‖y‖) ↔ IsMin f ρ β w₀ R K M (toC ρ β x) := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun q' hq' => ?_⟩
      have := h2 (ofC (hq'.mem ρ β)) (by change IsSol _ _ _ _ _ _; rwa [toC_ofC hρ])
      rwa [norm_ofC hρ, ← nrm_toC (β := β) hρ] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun y hy => ?_⟩
      have := h2 _ hy
      rwa [nrm_toC hρ, nrm_toC hρ] at this
  obtain ⟨x, hx, hu⟩ := existsUnique_min hne hclosed hconv
  refine ⟨toC ρ β x, (hiff x).1 hx, fun q hq => ?_⟩
  have := hu (ofC (hq.sol.mem ρ β)) ((hiff _).2 (by rwa [toC_ofC hρ]))
  rw [← this, toC_ofC hρ]

/-- For `M ≥ C K` the first `K` equations have a solution of degree `≤ M` that is not much longer than a
given solution `x` of all equations. -/
theorem approx (hne : f w₀ ≠ w₀) (hd : deriv f w₀ ≠ 0) {x : ℕ → ℂ} (hx : MemH ρ β x) :
    ∃ C : ℕ, ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ K M : ℕ, C * K ≤ M →
      ∃ y, IsSol f w₀ (Lam f w₀ x) K M y ∧ nrm ρ β y ≤ nrm ρ β x + E K := by
  have hρ := P.pos
  obtain ⟨r', hr', r, hr0, hr, hLam⟩ := P.Lam_le
  obtain ⟨C₁, hC₁, hinv⟩ := right_inverse P hne hd β
  obtain ⟨r₂, hr₂, hr₂ρ⟩ := exists_between hr
  have hr₂0 : 0 < r₂ := hr0.trans_lt hr₂
  set θ := r / r₂ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one hr₂0).2 hr₂
  have hs := hx.summable hρ hr₂0.le hr₂ρ
  set S := ∑' m, ‖x m‖ * r₂ ^ m with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  set B := max 1 (1 / r') with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  -- the constant
  obtain ⟨C, hC2, hC⟩ : ∃ C : ℕ, 2 ≤ C ∧ C₁ * B * θ ^ C ≤ 1 / 2 := by
    have h1 : Tendsto (fun n : ℕ => C₁ * B * θ ^ n) atTop (𝓝 (C₁ * B * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul _
    rw [mul_zero] at h1
    obtain ⟨n, h2, h3⟩ := ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop 2)).exists
    exact ⟨n, h3, h2⟩
  refine ⟨C, fun K => 2 * S * (1 / 2) ^ K, ?_, fun K M hM => ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * S)
  -- the two parts of `x`
  set t : ℕ → ℂ := fun m => if M < m then x m else 0 with ht
  set u : ℕ → ℂ := fun m => if M < m then 0 else x m with hu
  have hut : u + t = x := by ext m; simp only [hu, ht, Pi.add_apply]; split_ifs <;> simp
  have hu0 : u 0 = 0 := by simp [hu, hx.1]
  have hudeg : ∀ m, M < m → u m = 0 := fun m hm => by simp [hu, hm]
  have hum : MemH ρ β u := memH_of_fin hu0 hudeg
  have hle : ∀ m, ‖t m‖ ≤ ‖x m‖ := fun m => by simp only [ht]; split_ifs <;> simp
  have htm : MemH ρ β t := ⟨by simp [ht], Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => by gcongr; exact hle m) hx.2⟩
  have hunrm : nrm ρ β u ≤ nrm ρ β x := by
    refine Real.sqrt_le_sqrt (hum.2.tsum_le_tsum (fun m => ?_) hx.2)
    gcongr
    simp only [hu]; split_ifs <;> simp
  -- the tail is small
  have htv : ∀ z, ‖z‖ ≤ r → ‖ev t z‖ ≤ S * θ ^ M := by
    intro z hz
    have hsz := htm.summable hρ (norm_nonneg z) (hz.trans_lt hr)
    refine (norm_ev_le hsz).trans ?_
    rw [hS, ← tsum_mul_right]
    refine hsz.tsum_le_tsum (fun m => ?_) (hs.mul_right _)
    by_cases h : M < m
    · have h1 : r ^ m = θ ^ m * r₂ ^ m := by rw [← mul_pow, hθ, div_mul_cancel₀ _ hr₂0.ne']
      calc ‖t m‖ * ‖z‖ ^ m ≤ ‖x m‖ * r ^ m := by gcongr; exact hle m
        _ = ‖x m‖ * r₂ ^ m * θ ^ m := by rw [h1]; ring
        _ ≤ ‖x m‖ * r₂ ^ m * θ ^ M := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one hθ0 hθ1.le h.le
    · simp only [ht, h, ite_false, norm_zero, zero_mul]; positivity
  have hg : ∀ n < K, ‖Lam f w₀ t n‖ ≤ 2 * (S * θ ^ M) * B ^ K := by
    intro n hn
    refine (hLam β t htm _ htv n).trans ?_
    rw [div_eq_mul_inv]
    gcongr
    calc (r' ^ n)⁻¹ = (1 / r') ^ n := by rw [one_div, inv_pow]
      _ ≤ B ^ n := by gcongr; exact le_max_right _ _
      _ ≤ B ^ K := by gcongr
  obtain ⟨c, hc, hcdeg, hceq, hcn⟩ := hinv K (Lam f w₀ t) _ (by positivity) hg
  obtain ⟨h1, h2⟩ := hum.add hρ hc
  refine ⟨u + c, ⟨h1.1, fun m hm => ?_, fun n hn => ?_⟩, h2.trans (add_le_add hunrm (hcn.trans ?_))⟩
  · have : 2 * K ≤ C * K := by gcongr
    simp [hudeg m hm, hcdeg m (by omega)]
  · rw [Lam_add P hum hc, hceq n hn, ← Lam_add P hum htm, hut]
  · have h3 : θ ^ M ≤ (θ ^ C) ^ K := by
      rw [← pow_mul]; exact pow_le_pow_of_le_one hθ0 hθ1.le hM
    calc C₁ ^ K * (2 * (S * θ ^ M) * B ^ K) ≤ C₁ ^ K * (2 * (S * (θ ^ C) ^ K) * B ^ K) := by gcongr
      _ = 2 * S * (C₁ * B * θ ^ C) ^ K := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2 * S * (1 / 2) ^ K := by gcongr

/-- **Convergence, general form.** -/
theorem conv_abstract (hne : f w₀ ≠ w₀) (hd : deriv f w₀ ≠ 0)
    (hun : ∀ c, MemH ρ β c → (∀ n, Lam f w₀ c n = 0) → c = 0) {x : ℕ → ℂ} (hx : MemH ρ β x) :
    ∃ C : ℕ, ∀ M : ℕ → ℕ, (∀ K, C * K ≤ M K) →
      (∀ K, ∃! q, IsMin f ρ β w₀ (Lam f w₀ x) K (M K) q) ∧
      ∀ Q : ℕ → ℕ → ℂ, (∀ K, IsMin f ρ β w₀ (Lam f w₀ x) K (M K) (Q K)) →
        Tendsto (fun K => nrm ρ β (Q K - x)) atTop (𝓝 0) := by
  have hρ := P.pos
  obtain ⟨C, E, hE, h⟩ := approx P hne hd hx
  choose L hL using P.exists_LamH β
  refine ⟨C, fun M hM => ⟨fun K => ?_, fun Q hQ => ?_⟩⟩
  · obtain ⟨y, hy, -⟩ := h K (M K) (hM K)
    exact existsUnique_isMin P ⟨y, hy⟩
  · have hQm : ∀ K, MemH ρ β (Q K) := fun K => (hQ K).sol.mem ρ β
    have h1 := tendsto_of_norm_le L (X := fun K => ofC (hQm K)) (x := ofC hx) (l := atTop)
      (N := fun K => nrm ρ β x + E K) (fun y hy => ?_) (fun n => ?_) ?_ ?_
    · have h2 := tendsto_iff_norm_sub_tendsto_zero.1 h1
      exact h2.congr fun K => ((hQm K).sub hρ hx).2.symm
    · refine toC_inj (β := β) hρ ?_
      rw [hun _ (toC_mem hρ y) fun n => by rw [← hL]; exact hy n]
      ext m; cases m <;> simp [toC]
    · filter_upwards [eventually_gt_atTop n] with K hK
      rw [hL, hL, toC_ofC hρ, toC_ofC hρ]
      exact (hQ K).sol.eqs n hK
    · rw [norm_ofC hρ]; simpa using hE.const_add (nrm ρ β x)
    · refine Eventually.of_forall fun K => ?_
      obtain ⟨y, hy, hy'⟩ := h K (M K) (hM K)
      rw [norm_ofC hρ]
      exact ((hQ K).min y hy).trans hy'

/-- **Bounded solutions converge, general form**: the number `M i` of unknowns is arbitrary. -/
theorem cond_abstract (hun : ∀ c, MemH ρ β c → (∀ n, Lam f w₀ c n = 0) → c = 0) {x : ℕ → ℂ}
    (hx : MemH ρ β x) {ι : Type*} {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop)
    {q : ι → ℕ → ℂ} (hq : ∀ᶠ i in l, MemH ρ β (q i) ∧ ∀ n < N i, Lam f w₀ (q i) n = Lam f w₀ x n)
    {C : ℝ} (hC : ∀ᶠ i in l, nrm ρ β (q i) ≤ C) (m : ℕ) :
    Tendsto (fun i => q i m) l (𝓝 (x m)) := by
  classical
  have hρ := P.pos
  choose L hL using P.exists_LamH β
  set X : ι → HS := fun i => if h : MemH ρ β (q i) then ofC h else 0 with hX
  have hXq : ∀ᶠ i in l, toC ρ β (X i) = q i := by
    filter_upwards [hq] with i hi
    simp only [hX, hi.1, dite_true]
    exact toC_ofC hρ hi.1
  have h1 := tendsto_inner L (X := X) (x := ofC hx) (l := l) (C := C) (fun y hy => by
      refine toC_inj (β := β) hρ ?_
      rw [hun _ (toC_mem hρ y) fun n => by rw [← hL]; exact hy n]
      ext m; cases m <;> simp [toC])
    (fun n => by
      filter_upwards [hq, hXq, hN.eventually_gt_atTop n] with i h1 h2 h3
      rw [hL, hL, h2, toC_ofC hρ]; exact h1.2 n h3)
    (by
      filter_upwards [hXq, hC] with i h1 h2
      rw [← nrm_toC (β := β) hρ, h1]; exact h2)
  cases m with
  | zero =>
    rw [hx.1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq] with i hi using hi.1.1.symm
  | succ m =>
    have h2 := (h1 (lp.single 2 m (1 : ℂ))).div_const (wt ρ β (m + 1) : ℂ)
    simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h2
    have e : ∀ y : HS, y m / (wt ρ β (m + 1) : ℂ) = toC ρ β y (m + 1) := fun _ => rfl
    simp only [e] at h2
    rw [toC_ofC hρ] at h2
    refine h2.congr' ?_
    filter_upwards [hXq] with i hi
    rw [hi]

end

/-! ### Locally uniform convergence -/

lemma locUnif_of_closedBall {ρ : ℝ} {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (h : ∀ r < ρ, TendstoUniformlyOn F G l (closedBall 0 r)) :
    TendstoLocallyUniformlyOn F G l (ball 0 ρ) := by
  intro u hu z hz
  obtain ⟨r, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  refine ⟨closedBall 0 r, mem_nhdsWithin_of_mem_nhds ?_, h r h2 u hu⟩
  exact mem_of_superset (isOpen_ball.mem_nhds (by simpa using h1)) ball_subset_closedBall

/-- Convergence in the norm implies locally uniform convergence. -/
theorem locUnif_of_nrm {ρ β : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {q : ι → ℕ → ℂ} {x : ℕ → ℂ}
    (hq : ∀ i, MemH ρ β (q i)) (hx : MemH ρ β x) (h : Tendsto (fun i => nrm ρ β (q i - x)) l (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun i => ev (q i)) (ev x) l (ball 0 ρ) := by
  refine locUnif_of_closedBall fun r hr => ?_
  obtain ⟨C, hC, h1⟩ := ev_le_nrm β hρ hr
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h2 := h.const_mul C
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds hε)] with i hi z hz
  have hz : ‖z‖ ≤ r := by simpa using hz
  rw [dist_comm, dist_eq_norm, ← ev_sub hρ (hq i) hx (hz.trans_lt hr)]
  exact (h1 _ ((hq i).sub hρ hx).1 z hz).trans_lt hi

/-- Bounded norms and convergence of all coefficients imply locally uniform convergence. -/
theorem locUnif_of_coeff {ρ β C : ℝ} (hρ : 0 < ρ) {ι : Type*} {l : Filter ι} {q : ι → ℕ → ℂ}
    {x : ℕ → ℂ} (hq : ∀ᶠ i in l, MemH ρ β (q i) ∧ nrm ρ β (q i) ≤ C) (hx : MemH ρ β x)
    (h : ∀ m, Tendsto (fun i => q i m) l (𝓝 (x m))) :
    TendstoLocallyUniformlyOn (fun i => ev (q i)) (ev x) l (ball 0 ρ) := by
  refine locUnif_of_closedBall fun r hr => ?_
  rcases lt_or_ge r 0 with hr0 | hr0
  · rw [closedBall_eq_empty.2 hr0]; exact tendstoUniformlyOn_empty
  obtain ⟨r₂, h1, h2⟩ := exists_between hr
  have hr₂ : 0 < r₂ := hr0.trans_lt h1
  obtain ⟨A, hA, hb⟩ := ev_bound (β := β) (τ := |1 / 2 - β| + 1) hρ (by positivity)
    (by linarith [le_abs_self (1 / 2 - β)])
  set D := A * (C + nrm ρ β x) * (1 - r₂ / ρ) ^ (-(|1 / 2 - β| + 1)) with hD
  have hpos : 0 < 1 - r₂ / ρ := by rw [sub_pos, div_lt_one hρ]; exact h2
  have hterm : ∀ᶠ i in l, ∀ m, ‖‖q i m - x m‖ * r ^ m‖ ≤ D * (r / r₂) ^ m := by
    filter_upwards [hq] with i ⟨a1, a2⟩ m
    obtain ⟨c1, c2⟩ := a1.sub hρ hx
    have c3 : nrm ρ β (q i - x) ≤ C + nrm ρ β x := by
      rw [c2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_ofC hρ, norm_ofC hρ]; gcongr
    obtain ⟨d1, d2⟩ := hb _ c1 r₂ hr₂.le h2
    have d3 := (d1.le_tsum m fun j _ => by positivity).trans d2
    have d4 : ‖q i m - x m‖ * r₂ ^ m ≤ D := by
      rw [Pi.sub_apply] at d3
      refine d3.trans ?_
      rw [hD]; gcongr
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖q i m - x m‖ * r ^ m = ‖q i m - x m‖ * r₂ ^ m * (r / r₂) ^ m := by
          rw [div_pow]; field_simp
      _ ≤ _ := by gcongr
  have hsum : Summable fun m : ℕ => D * (r / r₂) ^ m :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hr₂).2 h1)).mul_left _
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := l) (g := fun _ => (0 : ℝ)) hsum
    (fun m => by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 (h m))).mul_const (r ^ m)
      simpa using this) hterm
  rw [tsum_zero] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), hq] with i hi ⟨a1, _⟩ z hz
  have hz : ‖z‖ ≤ r := by simpa using hz
  have c1 := (a1.sub hρ hx).1
  rw [dist_comm, dist_eq_norm, ← ev_sub hρ a1 hx (hz.trans_lt hr)]
  refine ((norm_ev_le (c1.summable hρ (norm_nonneg z) (hz.trans_lt hr))).trans ?_).trans_lt hi
  refine (c1.summable hρ (norm_nonneg z) (hz.trans_lt hr)).tsum_le_tsum (fun m => ?_)
    (c1.summable hρ hr0 hr)
  rw [Pi.sub_apply]; gcongr

end InfMat
