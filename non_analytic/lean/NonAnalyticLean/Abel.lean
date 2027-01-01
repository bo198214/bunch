/-
The regular Abel function of `f(y) = exp(β y) - κ exp(-q β y)`, `q > 0`, at a repelling fixed
point `p`, on `(p, ∞)`.
-/
import NonAnalyticLean.Limit
import ShishikuraLean.Schroeder

open Set Filter Topology Metric

namespace NonAnalytic

/-- the derivative of `f` -/
noncomputable def frd (β κ q y : ℝ) : ℝ :=
  β * Real.exp (β * y) + κ * (q * β) * Real.exp (-(q * β) * y)

lemma fc_hasDerivAt (β κ q y : ℝ) : HasDerivAt (fc β κ q) (frd β κ q y : ℝ) (y : ℂ) := by
  have h1 : HasDerivAt (fun w : ℂ => (β:ℂ) * w) β y := by
    simpa using (hasDerivAt_id (y:ℂ)).const_mul (β:ℂ)
  have h2 : HasDerivAt (fun w : ℂ => -((q:ℂ) * β) * w) (-(q * β)) y := by
    simpa using (hasDerivAt_id (y:ℂ)).const_mul (-((q:ℂ) * β))
  refine (h1.cexp.sub (h2.cexp.const_mul (κ:ℂ))).congr_deriv ?_
  rw [frd]; push_cast; ring

lemma fr_hasDerivAt (β κ q y : ℝ) : HasDerivAt (fr β κ q) (frd β κ q y) y := by
  have h := (fc_hasDerivAt β κ q y).real_of_complex
  simpa [fc_ofReal] using h

lemma fr_continuous (β κ q : ℝ) : Continuous (fr β κ q) := by unfold fr; fun_prop

lemma fr_analyticAt (β κ q y : ℝ) : AnalyticAt ℝ (fr β κ q) y := by unfold fr; fun_prop

lemma fr_strictMono {β κ q : ℝ} (hb : 0 < β) (hk : 0 ≤ κ) (hq : 0 ≤ q) :
    StrictMono (fr β κ q) := fun x y hxy => by
  have h := fr_sub_ge hb hk hq hxy.le
  have : 0 < β * Real.exp (β * x) * (y - x) := by have := sub_pos.2 hxy; positivity
  linarith

lemma fr_surjective {β κ q : ℝ} (hb : 0 < β) (hk : 0 < κ) (hq : 0 < q) :
    Function.Surjective (fr β κ q) := by
  have hqb : 0 < q * β := by positivity
  refine (fr_continuous β κ q).surjective ?_ ?_
  · have h1 : Tendsto (fun y => Real.exp (β * y)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
    have h2 : Tendsto (fun y => -(κ * Real.exp (-(q * β) * y))) atTop (𝓝 (-(κ * 0))) :=
      ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hqb))).const_mul κ).neg
    exact (h1.atTop_add h2).congr fun y => by simp [fr, sub_eq_add_neg]
  · have h1 : Tendsto (fun y => Real.exp (β * y)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hb)
    have h2 : Tendsto (fun y => -(κ * Real.exp (-(q * β) * y))) atBot atBot :=
      tendsto_neg_atTop_atBot.comp ((Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atBot_of_neg (neg_neg_of_pos hqb))).const_mul_atTop hk)
    exact (h1.add_atBot h2).congr fun y => by simp [fr, sub_eq_add_neg]

/-- the inverse function of `f` -/
noncomputable def li (β κ q : ℝ) : ℝ → ℝ := Function.invFun (fr β κ q)

section
variable {β κ q : ℝ} (hb : 0 < β) (hk : 0 < κ) (hq : 0 < q)
include hb hk hq

lemma fr_li (z : ℝ) : fr β κ q (li β κ q z) = z :=
  Function.rightInverse_invFun (fr_surjective hb hk hq) z

lemma li_fr (z : ℝ) : li β κ q (fr β κ q z) = z :=
  Function.leftInverse_invFun (fr_strictMono hb hk.le hq.le).injective z

lemma li_strictMono : StrictMono (li β κ q) := fun x y hxy => by
  rw [← (fr_strictMono hb hk.le hq.le).lt_iff_lt, fr_li hb hk hq, fr_li hb hk hq]; exact hxy

lemma li_continuous : Continuous (li β κ q) :=
  (li_strictMono hb hk hq).monotone.continuous_of_surjective fun z => ⟨_, li_fr hb hk hq z⟩

lemma li_inv : Inv β κ q (li β κ q) where
  mono := fun _ _ _ h => (li_strictMono hb hk hq).monotone h
  ge := fun y => by
    rw [← (fr_strictMono hb hk.le hq.le).le_iff_le, fr_li hb hk hq, fr, er]
    have := Real.exp_pos (-(q * β) * y)
    nlinarith
  le := by
    have h1 : Tendsto (fun y => (Real.exp β - 1) * er β y) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).const_mul_atTop
        (by linarith [Real.add_one_lt_exp hb.ne'])
    filter_upwards [h1.eventually_ge_atTop (1 + κ), eventually_ge_atTop 0] with y hy hy0
    rw [← (fr_strictMono hb hk.le hq.le).le_iff_le, fr_li hb hk hq, fr]
    have e1 : Real.exp (β * (y + 1)) = Real.exp β * er β y := by
      rw [er, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(q * β) * (y + 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [mul_pos hq hb, mul_nonneg (mul_pos hq hb).le hy0]
    rw [e1]; nlinarith
  inv := fun z _ => fr_li hb hk hq z

lemma li_analytic (y : ℝ) : AnalyticAt ℝ (li β κ q) y ∧ 0 < deriv (li β κ q) y := by
  have hd := fr_hasDerivAt β κ q (li β κ q y)
  have hpos : 0 < frd β κ q (li β κ q y) := by unfold frd; positivity
  have hd' : deriv (fr β κ q) (li β κ q y) ≠ 0 := by rw [hd.deriv]; exact hpos.ne'
  have ha := fr_analyticAt β κ q (li β κ q y)
  have hc := (li_continuous hb hk hq).continuousAt (x := y)
  constructor
  · have hl := ha.analyticAt_localInverse hd'
    rw [fr_li hb hk hq] at hl
    refine hl.congr ?_
    filter_upwards [hc.eventually
      (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv hd').eventually_left_inverse] with w hw
    rw [fr_li hb hk hq] at hw; exact hw
  · rw [(hd.of_local_left_inverse hc hpos.ne'
      (Eventually.of_forall fun w => fr_li hb hk hq w)).deriv]
    positivity

lemma li_iter_analytic (n : ℕ) (y : ℝ) :
    AnalyticAt ℝ (li β κ q)^[n] y ∧ 0 < deriv (li β κ q)^[n] y := by
  induction n with
  | zero => exact ⟨analyticAt_id, by simp⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := li_analytic hb hk hq ((li β κ q)^[n] y)
    rw [Function.iterate_succ']
    refine ⟨h1.comp ih.1, ?_⟩
    rw [deriv_comp y h1.differentiableAt ih.1.differentiableAt]
    exact mul_pos h2 ih.2
end

/-- `α` is an Abel function of `f` on `(p, ∞)`, analytic with positive derivative. -/
structure IsAbel (f : ℝ → ℝ) (p : ℝ) (α : ℝ → ℝ) : Prop where
  analytic : ∀ y, p < y → AnalyticAt ℝ α y
  deriv_pos : ∀ y, p < y → 0 < deriv α y
  eq : ∀ y, p < y → α (f y) = α y + 1

/-- `α` is the logarithm of the (analytic) Schröder function at `p`: `α` is the regular Abel
function at `p`. -/
def IsRegular (f : ℝ → ℝ) (p : ℝ) (α : ℝ → ℝ) : Prop :=
  ∃ χ : ℝ → ℝ, AnalyticAt ℝ χ p ∧ χ p = 0 ∧ deriv χ p = 1 ∧
    (∀ᶠ y in 𝓝 p, χ (f y) = deriv f p * χ y) ∧
    ∀ᶠ y in 𝓝[>] p, α y = Real.log (χ y) / Real.log (deriv f p)

lemma fr_gt {β κ q p : ℝ} (hp : fr β κ q p = p) (hd : ∀ y, p ≤ y → 1 < frd β κ q y) :
    ∀ y, p < y → y < fr β κ q y := by
  intro y hy
  have hD : ∀ z, HasDerivAt (fun z => fr β κ q z - z) (frd β κ q z - 1) z := fun z =>
    (fr_hasDerivAt β κ q z).sub (hasDerivAt_id z)
  have hm : StrictMonoOn (fun z => fr β κ q z - z) (Ici p) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici p)
      (fun z _ => (hD z).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ici] at hz
    rw [(hD z).deriv]; linarith [hd z (le_of_lt hz)]
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy
  simp only [hp] at this; linarith

/-- The regular Abel function exists. -/
theorem exists_regular {β κ q p : ℝ} (hb : 0 < β) (hk : 0 < κ) (hq : 0 < q)
    (hp : fr β κ q p = p) (hd : ∀ y, p ≤ y → 1 < frd β κ q y) :
    ∃ α : ℝ → ℝ, IsAbel (fr β κ q) p α ∧ IsRegular (fr β κ q) p α := by
  set f := fr β κ q with hf
  set L := li β κ q with hL
  set Λ := frd β κ q p with hΛ
  have hΛ1 : 1 < Λ := hd p le_rfl
  have hΛ0 : 0 < Λ := by linarith
  have hlΛ : 0 < Real.log Λ := Real.log_pos hΛ1
  have hgt := fr_gt hp hd
  have hLp : L p = p := by
    have := li_fr hb hk hq p; rwa [← hf, hp] at this
  have hLm := li_strictMono hb hk hq
  have hLgt : ∀ y, p < y → p < L y := fun y hy => by have := hLm hy; rwa [← hL, hLp] at this
  have hLlt : ∀ y, p < y → L y < y := fun y hy => by
    have := hgt _ (hLgt y hy); rwa [hL, fr_li hb hk hq] at this
  have hLit : ∀ n y, p < y → p < L^[n] y := by
    intro n y hy
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hLgt _ ih
  -- the Schröder function
  have hcd := fc_hasDerivAt β κ q p
  obtain ⟨χc, hχa, hχ0, hχ1, hχe⟩ := Shishikura.exists_schroeder (F := fc β κ q) (p := (p:ℂ))
    (Λ := ((Λ:ℝ):ℂ)) ((fc_differentiable β κ q).analyticAt _)
    (by rw [fc_ofReal, ← hf, hp]) hcd.deriv (by exact_mod_cast hΛ0.ne')
    (by rw [Complex.norm_real, Real.norm_of_nonneg hΛ0.le]; exact hΛ1.ne')
  set χ : ℝ → ℝ := fun t => (χc t).re with hχ
  have hχan : AnalyticAt ℝ χ p := hχa.re_ofReal
  have hχd : HasDerivAt χ 1 p := by
    have := hχa.differentiableAt.hasDerivAt.real_of_complex
    rw [hχ1] at this; simpa using this
  have hχp : χ p = 0 := by simp [hχ, hχ0]
  have hχeq : ∀ᶠ t in 𝓝 p, χ (f t) = Λ * χ t := by
    have hc : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 p) (𝓝 (p:ℂ)) := Complex.continuous_ofReal.tendsto p
    filter_upwards [hc.eventually hχe] with t ht
    rw [fc_ofReal] at ht
    simp only [hχ, hf]; rw [ht]; simp
  have hdpos : ∀ᶠ t in 𝓝 p, 0 < deriv χ t :=
    hχan.deriv.continuousAt.eventually (lt_mem_nhds (by rw [hχd.deriv]; exact one_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hχeq.and hdpos).and hχan.eventually_analyticAt)
  have hin : ∀ t, p < t → t < p + ε → t ∈ ball p ε := fun t h1 h2 => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hχpos : ∀ t, p < t → t < p + ε → 0 < χ t := by
    have hm : StrictMonoOn χ (ball p ε) := strictMonoOn_of_deriv_pos (convex_ball p ε)
      (fun t ht => (hball t ht).2.continuousAt.continuousWithinAt)
      (fun t ht => (hball t (interior_subset ht)).1.2)
    intro t h1 h2
    have := hm (mem_ball_self hε) (hin t h1 h2) h1
    rwa [hχp] at this
  -- the local Abel function
  set a₀ : ℝ → ℝ := fun t => Real.log (χ t) / Real.log Λ with ha₀
  have hstep : ∀ t, p < t → t < p + ε → a₀ (L t) + 1 = a₀ t := by
    intro t h1 h2
    have h3 := hLgt t h1
    have h4 := (hLlt t h1).trans h2
    have h5 := (hball _ (hin _ h3 h4)).1.1
    rw [hL, hf, fr_li hb hk hq] at h5
    simp only [ha₀]
    rw [h5, Real.log_mul hΛ0.ne' (hχpos _ h3 h4).ne']
    field_simp; ring
  have hind : ∀ y, p < y → ∀ n, L^[n] y < p + ε → ∀ k, L^[n + k] y < p + ε ∧
      a₀ (L^[n + k] y) + ((n + k : ℕ) : ℝ) = a₀ (L^[n] y) + n := by
    intro y hy n hn k
    induction k with
    | zero => exact ⟨hn, by simp⟩
    | succ k ih =>
      have h1 := hLit (n + k) y hy
      have h2 := hstep _ h1 ih.1
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      refine ⟨(hLlt _ h1).trans ih.1, ?_⟩
      rw [← ih.2, ← h2]; push_cast; ring
  have hind' : ∀ y, p < y → ∀ n m, L^[n] y < p + ε → L^[m] y < p + ε →
      a₀ (L^[n] y) + n = a₀ (L^[m] y) + m := by
    intro y hy n m hn hm
    rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hind y hy n hn k).2.symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hind y hy m hm k).2
  have hreach : ∀ y, p < y → ∃ n, L^[n] y < p + ε := by
    intro y hy
    have hanti : Antitone fun n => L^[n] y := antitone_nat_of_succ_le fun n => by
      rw [Function.iterate_succ_apply']; exact (hLlt _ (hLit n y hy)).le
    have hlim := tendsto_atTop_ciInf hanti ⟨p, by rintro _ ⟨n, rfl⟩; exact (hLit n y hy).le⟩
    set l := ⨅ n, L^[n] y
    have hpl : p ≤ l := ge_of_tendsto' hlim fun n => (hLit n y hy).le
    have hfix := isFixedPt_of_tendsto_iterate hlim (li_continuous hb hk hq).continuousAt
    have hlp : l = p := by
      rcases hpl.lt_or_eq with h | h
      · exact absurd hfix (hLlt l h).ne
      · exact h.symm
    rw [hlp] at hlim
    exact (hlim.eventually_lt_const (by linarith : p < p + ε)).exists
  choose! N hN using hreach
  set α : ℝ → ℝ := fun y => a₀ (L^[N y] y) + N y with hα
  have hαn : ∀ y, p < y → ∀ n, L^[n] y < p + ε → α y = a₀ (L^[n] y) + n := fun y hy n hn =>
    hind' y hy _ _ (hN y hy) hn
  have hder : deriv f p = Λ := (fr_hasDerivAt β κ q p).deriv
  have hloc : ∀ y, p < y → AnalyticAt ℝ α y ∧ 0 < deriv α y := by
    intro y hy
    obtain ⟨l1, l2⟩ := li_iter_analytic hb hk hq (N y) y
    rw [← hL] at l1 l2
    have t1 := hLit (N y) y hy
    have t2 := hN y hy
    have t3 := hball _ (hin _ t1 t2)
    have t4 := hχpos _ t1 t2
    have g1 : AnalyticAt ℝ (fun z => χ (L^[N y] z)) y := AnalyticAt.comp (g := χ) t3.2 l1
    have gd : HasDerivAt (fun z => χ (L^[N y] z)) (deriv χ (L^[N y] y) * deriv L^[N y] y) y :=
      (t3.2.differentiableAt.hasDerivAt).comp y l1.differentiableAt.hasDerivAt
    have g2 : AnalyticAt ℝ (fun z => a₀ (L^[N y] z) + N y) y :=
      ((g1.log t4).div_const).add analyticAt_const
    have g3 := ((gd.log t4.ne').div_const (Real.log Λ)).add_const ((N y : ℕ) : ℝ)
    have hev : (fun z => a₀ (L^[N y] z) + N y) =ᶠ[𝓝 y] α := by
      filter_upwards [lt_mem_nhds hy, l1.continuousAt.eventually (gt_mem_nhds t2)] with z h1 h2
      exact (hαn z h1 _ h2).symm
    refine ⟨g2.congr hev, ?_⟩
    rw [← hev.deriv_eq, show deriv (fun z => a₀ (L^[N y] z) + N y) y = _ from g3.deriv]
    have := t3.1.2
    positivity
  refine ⟨α, ⟨fun y hy => (hloc y hy).1, fun y hy => (hloc y hy).2, fun y hy => ?_⟩,
    χ, hχan, hχp, hχd.deriv, by rw [hder]; exact hχeq, ?_⟩
  · have h1 : L^[N y + 1] (f y) = L^[N y] y := by
      rw [Function.iterate_succ_apply, hL, hf, li_fr hb hk hq]
    rw [hαn (f y) (hy.trans (hgt y hy)) (N y + 1) (by rw [h1]; exact hN y hy), h1,
      hαn y hy _ (hN y hy)]
    push_cast; ring
  · rw [hder]
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith : p < p + ε))] with y h1 h2
    have := hαn y h1 0 h2
    simpa using this

end NonAnalytic
