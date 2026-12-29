import Mathlib

/-!
# A curve that runs into a fixed point is a graph in logarithmic coordinates
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace Shishikura

/-- If `v` runs into `0` with the derivative `A ≠ 0` as `t → 1`, then `log v` runs along the graph
of a function `g`, and `g → arg (-A)`. -/
lemma exists_logGraph {v v' : ℝ → ℂ} {A : ℂ} (hA : A ≠ 0)
    (hd : ∀ᶠ t in 𝓝[<] (1:ℝ), HasDerivAt v (v' t) t) (h' : Tendsto v' (𝓝[<] 1) (𝓝 A))
    (hs : Tendsto (fun t : ℝ => v t / ((t:ℂ) - 1)) (𝓝[<] 1) (𝓝 A)) {η : ℝ} (hη : 0 < η)
    {S : Set ℝ} (hS : S ∈ 𝓝[<] (1:ℝ)) :
    ∃ (M : ℝ) (g T : ℝ → ℝ), Continuous g ∧ (∀ X, |g X - arg (-A)| < η) ∧
      (∀ X < M, T X ∈ S ∧ v (T X) = Complex.exp (X + g X * I) ∧ ∃ g' k : ℝ, k < 0 ∧
        HasDerivAt g g' X ∧ v' (T X) / v (T X) = k * (1 + g' * I)) ∧
      ∀ N, ∀ᶠ t in 𝓝[<] (1:ℝ), ∃ X < N, X < M ∧ T X = t := by
  have hA1 : -A ≠ 0 := neg_ne_zero.2 hA
  set u : ℝ → ℂ := fun t => v t / ((1 - (t:ℂ)) * -A) with hu
  have hut : Tendsto u (𝓝[<] 1) (𝓝 1) := by
    have h1 := hs.div_const A
    rw [div_self hA] at h1
    refine h1.congr fun t => ?_
    rw [hu, div_div]; simp only
    congr 1; ring
  set ζ : ℝ → ℂ := fun t => (Real.log (1 - t) : ℂ) + Complex.log (-A) + Complex.log (u t) with hζ
  have hlogt : Tendsto (fun t => Complex.log (u t)) (𝓝[<] 1) (𝓝 0) := by
    have := (continuousAt_clog one_mem_slitPlane).tendsto.comp hut
    rwa [Complex.log_one] at this
  have hq : Tendsto (fun t : ℝ => (((1 - t : ℝ) : ℂ) * (v' t / v t)).re) (𝓝[<] 1) (𝓝 (-1)) := by
    have h1 : Tendsto (fun t : ℝ => -(v' t / (v t / ((t:ℂ) - 1)))) (𝓝[<] 1) (𝓝 (-(A / A))) :=
      (h'.div hs hA).neg
    rw [div_self hA] at h1
    have h2 := (continuous_re.tendsto (-1:ℂ)).comp h1
    rw [neg_re, one_re] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t < 1 := ht
    have h3 : (t:ℂ) - 1 ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
    simp only [Function.comp_apply]
    congr 1; push_cast
    rw [div_div_eq_mul_div]; ring
  have hvn : ∀ᶠ t in 𝓝[<] (1:ℝ), v t ≠ 0 := by
    filter_upwards [hs.eventually_ne hA] with t h1 h2
    rw [h2, zero_div] at h1; exact h1 rfl
  have hall : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ S ∧ HasDerivAt v (v' t) t ∧ u t ∈ slitPlane ∧
      |(Complex.log (u t)).im| < η ∧ v t ≠ 0 ∧ (v' t / v t).re < 0 := by
    have h1 : ∀ᶠ t in 𝓝[<] (1:ℝ), |(Complex.log (u t)).im| < η := by
      have h2 := (continuous_abs.tendsto _).comp ((continuous_im.tendsto (0:ℂ)).comp hlogt)
      have h4 : |(0:ℂ).im| < η := by simpa using hη
      exact h2.eventually (gt_mem_nhds h4)
    filter_upwards [hS, hd, hut.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane), h1, hvn,
      hq.eventually (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num)), self_mem_nhdsWithin]
      with t a b c d e f ht
    refine ⟨a, b, c, d, e, ?_⟩
    have ht' : 0 < 1 - t := sub_pos.2 ht
    rw [re_ofReal_mul] at f
    by_contra h; rw [not_lt] at h; linarith [mul_nonneg ht'.le h]
  obtain ⟨t₁, ht₁, hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hall
  have ht₁' : t₁ < 1 := ht₁
  -- properties of the logarithm
  have hexp : ∀ t ∈ Ioo t₁ 1, Complex.exp (ζ t) = v t := by
    intro t ht
    have h1 := hI ht
    have h2 : (0:ℝ) < 1 - t := sub_pos.2 ht.2
    have h3 : (1 - (t:ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; exact h2.ne'
    rw [hζ]; simp only
    rw [Complex.exp_add, Complex.exp_add, ← ofReal_exp, Real.exp_log h2, Complex.exp_log hA1,
      Complex.exp_log (slitPlane_ne_zero h1.2.2.1), hu]
    push_cast; field_simp
  have hζd : ∀ t ∈ Ioo t₁ 1, HasDerivAt ζ (v' t / v t) t := by
    intro t ht
    have h1 := hI ht
    have h2 : (0:ℝ) < 1 - t := sub_pos.2 ht.2
    have h3 : (1 - (t:ℂ)) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; exact h2.ne'
    have h4 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log h2.ne'
    have h5 : HasDerivAt (fun t : ℝ => (1 - (t:ℂ)) * -A) (-1 * -A) t :=
      (((hasDerivAt_id t).ofReal_comp).const_sub (1:ℂ)).mul_const _
    have h6 := (h1.2.1.div h5 (mul_ne_zero h3 hA1)).clog_real h1.2.2.1
    have h7 := (h4.ofReal_comp.add_const (Complex.log (-A))).add h6
    refine HasDerivAt.congr_deriv h7 ?_
    have h8 := h1.2.2.2.2.1
    push_cast
    simp only [Pi.div_apply]
    field_simp
    ring
  set x : ℝ → ℝ := fun t => (ζ t).re with hx
  have hxd : ∀ t ∈ Ioo t₁ 1, HasDerivAt x (v' t / v t).re t := fun t ht =>
    (reCLM.hasFDerivAt (x := ζ t)).comp_hasDerivAt t (hζd t ht)
  have hxc : ContinuousOn x (Ioo t₁ 1) := fun t ht => (hxd t ht).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn x (Ioo t₁ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hxc fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hxd t ht).deriv]; exact (hI ht).2.2.2.2.2
  have hxlim : Tendsto x (𝓝[<] 1) atBot := by
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_left 1).tendsto 1
        rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (show t < 1 from ht)
    have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun t => (Complex.log (-A) + Complex.log (u t)).re) (𝓝[<] 1)
        (𝓝 (Complex.log (-A) + 0).re) :=
      (continuous_re.tendsto _).comp (hlogt.const_add _)
    refine (h2.atBot_add h3).congr fun t => ?_
    simp [hx, hζ]; ring
  have hmem1 : Ioo t₁ 1 ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT ht₁'
  obtain ⟨t₂, ht₂⟩ : (Ioo t₁ 1).Nonempty := nonempty_Ioo.2 ht₁'
  set x₁ := x t₂ with hx₁
  have hex : ∀ X, ∃ t, X < x₁ → t ∈ Ioo t₁ 1 ∧ x t = X := by
    intro X
    by_cases hX : X < x₁
    · obtain ⟨t₃, h1, h2⟩ := ((hxlim.eventually (eventually_lt_atBot X)).and hmem1).exists
      obtain ⟨t, h3, h4⟩ := isPreconnected_Ioo.intermediate_value h2 ht₂ hxc ⟨h1.le, hX.le⟩
      exact ⟨t, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hX⟩
  choose T hT using hex
  have hTx : ∀ t ∈ Ioo t₁ 1, x t < x₁ → T (x t) = t := fun t ht h =>
    hanti.injOn (hT _ h).1 ht (hT _ h).2
  have hTanti : StrictAntiOn T (Iio x₁) := by
    intro X hX Y hY hXY
    by_contra h
    rw [not_lt] at h
    have := hanti.antitoneOn (hT X hX).1 (hT Y hY).1 h
    rw [(hT X hX).2, (hT Y hY).2] at this; linarith
  have hTc : ∀ X < x₁, ContinuousAt T X := by
    intro X hX
    have hm : StrictMonoOn (fun X => -T X) (Iio x₁) := fun X hX Y hY h =>
      neg_lt_neg (hTanti hX hY h)
    have hk : ContinuousAt (fun X => -T X) X := by
      refine hm.continuousAt_of_image_mem_nhds (Iio_mem_nhds hX) ?_
      have h2 : T '' Iio x₁ ∈ 𝓝 (T X) := by
        have h1 := (hxd _ (hT X hX).1).continuousAt.eventually
          (gt_mem_nhds (show x (T X) < x₁ by rw [(hT X hX).2]; exact hX))
        filter_upwards [h1, isOpen_Ioo.mem_nhds (hT X hX).1] with t a b
        exact ⟨x t, a, hTx t b a⟩
      have h3 : Tendsto (fun y : ℝ => -y) (𝓝 (-T X)) (𝓝 (T X)) := by
        have := (continuous_neg (G := ℝ)).tendsto (-T X); rwa [neg_neg] at this
      filter_upwards [h3 h2] with y ⟨z, hz, hz'⟩
      exact ⟨z, hz, by simp only; rw [hz', neg_neg]⟩
    simpa using hk.neg
  have hTd : ∀ X < x₁, HasDerivAt T (v' (T X) / v (T X)).re⁻¹ X := by
    intro X hX
    refine HasDerivAt.of_local_left_inverse (hTc X hX) (hxd _ (hT X hX).1)
      (hI (hT X hX).1).2.2.2.2.2.ne ?_
    filter_upwards [Iio_mem_nhds hX] with Y hY using (hT Y hY).2
  set g₀ : ℝ → ℝ := fun X => (ζ (T X)).im with hg₀
  have hgd : ∀ X < x₁, HasDerivAt g₀
      ((v' (T X) / v (T X)).re⁻¹ * (v' (T X) / v (T X)).im) X := by
    intro X hX
    have h1 : HasDerivAt (fun t => (ζ t).im) (v' (T X) / v (T X)).im (T X) :=
      (imCLM.hasFDerivAt (x := ζ (T X))).comp_hasDerivAt (T X) (hζd _ (hT X hX).1)
    have := h1.comp X (hTd X hX)
    rw [mul_comm] at this; exact this
  have hmin : ∀ X, min X (x₁ - 1) < x₁ := fun X => (min_le_right _ _).trans_lt (by linarith)
  refine ⟨x₁ - 1, fun X => g₀ (min X (x₁ - 1)), T, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro X
    exact ContinuousAt.comp (f := fun X => min X (x₁ - 1)) (hgd _ (hmin X)).continuousAt
      (by fun_prop)
  · intro X
    have h1 := (hI (hT _ (hmin X)).1).2.2.2.1
    have h2 : g₀ (min X (x₁ - 1)) - arg (-A) = (Complex.log (u (T (min X (x₁ - 1))))).im := by
      simp only [hg₀, hζ, add_im, ofReal_im, Complex.log_im]; ring
    rw [h2]; exact h1
  · intro X hX
    have hX1 : X < x₁ := by linarith
    have hm : min X (x₁ - 1) = X := min_eq_left hX.le
    have h1 := hI (hT X hX1).1
    have h2 := h1.2.2.2.2.2
    refine ⟨h1.1, ?_, _, _, h2, ((hgd X hX1).congr_of_eventuallyEq ?_), ?_⟩
    · rw [← hexp _ (hT X hX1).1]
      congr 1
      simp only [hm, hg₀]
      refine Complex.ext ?_ ?_
      · simp; exact (hT X hX1).2
      · simp
    · filter_upwards [Iio_mem_nhds hX] with Y hY
      simp only [min_eq_left (show Y ≤ x₁ - 1 from (show Y < x₁ - 1 from hY).le)]
    · refine Complex.ext ?_ ?_
      · simp
      · simp only [mul_im, add_re, add_im, ofReal_re, ofReal_im, one_re, one_im, I_re, I_im, mul_re]
        have := h2.ne
        field_simp
        ring
  · intro N
    filter_upwards [hmem1, hxlim.eventually (eventually_lt_atBot N),
      hxlim.eventually (eventually_lt_atBot (x₁ - 1))] with t a b c
    exact ⟨x t, b, c, hTx t a (by linarith)⟩

end Shishikura
