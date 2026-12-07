/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import HANMultipleChoice.GEV

/-!
# Choice probabilities from a joint distribution function: (26.27) (Hansen, §26.13, p. 849)

The step of the proofs of Theorems 26.1–26.3 that turns a joint distribution function into a
choice probability: if `ε` has law `ν` on `ℝ^J` with distribution function `F`, `F` has a
continuous partial derivative `F_j` in its `j`-th argument, and `μ_{jj} = 0`, then
`P[ε_ℓ ≤ ε_j + μ_{jℓ} for all ℓ] = ∫ F_j(v + μ_{j1}, …, v + μ_{jJ}) dv` (26.27).

The proof (`cfc_choice_prob`) differentiates `g(t) = P[ε_j ≤ t, ε_ℓ ≤ ε_j + μ_{jℓ} ∀ℓ]`: an
increment `g(s') − g(s)` lies between two increments of `F` in its `j`-th argument
(`cfc_increment`), so by the mean value theorem and the continuity of `F_j` the derivative is
`F_j(t + μ_{j·})`; the fundamental theorem of calculus on `ℝ` finishes. This makes precise the
text's "the `J − 1` inner set of integrals equals `F_j`", which presupposes a joint density.

* `theorem_26_1_law`: **Theorem 26.1** as a statement about any law with GEV distribution
  function (26.3): `P[Y = j] = exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`. Instance: the product Gumbel law
  for `τ = 1` (`theorem_26_1_law_instance`), where it agrees with `theorem_26_1_iid`.
-/

namespace Hansen.MultipleChoice

open MeasureTheory Filter Topology Finset AKMM.SovereignDefault
open scoped Matrix

/-- The probability of a strip `{s < ε_j ≤ s', ε_ℓ ≤ a_ℓ (ℓ ≠ j)}` is the increment
`F(a; ε_j = s') − F(a; ε_j = s)` of the distribution function. -/
theorem cfc_strip {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsFiniteMeasure ν] (F : (ι → ℝ) → ℝ) (hF : ∀ a, ν.real (Set.Iic a) = F a) (j : ι)
    (a : ι → ℝ) {s s' : ℝ} (hss : s ≤ s') :
    ν.real (Set.Iic (Function.update a j s') \ Set.Iic (Function.update a j s)) =
      F (Function.update a j s') - F (Function.update a j s) := by
  have hsub : Set.Iic (Function.update a j s) ⊆ Set.Iic (Function.update a j s') := by
    refine Set.Iic_subset_Iic.2 fun ℓ => ?_
    by_cases h : ℓ = j
    · subst h; simp [hss]
    · simp [Function.update_of_ne h]
  rw [measureReal_sdiff hsub measurableSet_Iic, hF, hF]

/-- The increment of `g(t) = P[ε_j ≤ t, ε_ℓ ≤ ε_j + μ_ℓ ∀ℓ]` over `(s, s']` lies between the
increments of `F` in its `j`-th argument at the points `s + μ` and `s' + μ`. -/
theorem cfc_increment {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsFiniteMeasure ν] (F : (ι → ℝ) → ℝ) (hF : ∀ a, ν.real (Set.Iic a) = F a) (j : ι)
    (μ : ι → ℝ) (hμ : μ j = 0) {s s' : ℝ} (hss : s ≤ s') :
    F (Function.update (fun ℓ => s + μ ℓ) j s') - F (Function.update (fun ℓ => s + μ ℓ) j s) ≤
        ν.real {ε | ε j ≤ s' ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} - ν.real {ε | ε j ≤ s ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ}
      ∧ ν.real {ε | ε j ≤ s' ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} - ν.real {ε | ε j ≤ s ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ}
        ≤ F (Function.update (fun ℓ => s' + μ ℓ) j s') -
          F (Function.update (fun ℓ => s' + μ ℓ) j s) := by
  set E : ℝ → Set (ι → ℝ) := fun t => {ε | ε j ≤ t ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hE
  have hEm : ∀ t, MeasurableSet (E t) := by
    intro t
    have : E t = {ε : ι → ℝ | ε j ≤ t} ∩ ⋂ ℓ, {ε : ι → ℝ | ε ℓ ≤ ε j + μ ℓ} := by
      ext ε; simp [hE]
    rw [this]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun ℓ => measurableSet_le (by fun_prop) (by fun_prop))
  have hsub : E s ⊆ E s' := fun ε hε => ⟨hε.1.trans hss, hε.2⟩
  have hdiff : ν.real (E s') - ν.real (E s) = ν.real (E s' \ E s) :=
    (measureReal_sdiff hsub (hEm s)).symm
  change F _ - F _ ≤ ν.real (E s') - ν.real (E s) ∧ ν.real (E s') - ν.real (E s) ≤ F _ - F _
  rw [hdiff, ← cfc_strip ν F hF j _ hss, ← cfc_strip ν F hF j _ hss]
  refine ⟨measureReal_mono fun ε hε => ?_, measureReal_mono fun ε hε => ?_⟩
  · obtain ⟨h1, h2⟩ := hε
    simp only [Set.mem_Iic, Pi.le_def, not_forall, not_le] at h1 h2
    obtain ⟨ℓ0, hℓ0⟩ := h2
    have hj : s < ε j := by
      by_cases h : ℓ0 = j
      · subst h; simpa using hℓ0
      · have := h1 ℓ0
        rw [Function.update_of_ne h] at this hℓ0
        linarith
    refine ⟨⟨by simpa using h1 j, fun ℓ => ?_⟩, fun h => ?_⟩
    · by_cases h : ℓ = j
      · subst h; simp [hμ]
      · have := h1 ℓ
        rw [Function.update_of_ne h] at this
        linarith
    · linarith [h.1]
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hε
    have hj : s < ε j := by
      by_contra hc
      exact h3 ⟨not_lt.1 hc, h2⟩
    refine ⟨fun ℓ => ?_, fun h => ?_⟩
    · by_cases h : ℓ = j
      · subst h; simpa using h1
      · rw [Function.update_of_ne h]
        linarith [h2 ℓ]
    · have := h j
      simp only [Function.update_self] at this
      linarith

/-- **Hansen, (26.27)**, p. 849: if `ε ∼ ν` has distribution function `F` with a continuous
partial derivative `F_j` in its `j`-th argument, and `μ_j = 0`, then
`P[ε_ℓ ≤ ε_j + μ_ℓ for all ℓ] = ∫ F_j(v + μ_1, …, v + μ_J) dv`. -/
theorem cfc_choice_prob {ι : Type*} [Finite ι] [DecidableEq ι] (ν : Measure (ι → ℝ))
    [IsProbabilityMeasure ν] (F Fj : (ι → ℝ) → ℝ) (j : ι) (hF : ∀ a, ν.real (Set.Iic a) = F a)
    (hd : ∀ a, HasDerivAt (fun t => F (Function.update a j t)) (Fj a) (a j))
    (hc : Continuous Fj) (μ : ι → ℝ) (hμ : μ j = 0) :
    ν.real {ε | ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} = ∫ v, Fj (fun ℓ => v + μ ℓ) := by
  set p : ℝ → ι → ℝ := fun c ℓ => c + μ ℓ with hp
  set E : ℝ → Set (ι → ℝ) := fun t => {ε | ε j ≤ t ∧ ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hE
  set g : ℝ → ℝ := fun t => ν.real (E t) with hg
  set Φ : ℝ × ℝ → ℝ := fun q => Fj (Function.update (p q.1) j q.2) with hΦ
  have hΦc : Continuous Φ := hc.comp (Continuous.update (by fun_prop) j (by fun_prop))
  have hpt : ∀ t, Function.update (p t) j t = p t := fun t =>
    Function.update_eq_self_iff.2 (by simp [hp, hμ])
  -- the derivative of `F` along the `j`-th coordinate at every point
  have hdF : ∀ (a : ι → ℝ) (s : ℝ),
      HasDerivAt (fun r => F (Function.update a j r)) (Fj (Function.update a j s)) s := by
    intro a s
    have h := hd (Function.update a j s)
    simp only [Function.update_idem, Function.update_self] at h
    exact h
  -- mean value theorem along the `j`-th coordinate
  have hmvt : ∀ (a : ι → ℝ) {s s' : ℝ}, s < s' → ∃ ξ ∈ Set.Ioo s s',
      F (Function.update a j s') - F (Function.update a j s) =
        Fj (Function.update a j ξ) * (s' - s) := by
    intro a s s' hss
    obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (fun r => F (Function.update a j r))
      (fun r => Fj (Function.update a j r)) hss
      (fun r _ => (hdF a r).continuousAt.continuousWithinAt) (fun r _ => hdF a r)
    refine ⟨ξ, hξ, ?_⟩
    rw [h, div_mul_cancel₀ _ (sub_pos.2 hss).ne']
  -- bounds on the increments of `g`
  have hinc : ∀ {s s' : ℝ}, s < s' → ∃ ξ₁ ∈ Set.Ioo s s', ∃ ξ₂ ∈ Set.Ioo s s',
      Φ (s, ξ₁) * (s' - s) ≤ g s' - g s ∧ g s' - g s ≤ Φ (s', ξ₂) * (s' - s) := by
    intro s s' hss
    obtain ⟨h1, h2⟩ := cfc_increment ν F hF j μ hμ hss.le
    obtain ⟨ξ₁, hξ₁, e₁⟩ := hmvt (p s) hss
    obtain ⟨ξ₂, hξ₂, e₂⟩ := hmvt (p s') hss
    exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, e₁ ▸ h1, e₂ ▸ h2⟩
  -- the derivative of `g`
  have hderiv : ∀ t, HasDerivAt g (Fj (p t)) t := by
    intro t
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 (hΦc.continuousAt (x := (t, t))) e he
    refine ⟨δ, hδ, fun {s} hs hst => ?_⟩
    have hΦt : Φ (t, t) = Fj (p t) := by simp only [hΦ, hpt]
    have hclose : ∀ c ξ : ℝ, |c - t| < δ → |ξ - t| < δ → |Φ (c, ξ) - Fj (p t)| < e := by
      intro c ξ hc hξ
      have := @hδΦ (c, ξ) (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hc hξ)
      rwa [Real.dist_eq, hΦt] at this
    rw [Real.dist_eq] at hst ⊢
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.1 hs) with hlt | hgt
    · -- `s < t`
      obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hl, hu⟩ := hinc hlt
      have hts : 0 < t - s := sub_pos.2 hlt
      have hq : (g s - g t) / (s - t) = (g t - g s) / (t - s) := by
        rw [← neg_sub (g t), ← neg_sub t, neg_div_neg_eq]
      rw [hq]
      have h1 := hclose s ξ₁ hst (by rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₁.1, hξ₁.2])
      have h2 := hclose t ξ₂ (by simpa using hδ) (by
        rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₂.1, hξ₂.2])
      rw [abs_lt] at h1 h2 ⊢
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hts]; nlinarith [h1.1]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hts]; nlinarith [h2.2]
    · -- `t < s`
      obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hl, hu⟩ := hinc hgt
      have hts : 0 < s - t := sub_pos.2 hgt
      have h1 := hclose t ξ₁ (by simpa using hδ) (by
        rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₁.1, hξ₁.2])
      have h2 := hclose s ξ₂ hst (by rw [abs_lt] at hst ⊢; constructor <;> linarith [hξ₂.1, hξ₂.2])
      rw [abs_lt] at h1 h2 ⊢
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hts]; nlinarith [h1.1]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hts]; nlinarith [h2.2]
  -- monotonicity and nonnegativity of the derivative
  have hEm : ∀ t, MeasurableSet (E t) := by
    intro t
    have : E t = {ε : ι → ℝ | ε j ≤ t} ∩ ⋂ ℓ, {ε : ι → ℝ | ε ℓ ≤ ε j + μ ℓ} := by
      ext ε; simp [hE]
    rw [this]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (MeasurableSet.iInter fun ℓ => measurableSet_le (by fun_prop) (by fun_prop))
  have hmono : Monotone g := fun s s' hss => measureReal_mono fun ε hε => ⟨hε.1.trans hss, hε.2⟩
  have hnn : ∀ t, 0 ≤ Fj (p t) := fun t => (hderiv t).deriv ▸ hmono.deriv_nonneg
  -- limits at `±∞`, through the marginal law of `ε_j`
  set νj : Measure ℝ := ν.map (fun ε => ε j) with hνj
  have hνjP : IsProbabilityMeasure νj := inferInstance
  have hcdf : ∀ t, ProbabilityTheory.cdf νj t = ν.real {ε | ε j ≤ t} := by
    intro t
    rw [ProbabilityTheory.cdf_eq_real, hνj, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  set A : Set (ι → ℝ) := {ε | ∀ ℓ, ε ℓ ≤ ε j + μ ℓ} with hA
  have hbot : Tendsto g atBot (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ProbabilityTheory.tendsto_cdf_atBot (μ := νj)) (fun t => measureReal_nonneg) fun t => ?_
    rw [hcdf]
    exact measureReal_mono fun ε hε => hε.1
  have htop : Tendsto g atTop (𝓝 (ν.real A)) := by
    have hlow : Tendsto (fun t => ν.real A - (1 - ProbabilityTheory.cdf νj t)) atTop
        (𝓝 (ν.real A)) := by
      have := (ProbabilityTheory.tendsto_cdf_atTop (μ := νj)).const_sub 1
      simpa using this.const_sub (ν.real A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun t => ?_)
      fun t => measureReal_mono fun ε hε => hε.2
    have hsplit : A ⊆ E t ∪ {ε | t < ε j} := by
      intro ε hε
      by_cases h : ε j ≤ t
      · exact Or.inl ⟨h, hε⟩
      · exact Or.inr (not_le.1 h)
    have h1 : ν.real A ≤ ν.real (E t) + ν.real {ε : ι → ℝ | t < ε j} :=
      (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    have h2 : ν.real {ε : ι → ℝ | t < ε j} = 1 - ProbabilityTheory.cdf νj t := by
      rw [hcdf, ← probReal_compl_eq_one_sub (measurableSet_le (by fun_prop) (by fun_prop))]
      congr 1
      ext ε; simp
    change ν.real A - (1 - ProbabilityTheory.cdf νj t) ≤ ν.real (E t)
    linarith
  -- integrability of the derivative
  have hint : Integrable fun t => Fj (p t) := by
    have hIoi : IntegrableOn (fun t => Fj (p t)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hderiv x) (fun x _ => hnn x) htop
    have hcont : Continuous fun t => Fj (p t) := hc.comp (by fun_prop)
    have hIic : IntegrableOn (fun t => Fj (p t)) (Set.Iic 0) := by
      refine integrableOn_Iic_of_intervalIntegral_norm_bounded (g 0) 0
        (a := fun n : ℕ => -(n : ℝ)) (l := atTop)
        (fun n => hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) ?_
      refine Eventually.of_forall fun n => ?_
      have heq : ∫ x in -(n : ℝ)..0, ‖Fj (p x)‖ = ∫ x in -(n : ℝ)..0, Fj (p x) :=
        intervalIntegral.integral_congr fun x _ => by
          simp only [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont.intervalIntegrable _ _)]
      linarith [show 0 ≤ g (-(n : ℝ)) from measureReal_nonneg]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_zero]

/-- **Theorem 26.1** (Hansen, p. 831; proof pp. 849–850) for a random vector: if the errors
`ε ∼ ν` have the GEV distribution function (26.3) with `τ > 0`, the response probabilities of
`U_j* = X'β_j + ε_j` are `P[Y = j] = exp(X'β_j/τ)/Σ_ℓ exp(X'β_ℓ/τ)`. -/
theorem theorem_26_1_law {ι : Type*} [Fintype ι] {k : ℕ}
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν] {τ : ℝ} (hτ : 0 < τ)
    (hν : ∀ a, ν (Set.Iic a) = ENNReal.ofReal (gevCDF τ a)) (β : ι → Fin k → ℝ)
    (X : Fin k → ℝ) (j : ι) :
    ν.real (choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j) = logitProb (fun ℓ => X ⬝ᵥ β ℓ / τ) j := by
  classical
  have hne : Nonempty ι := ⟨j⟩
  have hF : ∀ a, ν.real (Set.Iic a) = gevCDF τ a := fun a => by
    rw [measureReal_def, hν, ENNReal.toReal_ofReal (gevCDF_pos τ a).le]
  have hset : choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j =
      {ε | ∀ ℓ, ε ℓ ≤ ε j + (X ⬝ᵥ β j - X ⬝ᵥ β ℓ)} := by
    ext ε
    simp only [choiceSet, Set.mem_ofPred_eq]
    exact forall_congr' fun ℓ => by constructor <;> intro h <;> linarith
  rw [hset, cfc_choice_prob ν (gevCDF τ) (fun a => gevPartial τ a j) j hF
    (fun a => gev_hasDerivAt hτ a j) (gev_partial_continuous τ j) _ (sub_self _)]
  exact theorem_26_1 hτ β X j

/-- Hansen, p. 831: the hypotheses of `theorem_26_1_law` hold for `τ = 1` with the product of
independent Type I extreme value laws, where its conclusion agrees with `theorem_26_1_iid`. -/
theorem theorem_26_1_law_instance {n k : ℕ} (β : Fin (n + 1) → Fin k → ℝ) (X : Fin k → ℝ)
    (j : Fin (n + 1)) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) => ev_gumbel) ∧
      (∀ a, (Measure.pi fun _ : Fin (n + 1) => ev_gumbel) (Set.Iic a) =
        ENNReal.ofReal (gevCDF 1 a)) ∧
      (Measure.pi fun _ : Fin (n + 1) => ev_gumbel).real (choiceSet (fun ℓ => X ⬝ᵥ β ℓ) j) =
        logitProb (fun ℓ => X ⬝ᵥ β ℓ / 1) j := by
  have hP : IsProbabilityMeasure ev_gumbel := gp_isProbabilityMeasure
  refine ⟨inferInstance, gev_tau_one_law, ?_⟩
  exact theorem_26_1_law _ one_pos gev_tau_one_law β X j

end Hansen.MultipleChoice
