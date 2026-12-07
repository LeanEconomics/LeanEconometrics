/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.CondExpIndep
import EMFSamplingDistributions.GaussianConditioning

/-!
# The classical regression model for random samples

Hayashi, *Econometrics* (2000), §1.1, "The Classical Regression Model for Random Samples",
(1.1.15)–(1.1.17), p. 12, and Review Questions 1.1.2 and 1.1.4, pp. 13–14.

The sample `{yᵢ, xᵢ}` is a random sample: the observations `(yᵢ, xᵢ)` are independent (identical
distribution is not needed for the conditioning steps). Conditioning on the whole regressor
matrix `X` is conditioning on `σ(x₁, …, xₙ) = ⋁ₖ σ(xₖ)`. With the error
`εᵢ = yᵢ − xᵢ'β` of Assumption 1.1:

* (1.1.15): `E(εᵢ | X) = E(εᵢ | xᵢ)`, `E(εᵢ² | X) = E(εᵢ² | xᵢ)` (`eq_1_1_15`) and, Review
  Question 1.1.2, `E(εᵢεⱼ | X) = E(εᵢ | xᵢ)E(εⱼ | xⱼ)` for `i ≠ j` (`review_1_1_2`);
* (1.1.16)–(1.1.17): Assumptions 1.2 and 1.4 reduce to `E(εᵢ | xᵢ) = 0` and
  `E(εᵢ² | xᵢ) = σ²` (`eq_1_1_16_17`);
* Review Question 1.1.4: a random sample of jointly normal pairs `(CONᵢ, YDᵢ)` with common means,
  variances and covariance satisfies Assumptions 1.1, 1.2 and 1.4, with
  `β₂ = Cov(CON, YD)/Var(YD)`, `β₁ = E(CON) − β₂E(YD)` and
  `σ² = Var(CON) − Cov(CON, YD)²/Var(YD)` (`review_1_1_4`).

The engine is F3's conditional independence lemma (`cei_condExp_sample`,
`cei_condExp_mul_sample`, `cei_sample_errors`) and Gaussian conditioning (`gc_biv_condExp`,
`gc_biv_indep`). The positivity `σ² > 0` in (1.1.17) is not part of `review_1_1_4`: it holds iff
the normal pair is non-degenerate.
-/

namespace Hayashi.FiniteSampleOLS

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- Hayashi, (1.1.15), p. 12, first two lines: for a random sample with Assumption 1.1,
`εᵢ = yᵢ − xᵢ'β`, `E(εᵢ | X) = E(εᵢ | xᵢ)` and `E(εᵢ² | X) = E(εᵢ² | xᵢ)`, where conditioning
on `X` is conditioning on `σ(x₁, …, xₙ)`. -/
theorem eq_1_1_15 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ} (hy : ∀ i, Measurable (y i))
    (hx : ∀ i, Measurable (x i)) (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ)
    (hε2 : ∀ i, Integrable (fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2) μ) (i : ι) :
    μ[fun ω => y i ω - ∑ j, x i ω j * β j | ⨆ l, MeasurableSpace.comap (x l) inferInstance]
        =ᵐ[μ] μ[fun ω => y i ω - ∑ j, x i ω j * β j |
          MeasurableSpace.comap (x i) inferInstance] ∧
      μ[fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2 |
          ⨆ l, MeasurableSpace.comap (x l) inferInstance]
        =ᵐ[μ] μ[fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2 |
          MeasurableSpace.comap (x i) inferInstance] := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  have hm : Measurable[MeasurableSpace.comap (fun ω => (y i ω, x i ω)) inferInstance]
      (fun ω => y i ω - ∑ j, x i ω j * β j) := hg.comp (Measurable.of_comap_le le_rfl)
  exact ⟨cei_condExp_sample hD hind hXD i hm.stronglyMeasurable (hεi i),
    cei_condExp_sample hD hind hXD i (hm.pow_const 2).stronglyMeasurable (hε2 i)⟩

/-- **Hayashi, Review Question 1.1.2** (p. 13), the last equality of (1.1.15): for a random
sample with `εᵢ = yᵢ − xᵢ'β` and `i ≠ j`, `E(εᵢεⱼ | X) = E(εᵢ | xᵢ)E(εⱼ | xⱼ)`. The book's hint,
`E(εᵢεⱼ | X) = E[εⱼE(εᵢ | X, εⱼ) | X]` with `(εᵢ, xᵢ)` independent of
`(εⱼ, x₁, …, xᵢ₋₁, xᵢ₊₁, …, xₙ)`, is the proof of F3's `cei_condExp_mul_sample`. -/
theorem review_1_1_2 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ} (hy : ∀ i, Measurable (y i))
    (hx : ∀ i, Measurable (x i)) (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ) {i j : ι} (hij : i ≠ j) :
    μ[(fun ω => y i ω - ∑ l, x i ω l * β l) * (fun ω => y j ω - ∑ l, x j ω l * β l) |
        ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ]
      μ[fun ω => y i ω - ∑ l, x i ω l * β l | MeasurableSpace.comap (x i) inferInstance] *
        μ[fun ω => y j ω - ∑ l, x j ω l * β l | MeasurableSpace.comap (x j) inferInstance] := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  exact cei_condExp_mul_sample hD hind hXD hij
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable (hεi i) (hεi j)

/-- Hayashi, (1.1.16)–(1.1.17), p. 12: for a random sample, Assumption 1.2 reduces to
`E(εᵢ | xᵢ) = 0` and Assumption 1.4 to `E(εᵢ² | xᵢ) = σ²`: these imply `E(εᵢ | X) = 0`,
`E(εᵢεⱼ | X) = 0` for `i ≠ j` and `E(εᵢ² | X) = σ²`, i.e. `E(εε' | X) = σ²Iₙ` ((1.1.14)). -/
theorem eq_1_1_16_17 {Ω ι k : Type*} [Fintype k] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ}
    (hy : ∀ i, Measurable (y i)) (hx : ∀ i, Measurable (x i))
    (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    {σ2 : ℝ} (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ)
    (hε2 : ∀ i, Integrable ((fun ω => y i ω - ∑ j, x i ω j * β j) *
      (fun ω => y i ω - ∑ j, x i ω j * β j)) μ)
    (h12 : ∀ i, μ[fun ω => y i ω - ∑ j, x i ω j * β j |
      MeasurableSpace.comap (x i) inferInstance] =ᵐ[μ] 0)
    (h14 : ∀ i, μ[(fun ω => y i ω - ∑ j, x i ω j * β j) *
      (fun ω => y i ω - ∑ j, x i ω j * β j) | MeasurableSpace.comap (x i) inferInstance]
        =ᵐ[μ] fun _ => σ2) :
    (∀ i, μ[fun ω => y i ω - ∑ j, x i ω j * β j |
      ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ] 0) ∧
    (∀ i i', μ[(fun ω => y i ω - ∑ j, x i ω j * β j) *
        (fun ω => y i' ω - ∑ j, x i' ω j * β j) |
          ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ]
        fun _ => if i = i' then σ2 else 0) := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors (ε := fun i ω => y i ω - ∑ j, x i ω j * β j) hD hind
    hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hεi hε2 h12
  refine ⟨h1, fun i i' => ?_⟩
  by_cases hii : i = i'
  · subst hii
    simpa using (h3 i).trans (h14 i)
  · refine (h2 i i' hii).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hii]

/-- **Hayashi, Review Question 1.1.4** (p. 14), normally distributed random sample: let the
pairs `(YDᵢ, CONᵢ)` be independent across `i`, each jointly normal with the same means
`E(YD) = m_x`, `E(CON) = m_y`, variances `v_x ≠ 0`, `v_y` and covariance `c` (the identical
distribution of the random sample). With `β₂ = c/v_x`, `β₁ = m_y − β₂m_x` and
`εᵢ = CONᵢ − β₁ − β₂YDᵢ` (Assumption 1.1 by construction): `E(εᵢ | YD₁, …, YDₙ) = 0`
(Assumption 1.2), and `E(εᵢεⱼ | YD) = σ²` if `i = j` and `0` otherwise, with
`σ² = v_y − c²/v_x` (Assumption 1.4). -/
theorem review_1_1_4 {Ω ι : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hG : ∀ i, HasGaussianLaw (fun ω => (X i ω, Y i ω)) μ)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ) {mx my vx vy c : ℝ} (hvx : vx ≠ 0)
    (hmx : ∀ i, μ[X i] = mx) (hmy : ∀ i, μ[Y i] = my) (hvX : ∀ i, Var[X i; μ] = vx)
    (hvY : ∀ i, Var[Y i; μ] = vy) (hc : ∀ i, cov[Y i, X i; μ] = c) {β₁ β₂ : ℝ}
    (hβ₂ : β₂ = c / vx) (hβ₁ : β₁ = my - β₂ * mx) :
    (∀ i, μ[fun ω => Y i ω - (β₁ + β₂ * X i ω) |
      ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ] 0) ∧
    (∀ i j, μ[(fun ω => Y i ω - (β₁ + β₂ * X i ω)) * (fun ω => Y j ω - (β₁ + β₂ * X j ω)) |
        ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        fun _ => if i = j then vy - c ^ 2 / vx else 0) := by
  have hD : ∀ l, Measurable fun ω => (X l ω, Y l ω) := fun l => (hX l).prodMk (hY l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (X l ω, Y l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_fst.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (X l ω, Y l ω)) inferInstance] (X l))
  have hg : Measurable fun p : ℝ × ℝ => p.2 - (β₁ + β₂ * p.1) := by fun_prop
  -- moments of a single observation
  have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => (hG i).fst.memLp_two
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => (hG i).snd.memLp_two
  have hε2 : ∀ i, MemLp (fun ω => Y i ω - (β₁ + β₂ * X i ω)) 2 μ := fun i =>
    (hY2 i).sub ((memLp_const β₁).add ((hX2 i).const_mul β₂))
  have hεi : ∀ i, Integrable (fun ω => Y i ω - (β₁ + β₂ * X i ω)) μ := fun i =>
    (hε2 i).integrable one_le_two
  have hεε : ∀ i, Integrable ((fun ω => Y i ω - (β₁ + β₂ * X i ω)) *
      (fun ω => Y i ω - (β₁ + β₂ * X i ω))) μ := fun i => (hε2 i).integrable_mul (hε2 i)
  have hb : ∀ i, cov[Y i, X i; μ] / Var[X i; μ] = β₂ := fun i => by rw [hc, hvX, hβ₂]
  -- Assumption 1.2 for one observation: `E(εᵢ | YDᵢ) = 0`
  have hmean : ∀ i, μ[fun ω => Y i ω - (β₁ + β₂ * X i ω) |
      MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ] 0 := by
    intro i
    have hle : MeasurableSpace.comap (X i) inferInstance ≤ mΩ := (hX i).comap_le
    have hlin : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
        (fun ω => β₁ + β₂ * X i ω) :=
      (measurable_const.add (measurable_const.mul
        (Measurable.of_comap_le le_rfl))).stronglyMeasurable
    have hlini : Integrable (fun ω => β₁ + β₂ * X i ω) μ :=
      (integrable_const β₁).add (((hX2 i).integrable one_le_two).const_mul β₂)
    have h1 := condExp_sub (m := MeasurableSpace.comap (X i) inferInstance)
      ((hY2 i).integrable one_le_two) hlini
    have h2 := gc_biv_condExp (hG i) (by rw [hvX]; exact hvx) (hX i) (hY i)
    rw [condExp_of_stronglyMeasurable hle hlin hlini] at h1
    filter_upwards [h1, h2] with ω h1 h2
    rw [show (fun ω => Y i ω - (β₁ + β₂ * X i ω)) = Y i - fun ω => β₁ + β₂ * X i ω from rfl,
      h1, Pi.sub_apply, h2, hb, hmy, hmx, hβ₁, Pi.zero_apply]
    ring
  -- Assumption 1.4 for one observation: `E(εᵢ² | YDᵢ) = σ²`
  have hsq : ∀ i, μ[(fun ω => Y i ω - (β₁ + β₂ * X i ω)) *
      (fun ω => Y i ω - (β₁ + β₂ * X i ω)) | MeasurableSpace.comap (X i) inferInstance]
        =ᵐ[μ] fun _ => vy - c ^ 2 / vx := by
    intro i
    obtain ⟨ε, hεdef⟩ : ∃ ε : Ω → ℝ, ε = fun ω => Y i ω - (β₁ + β₂ * X i ω) := ⟨_, rfl⟩
    rw [← hεdef]
    have hind1 : IndepFun (X i) ε μ := by
      have h := (gc_biv_indep (hG i) (by rw [hvX]; exact hvx)).comp measurable_id
        (measurable_id.sub_const β₁)
      rw [hb] at h
      convert h using 1
      · rfl
      · rw [hεdef]
        funext ω
        simp only [Function.comp_apply, id]
        ring
    have hεm : Measurable ε := by
      rw [hεdef]; exact (hY i).sub (measurable_const.add (measurable_const.mul (hX i)))
    have hεεm : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] (ε * ε) :=
      ((Measurable.of_comap_le le_rfl).mul (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq hεm.comap_le (hX i).comap_le hεεm
      ((IndepFun_iff_Indep _ _ μ).1 hind1.symm)
    refine hce.trans (Filter.EventuallyEq.of_eq (funext fun _ => ?_))
    have hm0 : μ[ε] = 0 := by
      have hXb : Integrable (fun ω => β₂ * X i ω) μ :=
        ((hX2 i).integrable one_le_two).const_mul β₂
      have hlin1 : Integrable (fun ω => β₁ + β₂ * X i ω) μ := (integrable_const β₁).add hXb
      simp only [hεdef]
      rw [integral_sub ((hY2 i).integrable one_le_two) hlin1,
        integral_add (integrable_const β₁) hXb, integral_const_mul, integral_const, hmy, hmx,
        hβ₁]
      simp
    have hvar : Var[ε; μ] = ∫ ω, (ε * ε) ω ∂μ := by
      rw [variance_eq_integral hεm.aemeasurable, hm0]
      simp [pow_two]
    have hvar2 : Var[ε; μ] = vy - c ^ 2 / vx := by
      have e : ε = fun ω => (Y i ω - β₂ * X i ω) - β₁ := by
        rw [hεdef]; funext ω; ring
      have hW2 : MemLp (fun ω => Y i ω - β₂ * X i ω) 2 μ := (hY2 i).sub ((hX2 i).const_mul β₂)
      rw [e, variance_sub_const hW2.aestronglyMeasurable,
        variance_fun_sub (hY2 i) ((hX2 i).const_mul β₂), covariance_const_mul_right,
        variance_const_mul, hvY, hvX, hc, hβ₂]
      field_simp
      ring
    rw [← hvar, hvar2]
  -- lift to the whole sample
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors (ε := fun i ω => Y i ω - (β₁ + β₂ * X i ω)) hD
    hind hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hεi hεε
    hmean
  refine ⟨h1, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using (h3 i).trans (hsq i)
  · refine (h2 i j hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hij]

end Hayashi.FiniteSampleOLS
