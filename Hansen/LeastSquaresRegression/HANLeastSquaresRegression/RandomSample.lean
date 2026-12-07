/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.CondExpIndep

/-!
# Conditioning on the regressors of a random sample

Hansen, *Econometrics* (2022), §4.5, (4.4), p. 100, and §4.6, the derivation of (4.8), p. 102.

Under Assumption 4.1 the observations `(Yᵢ, Xᵢ)` are independent (identical distribution is not
needed here), and conditioning on `X` is conditioning on `σ(X₁, …, Xₙ)`:

* (4.4): `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β` under the linear conditional mean (4.2)
  (`eq_4_4`);
* p. 102: for `i ≠ j`, `E[eᵢeⱼ | X] = E[eᵢ | Xᵢ]E[eⱼ | Xⱼ] = 0`, and `E[eᵢ² | X] = E[eᵢ² | Xᵢ] =
  σᵢ²`, so `D = E[ee' | X] = diag(σ₁², …, σₙ²)` (`eq_4_8`).

The proofs are F3's conditional independence lemma (`cei_condExp_sample`,
`cei_condExp_mul_sample`, `cei_sample_errors`). The fixed-design results of this project take
`D` as given (corrections, item 9); `eq_4_8` derives its diagonal form.
-/

namespace Hansen.LeastSquaresRegression

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- Hansen, **(4.4)**, p. 100: for independent observations `(Yᵢ, Xᵢ)` with the linear
conditional mean `E[Yᵢ | Xᵢ] = Xᵢ'β` ((4.2)), `E[Yᵢ | X₁, …, Xₙ] = E[Yᵢ | Xᵢ] = Xᵢ'β`
almost surely. -/
theorem eq_4_4 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {X : ι → Ω → k → ℝ} (hY : ∀ i, Measurable (Y i))
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (hYi : ∀ i, Integrable (Y i) μ) (β : k → ℝ)
    (hlin : ∀ i, μ[Y i | MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ]
      fun ω => ∑ j, X i ω j * β j) (i : ι) :
    μ[Y i | ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        μ[Y i | MeasurableSpace.comap (X i) inferInstance] ∧
      μ[Y i | ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        fun ω => ∑ j, X i ω j * β j := by
  have hD : ∀ l, Measurable fun ω => (Y l ω, X l ω) := fun l => (hY l).prodMk (hX l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance] (X l))
  have hm : Measurable[MeasurableSpace.comap (fun ω => (Y i ω, X i ω)) inferInstance] (Y i) :=
    measurable_fst.comp (Measurable.of_comap_le le_rfl)
  have h := cei_condExp_sample hD hind hXD i hm.stronglyMeasurable (hYi i)
  exact ⟨h, h.trans (hlin i)⟩

/-- Hansen, **(4.8)**, p. 102: for independent observations `(Yᵢ, Xᵢ)`, errors
`eᵢ = Yᵢ − Xᵢ'β` with `E[eᵢ | Xᵢ] = 0` ((4.2)) and `eᵢ²` integrable, the conditional covariance
matrix `D = E[ee' | X]` is diagonal with `i`th diagonal element `σᵢ² = E[eᵢ² | Xᵢ]`: entry
`(i, j)` is `σᵢ²` if `i = j` and `0` otherwise. For `i ≠ j` the entry is Hansen's
`E[eᵢ | Xᵢ]E[eⱼ | Xⱼ]` (`cei_condExp_mul_sample`). -/
theorem eq_4_8 {Ω ι k : Type*} [Fintype k] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} {X : ι → Ω → k → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun (fun i ω => (Y i ω, X i ω)) μ) (β : k → ℝ)
    (hei : ∀ i, Integrable (fun ω => Y i ω - ∑ j, X i ω j * β j) μ)
    (he2 : ∀ i, Integrable ((fun ω => Y i ω - ∑ j, X i ω j * β j) *
      (fun ω => Y i ω - ∑ j, X i ω j * β j)) μ)
    (hmean : ∀ i, μ[fun ω => Y i ω - ∑ j, X i ω j * β j |
      MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ] 0) (i i' : ι) :
    μ[(fun ω => Y i ω - ∑ j, X i ω j * β j) * (fun ω => Y i' ω - ∑ j, X i' ω j * β j) |
        ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
      if i = i' then μ[(fun ω => Y i ω - ∑ j, X i ω j * β j) *
        (fun ω => Y i ω - ∑ j, X i ω j * β j) | MeasurableSpace.comap (X i) inferInstance]
      else 0 := by
  have hD : ∀ l, Measurable fun ω => (Y l ω, X l ω) := fun l => (hY l).prodMk (hX l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (Y l ω, X l ω)) inferInstance] (X l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  obtain ⟨-, h2, h3⟩ := cei_sample_errors (ε := fun i ω => Y i ω - ∑ j, X i ω j * β j) hD hind
    hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hei he2 hmean
  by_cases hii : i = i'
  · subst hii
    simpa using h3 i
  · simpa [hii] using h2 i i' hii

end Hansen.LeastSquaresRegression
