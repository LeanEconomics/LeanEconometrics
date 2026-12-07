/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.CondExpIndep

/-!
# Analytical Exercise 1(c): conditional moments given the whole sample

Hayashi, *Econometrics* (2000), Problem Set for Chapter 5, Analytical Exercise 1(c),
pp. 351–352.

Under (i) `{yᵢ, Fᵢ}` i.i.d., (ii) `E(ηᵢ | Fᵢ) = 0` and (iii) `E(ηᵢηᵢ' | Fᵢ) = σ_η²I_M`, the
regressors `W = [D ⋮ F]` of the pooled LSDV regression (3) are exogenous, `E(η | W) = 0`, and
the errors are spherical, `E(ηη' | W) = σ_η²I_{Mn}` (`exercise_5_1_c_cond`). The dummy block `D`
is non-random, so conditioning on `W` is conditioning on `σ(F₁, …, Fₙ)`; the stacked `Mn`-vector
`η` is indexed by `(i, m)` (observation, then period), as in the chapter's `vStack`. Only the
independence of the observations is used. The proof is F3's conditional independence lemma
(`cei_sample_errors_vec`). With these moments, the fixed-design results `exercise_5_1_c_unbiased`,
`exercise_5_1_c_var` and `exercise_5_1_c_s2` apply conditionally on `W`.
-/

namespace Hayashi.PanelData

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- **Hayashi, Analytical Exercise 1(c)** (pp. 351–352): for independent observations
`Dᵢ = (yᵢ, Fᵢ)`, `Fᵢ` a function of `Dᵢ`, and errors `ηᵢₘ` functions of `Dᵢ` with
`E(ηᵢₘ | Fᵢ) = 0` and `E(ηᵢₘηᵢₕ | Fᵢ) = σ_η²` if `m = h` and `0` otherwise, the stacked error
satisfies `E(η | W) = 0` and `E(ηη' | W) = σ_η²I_{Mn}`, where `σ(W) = σ(F₁, …, Fₙ)`. -/
theorem exercise_5_1_c_cond {Ω N ι β γ : Type*} [DecidableEq N] [DecidableEq ι]
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {D : N → Ω → γ} {F : N → Ω → β} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D P) (hFD : ∀ i, mβ.comap (F i) ≤ mγ.comap (D i))
    {η : N → ι → Ω → ℝ} (hη : ∀ i m, StronglyMeasurable[mγ.comap (D i)] (η i m))
    (hηi : ∀ i m, Integrable (η i m) P) (hη2 : ∀ i m h, Integrable (η i m * η i h) P)
    {σ2 : ℝ} (hmean : ∀ i m, P[η i m | mβ.comap (F i)] =ᵐ[P] 0)
    (hsph : ∀ i m h, P[η i m * η i h | mβ.comap (F i)] =ᵐ[P] fun _ => if m = h then σ2 else 0) :
    (∀ c : N × ι, P[η c.1 c.2 | ⨆ i, mβ.comap (F i)] =ᵐ[P] 0) ∧
    ∀ c d : N × ι, P[η c.1 c.2 * η d.1 d.2 | ⨆ i, mβ.comap (F i)] =ᵐ[P]
      fun _ => if c = d then σ2 else 0 := by
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors_vec hD hind hFD hη hηi hη2 hmean
  refine ⟨fun c => h1 c.1 c.2, ?_⟩
  rintro ⟨i, m⟩ ⟨j, h⟩
  by_cases hij : i = j
  · subst hij
    refine ((h3 i m h).trans (hsph i m h)).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp
  · refine (h2 i j m h hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hij]

end Hayashi.PanelData
