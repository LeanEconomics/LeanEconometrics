/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMultipleEquationGMM.ThreeSLS
import EMFSamplingDistributions.CondExpIndep

/-!
# Analytical Exercise 3(b): SUR with an i.i.d. sample

Hayashi, *Econometrics* (2000), Problem Set for Chapter 4, Analytical Exercise 3(b), pp. 310–311.

The SUR model is specialised by `E(εᵢₘ | zᵢ₁, …, zᵢₘ) = 0` and by the i.i.d. sampling of
`{yᵢ₁, …, yᵢₘ, zᵢ₁, …, zᵢₘ}`; with conditional homoskedasticity (Assumption 4.7 with
`xᵢ` the union of the `zᵢₘ`), `E(εᵢₘεᵢₕ | zᵢ) = σₘₕ`. The exercise asks for
`E(ε | Z) = 0` and `E(εε' | Z) = Σ ⊗ Iₙ` for the stacked `Mn`-vector `ε` (rows ordered by
equation, then observation, as in Analytical Exercise 1). Conditioning on `Z` is conditioning on
`σ(z₁, …, zₙ)`, and only the independence of the observations is used. The proof is F3's
conditional independence lemma (`cei_sample_errors_vec`); the `(m, h)` block of the conclusion
is `σₘₕIₙ` in the form of the chapter's `kronS Σ 1` (`exercise_4_3_b`).
-/

namespace Hayashi.MultipleEquationGMM

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- **Hayashi, Analytical Exercise 3(b)** (p. 311): in the SUR model with independent
observations `Dᵢ = (yᵢ₁, …, yᵢₘ, zᵢ)`, `zᵢ` a function of `Dᵢ`, errors `εᵢₘ` functions of `Dᵢ`
with `E(εᵢₘ | zᵢ) = 0` and `E(εᵢₘεᵢₕ | zᵢ) = σₘₕ`, the stacked error satisfies
`E(ε | Z) = 0` and `E(εε' | Z) = Σ ⊗ Iₙ`: entry `((m, i), (h, j))` is `σₘₕ` if `i = j` and `0`
otherwise. -/
theorem exercise_4_3_b {Ω ι β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {D : Fin n → Ω → γ} {z : Fin n → Ω → β} (hD : ∀ i, Measurable (D i))
    (hind : iIndepFun D P) (hzD : ∀ i, mβ.comap (z i) ≤ mγ.comap (D i))
    {ε : ι → Fin n → Ω → ℝ} (hε : ∀ m i, StronglyMeasurable[mγ.comap (D i)] (ε m i))
    (hεi : ∀ m i, Integrable (ε m i) P) (hε2 : ∀ m h i, Integrable (ε m i * ε h i) P)
    (Sg : Matrix ι ι ℝ) (hmean : ∀ m i, P[ε m i | mβ.comap (z i)] =ᵐ[P] 0)
    (hhom : ∀ m h i, P[ε m i * ε h i | mβ.comap (z i)] =ᵐ[P] fun _ => Sg m h) :
    (∀ p : Σ _ : ι, Fin n, P[ε p.1 p.2 | ⨆ i, mβ.comap (z i)] =ᵐ[P] 0) ∧
    ∀ p q : Σ _ : ι, Fin n, P[ε p.1 p.2 * ε q.1 q.2 | ⨆ i, mβ.comap (z i)] =ᵐ[P]
      fun _ => kronS Sg 1 p q := by
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors_vec (ε := fun i m => ε m i) hD hind hzD
    (fun i m => hε m i) (fun i m => hεi m i) (fun i m h => hε2 m h i) (fun i m => hmean m i)
  refine ⟨fun p => h1 p.2 p.1, ?_⟩
  rintro ⟨m, i⟩ ⟨h, j⟩
  by_cases hij : i = j
  · subst hij
    refine ((h3 i m h).trans (hhom m h i)).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [kronS]
  · refine (h2 i j m h hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [kronS, Matrix.one_apply_ne hij]

end Hayashi.MultipleEquationGMM
