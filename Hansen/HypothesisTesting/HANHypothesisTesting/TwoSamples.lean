/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Exercises
import HANRestrictedEstimation.IndependentSamples

/-!
# Exercise 9.2: comparing the coefficients of two independent samples

Hansen, *Econometrics* (2022), §9.24, Exercise 9.2, p. 250.

Two independent samples `(Y₁ᵢ, X₁ᵢ)` and `(Y₂ᵢ, X₂ᵢ)`, each of size `n`, with OLS estimators
`β̂₁` and `β̂₂`.

* (a) `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)`: `exercise_9_2_a` (independent estimators;
  the joint step is F4's `indjoint_sub_gaussian`) and `exercise_9_2_a_ols` (OLS under
  Assumption 7.2 for each sample; independence from HAN8 `indsamp_indepFun_olsB`).
* (b) the Wald statistic `W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁)` (`twoSampleWald`).
* (c) under `H₀ : β₁ = β₂`, `W →d χ²_k`: `exercise_9_2_c` and `exercise_9_2_c_ols` (Hayashi's
  Wald step `test_wald_core`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares Hansen.RestrictedEstimation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω}

/-- Hansen, Exercise 9.2(a), p. 250: if `β̂₁ₙ ⟂ β̂₂ₙ` (independent samples) and
`√n(β̂ⱼ − βⱼ) →d N(0, Vⱼ)`, then `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)`. -/
theorem exercise_9_2_a [IsProbabilityMeasure P] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β₁ β₂ : EuclideanSpace ℝ k} {V₁ V₂ : Matrix k k ℝ} (hV₁ : V₁.PosSemidef)
    (hV₂ : V₂.PosSemidef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β₁)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β₂)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • ((b₂ n ω - b₁ n ω) - (β₂ - β₁))) atTop id
      (fun _ => P) (multivariateGaussian 0 (V₁ + V₂)) := by
  have hφ : ∀ (n : ℕ) (β : EuclideanSpace ℝ k),
      Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - β) := fun _ _ => by fun_prop
  have h := indjoint_sub_gaussian hV₂ hV₁ h₂ h₁ fun n =>
    (hind n).symm.comp (hφ n β₂) (hφ n β₁)
  have he : (fun (n : ℕ) ω => √(n : ℝ) • ((b₂ n ω - b₁ n ω) - (β₂ - β₁))) =
      fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β₂) - √(n : ℝ) • (b₁ n ω - β₁) := by
    funext n ω
    rw [← smul_sub]
    congr 1
    abel
  rw [he, add_comm]
  exact h

/-- Hansen, Exercise 9.2(b), p. 250: the Wald statistic for `H₀ : β₂ = β₁`,
`W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁)`. -/
noncomputable def twoSampleWald (b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k)
    (Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  n * inner ℝ (b₂ n ω - b₁ n ω) (mulVecE (Vh₁ n ω + Vh₂ n ω)⁻¹ (b₂ n ω - b₁ n ω))

/-- Hansen, Exercise 9.2(c), p. 250: under `H₀ : β₁ = β₂ = β`, with independent
`√n`-asymptotically normal `β̂₁`, `β̂₂`, consistent measurable `V̂ⱼ →p Vⱼ` and `V₁ + V₂ > 0`,
the Wald statistic satisfies `W →d χ²_k`. -/
theorem exercise_9_2_c [IsProbabilityMeasure P] [Nonempty k]
    [IsProbabilityMeasure (chiSq (Fintype.card k))] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} {V₁ V₂ : Matrix k k ℝ} (hV₁ : V₁.PosSemidef)
    (hV₂ : V₂.PosSemidef) (hV : (V₁ + V₂).PosDef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) (hbm₁ : ∀ n, Measurable (b₁ n))
    (hbm₂ : ∀ n, Measurable (b₂ n)) {Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ}
    (hVh₁ : PlimMat P Vh₁ V₁) (hVh₂ : PlimMat P Vh₂ V₂) (hVm₁ : ∀ n, Measurable (Vh₁ n))
    (hVm₂ : ∀ n, Measurable (Vh₂ n)) :
    TendstoInDistribution (twoSampleWald b₁ b₂ Vh₁ Vh₂) atTop id (fun _ => P)
      (chiSq (Fintype.card k)) := by
  have hc := exercise_9_2_a hV₁ hV₂ h₁ h₂ hind
  simp only [sub_self, sub_zero] at hc
  have hQn : PlimMat P (fun n ω => Vh₁ n ω + Vh₂ n ω) (V₁ + V₂) := fun i j =>
    cmt_plim_add (hVh₁ i j) (hVh₂ i j)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (b₂ n ω - b₁ n ω))
        (mulVecE (Vh₁ n ω + Vh₂ n ω)⁻¹ (√(n : ℝ) • (b₂ n ω - b₁ n ω)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (b₂ n ω - b₁ n ω) :=
      (measurable_const_smul _).comp ((hbm₂ n).sub (hbm₁ n))
    have hQm : Measurable fun ω => (Vh₁ n ω + Vh₂ n ω)⁻¹ :=
      setup_measurable_inv.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hVm₁ n))).add
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hVm₂ n))))
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hV hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, twoSampleWald]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Hansen, **Exercise 9.2(a)**, p. 250: OLS on two independent samples, each satisfying
Assumption 7.2: `√n((β̂₂ − β̂₁) − (β₂ − β₁)) →d N(0, V₁ + V₂)` with `Vⱼ = Q_XX,ⱼ⁻¹ΩⱼQ_XX,ⱼ⁻¹`. -/
theorem exercise_9_2_a_ols [IsProbabilityMeasure P] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        ((olsB y₂ x₂ n ω - olsB y₁ x₁ n ω) - (projCoef P y₂ x₂ - projCoef P y₁ x₁))) atTop id
      (fun _ => P) (multivariateGaussian 0
        (avar P y₁ x₁ (projCoef P y₁ x₁) + avar P y₂ x₂ (projCoef P y₂ x₂))) :=
  exercise_9_2_a (normal_avar_posSemidef hA₁) (normal_avar_posSemidef hA₂) (theorem_7_3 hA₁)
    (theorem_7_3 hA₂) (indsamp_indepFun_olsB hind)

/-- Hansen, **Exercise 9.2(b)–(c)**, p. 250: OLS on two independent samples, each satisfying
Assumption 7.2; under `H₀ : β₁ = β₂`, with consistent measurable `V̂ⱼ` and `V₁ + V₂ > 0`, the
Wald statistic `W = n(β̂₂ − β̂₁)'(V̂₁ + V̂₂)⁻¹(β̂₂ − β̂₁) →d χ²_k`. -/
theorem exercise_9_2_c_ols [IsProbabilityMeasure P] [Nonempty k]
    [IsProbabilityMeasure (chiSq (Fintype.card k))] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P)
    (hH0 : projCoef P y₂ x₂ = projCoef P y₁ x₁)
    (hV : (avar P y₁ x₁ (projCoef P y₁ x₁) + avar P y₂ x₂ (projCoef P y₂ x₂)).PosDef)
    {Vh₁ Vh₂ : ℕ → Ω → Matrix k k ℝ} (hVh₁ : PlimMat P Vh₁ (avar P y₁ x₁ (projCoef P y₁ x₁)))
    (hVh₂ : PlimMat P Vh₂ (avar P y₂ x₂ (projCoef P y₂ x₂))) (hVm₁ : ∀ n, Measurable (Vh₁ n))
    (hVm₂ : ∀ n, Measurable (Vh₂ n)) :
    TendstoInDistribution (twoSampleWald (olsB y₁ x₁) (olsB y₂ x₂) Vh₁ Vh₂) atTop id
      (fun _ => P) (chiSq (Fintype.card k)) := by
  have h₂ := theorem_7_3 hA₂
  have hp₂ := normal_avar_posSemidef hA₂
  rw [hH0] at h₂ hp₂ hV hVh₂
  have hm₁ := setup_olsAssumptions hA₁.toAssumption71
  have hm₂ := setup_olsAssumptions hA₂.toAssumption71
  exact exercise_9_2_c (normal_avar_posSemidef hA₁) hp₂ hV (theorem_7_3 hA₁) h₂
    (indsamp_indepFun_olsB hind) (fun n => setup_measurable_olsB hm₁.meas_y hm₁.meas_x n)
    (fun n => setup_measurable_olsB hm₂.meas_y hm₂.meas_x n) hVh₁ hVh₂ hVm₁ hVm₂

end Hansen.HypothesisTesting
