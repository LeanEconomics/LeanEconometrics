/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.Exercises
import EMFAsymptotics.IndependentJoint

/-!
# Exercise 8.18(b) from the independence of the two samples

Hansen, *Econometrics* (2022), §8.17, Exercise 8.18(b), p. 219.

`exercise_8_18_b` derives the limit of the efficient minimum distance estimator under
`β₁ = β₂` from the joint asymptotic normality of the stacked OLS estimators `(β̂₁, β̂₂)`. Here
that joint step is proved from the independence of the two samples, with F4's
`indjoint_stack_gaussian` (`Xₙ ⟂ Yₙ`, `Xₙ →d N(0, V₁)`, `Yₙ →d N(0, V₂)` give
`(Xₙ', Yₙ')' →d N(0, diag(V₁, V₂))`).

* `indsamp_indepFun_olsB`: least squares estimators computed from two independent samples are
  independent (each is measurable with respect to the σ-algebra of its own sample).
* `exercise_8_18_b_indep`: Exercise 8.18(b) for independent estimators `β̂₁`, `β̂₂` with
  `√n(β̂ⱼ − β) →d N(0, Vⱼ)`.
* `exercise_8_18_b_ols`: Exercise 8.18(b) for OLS on two independent samples satisfying
  Assumption 7.2 with a common projection coefficient `β₁ = β₂`.
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-- Least squares estimators from two independent samples `(Y₁ᵢ, X₁ᵢ)` and `(Y₂ᵢ, X₂ᵢ)` are
independent: `β̂₁ₙ` is a function of the first sample and `β̂₂ₙ` of the second. -/
theorem indsamp_indepFun_olsB {P : Measure Ω} {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k}
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P) (n : ℕ) :
    IndepFun (olsB y₁ x₁ n) (olsB y₂ x₂ n) P := by
  set W₁ : Ω → ℕ → ℝ × EuclideanSpace ℝ k := fun ω t => (y₁ t ω, x₁ t ω)
  set W₂ : Ω → ℕ → ℝ × EuclideanSpace ℝ k := fun ω t => (y₂ t ω, x₂ t ω)
  set m₁ : MeasurableSpace Ω := MeasurableSpace.comap W₁ inferInstance
  set m₂ : MeasurableSpace Ω := MeasurableSpace.comap W₂ inferInstance
  have hW₁ : Measurable[m₁] W₁ := comap_measurable W₁
  have hW₂ : Measurable[m₂] W₂ := comap_measurable W₂
  have hb₁ : Measurable[m₁] (olsB y₁ x₁ n) :=
    setup_measurable_olsB (mΩ := m₁)
      (fun t => measurable_fst.comp ((measurable_pi_apply t).comp hW₁))
      (fun t => measurable_snd.comp ((measurable_pi_apply t).comp hW₁)) n
  have hb₂ : Measurable[m₂] (olsB y₂ x₂ n) :=
    setup_measurable_olsB (mΩ := m₂)
      (fun t => measurable_fst.comp ((measurable_pi_apply t).comp hW₂))
      (fun t => measurable_snd.comp ((measurable_pi_apply t).comp hW₂)) n
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 hind)
      (measurable_iff_comap_le.1 hb₁)) (measurable_iff_comap_le.1 hb₂))

/-- Hansen, Exercise 8.18(b), p. 219, from independence: if `β̂₁ₙ ⟂ β̂₂ₙ` (two independent
samples), `√n(β̂ⱼ − β) →d N(0, Vⱼ)`, `diag(V₁, V₂) > 0` and `V̂ →p diag(V₁, V₂)`, the efficient
minimum distance estimator `β̃` under `β₁ = β₂` computed from the stacked `(β̂₁, β̂₂)` satisfies
`√n(β̃ − (β, β)) →d N(0, V_emd)`, whose `β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k} (β : k → ℝ) {V₁ V₂ : Matrix k k ℝ}
    (hV : (fromBlocks V₁ 0 0 V₂).PosDef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - toLp 2 β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - toLp 2 β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) (hbm₁ : ∀ n, Measurable (b₁ n))
    (hbm₂ : ∀ n, Measurable (b₂ n)) {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks V₁ 0 0 V₂)) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (toLp 2 (Sum.elim (ofLp (b₁ n ω)) (ofLp (b₂ n ω)))) (Vh n ω)⁻¹ (diffR k) 0 -
          toLp 2 (Sum.elim β β))) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV (fromBlocks V₁ 0 0 V₂) (diffR k))) := by
  have hV₁ : V₁.PosSemidef := by
    convert hV.posSemidef.submatrix Sum.inl using 1
    ext i j
    rfl
  have hV₂ : V₂.PosSemidef := by
    convert hV.posSemidef.submatrix Sum.inr using 1
    ext i j
    rfl
  have hφ : ∀ n : ℕ, Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - toLp 2 β) :=
    fun _ => by fun_prop
  have hst := indjoint_stack_gaussian hV₁ hV₂ h₁ h₂ fun n => (hind n).comp (hφ n) (hφ n)
  have hg : Continuous fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (k ⊕ k)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have he : (fun (n : ℕ) ω => (toLp 2 (Sum.elim (ofLp (√(n : ℝ) • (b₁ n ω - toLp 2 β)))
      (ofLp (√(n : ℝ) • (b₂ n ω - toLp 2 β)))) : EuclideanSpace ℝ (k ⊕ k))) =
      fun (n : ℕ) ω => √(n : ℝ) • (toLp 2 (Sum.elim (ofLp (b₁ n ω)) (ofLp (b₂ n ω))) -
        toLp 2 (Sum.elim β β)) := by
    funext n ω
    ext i
    rcases i with i | i <;> simp
  rw [he] at hst
  exact exercise_8_18_b β hV hst
    (fun n => (hg.measurable.comp ((hbm₁ n).prodMk (hbm₂ n))).aemeasurable) hVh hVm

/-- Hansen, **Exercise 8.18(b)**, p. 219: two independent samples `(Y₁ᵢ, X₁ᵢ)`, `(Y₂ᵢ, X₂ᵢ)`
each satisfying Assumption 7.2, with a common projection coefficient `β₁ = β₂ = β`; OLS on each
sample, and `V̂ →p diag(V₁, V₂) > 0` with `Vⱼ` the asymptotic variance of `β̂ⱼ`. The efficient
minimum distance estimator under `β₁ = β₂` satisfies `√n(β̃ − (β, β)) →d N(0, V_emd)`, whose
`β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b_ols {P : Measure Ω} [IsProbabilityMeasure P] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂) (hβ : projCoef P y₂ x₂ = projCoef P y₁ x₁)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P)
    (hV : (fromBlocks (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0
      (avar P y₂ x₂ (projCoef P y₂ x₂))).PosDef)
    {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0
      (avar P y₂ x₂ (projCoef P y₂ x₂)))) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (toLp 2 (Sum.elim (ofLp (olsB y₁ x₁ n ω)) (ofLp (olsB y₂ x₂ n ω)))) (Vh n ω)⁻¹
          (diffR k) 0 - toLp 2 (Sum.elim (ofLp (projCoef P y₁ x₁)) (ofLp (projCoef P y₁ x₁)))))
      atTop id (fun _ => P) (multivariateGaussian 0 (emdV (fromBlocks
        (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0 (avar P y₂ x₂ (projCoef P y₂ x₂))) (diffR k))) := by
  have h₁ := theorem_7_3 hA₁
  have h₂ := theorem_7_3 hA₂
  rw [hβ] at h₂ hV hVh ⊢
  have hm₁ := setup_olsAssumptions hA₁.toAssumption71
  have hm₂ := setup_olsAssumptions hA₂.toAssumption71
  exact exercise_8_18_b_indep (ofLp (projCoef P y₁ x₁)) hV h₁ h₂ (indsamp_indepFun_olsB hind)
    (fun n => setup_measurable_olsB hm₁.meas_y hm₁.meas_x n)
    (fun n => setup_measurable_olsB hm₂.meas_y hm₂.meas_x n) hVh hVm

end Hansen.RestrictedEstimation
