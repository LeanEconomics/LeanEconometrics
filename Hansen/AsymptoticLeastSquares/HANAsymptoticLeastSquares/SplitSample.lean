/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.ExercisesC
import EMFAsymptotics.IndependentJoint

/-!
# Exercise 7.19: least squares on the two halves of a split sample

Hansen, *Econometrics* (2022), §7.22, Exercise 7.19, p. 193.

With `2n` observations split into two halves of `n`, least squares on each half gives `β̂₁`
and `β̂₂`, and `√n(β̂₁ − β̂₂) →d N(0, 2V_β)`. The two estimators are independent (they are
functions of disjoint blocks of an i.i.d. sample), each is asymptotically `N(0, V_β)`
(Theorem 7.3, `theorem_7_3`), and the joint convergence of independent sequences (F4
`indjoint_sub_gaussian`) gives the limit of the difference.

* `split_sub_gaussian`: the general step: independent `β̂₁`, `β̂₂` with
  `√n(β̂ⱼ − β) →d N(0, V)` give `√n(β̂₁ − β̂₂) →d N(0, 2V)`.
* `exercise_7_19`: under Assumption 7.2, with the halves the even- and odd-numbered
  observations (`splitEven`, `splitOdd`). Hansen splits at random; for an i.i.d. sample any
  split of the `2n` observations into two halves that does not depend on the data gives the same
  joint law of `(β̂₁, β̂₂)`, so a fixed split is used (corrections 15). Supporting results: the
  halves are random samples satisfying Assumption 7.2 with the same `β` and `V_β`
  (`split_assumption72_even`, `split_assumption72_odd`, `split_projCoef_odd`, `split_avar_odd`),
  and the two estimators are independent (`split_indepFun_olsB`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- Hansen, Exercise 7.19, p. 193 (the general step): if `β̂₁ₙ` and `β̂₂ₙ` are independent for
each `n` and `√n(β̂ⱼ − β) →d N(0, V)` for `j = 1, 2`, then `√n(β̂₁ − β̂₂) →d N(0, 2V)`. -/
theorem split_sub_gaussian [IsProbabilityMeasure P] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} {V : Matrix k k ℝ} (hV : V.PosSemidef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - b₂ n ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((2 : ℝ) • V)) := by
  have hφ : ∀ n : ℕ, Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - β) := fun _ => by
    fun_prop
  have h := indjoint_sub_gaussian hV hV h₁ h₂ fun n => (hind n).comp (hφ n) (hφ n)
  have he : (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - b₂ n ω)) =
      fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β) - √(n : ℝ) • (b₂ n ω - β) := by
    funext n ω
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [he, two_smul]
  exact h

/-- The even-numbered observations `Z₀, Z₂, Z₄, …` (the first half of a split sample). -/
def splitEven {α : Type*} (z : ℕ → Ω → α) : ℕ → Ω → α := fun t => z (2 * t)

/-- The odd-numbered observations `Z₁, Z₃, Z₅, …` (the second half of a split sample). -/
def splitOdd {α : Type*} (z : ℕ → Ω → α) : ℕ → Ω → α := fun t => z (2 * t + 1)

omit [Fintype k] [DecidableEq k] in
/-- The even-numbered observations of a random sample are a random sample. -/
theorem split_randomSample_even (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    RandomSample P (fun t ω => (splitEven y t ω, splitEven x t ω)) :=
  ⟨fun t => h.measurable (2 * t),
    h.indep.precomp (g := fun t => 2 * t) fun a b hab => by simpa using hab,
    fun t => h.identDistrib (2 * t)⟩

omit [Fintype k] [DecidableEq k] in
/-- The odd-numbered observations of a random sample are a random sample. -/
theorem split_randomSample_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    RandomSample P (fun t ω => (splitOdd y t ω, splitOdd x t ω)) :=
  ⟨fun t => h.measurable (2 * t + 1),
    h.indep.precomp (g := fun t => 2 * t + 1) fun a b hab => by simpa using hab,
    fun t => (h.identDistrib (2 * t + 1)).trans (h.identDistrib 1).symm⟩

omit [Fintype k] [DecidableEq k] in
/-- In a random sample, `E φ(Y₁, X₁) = E φ(Y₀, X₀)` for measurable `φ`. -/
theorem split_integral_one (h : RandomSample P (fun t ω => (y t ω, x t ω)))
    {φ : ℝ × EuclideanSpace ℝ k → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (y 1 ω, x 1 ω) ∂P = ∫ ω, φ (y 0 ω, x 0 ω) ∂P :=
  ((h.identDistrib 1).comp hφ).integral_eq

omit [Fintype k] [DecidableEq k] in
/-- The odd half has the same `Q_XX` as the sample. -/
theorem split_sigmaXX_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    sigmaXX P (splitOdd x) = sigmaXX P x := by
  ext a b
  exact split_integral_one (φ := fun p => p.2 a * p.2 b) h (by fun_prop)

omit [Fintype k] [DecidableEq k] in
/-- The odd half has the same `Q_XY` as the sample. -/
theorem split_qXY_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    qXY P (splitOdd y) (splitOdd x) = qXY P y x := by
  ext a
  exact split_integral_one (φ := fun p => p.2 a * p.1) h (by fun_prop)

/-- The odd half has the same projection coefficient `β` as the sample. -/
theorem split_projCoef_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    projCoef P (splitOdd y) (splitOdd x) = projCoef P y x := by
  rw [projCoef, projCoef, split_sigmaXX_odd h, split_qXY_odd h]

/-- The odd half has the same asymptotic variance `V_β = Q_XX⁻¹ΩQ_XX⁻¹` as the sample. -/
theorem split_avar_odd (h : RandomSample P (fun t ω => (y t ω, x t ω)))
    (β : EuclideanSpace ℝ k) : avar P (splitOdd y) (splitOdd x) β = avar P y x β := by
  have hS : smat P (splitOdd y) (splitOdd x) β = smat P y x β := by
    ext a b
    exact split_integral_one
      (φ := fun p => ((p.1 - inner ℝ p.2 β) • p.2) a * ((p.1 - inner ℝ p.2 β) • p.2) b) h
      (by fun_prop)
  rw [avar, avar, split_sigmaXX_odd h, hS]

omit [DecidableEq k] in
/-- The even half satisfies Assumption 7.2. -/
theorem split_assumption72_even (h : Assumption72 P y x) :
    Assumption72 P (splitEven y) (splitEven x) :=
  ⟨split_randomSample_even h.sample, h.y_four, h.x_four, h.posDef⟩

omit [DecidableEq k] in
/-- The odd half satisfies Assumption 7.2. -/
theorem split_assumption72_odd (h : Assumption72 P y x) :
    Assumption72 P (splitOdd y) (splitOdd x) := by
  have h1 := h.sample.identDistrib 1
  refine ⟨split_randomSample_odd h.sample, ?_, ?_, ?_⟩
  · exact (h1.comp measurable_fst).memLp_iff.2 h.y_four
  · exact (h1.comp measurable_snd).memLp_iff.2 h.x_four
  · rw [split_sigmaXX_odd h.sample]
    exact h.posDef

/-- The least squares estimators on the two halves are independent: they are functions of
disjoint sets of observations of an i.i.d. sample. -/
theorem split_indepFun_olsB (h : RandomSample P (fun t ω => (y t ω, x t ω))) (n : ℕ) :
    IndepFun (olsB (splitEven y) (splitEven x) n) (olsB (splitOdd y) (splitOdd x) n) P := by
  set W : ℕ → Ω → ℝ × EuclideanSpace ℝ k := fun t ω => (y t ω, x t ω) with hW
  set mW : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (W i) inferInstance
  have hI : iIndep mW P := (iIndepFun_iff_iIndep _ _ _).1 h.indep
  have hle : ∀ i, mW i ≤ mΩ := fun i => (h.measurable i).comap_le
  set S : Set ℕ := Set.range fun t => 2 * t
  set T : Set ℕ := Set.range fun t => 2 * t + 1
  have hST : Disjoint S T := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp only at hb
    omega
  have hInd := indep_iSup_of_disjoint hle hI hST
  have hWS : ∀ i ∈ S, Measurable[⨆ j ∈ S, mW j] (W i) := fun i hi =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ S) => mW j) i hi)
  have hWT : ∀ i ∈ T, Measurable[⨆ j ∈ T, mW j] (W i) := fun i hi =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ T) => mW j) i hi)
  have hbE : Measurable[⨆ j ∈ S, mW j] (olsB (splitEven y) (splitEven x) n) :=
    setup_measurable_olsB (mΩ := ⨆ j ∈ S, mW j)
      (fun t => measurable_fst.comp (hWS (2 * t) ⟨t, rfl⟩))
      (fun t => measurable_snd.comp (hWS (2 * t) ⟨t, rfl⟩)) n
  have hbO : Measurable[⨆ j ∈ T, mW j] (olsB (splitOdd y) (splitOdd x) n) :=
    setup_measurable_olsB (mΩ := ⨆ j ∈ T, mW j)
      (fun t => measurable_fst.comp (hWT (2 * t + 1) ⟨t, rfl⟩))
      (fun t => measurable_snd.comp (hWT (2 * t + 1) ⟨t, rfl⟩)) n
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hInd (measurable_iff_comap_le.1 hbE))
    (measurable_iff_comap_le.1 hbO))

/-- Hansen, **Exercise 7.19**, p. 193: split `2n` observations into two halves of `n` (here the
even- and odd-numbered observations; any data-independent split has the same joint law) and let
`β̂₁`, `β̂₂` be least squares on each half. Under Assumption 7.2,
`√n(β̂₁ − β̂₂) →d N(0, 2V_β)`. -/
theorem exercise_7_19 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (splitEven y) (splitEven x) n ω - olsB (splitOdd y) (splitOdd x) n ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((2 : ℝ) • avar P y x (projCoef P y x))) := by
  have h₁ := theorem_7_3 (split_assumption72_even h)
  have h₂ := theorem_7_3 (split_assumption72_odd h)
  rw [split_projCoef_odd h.sample, split_avar_odd h.sample] at h₂
  exact split_sub_gaussian (normal_avar_posSemidef h) h₁ h₂ (split_indepFun_olsB h.sample)

end Hansen.AsymptoticLeastSquares
