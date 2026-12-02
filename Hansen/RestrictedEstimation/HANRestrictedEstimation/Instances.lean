/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.FiniteSample
import HANRestrictedEstimation.Nonlinear
import HANAsymptoticLeastSquares.Inference

/-!
# Non-vacuity: models satisfying the hypotheses of Chapter 8

Hansen, *Econometrics* (2022), Chapter 8. Every hypothesis bundle of the chapter is shown to be
satisfiable:

* **the homoskedastic Gaussian model with a concrete `R`** (`inst_gaussian_model`): `n = 3`,
  `k = 2`, `X = [[1, 0], [0, 1], [1, 1]]`, the exclusion `R = (0, 1)'`, `e ~ N(0, I₃)` on its own
  law; `X'X` is nonsingular, `R` has rank `1`, Hayashi's `ErrorMoments` holds (Theorems 8.2–8.4)
  and `V⁰_β̃ = ((X'X)⁻¹ − A)σ²` has `[V⁰]₁₁ = 1/2 > 0` (part 4 of Theorem 8.5) and `[V⁰]₂₂ = 0`
  for the excluded coefficient (`inst_gaussian_vzero`);
* **Assumptions 7.2, 8.1, 8.2 and `V_β > 0`** (`inst_asymptotic`): Hansen Ch 7's heteroskedastic
  design (`insthP`: `X = Z`, `Y = ZU` with `Z, U` independent `N(0, 1)`, `β = 0`, `V_β = E Z⁴`)
  with `R = 1`, `c = 0` and `Ŵ = 1`, so Theorems 8.6–8.9, (8.37) and (8.40) apply;
* **Assumption 8.3 and the hypotheses of Theorem 8.10** (`inst_theorem_8_10`): the same design
  with `r(β) = β`, `Ŵ = 1` and `β̃ = 0`;
* the heteroskedastic design of §7.4 used in (8.32)–(8.34) is `eq_8_32_8_34`.
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares Miao.StructuralEstimation

/-- The regressor matrix `X = [[1, 0], [0, 1], [1, 1]]` of the Gaussian instance. -/
def instX : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

/-- `X'X = [[2, 1], [1, 2]]`. -/
theorem inst_gram : instXᵀ * instX = !![2, 1; 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [instX, mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- `(X'X)⁻¹ = (1/3)[[2, −1], [−1, 2]]`. -/
theorem inst_gram_inv : (instXᵀ * instX)⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
  rw [inst_gram]
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `X'X` is nonsingular. -/
theorem inst_gram_det : (instXᵀ * instX).det ≠ 0 := by
  rw [inst_gram, det_fin_two_of]; norm_num

/-- The exclusion `R = (0, 1)'` has rank `1`. -/
theorem inst_exclR2_rank : exclR2.rank = Fintype.card (Fin 1) := by
  refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
  funext i; fin_cases i
  have := congrFun hab 1
  simpa [exclR2, mulVec, dotProduct] using this

/-- `V⁰_β̃/σ² = (X'X)⁻¹ − A = [[1/2, 0], [0, 0]]` in the Gaussian instance. -/
theorem inst_gaussian_vzero : clsV0 instX exclR2 = !![1 / 2, 0; 0, 0] := by
  have h1 : exclR2ᵀ * (instXᵀ * instX)⁻¹ * exclR2 = !![2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, mul_apply, Fin.sum_univ_two]; norm_num
  have i1 : (!![2 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have f1 : (instXᵀ * instX)⁻¹ * exclR2 = !![-1 / 3; 2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, mul_apply, Fin.sum_univ_two] <;> norm_num
  have f2 : (!![-1 / 3; 2 / 3] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![3 / 2] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![-1 / 2; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]; norm_num
  have f3 : exclR2ᵀ * (instXᵀ * instX)⁻¹ = !![-1 / 3, 2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i; fin_cases j <;>
      simp [exclR2, mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA : clsA instX exclR2 = !![1 / 6, -1 / 3; -1 / 3, 2 / 3] := by
    rw [clsA, h1, i1, f1, f2, Matrix.mul_assoc, f3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> norm_num
  rw [clsV0, hA, inst_gram_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Non-vacuity of Theorems 8.1–8.5 (`inst_gaussian_model`): on `ℝ³` with its standard Gaussian
law, `e = id ~ N(0, I₃)`, the design `X` and the exclusion `R` satisfy every hypothesis of
Theorems 8.1–8.5 (including `[V⁰]₁₁ > 0` for the `t`-statistic of the first coefficient), and the
Gaussian error satisfies Hayashi's `ErrorMoments` (homoskedasticity with `σ² = 1`). -/
theorem inst_gaussian_model :
    HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
      (instXᵀ * instX).det ≠ 0 ∧ exclR2.rank = Fintype.card (Fin 1) ∧
      0 < Fintype.card (Fin 1) ∧ 0 < clsV0 instX exclR2 0 0 ∧
      ErrorMoments (Fin 3) (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (fun x : EuclideanSpace ℝ (Fin 3) => fun i => x i) 1 1 := by
  refine ⟨HasLaw.id, inst_gram_det, inst_exclR2_rank, by simp, ?_,
    moments_gaussian one_pos PosDef.one⟩
  rw [inst_gaussian_vzero]; simp

/-- Non-vacuity of Assumption 8.2: a constant positive definite weight. -/
theorem inst_assumption82_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Type*}
    {W : Matrix k k ℝ} (hW : W.PosDef) : Assumption82 P (fun _ _ => W) W :=
  ⟨an_plimMat_const W, hW, fun _ => measurable_const⟩

/-- Non-vacuity of Theorems 8.6–8.9, (8.37), (8.38) and (8.40): Hansen Ch 7's heteroskedastic
design satisfies Assumption 7.2 with `V_β > 0`; with `R = 1`, `c = 0` Assumption 8.1 holds and
`Ŵ = 1` satisfies Assumption 8.2. -/
theorem inst_asymptotic :
    Assumption72 insthP insthY insthX ∧
      (avar insthP insthY insthX (projCoef insthP insthY insthX)).PosDef ∧
      Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef insthP insthY insthX) 0 ∧
      Assumption82 insthP (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
  obtain ⟨h72, -, h74⟩ := insth_assumption74
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h74
  refine ⟨h72, h74, ⟨Matrix.rank_one, ?_⟩, inst_assumption82_const PosDef.one⟩
  rw [insth_projCoef]; simp

/-- The Jacobian functionals of the linear restriction `r(θ) = θ` (`k = q = 1`). -/
noncomputable def instDr : (Fin 1 → ℝ) → Fin 1 → (Fin 1 → ℝ) →L[ℝ] ℝ :=
  fun _ _ => ContinuousLinearMap.proj 0

/-- Non-vacuity of Assumption 8.3 and of Theorem 8.10: in the heteroskedastic design of Ch 7 with
`r(θ) = θ` (so `β = 0` satisfies the constraint), `Ŵ = 1` and `β̃ = 0`, every hypothesis of
`theorem_8_10_ols` holds. -/
theorem inst_theorem_8_10 :
    Assumption72 insthP insthY insthX ∧
      Assumption82 insthP (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ∧
      (∀ (n : ℕ) (ω : ℕ → ℝ × ℝ), ((fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) n ω)ᵀ = 1) ∧
      Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr (ofLp (projCoef insthP insthY insthX)) ∧
      (∀ _ : ℕ, AEMeasurable (fun (_ : ℕ → ℝ × ℝ) => (0 : EuclideanSpace ℝ (Fin 1))) insthP) ∧
      ∀ (n : ℕ) (ω : ℕ → ℝ × ℝ), ofLp (0 : EuclideanSpace ℝ (Fin 1)) = 0 ∧
        ∀ θ : EuclideanSpace ℝ (Fin 1), ofLp θ = 0 →
          ofLp (olsB insthY insthX n ω - 0) ⬝ᵥ
              ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ofLp (olsB insthY insthX n ω - 0)) ≤
            ofLp (olsB insthY insthX n ω - θ) ⬝ᵥ
              ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ofLp (olsB insthY insthX n ω - θ)) := by
  have hjac : ∀ θ, gm_jacobian (instDr θ) = 1 := fun θ => by
    ext i j; fin_cases i; fin_cases j; simp [gm_jacobian, instDr]
  refine ⟨insth_assumption72, inst_assumption82_const PosDef.one, fun _ _ => transpose_one,
    ⟨by rw [insth_projCoef]; rfl, ⟨1, one_pos, fun θ _ j => ?_⟩, fun i j => ?_, ?_⟩,
    fun _ => aemeasurable_const, fun n ω => ⟨by simp, fun θ hθ => ?_⟩⟩
  · have : (fun θ' : Fin 1 → ℝ => θ' j) = fun θ' => instDr θ j θ' := by
      funext θ'; fin_cases j; simp [instDr]
    rw [this]
    exact (instDr θ j).hasStrictFDerivAt
  · simp only [hjac]; exact continuousAt_const
  · rw [hjac]; exact Matrix.rank_one
  · have : θ = 0 := by
      apply (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).injective
      simpa using hθ
    rw [this]

end Hansen.RestrictedEstimation
