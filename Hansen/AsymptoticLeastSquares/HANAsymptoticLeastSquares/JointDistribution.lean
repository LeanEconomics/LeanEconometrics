/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Partitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Joint distribution of the coefficient estimators

Hansen, *Econometrics* (2022), §7.4, pp. 168–170, and Exercises 7.4–7.5 (p. 190).

Proved:
* the two-regressor homoskedastic case: with mean-zero, unit-variance regressors with
  correlation `ρ`, `V⁰_β = σ²Q_XX⁻¹ = σ²/(1 − ρ²)·[[1, −ρ], [−ρ, 1]]` (`jd_homo_two`), so
  positively correlated regressors give negatively correlated estimators (`jd_homo_two_neg`);
* the heteroskedastic four-point example (Exercise 7.4 (a)–(f), `exercise_7_4`): `Q_XX`,
  `Ω`, and the corrected `V_β = Q_XX⁻¹ΩQ_XX⁻¹ = (2/3)[[1, 1/4], [1/4, 1]]` with correlation
  `1/4` (`jd_example_vbeta`, `jd_example_corr`). The book prints the prefactor `9/16` for
  `16/9` and the result `(4/3)[[1, 1/4], [1/4, 1]]`; both are false
  (`jd_example_printed_false`; corrections 1);
* the partitioned inverse used on p. 170 and the homoskedastic covariance
  `cov(β̂₁, β̂₂) = −σ²Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹` (`jd_homo_cov12`, from F1's `eq_A_3`), and the
  partitioned sandwich formulas (7.13)–(7.16) (`eq_7_14`, `eq_7_15`, `eq_7_16`; Exercise 7.5,
  `exercise_7_5`).

The four-point law is represented by its probabilities on the support
`(X₁, X₂) ∈ {(1, 1), (−1, −1), (1, −1), (−1, 1)}` and the conditional second moments
`E[e² | X]`; expectations involving `e²` are computed by the law of iterated expectations
`E[g(X)e²] = E[g(X)E[e² | X]]`.
-/

namespace Hansen.AsymptoticLeastSquares

open Matrix Econometrics.MatrixAlgebra

/-! ### Two regressors, homoskedastic -/

/-- Hansen, p. 168: with two mean-zero, unit-variance regressors with correlation `ρ`
(`|ρ| < 1`) and a homoskedastic error,
`V⁰_β = σ²Q_XX⁻¹ = σ²/(1 − ρ²)·[[1, −ρ], [−ρ, 1]]`. -/
theorem jd_homo_two (σ2 ρ : ℝ) (hρ : ρ ^ 2 < 1) :
    σ2 • (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (σ2 / (1 - ρ ^ 2)) • !![1, -ρ; -ρ, 1] := by
  have h1 : (1 - ρ ^ 2) ≠ 0 := by linarith
  have hinv : (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 - ρ ^ 2)⁻¹ • !![1, -ρ; -ρ, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [hinv, smul_smul, div_eq_mul_inv]

/-- Hansen, p. 168: if the regressors are positively correlated (`0 < ρ < 1`) and `σ² > 0`, the
coefficient estimators are negatively correlated: the off-diagonal entry of `V⁰_β` is
negative. -/
theorem jd_homo_two_neg {σ2 ρ : ℝ} (hσ : 0 < σ2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (σ2 • (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) 0 1 < 0 := by
  rw [jd_homo_two σ2 ρ (by nlinarith)]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  have : 0 < 1 - ρ ^ 2 := by nlinarith
  have : 0 < σ2 / (1 - ρ ^ 2) := div_pos hσ this
  nlinarith

/-! ### The heteroskedastic four-point example (Exercise 7.4) -/

/-- The support points `(X₁, X₂)`: `(1, 1)`, `(−1, −1)`, `(1, −1)`, `(−1, 1)`. -/
def jdX1 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The second regressor at the support points. -/
def jdX2 : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The probabilities `3/8, 3/8, 1/8, 1/8`. -/
noncomputable def jdProb : Fin 4 → ℝ := ![3 / 8, 3 / 8, 1 / 8, 1 / 8]

/-- `E[e² | X]`: `5/4` when `X₁ = X₂`, `1/4` when `X₁ ≠ X₂`. -/
noncomputable def jdS2 : Fin 4 → ℝ := ![5 / 4, 5 / 4, 1 / 4, 1 / 4]

/-- The expectation of a function of `X` under the four-point law. -/
noncomputable def jdE (f : Fin 4 → ℝ) : ℝ := ∑ i, jdProb i * f i

/-- The four-point law is a probability distribution. -/
theorem jd_prob : (∀ i, 0 ≤ jdProb i) ∧ ∑ i, jdProb i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [jdProb] <;> norm_num
  · simp [jdProb, Fin.sum_univ_four]
    norm_num

/-- Hansen, **Exercise 7.4** (p. 190), (a)–(f): `E X₁ = 0`, `E X₁² = 1`, `E X₁X₂ = 1/2`,
`E e² = 1`, `E X₁²e² = 1`, `E X₁X₂e² = 7/8` (with `E[g(X)e²] = E[g(X)E[e² | X]]`). -/
theorem exercise_7_4 :
    jdE jdX1 = 0 ∧ jdE (fun i => jdX1 i ^ 2) = 1 ∧ jdE (fun i => jdX1 i * jdX2 i) = 1 / 2 ∧
      jdE jdS2 = 1 ∧ jdE (fun i => jdX1 i ^ 2 * jdS2 i) = 1 ∧
      jdE (fun i => jdX1 i * jdX2 i * jdS2 i) = 7 / 8 := by
  simp only [jdE, Fin.sum_univ_four, jdProb, jdX1, jdX2, jdS2]
  norm_num

/-- Hansen, p. 168: the regressors are mean zero with unit variance (by symmetry also
`E X₂ = 0`, `E X₂² = 1`, `E X₂²e² = 1`) and correlation `1/2`. -/
theorem jd_example_x2 :
    jdE jdX2 = 0 ∧ jdE (fun i => jdX2 i ^ 2) = 1 ∧ jdE (fun i => jdX2 i ^ 2 * jdS2 i) = 1 := by
  simp only [jdE, Fin.sum_univ_four, jdProb, jdX2, jdS2]
  norm_num

/-- `Q_XX = [[1, 1/2], [1/2, 1]]` and `Ω = E[XX'e²] = [[1, 7/8], [7/8, 1]]` in the example. -/
theorem jd_example_moments :
    (Matrix.of fun a b => jdE fun i => ![jdX1, jdX2] a i * ![jdX1, jdX2] b i) =
        !![1, 1 / 2; 1 / 2, 1] ∧
      (Matrix.of fun a b => jdE fun i => ![jdX1, jdX2] a i * ![jdX1, jdX2] b i * jdS2 i) =
        !![1, 7 / 8; 7 / 8, 1] := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [jdE, Fin.sum_univ_four, jdProb, jdX1, jdX2, jdS2] <;> norm_num

/-- `Q_XX⁻¹ = (4/3)[[1, −1/2], [−1/2, 1]]`. -/
theorem jd_example_qinv :
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (4 / 3 : ℝ) • !![1, -1 / 2; -1 / 2, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Hansen, p. 169, corrected: in the heteroskedastic example
`V_β = Q_XX⁻¹ΩQ_XX⁻¹ = (16/9)[[1, −1/2], [−1/2, 1]]Ω[[1, −1/2], [−1/2, 1]]
= (2/3)[[1, 1/4], [1/4, 1]]`. -/
theorem jd_example_vbeta :
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (16 / 9 : ℝ) • (!![1, -1 / 2; -1 / 2, 1] * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] := by
  rw [jd_example_qinv]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Hansen, p. 169: the estimators are positively correlated, with correlation
`V₁₂/√(V₁₁V₂₂) = 1/4`. -/
theorem jd_example_corr :
    ((2 / 3 : ℝ) * (1 / 4)) / √((2 / 3 : ℝ) * (2 / 3)) = 1 / 4 := by
  rw [Real.sqrt_mul_self (by norm_num)]
  norm_num

/-- Hansen, p. 169, **as printed: false** (corrections 1). Neither printed line is `V_β`:
`(9/16)[[1, −1/2], [−1/2, 1]]Ω[[1, −1/2], [−1/2, 1]] ≠ V_β` and
`(4/3)[[1, 1/4], [1/4, 1]] ≠ V_β`. -/
theorem jd_example_printed_false :
    (9 / 16 : ℝ) • (!![1, -1 / 2; -1 / 2, 1] * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ≠
      (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ∧
    (4 / 3 : ℝ) • (!![1, 1 / 4; 1 / 4, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
  rw [jd_example_vbeta.2]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00

/-! ### Partitioned formulas -/

variable {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]

/-- Hansen, p. 170 (from (2.43)): under homoskedasticity `V⁰_β = σ²Q_XX⁻¹`, whose off-diagonal
block is `cov(β̂₁, β̂₂) = −σ²Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹`. -/
theorem jd_homo_cov12 (σ2 : ℝ) (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ)
    (Q₂₁ : Matrix k₂ k₁ ℝ) (Q₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    (σ2 • (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₂ =
      -(σ2 • ((Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * Q₁₂ * Q₂₂⁻¹)) := by
  rw [eq_A_3 Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁, fromBlocks_smul, toBlocks_fromBlocks₁₂,
    smul_neg]

omit [DecidableEq k₁] [DecidableEq k₂] in
/-- The blocks of a sandwich `M Ω M` with `M = [[A, B], [C, D]]` partitioned conformably. -/
theorem jd_sandwich_blocks {A : Matrix k₁ k₁ ℝ} {B : Matrix k₁ k₂ ℝ} {C : Matrix k₂ k₁ ℝ}
    {D : Matrix k₂ k₂ ℝ} (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) :
    (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₁₁ =
        (A * O₁₁ + B * O₂₁) * A + (A * O₁₂ + B * O₂₂) * C ∧
      (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₂₁ =
        (C * O₁₁ + D * O₂₁) * A + (C * O₁₂ + D * O₂₂) * C ∧
      (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₂₂ =
        (C * O₁₁ + D * O₂₁) * B + (C * O₁₂ + D * O₂₂) * D := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [fromBlocks_multiply]

/-- The two Schur-complement forms of the off-diagonal blocks of `Q_XX⁻¹` ((2.43), F1's
`part_inv_two_forms`). -/
theorem jd_offdiag_forms (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ)
    (Q₂₁ : Matrix k₂ k₁ ℝ) (Q₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    -((Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * Q₁₂ * Q₂₂⁻¹) = -(Q₁₁⁻¹ * Q₁₂ * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹) ∧
      -(Q₂₂⁻¹ * Q₂₁ * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹) =
        -((Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * Q₂₁ * Q₁₁⁻¹) := by
  obtain ⟨f₂, f₁⟩ := part_inv_two_forms Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  have e := fromBlocks_inj.mp (f₂.symm.trans f₁)
  exact ⟨e.2.1, e.2.2.1⟩

/-- Hansen, (7.13)–(7.16), p. 170 (**Exercise 7.5**): with `Q_XX` and `Ω` partitioned
conformably with `β = (β₁, β₂)`, the blocks of `V_β = Q_XX⁻¹ΩQ_XX⁻¹` are
`V₁₁ = Q₁₁·₂⁻¹(Ω₁₁ − Q₁₂Q₂₂⁻¹Ω₂₁ − Ω₁₂Q₂₂⁻¹Q₂₁ + Q₁₂Q₂₂⁻¹Ω₂₂Q₂₂⁻¹Q₂₁)Q₁₁·₂⁻¹`,
`V₂₁ = Q₂₂·₁⁻¹(Ω₂₁ − Q₂₁Q₁₁⁻¹Ω₁₁ − Ω₂₂Q₂₂⁻¹Q₂₁ + Q₂₁Q₁₁⁻¹Ω₁₂Q₂₂⁻¹Q₂₁)Q₁₁·₂⁻¹` and
`V₂₂ = Q₂₂·₁⁻¹(Ω₂₂ − Q₂₁Q₁₁⁻¹Ω₁₂ − Ω₂₁Q₁₁⁻¹Q₁₂ + Q₂₁Q₁₁⁻¹Ω₁₁Q₁₁⁻¹Q₁₂)Q₂₂·₁⁻¹`. -/
theorem exercise_7_5 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₁ =
      (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * (O₁₁ - Q₁₂ * Q₂₂⁻¹ * O₂₁ - O₁₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₁₂ * Q₂₂⁻¹ * O₂₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ ∧
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₁ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₁ - Q₂₁ * Q₁₁⁻¹ * O₁₁ - O₂₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₂₁ * Q₁₁⁻¹ * O₁₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ ∧
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₂ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₂ - Q₂₁ * Q₁₁⁻¹ * O₁₂ - O₂₁ * Q₁₁⁻¹ * Q₁₂ +
        Q₂₁ * Q₁₁⁻¹ * O₁₁ * Q₁₁⁻¹ * Q₁₂) * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ := by
  obtain ⟨hB, hC⟩ := jd_offdiag_forms Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  rw [eq_A_3 Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁]
  set A := (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹
  set D := (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹
  obtain ⟨b11, b21, b22⟩ := jd_sandwich_blocks (A := A) (B := -(A * Q₁₂ * Q₂₂⁻¹))
    (C := -(D * Q₂₁ * Q₁₁⁻¹)) (D := D) O₁₁ O₁₂ O₂₁ O₂₂
  refine ⟨?_, ?_, ?_⟩
  · rw [b11, ← hC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [b21, show (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₂ + D * O₂₂) * -(D * Q₂₁ * Q₁₁⁻¹) =
      (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₂ + D * O₂₂) * -(Q₂₂⁻¹ * Q₂₁ * A) by rw [hC]]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [b22, show (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₁ + D * O₂₁) * -(A * Q₁₂ * Q₂₂⁻¹) =
      (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₁ + D * O₂₁) * -(Q₁₁⁻¹ * Q₁₂ * D) by rw [hB]]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel

/-- Hansen, (7.14), p. 170. -/
theorem eq_7_14 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₁ =
      (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * (O₁₁ - Q₁₂ * Q₂₂⁻¹ * O₂₁ - O₁₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₁₂ * Q₂₂⁻¹ * O₂₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).1

/-- Hansen, (7.15), p. 170. -/
theorem eq_7_15 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₁ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₁ - Q₂₁ * Q₁₁⁻¹ * O₁₁ - O₂₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₂₁ * Q₁₁⁻¹ * O₁₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).2.1

/-- Hansen, (7.16), p. 170. -/
theorem eq_7_16 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₂ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₂ - Q₂₁ * Q₁₁⁻¹ * O₁₂ - O₂₁ * Q₁₁⁻¹ * Q₁₂ +
        Q₂₁ * Q₁₁⁻¹ * O₁₁ * Q₁₁⁻¹ * Q₁₂) * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).2.2

omit [DecidableEq k₂] in
/-- Hansen, p. 175: with the selector `R = [I; 0]`, `V_θ = R'V_βR = V₁₁`, the upper-left block of
(7.13). -/
theorem jd_selector (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (Matrix.fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ)).transpose * V *
        Matrix.fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ) = V.toBlocks₁₁ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.toBlocks₁₁, Fintype.sum_sum_type, Matrix.one_apply]

end Hansen.AsymptoticLeastSquares
