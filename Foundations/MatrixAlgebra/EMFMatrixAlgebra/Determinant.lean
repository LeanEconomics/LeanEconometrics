/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Real.Basic

/-!
# The determinant

Hansen (2022), §A.8, pp. 963–964: the Leibniz definition, the `2 × 2` formula, minors and
cofactors, Laplace's expansion, and Theorem A.1 (parts 1–12).

Theorem A.1 parts 1–11 are thin wrappers over Mathlib. Part 12 is misprinted: the book writes
`A⁻¹ = (det A)⁻¹ C` with `C` the matrix of cofactors; the correct statement uses the transpose
`C'` (the adjugate). `theorem_A_1_12` proves `A⁻¹ = (det A)⁻¹ C'` and
`theorem_A_1_12_printed_false` shows the printed form fails for `A = [1 2; 3 4]`.

Cofactors need the sign `(−1)^{i+j}`, so they are defined for `Fin (n + 1)`-indexed matrices
(`determCofactor`), as in the book; the other parts hold for any finite index type.
-/

namespace Econometrics.MatrixAlgebra

open Matrix Equiv

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, §A.8, p. 963, the Leibniz definition: `det A = ∑_π ε_π a_{1π(1)} ⋯ a_{kπ(k)}`. -/
theorem determ_leibniz (A : Matrix k k ℝ) :
    A.det = ∑ σ : Perm k, (Perm.sign σ : ℝ) * ∏ i, A i (σ i) := by
  rw [← det_transpose, det_apply']
  simp only [transpose_apply]

/-- Hansen, §A.8, p. 963: for `2 × 2` `A`, `det A = a₁₁a₂₂ − a₁₂a₂₁`. -/
theorem determ_two (A : Matrix (Fin 2) (Fin 2) ℝ) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  det_fin_two A

/-- Hansen, §A.8, p. 963: the cofactor `Cᵢⱼ = (−1)^{i+j} Mᵢⱼ`, where the minor `Mᵢⱼ` is the
determinant of `A` with row `i` and column `j` removed. -/
noncomputable def determCofactor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  (-1) ^ (i + j : ℕ) * (A.submatrix i.succAbove j.succAbove).det

/-- Hansen, §A.8, p. 963, **Laplace's expansion**: `det A = ∑ⱼ aᵢⱼCᵢⱼ` for every row `i`. -/
theorem determ_laplace {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    A.det = ∑ j, A i j * determCofactor A i j := by
  rw [det_succ_row A i]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [determCofactor]
  ring

/-- The cofactor matrix is the transpose of the adjugate: `Cᵢⱼ = adj(A)ⱼᵢ`. -/
theorem determ_cofactor_eq_adjugate {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) : determCofactor A i j = adjugate A j i := by
  rw [adjugate_fin_succ_eq_det_submatrix, determCofactor]

/-- **Theorem A.1.1** (Hansen, p. 963): `det A = det A'`. -/
theorem theorem_A_1_1 (A : Matrix k k ℝ) : A.det = Aᵀ.det := (det_transpose A).symm

/-- **Theorem A.1.2** (Hansen, p. 963): `det(cA) = cᵏ det A`. -/
theorem theorem_A_1_2 (c : ℝ) (A : Matrix k k ℝ) :
    (c • A).det = c ^ Fintype.card k * A.det := det_smul A c

/-- **Theorem A.1.3** (Hansen, p. 963): `det(AB) = det(BA) = (det A)(det B)`. -/
theorem theorem_A_1_3 (A B : Matrix k k ℝ) :
    (A * B).det = (B * A).det ∧ (A * B).det = A.det * B.det :=
  ⟨det_mul_comm A B, det_mul A B⟩

/-- **Theorem A.1.4** (Hansen, p. 963): `det(A⁻¹) = (det A)⁻¹` (over `ℝ` both sides are `0` when
`A` is singular). -/
theorem theorem_A_1_4 (A : Matrix k k ℝ) : A⁻¹.det = A.det⁻¹ := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']

/-- **Theorem A.1.5** (Hansen, p. 963): `det [A B; C D] = (det D) det(A − BD⁻¹C)` if
`det D ≠ 0`. -/
theorem theorem_A_1_5 {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix k k ℝ)
    (B : Matrix k l ℝ) (C : Matrix l k ℝ) (D : Matrix l l ℝ) (hD : D.det ≠ 0) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  let : Invertible D := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

/-- **Theorem A.1.6** (Hansen, p. 964): `det [A B; 0 D] = det A det D` and
`det [A 0; C D] = det A det D`. -/
theorem theorem_A_1_6 {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix k k ℝ)
    (B : Matrix k l ℝ) (C : Matrix l k ℝ) (D : Matrix l l ℝ) :
    (fromBlocks A B 0 D).det = A.det * D.det ∧ (fromBlocks A 0 C D).det = A.det * D.det :=
  ⟨det_fromBlocks_zero₂₁ A B D, det_fromBlocks_zero₁₂ A C D⟩

omit [Fintype k] [DecidableEq k] in
/-- **Theorem A.1.7** (Hansen, p. 964): for `p × q` `A` and `q × p` `B`,
`det(Iₚ + AB) = det(I_q + BA)`. -/
theorem theorem_A_1_7 {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (A : Matrix p q ℝ) (B : Matrix q p ℝ) : (1 + A * B).det = (1 + B * A).det :=
  det_one_add_mul_comm A B

/-- **Theorem A.1.8** (Hansen, p. 964): if `A` and `D` are nonsingular,
`det(A − BD⁻¹C) = (det A / det D) det(D − CA⁻¹B)`. -/
theorem theorem_A_1_8 {l : Type*} [Fintype l] [DecidableEq l] (A : Matrix k k ℝ)
    (B : Matrix k l ℝ) (C : Matrix l k ℝ) (D : Matrix l l ℝ) (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) :
    (A - B * D⁻¹ * C).det = A.det / D.det * (D - C * A⁻¹ * B).det := by
  let : Invertible D := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have h₁ := det_fromBlocks₁₁ A B C D
  have h₂ := det_fromBlocks₂₂ A B C D
  rw [invOf_eq_nonsing_inv] at h₁ h₂
  rw [h₁] at h₂
  field_simp
  linarith

/-- **Theorem A.1.9** (Hansen, p. 964): `det A ≠ 0` if and only if `A` is nonsingular
(invertible). -/
theorem theorem_A_1_9 (A : Matrix k k ℝ) : A.det ≠ 0 ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- **Theorem A.1.10** (Hansen, p. 964): the determinant of a triangular matrix (upper or lower)
is the product of its diagonal elements. -/
theorem theorem_A_1_10 [LinearOrder k] (A : Matrix k k ℝ) :
    (A.IsUpperTriangular → A.det = ∏ i, A i i) ∧ (A.IsLowerTriangular → A.det = ∏ i, A i i) :=
  ⟨fun h => det_of_isUpperTriangular h, fun h => det_of_isLowerTriangular A h⟩

/-- **Theorem A.1.11** (Hansen, p. 964): if `A` is (square) orthonormal, `A'A = I`, then
`det A = ±1`. -/
theorem theorem_A_1_11 (A : Matrix k k ℝ) (hA : Aᵀ * A = 1) : A.det = 1 ∨ A.det = -1 := by
  have h := congrArg det hA
  rw [det_mul, det_transpose, det_one] at h
  have : (A.det - 1) * (A.det + 1) = 0 := by
    rw [show (A.det - 1) * (A.det + 1) = A.det * A.det - 1 by ring, h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

/-- **Theorem A.1.12** (Hansen, p. 964), corrected: `A⁻¹ = (det A)⁻¹ C'`, where `C` is the matrix
of cofactors; the book omits the transpose. -/
theorem theorem_A_1_12 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    A⁻¹ = A.det⁻¹ • (Matrix.of (determCofactor A))ᵀ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  congr 1
  ext i j
  simp only [transpose_apply, of_apply, determ_cofactor_eq_adjugate]

/-- Hansen, Theorem A.1.12 as printed, `A⁻¹ = (det A)⁻¹ C` with `C` the cofactor matrix itself,
is false: it fails for the nonsingular `A = [1 2; 3 4]`. -/
theorem theorem_A_1_12_printed_false :
    ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det ≠ 0 → A⁻¹ = A.det⁻¹ • Matrix.of (determCofactor A) := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4] with hAdef
  have hdet : A.det = -2 := by rw [det_fin_two]; simp [A]; norm_num
  have hA := h A (by rw [hdet]; norm_num)
  have hinv := theorem_A_1_12 A
  rw [hinv] at hA
  have e := congrFun (congrFun hA 0) 1
  simp only [Matrix.smul_apply, transpose_apply, of_apply, smul_eq_mul, hdet] at e
  simp only [determCofactor, det_unique, submatrix_apply] at e
  simp [A, Fin.succAbove] at e
  norm_num at e

end Econometrics.MatrixAlgebra
