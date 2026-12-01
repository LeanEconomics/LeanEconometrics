/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Basic.Real.Basic

/-!
# Kronecker products and the vec operator

Hansen (2022), §A.21 and Theorem A.7, pp. 975–976, and the Kronecker formulas of Hayashi (2000),
Appendix A, reconstructed from where Hayashi uses them in Chapter 4 (pp. 278, 288–289, 309).

Mathlib indexes `A ⊗ B` (`A ⊗ₖ B`) by pairs and `vec A` by `(column, row)` pairs, stacking the
columns of `A` as in the book. Theorem A.7 parts 1–8 are thin wrappers (`theorem_A_7_1` …
`theorem_A_7_8`); part 3 (associativity) holds up to the reindexing `(l × n) × q ≃ l × (n × q)`
of the index types. Parts 9–10 are `vec(ABC) = (C' ⊗ A) vec B` and
`tr(ABCD) = vec(D')'(C' ⊗ A) vec B`.

Hayashi's uses: the `(m, h)` block of `Σ ⊗ B` is `σₘₕB` (`kron_block`, p. 278, (4.5.11)); the
stacked product `(I_M ⊗ X)'y` has `m`-th block `X'yₘ` (`kron_one_transpose_mulVec`, p. 309);
`(I ⊗ X)'(A ⊗ B)(I ⊗ X) = A ⊗ X'BX` (`kron_sandwich`, p. 309, the computation of
`S'xz Ŝ⁻¹ Sxz`); with identical regressors SUR/GLS on `Z = I_M ⊗ X` reduces to equation-by-equation
OLS, `[Z'(S ⊗ I)Z]⁻¹Z'(S ⊗ I) = I_M ⊗ (X'X)⁻¹X'` (`kron_gls_identical_regressors`,
Analytical Exercise 4.2(c), p. 309); and `Σ ⊗ Iₙ` and `Iₙ ⊗ Σ` (and in general `A ⊗ B` and
`B ⊗ A`) differ by the commutation reindexing (`kron_comm`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix
open scoped Kronecker

variable {l m n p q r : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype r]

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.1** (Hansen, p. 976): `(A + B) ⊗ C = A ⊗ C + B ⊗ C`. -/
theorem theorem_A_7_1 (A B : Matrix l m ℝ) (C : Matrix n p ℝ) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := add_kronecker A B C

omit [Fintype l] [Fintype n] [Fintype q] [Fintype r] in
/-- **Theorem A.7.2** (Hansen, p. 976), the mixed-product rule: `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`. -/
theorem theorem_A_7_2 (A : Matrix l m ℝ) (B : Matrix n p ℝ) (C : Matrix m q ℝ)
    (D : Matrix p r ℝ) : (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (mul_kronecker_mul A C B D).symm

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.3** (Hansen, p. 976): `A ⊗ (B ⊗ C) = (A ⊗ B) ⊗ C`, up to the reassociation of
the pair indices. -/
theorem theorem_A_7_3 {s t : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) (C : Matrix s t ℝ) :
    reindex (Equiv.prodAssoc l n s) (Equiv.prodAssoc m p t) ((A ⊗ₖ B) ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C) :=
  kronecker_assoc A B C

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.4** (Hansen, p. 976): `(A ⊗ B)' = A' ⊗ B'`. -/
theorem theorem_A_7_4 (A : Matrix l m ℝ) (B : Matrix n p ℝ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (kroneckerMap_transpose _ A B).symm

omit [Fintype l] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.5** (Hansen, p. 976): `tr(A ⊗ B) = tr(A) tr(B)`. -/
theorem theorem_A_7_5 (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := trace_kronecker A B

omit [Fintype l] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.6** (Hansen, p. 976): for `m × m` `A` and `n × n` `B`,
`det(A ⊗ B) = (det A)ⁿ (det B)ᵐ`. -/
theorem theorem_A_7_6 [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card n * B.det ^ Fintype.card m := det_kronecker A B

omit [Fintype l] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.7** (Hansen, p. 976): `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹`. -/
theorem theorem_A_7_7 [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := inv_kronecker A B

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.8** (Hansen, p. 976): if `A > 0` and `B > 0` then `A ⊗ B > 0`. -/
theorem theorem_A_7_8 [Finite m] [Finite n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := hA.kronecker hB

omit [Fintype l] [Fintype p] [Fintype q] [Fintype r] in
/-- **Theorem A.7.9** (Hansen, p. 976): `vec(ABC) = (C' ⊗ A) vec(B)`. -/
theorem theorem_A_7_9 (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ) :
    vec (A * B * C) = (Cᵀ ⊗ₖ A) *ᵥ vec B := by
  rw [kronecker_mulVec_vec, transpose_transpose]

omit [Fintype q] [Fintype r] in
/-- **Theorem A.7.10** (Hansen, p. 976): `tr(ABCD) = vec(D')'(C' ⊗ A) vec(B)`. -/
theorem theorem_A_7_10 (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix n p ℝ)
    (D : Matrix p l ℝ) : (A * B * C * D).trace = vec Dᵀ ⬝ᵥ ((Cᵀ ⊗ₖ A) *ᵥ vec B) := by
  rw [← theorem_A_7_9, vec_dotProduct_vec, transpose_transpose, trace_mul_comm]

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- Hansen, §A.21, p. 976: the definition of `vec`: the entries of `A` with the columns stacked,
`vec(A)_{(j,i)} = aᵢⱼ`; and the block form of `A ⊗ B`, whose `(i, j)` block is `aᵢⱼB`. -/
theorem kron_defs (A : Matrix l m ℝ) (B : Matrix n p ℝ) (i : l) (j : m) (a : n) (b : p) :
    vec A (j, i) = A i j ∧ (A ⊗ₖ B) (i, a) (j, b) = A i j * B a b := ⟨rfl, rfl⟩

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- Hayashi, (4.5.11), p. 278, the block structure of a Kronecker product: the `(m, h)` block of
`Σ ⊗ B` is `σₘₕ B`. -/
theorem kron_block (S : Matrix l m ℝ) (B : Matrix n p ℝ) (i : l) (j : m) :
    (Matrix.of fun (a : n) (b : p) => (S ⊗ₖ B) (i, a) (j, b)) = S i j • B := by
  ext a b
  simp

omit [Fintype m] [Fintype p] [Fintype q] [Fintype r] in
/-- Hayashi, (A.11), as used on p. 309: the stacked product `(I_M ⊗ X)'y` has `m`-th block
`X'yₘ`, where `yₘ` is the `m`-th block of `y`. -/
theorem kron_one_transpose_mulVec [DecidableEq l] (X : Matrix n p ℝ) (y : l × n → ℝ) (i : l)
    (b : p) : (((1 : Matrix l l ℝ) ⊗ₖ X)ᵀ *ᵥ y) (i, b) = (Xᵀ *ᵥ fun a => y (i, a)) b := by
  rw [theorem_A_7_4, transpose_one]
  simp only [mulVec, dotProduct, kronecker_apply, transpose_apply, Fintype.sum_prod_type,
    one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

omit [Fintype m] [Fintype p] [Fintype q] [Fintype r] in
/-- Hayashi, (A.11), (A.13)–(A.15), as used on p. 309: `(I ⊗ X)'(A ⊗ B)(I ⊗ X) = A ⊗ X'BX`. -/
theorem kron_sandwich [DecidableEq l] (A : Matrix l l ℝ) (B : Matrix n n ℝ)
    (X : Matrix n p ℝ) :
    ((1 : Matrix l l ℝ) ⊗ₖ X)ᵀ * (A ⊗ₖ B) * ((1 : Matrix l l ℝ) ⊗ₖ X) = A ⊗ₖ (Xᵀ * B * X) := by
  rw [theorem_A_7_4, transpose_one, theorem_A_7_2, theorem_A_7_2, Matrix.one_mul, Matrix.mul_one]

omit [Fintype m] [Fintype q] [Fintype r] in
/-- Hayashi, Analytical Exercise 4.2(c), p. 309 (the matrix identity): with identical regressors
`Z = I_M ⊗ X`, GLS/SUR with any nonsingular weight `S ⊗ Iₙ` reduces to equation-by-equation OLS,
`[Z'(S ⊗ I)Z]⁻¹Z'(S ⊗ I) = I_M ⊗ (X'X)⁻¹X'`. -/
theorem kron_gls_identical_regressors [DecidableEq l] [DecidableEq n] [DecidableEq p]
    (S : Matrix l l ℝ) (hS : S.det ≠ 0) (X : Matrix n p ℝ) :
    (((1 : Matrix l l ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix n n ℝ)) * ((1 : Matrix l l ℝ) ⊗ₖ X))⁻¹ *
        (((1 : Matrix l l ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix n n ℝ))) =
      (1 : Matrix l l ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
  rw [kron_sandwich, Matrix.mul_one, theorem_A_7_7, theorem_A_7_4, transpose_one, theorem_A_7_2,
    Matrix.one_mul, Matrix.mul_one, theorem_A_7_2, nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS)]

omit [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] in
/-- Commutation: `A ⊗ B` and `B ⊗ A` differ by swapping the pair indices; in particular
`Σ ⊗ Iₙ` and `Iₙ ⊗ Σ` (Hayashi Ch 4: equation-major versus observation-major stacking) are
permutation-similar. -/
theorem kron_comm (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    reindex (Equiv.prodComm l n) (Equiv.prodComm m p) (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [mul_comm]

omit [Fintype l] [Fintype p] [Fintype q] [Fintype r] in
/-- The `vec` of a Kronecker-structured stacked vector: `vec(B)` for `B` with columns `bⱼ` is the
stack `(b₁', …, b_m')'`, so `(I ⊗ A)vec B = vec(AB)`. -/
theorem kron_one_mulVec_vec [DecidableEq m] (A : Matrix l n ℝ) (B : Matrix n m ℝ) :
    ((1 : Matrix m m ℝ) ⊗ₖ A) *ᵥ vec B = vec (A * B) :=
  (vec_mul_eq_mulVec A B).symm

end Econometrics.MatrixAlgebra
