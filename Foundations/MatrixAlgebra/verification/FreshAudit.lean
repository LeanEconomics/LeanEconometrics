import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Basic matrix algebra

Hansen (2022), Appendix A, §§A.3–A.7, pp. 960–963: addition and multiplication, the trace and
(A.1), rank and the inverse, the Woodbury identity, the Sherman–Morrison formula and (A.2), and
orthonormal matrices. Matrices are `Matrix k r ℝ` over arbitrary finite index types; a vector is
a function `k → ℝ`, `a'b` is `a ⬝ᵥ b` and `ab'` is `vecMulVec a b`.

Proved: the trace rules and `tr(AB) = tr(BA)` for rectangular `A`, `B` (`eq_A_1`); nonsingularity
as the absence of a nonzero null vector; the inverse rules for `(A')⁻¹`, `(AC)⁻¹`, `(A + C)⁻¹` and
`A⁻¹ − (A + C)⁻¹`; the Woodbury identity; the Sherman–Morrison formula and (A.2), both as cases
of a rank-one update `(A + c·bb')⁻¹` (`basic_inv_add_smul_vecMulVec`); the rank-one determinant
identity behind them; and for a square orthonormal `H`: `H⁻¹ = H'`, `HH' = I`, `(H')⁻¹ = H`.

Departure: the book's rank-one formulas need `1 ± b'A⁻¹b ≠ 0`, which is exactly when `A ± bb'` is
nonsingular (`basic_det_add_smul_vecMulVec`); the hypothesis is stated.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k r s : Type*} [Fintype k] [Fintype r] [Fintype s]

/-! ### §A.3–A.4 Addition and multiplication -/

omit [Fintype k] [Fintype r] in
/-- Hansen, §A.3, p. 960: matrix addition is commutative and associative. -/
theorem basic_add_comm_assoc (A B C : Matrix k r ℝ) :
    A + B = B + A ∧ A + (B + C) = (A + B) + C :=
  ⟨add_comm A B, (add_assoc A B C).symm⟩

/-- Hansen, §A.4, p. 960: for vectors, `a'b = b'a`. -/
theorem basic_dotProduct_comm (a b : k → ℝ) : a ⬝ᵥ b = b ⬝ᵥ a := dotProduct_comm a b

omit [Fintype k] [Fintype s] in
/-- Hansen, §A.4, p. 960: the `(i, j)` element of `AB` is the inner product of the `i`-th row of
`A` with the `j`-th column of `B`. -/
theorem basic_mul_apply (A : Matrix k r ℝ) (B : Matrix r s ℝ) (i : k) (j : s) :
    (A * B) i j = (fun l => A i l) ⬝ᵥ (fun l => B l j) := rfl

omit [Fintype k] in
/-- Hansen, §A.4, p. 960: matrix multiplication is associative and distributive. -/
theorem basic_mul_assoc_distrib {t : Type*} (A : Matrix k r ℝ) (B : Matrix r s ℝ)
    (C : Matrix s t ℝ) (D : Matrix r s ℝ) :
    A * (B * C) = (A * B) * C ∧ A * (B + D) = A * B + A * D :=
  ⟨(Matrix.mul_assoc A B C).symm, Matrix.mul_add A B D⟩

omit [Fintype k] [Fintype s] in
/-- Hansen, §A.4, p. 960: writing `A` by columns and `B` by rows, `AB = ∑ⱼ aⱼbⱼ'`. -/
theorem basic_mul_eq_sum_vecMulVec (A : Matrix k r ℝ) (B : Matrix r s ℝ) :
    A * B = ∑ j, vecMulVec (fun i => A i j) (B j) := by
  ext i l
  simp [mul_apply, vecMulVec_apply, Matrix.sum_apply]

/-- Hansen, §A.4, p. 961: `AIᵣ = A` and `IₖA = A`. -/
theorem basic_mul_one_one_mul [DecidableEq k] [DecidableEq r] (A : Matrix k r ℝ) :
    A * (1 : Matrix r r ℝ) = A ∧ (1 : Matrix k k ℝ) * A = A :=
  ⟨Matrix.mul_one A, Matrix.one_mul A⟩

/-! ### §A.5 Trace -/

/-- Hansen, §A.5, p. 961: `tr(cA) = c tr A`, `tr A' = tr A`, `tr(A + B) = tr A + tr B`,
`tr Iₖ = k`. -/
theorem basic_trace_rules [DecidableEq k] (c : ℝ) (A B : Matrix k k ℝ) :
    trace (c • A) = c * trace A ∧ trace Aᵀ = trace A ∧ trace (A + B) = trace A + trace B ∧
      trace (1 : Matrix k k ℝ) = Fintype.card k := by
  refine ⟨by simp [trace_smul], trace_transpose A, trace_add A B, by simp⟩

/-- Hansen, (A.1), p. 961: for `k × r` `A` and `r × k` `B`, `tr(AB) = tr(BA)`. -/
theorem eq_A_1 (A : Matrix k r ℝ) (B : Matrix r k ℝ) : trace (A * B) = trace (B * A) :=
  trace_mul_comm A B

/-- Hansen, §A.5, p. 961, the derivation of (A.1): `tr(AB) = ∑ᵢ aᵢ'bᵢ` where `aᵢ'` is the `i`-th
row of `A` and `bᵢ` the `i`-th column of `B`. -/
theorem basic_trace_mul_eq_sum (A : Matrix k r ℝ) (B : Matrix r k ℝ) :
    trace (A * B) = ∑ i, (fun l => A i l) ⬝ᵥ (fun l => B l i) := rfl

/-! ### §A.6 Rank and inverse -/

/-- Hansen, §A.6, p. 961: a square matrix is nonsingular (`det A ≠ 0`) exactly when there is no
`c ≠ 0` with `Ac = 0`. -/
theorem basic_det_ne_zero_iff [DecidableEq k] (A : Matrix k k ℝ) :
    A.det ≠ 0 ↔ ¬ ∃ c : k → ℝ, c ≠ 0 ∧ A *ᵥ c = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]

/-- Hansen, §A.6, p. 961: a square matrix has full rank `k` exactly when it is nonsingular. -/
theorem basic_rank_eq_card_iff [DecidableEq k] (A : Matrix k k ℝ) :
    A.rank = Fintype.card k ↔ A.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  constructor
  · intro h
    have hsurj : Function.Surjective A.mulVecLin := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fintype_fun_eq_card]
      exact h
    rw [← mulVec_injective_iff_isUnit]
    exact LinearMap.injective_iff_surjective.mpr hsurj
  · intro h
    exact rank_of_isUnit A h

/-- Hansen, §A.6, p. 961: the inverse of a nonsingular matrix is the unique `B` with
`AB = BA = Iₖ`. -/
theorem basic_inverse_unique [DecidableEq k] (A B : Matrix k k ℝ) (hA : A.det ≠ 0) :
    (A * A⁻¹ = 1 ∧ A⁻¹ * A = 1) ∧ (A * B = 1 → B = A⁻¹) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  exact ⟨⟨mul_nonsing_inv A hu, nonsing_inv_mul A hu⟩, fun h => (inv_eq_right_inv h).symm⟩

/-- Hansen, §A.6, p. 962: `(A⁻¹)' = (A')⁻¹` and `(AC)⁻¹ = C⁻¹A⁻¹`. -/
theorem basic_inv_transpose_mul [DecidableEq k] (A C : Matrix k k ℝ) :
    A⁻¹ᵀ = Aᵀ⁻¹ ∧ (A * C)⁻¹ = C⁻¹ * A⁻¹ :=
  ⟨transpose_nonsing_inv A, Matrix.mul_inv_rev A C⟩

/-- Hansen, §A.6, p. 962: for nonsingular `A` and `C`, `(A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹C⁻¹`. -/
theorem basic_inv_add [DecidableEq k] (A C : Matrix k k ℝ) (hA : A.det ≠ 0) (hC : C.det ≠ 0) :
    (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * C⁻¹ := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have key : A⁻¹ + C⁻¹ = C⁻¹ * (A + C) * A⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, nonsing_inv_mul C hCu, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv A hAu, Matrix.mul_one, add_comm]
  rw [key, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv A hAu,
    nonsing_inv_nonsing_inv C hCu, ← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul A hAu,
    Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv C hCu, Matrix.mul_one]

/-- Hansen, §A.6, p. 962: for nonsingular `A`, `C`, `A + C`,
`A⁻¹ − (A + C)⁻¹ = A⁻¹(A⁻¹ + C⁻¹)⁻¹A⁻¹`. -/
theorem basic_inv_sub_inv_add [DecidableEq k] (A C : Matrix k k ℝ) (hA : A.det ≠ 0)
    (hC : C.det ≠ 0) (hAC : (A + C).det ≠ 0) :
    A⁻¹ - (A + C)⁻¹ = A⁻¹ * (A⁻¹ + C⁻¹)⁻¹ * A⁻¹ := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hACu : IsUnit (A + C).det := isUnit_iff_ne_zero.mpr hAC
  have key : A⁻¹ + C⁻¹ = C⁻¹ * (A + C) * A⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, nonsing_inv_mul C hCu, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv A hAu, Matrix.mul_one, add_comm]
  rw [key, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv A hAu,
    nonsing_inv_nonsing_inv C hCu, ← Matrix.mul_assoc A⁻¹ A, nonsing_inv_mul A hAu,
    Matrix.one_mul]
  have h1 : (A + C)⁻¹ * C * A⁻¹ = (A + C)⁻¹ * ((A + C) - A) * A⁻¹ := by
    rw [add_sub_cancel_left]
  rw [h1, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hACu, Matrix.one_mul,
    Matrix.mul_assoc, mul_nonsing_inv A hAu, Matrix.mul_one]

/-- Hansen, §A.6, p. 962, the **Woodbury matrix identity**:
`(A + BCD)⁻¹ = A⁻¹ − A⁻¹BC(C + CDA⁻¹BC)⁻¹CDA⁻¹` for nonsingular `A` and `C + CDA⁻¹BC`
(Mathlib's binomial inverse theorem `Matrix.add_mul_mul_inv_eq_sub'`). -/
theorem basic_woodbury [DecidableEq k] [DecidableEq r] (A : Matrix k k ℝ) (B : Matrix k r ℝ)
    (C : Matrix r r ℝ) (D : Matrix r k ℝ) (hA : A.det ≠ 0)
    (h : (C + C * D * A⁻¹ * B * C).det ≠ 0) :
    (A + B * C * D)⁻¹ = A⁻¹ - A⁻¹ * B * C * (C + C * D * A⁻¹ * B * C)⁻¹ * C * D * A⁻¹ :=
  add_mul_mul_inv_eq_sub' A B C D ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

/-- Hansen, §A.6, p. 962, the rank-one determinant identity behind the Sherman–Morrison formula:
`det(A + c·bb') = det A · (1 + c·b'A⁻¹b)` for nonsingular `A`. -/
theorem basic_det_add_smul_vecMulVec [DecidableEq k] (A : Matrix k k ℝ) (hA : A.det ≠ 0)
    (b : k → ℝ) (c : ℝ) :
    (A + c • vecMulVec b b).det = A.det * (1 + c * (b ⬝ᵥ (A⁻¹ *ᵥ b))) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have e : A + c • vecMulVec b b = A * (1 + vecMulVec (A⁻¹ *ᵥ (c • b)) b) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv A hAu,
      one_mulVec, ← smul_vecMulVec]
  rw [e, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- Hansen, §A.6, p. 962: the rank-one update of an inverse,
`(A + c·bb')⁻¹ = A⁻¹ − c(1 + c·b'A⁻¹b)⁻¹A⁻¹bb'A⁻¹` for nonsingular `A` with
`1 + c·b'A⁻¹b ≠ 0`. -/
theorem basic_inv_add_smul_vecMulVec [DecidableEq k] (A : Matrix k k ℝ) (hA : A.det ≠ 0)
    (b : k → ℝ) (c : ℝ) (hq : 1 + c * (b ⬝ᵥ (A⁻¹ *ᵥ b)) ≠ 0) :
    (A + c • vecMulVec b b)⁻¹ =
      A⁻¹ - (c * (1 + c * (b ⬝ᵥ (A⁻¹ *ᵥ b)))⁻¹) • (A⁻¹ * vecMulVec b b * A⁻¹) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  apply inv_eq_right_inv
  set q := b ⬝ᵥ (A⁻¹ *ᵥ b) with hqdef
  set t := c * (1 + c * q)⁻¹ with ht
  set W := vecMulVec b (b ᵥ* A⁻¹) with hW
  have hX : A⁻¹ * vecMulVec b b * A⁻¹ = vecMulVec (A⁻¹ *ᵥ b) (b ᵥ* A⁻¹) := by
    rw [mul_vecMulVec, vecMulVec_mul]
  have hAX : A * (A⁻¹ * vecMulVec b b * A⁻¹) = W := by
    rw [hX, mul_vecMulVec, mulVec_mulVec, mul_nonsing_inv A hAu, one_mulVec]
  have hVinv : vecMulVec b b * A⁻¹ = W := by rw [vecMulVec_mul]
  have hVX : vecMulVec b b * (A⁻¹ * vecMulVec b b * A⁻¹) = q • W := by
    rw [hX, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hcoef : c - t - c * t * q = 0 := by
    rw [ht]
    field_simp
    ring
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_nonsing_inv A hAu, hAX, hVinv, hVX, smul_smul]
  calc (1 : Matrix k k ℝ) + c • W - t • (W + (c * q) • W)
      = 1 + (c - t - c * t * q) • W := by module
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

/-- Hansen, §A.6, p. 962, the **Sherman–Morrison formula**:
`(A + bb')⁻¹ = A⁻¹ − (1 + b'A⁻¹b)⁻¹A⁻¹bb'A⁻¹` for nonsingular `A` with `1 + b'A⁻¹b ≠ 0`. -/
theorem basic_sherman_morrison [DecidableEq k] (A : Matrix k k ℝ) (hA : A.det ≠ 0) (b : k → ℝ)
    (hq : 1 + b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) :
    (A + vecMulVec b b)⁻¹ = A⁻¹ - (1 + b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * vecMulVec b b * A⁻¹) := by
  have h := basic_inv_add_smul_vecMulVec A hA b 1 (by simpa using hq)
  simpa using h

/-- Hansen, (A.2), p. 962: `(A − bb')⁻¹ = A⁻¹ + (1 − b'A⁻¹b)⁻¹A⁻¹bb'A⁻¹` for nonsingular `A`
with `1 − b'A⁻¹b ≠ 0`. -/
theorem eq_A_2 [DecidableEq k] (A : Matrix k k ℝ) (hA : A.det ≠ 0) (b : k → ℝ)
    (hq : 1 - b ⬝ᵥ (A⁻¹ *ᵥ b) ≠ 0) :
    (A - vecMulVec b b)⁻¹ = A⁻¹ + (1 - b ⬝ᵥ (A⁻¹ *ᵥ b))⁻¹ • (A⁻¹ * vecMulVec b b * A⁻¹) := by
  have h := basic_inv_add_smul_vecMulVec A hA b (-1) (by simpa [sub_eq_add_neg] using hq)
  rw [show A - vecMulVec b b = A + (-1 : ℝ) • vecMulVec b b by
    rw [neg_one_smul, sub_eq_add_neg], h, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-! ### §A.7 Orthonormal matrices -/

/-- Hansen, §A.6–A.7, pp. 962–963: a square `H` with `H'H = Iₖ` is nonsingular, `H⁻¹ = H'`,
`HH' = Iₖ` and `(H')⁻¹ = H`. -/
theorem basic_orthonormal_square [DecidableEq k] (H : Matrix k k ℝ) (hH : Hᵀ * H = 1) :
    H.det ≠ 0 ∧ H⁻¹ = Hᵀ ∧ H * Hᵀ = 1 ∧ Hᵀ⁻¹ = H := by
  have hHH : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
  refine ⟨?_, inv_eq_left_inv hH, hHH, inv_eq_left_inv hHH⟩
  intro h0
  have := congrArg det hH
  rw [det_mul, det_transpose, h0, mul_zero, det_one] at this
  exact zero_ne_one this

/-- Hansen, §A.7, p. 963: a square orthonormal matrix has full rank. -/
theorem basic_orthonormal_rank [DecidableEq k] (H : Matrix k k ℝ) (hH : Hᵀ * H = 1) :
    H.rank = Fintype.card k :=
  (basic_rank_eq_card_iff H).mpr (basic_orthonormal_square H hH).1

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Partitioned matrices

Hansen (2022), §A.1, §A.4 and (A.3), pp. 959–962, and the partitioned-matrix formulas of
Hayashi (2000), Appendix A, reconstructed from where Hayashi uses them (the appendix is not in our
copy; the formulas are matched by content):

* 2 × 2 partitioned products (Hansen §A.4; `part_fromBlocks_mul`) and the partitioned inverse
  (A.3) with Hansen's mixed form (`eq_A_3`) and the four alternative block formulas
  (`part_inv_alt_11`, `part_inv_alt_22`, `part_inv_alt_12`, `part_inv_alt_21`), with the
  push-through identities behind them (`part_push_12`, `part_push_21`);
* M × M partitioned matrices over a `Σ`-type index (`partBlock`): the product (Hayashi (A.4),
  `part_block_mul`, `part_mulVec_block`, `part_block_blockDiagonal_self`,
  `part_block_blockDiagonal_ne`); block-diagonal products and transposes (Hayashi (A.5),
  `part_blockDiagonal_mul`); block-diagonal × partitioned × block-diagonal (Hayashi (A.6)–(A.7),
  `part_block_diag_mul_diag`, `part_blockDiagonal_mulVec`); the stacked quadratic form
  `[A₁' ⋯ A_M'] W [B₁; …; B_M] = ∑ₘ ∑ₕ Aₘ' Wₘₕ Bₕ` (Hayashi (A.8), `part_stacked_transpose_mul`);
  the inverse of a block-diagonal matrix (Hayashi (A.9), `part_blockDiagonal_inv`);
* the bordered inverse used by Hayashi on p. 171 (`part_bordered_inv`).

The block index is a `Fintype` `ι` and block `m` has its own finite row and column index types,
so blocks of different sizes (Hayashi's `Kₘ × Lₘ`) are allowed.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k₁ k₂ l₁ l₂ : Type*} [Fintype k₁] [Fintype k₂] [Fintype l₁] [Fintype l₂]

/-! ### 2 × 2 partitioned matrices -/

omit [Fintype l₁] [Fintype l₂] in
/-- Hansen, §A.4, p. 960: the product of 2 × 2 partitioned matrices is computed blockwise. -/
theorem part_fromBlocks_mul {p₁ p₂ : Type*} (A₁₁ : Matrix p₁ k₁ ℝ) (A₁₂ : Matrix p₁ k₂ ℝ)
    (A₂₁ : Matrix p₂ k₁ ℝ) (A₂₂ : Matrix p₂ k₂ ℝ) (B₁₁ : Matrix k₁ l₁ ℝ)
    (B₁₂ : Matrix k₁ l₂ ℝ) (B₂₁ : Matrix k₂ l₁ ℝ) (B₂₂ : Matrix k₂ l₂ ℝ) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) :=
  fromBlocks_multiply _ _ _ _ _ _ _ _

/-- Hansen, §A.4, p. 960: a row of column blocks times a column of row blocks,
`[A₁ A₂][B₁; B₂] = A₁B₁ + A₂B₂`. -/
theorem part_fromCols_mul_fromRows {p q : Type*} (A₁ : Matrix p k₁ ℝ) (A₂ : Matrix p k₂ ℝ)
    (B₁ : Matrix k₁ q ℝ) (B₂ : Matrix k₂ q ℝ) :
    fromCols A₁ A₂ * fromRows B₁ B₂ = A₁ * B₁ + A₂ * B₂ :=
  fromCols_mul_fromRows A₁ A₂ B₁ B₂

/-- The push-through identity `A₁₁·₂⁻¹A₁₂A₂₂⁻¹ = A₁₁⁻¹A₁₂A₂₂·₁⁻¹`, where
`A₁₁·₂ = A₁₁ − A₁₂A₂₂⁻¹A₂₁` and `A₂₂·₁ = A₂₂ − A₂₁A₁₁⁻¹A₁₂` (Hansen, p. 962). -/
theorem part_push_12 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹ = A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ := by
  set S₁ := A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁
  set S₂ := A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂
  have u₁₁ : IsUnit A₁₁.det := isUnit_iff_ne_zero.mpr h₁₁
  have u₂₂ : IsUnit A₂₂.det := isUnit_iff_ne_zero.mpr h₂₂
  have u₁ : IsUnit S₁.det := isUnit_iff_ne_zero.mpr h₁₁₂
  have u₂ : IsUnit S₂.det := isUnit_iff_ne_zero.mpr h₂₂₁
  have key : S₁ * (A₁₁⁻¹ * A₁₂) = A₁₂ * A₂₂⁻¹ * S₂ := by
    simp only [S₁, S₂, Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    rw [mul_nonsing_inv A₁₁ u₁₁, Matrix.one_mul, Matrix.mul_assoc A₁₂ A₂₂⁻¹ A₂₂,
      nonsing_inv_mul A₂₂ u₂₂, Matrix.mul_one]
  calc S₁⁻¹ * A₁₂ * A₂₂⁻¹ = S₁⁻¹ * (A₁₂ * A₂₂⁻¹ * S₂) * S₂⁻¹ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv S₂ u₂, Matrix.mul_one]
    _ = S₁⁻¹ * (S₁ * (A₁₁⁻¹ * A₁₂)) * S₂⁻¹ := by rw [key]
    _ = A₁₁⁻¹ * A₁₂ * S₂⁻¹ := by
        rw [← Matrix.mul_assoc S₁⁻¹, nonsing_inv_mul S₁ u₁, Matrix.one_mul]

/-- The push-through identity `A₂₂·₁⁻¹A₂₁A₁₁⁻¹ = A₂₂⁻¹A₂₁A₁₁·₂⁻¹` (Hansen, p. 962). -/
theorem part_push_21 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹ = A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ :=
  part_push_12 A₂₂ A₂₁ A₁₂ A₁₁ h₂₂ h₁₁ h₂₂₁ h₁₁₂

/-- The two Mathlib forms of the partitioned inverse, written with `⁻¹`: the form built on the
Schur complement of `A₂₂` and the form built on the Schur complement of `A₁₁`. -/
theorem part_inv_two_forms [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        fromBlocks (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ (-((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹))
          (-(A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹))
          (A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹) ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
        fromBlocks (A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹))
          (-((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹)) (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ := by
  let i₁₁ : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ (isUnit_iff_ne_zero.mpr h₁₁)
  let i₂₂ : Invertible A₂₂ := invertibleOfIsUnitDet A₂₂ (isUnit_iff_ne_zero.mpr h₂₂)
  let i₁ : Invertible (A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁) :=
    invertibleOfIsUnitDet _ (by rw [invOf_eq_nonsing_inv]; exact isUnit_iff_ne_zero.mpr h₁₁₂)
  let i₂ : Invertible (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) :=
    invertibleOfIsUnitDet _ (by rw [invOf_eq_nonsing_inv]; exact isUnit_iff_ne_zero.mpr h₂₂₁)
  let iF : Invertible (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := fromBlocks₂₂Invertible A₁₁ A₁₂ A₂₁ A₂₂
  have f₂ := invOf_fromBlocks₂₂_eq A₁₁ A₁₂ A₂₁ A₂₂
  have f₁ := invOf_fromBlocks₁₁_eq A₁₁ A₁₂ A₂₁ A₂₂
  simp only [invOf_eq_nonsing_inv] at f₁ f₂
  exact ⟨f₂, f₁⟩

/-- Hansen, (A.3), p. 962: the partitioned inverse
`[A₁₁ A₁₂; A₂₁ A₂₂]⁻¹ = [A₁₁·₂⁻¹, −A₁₁·₂⁻¹A₁₂A₂₂⁻¹; −A₂₂·₁⁻¹A₂₁A₁₁⁻¹, A₂₂·₁⁻¹]` with
`A₁₁·₂ = A₁₁ − A₁₂A₂₂⁻¹A₂₁` and `A₂₂·₁ = A₂₂ − A₂₁A₁₁⁻¹A₁₂`, for nonsingular `A₁₁`, `A₂₂` and
Schur complements. -/
theorem eq_A_3 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹ =
      fromBlocks (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ (-((A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹))
        (-((A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹)) (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ := by
  obtain ⟨f₂, f₁⟩ := part_inv_two_forms A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  have e := fromBlocks_inj.mp (f₂.symm.trans f₁)
  rw [f₂, fromBlocks_inj]
  exact ⟨rfl, rfl, e.2.2.1, e.2.2.2⟩

/-- Hansen, §A.6, p. 962, first alternative form: `A¹¹ = A₁₁⁻¹ + A₁₁⁻¹A₁₂A₂₂·₁⁻¹A₂₁A₁₁⁻¹`, i.e.
`A₁₁·₂⁻¹ = A₁₁⁻¹ + A₁₁⁻¹A₁₂A₂₂·₁⁻¹A₂₁A₁₁⁻¹`. -/
theorem part_inv_alt_11 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ =
      A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ * A₂₁ * A₁₁⁻¹ := by
  obtain ⟨f₂, f₁⟩ := part_inv_two_forms A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  exact (fromBlocks_inj.mp (f₂.symm.trans f₁)).1

/-- Hansen, §A.6, p. 962, second alternative form:
`A₂₂·₁⁻¹ = A₂₂⁻¹ + A₂₂⁻¹A₂₁A₁₁·₂⁻¹A₁₂A₂₂⁻¹`. -/
theorem part_inv_alt_22 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ =
      A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ * A₁₂ * A₂₂⁻¹ := by
  obtain ⟨f₂, f₁⟩ := part_inv_two_forms A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  exact (fromBlocks_inj.mp (f₂.symm.trans f₁)).2.2.2.symm

/-- Hansen, §A.6, p. 962, third alternative form: `A¹² = −A₁₁⁻¹A₁₂A₂₂·₁⁻¹`. -/
theorem part_inv_alt_12 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₁₂ = -(A₁₁⁻¹ * A₁₂ * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹) := by
  rw [(part_inv_two_forms A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).2, toBlocks_fromBlocks₁₂]

/-- Hansen, §A.6, p. 962, fourth alternative form: `A²¹ = −A₂₂⁻¹A₂₁A₁₁·₂⁻¹`. -/
theorem part_inv_alt_21 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂ : A₂₂.det ≠ 0) (h₁₁₂ : (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₂₁ = -(A₂₂⁻¹ * A₂₁ * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹) := by
  rw [(part_inv_two_forms A₁₁ A₁₂ A₂₁ A₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).1, toBlocks_fromBlocks₂₁]

/-- Hayashi, (A.10), as used on pp. 73 and 174: the lower-right block of the inverse of a
partitioned matrix is the inverse of the Schur complement of the upper-left block,
`((A)⁻¹)₂₂ = (A₂₂ − A₂₁A₁₁⁻¹A₁₂)⁻¹`; only `A₁₁` and the Schur complement need be nonsingular. -/
theorem part_inv_block_22 [DecidableEq k₁] [DecidableEq k₂] (A₁₁ : Matrix k₁ k₁ ℝ)
    (A₁₂ : Matrix k₁ k₂ ℝ) (A₂₁ : Matrix k₂ k₁ ℝ) (A₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : A₁₁.det ≠ 0)
    (h₂₂₁ : (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₂₂ = (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ := by
  let i₁₁ : Invertible A₁₁ := invertibleOfIsUnitDet A₁₁ (isUnit_iff_ne_zero.mpr h₁₁)
  let i₂ : Invertible (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) :=
    invertibleOfIsUnitDet _ (by rw [invOf_eq_nonsing_inv]; exact isUnit_iff_ne_zero.mpr h₂₂₁)
  let iF : Invertible (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := fromBlocks₁₁Invertible A₁₁ A₁₂ A₂₁ A₂₂
  have f₁ := invOf_fromBlocks₁₁_eq A₁₁ A₁₂ A₂₁ A₂₂
  simp only [invOf_eq_nonsing_inv] at f₁
  rw [f₁, toBlocks_fromBlocks₂₂]

/-- Hayashi, (A.10), as used on p. 171: the bordered inverse
`[1 μ'; μ Q]⁻¹ = [1 + μ'V⁻¹μ, −μ'V⁻¹; −V⁻¹μ, V⁻¹]` with `V = Q − μμ'` nonsingular (Hayashi's
`E(xx')⁻¹` for `x = (1, x̃')'`, `μ = E(x̃)`, `V = Var(x̃)`). -/
theorem part_bordered_inv [DecidableEq k₂] (μ : k₂ → ℝ) (Q : Matrix k₂ k₂ ℝ)
    (hV : (Q - vecMulVec μ μ).det ≠ 0) :
    (fromBlocks (1 : Matrix Unit Unit ℝ) (replicateRow Unit μ) (replicateCol Unit μ) Q)⁻¹ =
      fromBlocks (1 + replicateRow Unit μ * (Q - vecMulVec μ μ)⁻¹ * replicateCol Unit μ)
        (-(replicateRow Unit μ * (Q - vecMulVec μ μ)⁻¹))
        (-((Q - vecMulVec μ μ)⁻¹ * replicateCol Unit μ)) (Q - vecMulVec μ μ)⁻¹ := by
  have hcr : replicateCol Unit μ * (1 : Matrix Unit Unit ℝ)⁻¹ * replicateRow Unit μ =
      vecMulVec μ μ := by
    rw [inv_one, Matrix.mul_one, vecMulVec_eq Unit]
  let i₁₁ : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  let i₂ : Invertible (Q - replicateCol Unit μ * ⅟(1 : Matrix Unit Unit ℝ) *
      replicateRow Unit μ) :=
    invertibleOfIsUnitDet _ (by
      rw [invOf_eq_nonsing_inv, hcr]; exact isUnit_iff_ne_zero.mpr hV)
  let iF := fromBlocks₁₁Invertible (1 : Matrix Unit Unit ℝ) (replicateRow Unit μ)
    (replicateCol Unit μ) Q
  have f₁ := invOf_fromBlocks₁₁_eq (1 : Matrix Unit Unit ℝ) (replicateRow Unit μ)
    (replicateCol Unit μ) Q
  simp only [invOf_eq_nonsing_inv, inv_one, Matrix.one_mul, Matrix.mul_one] at f₁
  rw [vecMulVec_eq Unit]
  exact f₁

/-! ### M × M partitioned matrices (Hayashi, Appendix A) -/

variable {ι : Type*} [Fintype ι] {κ μ ν : ι → Type*} [∀ m, Fintype (κ m)]
  [∀ m, Fintype (μ m)] [∀ m, Fintype (ν m)]

/-- The `(m, h)` block `Wₘₕ` of a matrix indexed by `Σ`-types (Hayashi's partitioned matrices,
whose `(m, h)` block is `Kₘ × Lₕ`). -/
def partBlock (W : Matrix (Σ m, κ m) (Σ h, μ h) ℝ) (m h : ι) : Matrix (κ m) (μ h) ℝ :=
  fun i j => W ⟨m, i⟩ ⟨h, j⟩

/-- The `m`-th block of a stacked vector `v = (v₁', …, v_M')'`. -/
def partVec (v : (Σ m, κ m) → ℝ) (m : ι) : κ m → ℝ := fun i => v ⟨m, i⟩

omit [∀ m, Fintype (κ m)] [∀ m, Fintype (ν m)] in
/-- Hayashi, (A.4), as used on p. 263: the product of partitioned matrices is computed
blockwise, `(AB)ₘₕ = ∑ₗ AₘₗBₗₕ`. -/
theorem part_block_mul (A : Matrix (Σ m, κ m) (Σ l, μ l) ℝ) (B : Matrix (Σ l, μ l) (Σ h, ν h) ℝ)
    (m h : ι) : partBlock (A * B) m h = ∑ l, partBlock A m l * partBlock B l h := by
  ext i j
  simp only [partBlock, mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_sigma]

omit [∀ m, Fintype (κ m)] in
/-- Hayashi, (A.4), as used on p. 263 for (4.1.8): a partitioned matrix times a stacked vector
is computed blockwise, `(Av)ₘ = ∑ₕ Aₘₕvₕ`. -/
theorem part_mulVec_block (A : Matrix (Σ m, κ m) (Σ h, μ h) ℝ) (v : (Σ h, μ h) → ℝ) (m : ι) :
    partVec (A *ᵥ v) m = ∑ h, partBlock A m h *ᵥ partVec v h := by
  ext i
  simp only [partVec, partBlock, mulVec, dotProduct, Finset.sum_apply]
  rw [Fintype.sum_sigma]

variable [DecidableEq ι]

omit [Fintype ι] [∀ m, Fintype (κ m)] [∀ m, Fintype (μ m)] in
/-- The diagonal blocks of a block-diagonal matrix are its blocks. -/
theorem part_block_blockDiagonal_self (A : ∀ m, Matrix (κ m) (μ m) ℝ) (m : ι) :
    partBlock (blockDiagonal' A) m m = A m := by
  ext i j
  simp [partBlock]

omit [Fintype ι] [∀ m, Fintype (κ m)] [∀ m, Fintype (μ m)] in
/-- The off-diagonal blocks of a block-diagonal matrix are zero. -/
theorem part_block_blockDiagonal_ne (A : ∀ m, Matrix (κ m) (μ m) ℝ) {m h : ι} (hmh : m ≠ h) :
    partBlock (blockDiagonal' A) m h = 0 := by
  ext i j
  simp [partBlock, blockDiagonal'_apply_ne _ _ _ hmh]

omit [∀ m, Fintype (κ m)] in
/-- Hayashi, (A.4), as used on p. 263: a block-diagonal matrix times a stacked vector is the
stack of the blockwise products, `diag(Aₘ)(v₁; …; v_M) = (A₁v₁; …; A_Mv_M)`. -/
theorem part_blockDiagonal_mulVec (A : ∀ m, Matrix (κ m) (μ m) ℝ) (v : (Σ h, μ h) → ℝ)
    (m : ι) : partVec (blockDiagonal' A *ᵥ v) m = A m *ᵥ partVec v m := by
  rw [part_mulVec_block, Finset.sum_eq_single m]
  · rw [part_block_blockDiagonal_self]
  · intro h _ hm
    rw [part_block_blockDiagonal_ne _ (Ne.symm hm), zero_mulVec]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

omit [∀ m, Fintype (κ m)] [∀ m, Fintype (ν m)] in
/-- Hayashi, (A.5), as used on p. 271: the product of block-diagonal matrices is block diagonal
with the blockwise products, and the transpose of a block-diagonal matrix is block diagonal. -/
theorem part_blockDiagonal_mul (A : ∀ m, Matrix (κ m) (μ m) ℝ) (B : ∀ m, Matrix (μ m) (ν m) ℝ) :
    blockDiagonal' A * blockDiagonal' B = blockDiagonal' (fun m => A m * B m) ∧
      (blockDiagonal' A)ᵀ = blockDiagonal' (fun m => (A m)ᵀ) :=
  ⟨(blockDiagonal'_mul A B).symm, blockDiagonal'_transpose A⟩

omit [∀ m, Fintype (κ m)] in
/-- Hayashi, (A.6)–(A.7), as used on pp. 267, 278 and 315: for block-diagonal `A`, `B` and
partitioned `W`, the `(m, h)` block of `A W B` is `Aₘ Wₘₕ Bₕ`. -/
theorem part_block_diag_mul_diag {ρ : ι → Type*}
    (A : ∀ m, Matrix (κ m) (μ m) ℝ) (W : Matrix (Σ m, μ m) (Σ h, ν h) ℝ)
    (B : ∀ h, Matrix (ν h) (ρ h) ℝ) (m h : ι) :
    partBlock (blockDiagonal' A * W * blockDiagonal' B) m h = A m * partBlock W m h * B h := by
  rw [part_block_mul, Finset.sum_eq_single h]
  · rw [part_block_mul, Finset.sum_eq_single m]
    · rw [part_block_blockDiagonal_self, part_block_blockDiagonal_self]
    · intro l _ hl
      rw [part_block_blockDiagonal_ne _ (Ne.symm hl), Matrix.zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  · intro l _ hl
    rw [part_block_blockDiagonal_ne _ hl, Matrix.mul_zero]
  · intro hh
    exact absurd (Finset.mem_univ h) hh

/-- Hayashi, (A.9), as used on pp. 79 and 271: the inverse of a block-diagonal matrix with
nonsingular blocks is block diagonal with the inverse blocks. -/
theorem part_blockDiagonal_inv [∀ m, DecidableEq (κ m)] (A : ∀ m, Matrix (κ m) (κ m) ℝ)
    (hA : ∀ m, (A m).det ≠ 0) : (blockDiagonal' A)⁻¹ = blockDiagonal' (fun m => (A m)⁻¹) := by
  apply inv_eq_right_inv
  rw [← blockDiagonal'_mul]
  have : (fun m => A m * (A m)⁻¹) = (1 : ∀ m, Matrix (κ m) (κ m) ℝ) := by
    funext m
    exact mul_nonsing_inv (A m) (isUnit_iff_ne_zero.mpr (hA m))
  rw [this, blockDiagonal'_one]

omit [DecidableEq ι] in
/-- Hayashi, (A.8), as used on pp. 288–289: for row-stacked `A = [A₁; …; A_M]`,
`B = [B₁; …; B_M]` and partitioned `W`, `A' W B = ∑ₘ ∑ₕ Aₘ' Wₘₕ Bₕ`. -/
theorem part_stacked_transpose_mul {p q : Type*}
    (A : Matrix (Σ m, κ m) p ℝ) (W : Matrix (Σ m, κ m) (Σ h, μ h) ℝ) (B : Matrix (Σ h, μ h) q ℝ) :
    Aᵀ * W * B = ∑ m, ∑ h, (Matrix.of fun (i : κ m) (j : p) => A ⟨m, i⟩ j)ᵀ *
      partBlock W m h * (Matrix.of fun (i : μ h) (j : q) => B ⟨h, i⟩ j) := by
  ext a b
  simp only [mul_apply, Matrix.sum_apply, transpose_apply, of_apply, partBlock,
    Fintype.sum_sigma, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Eigenvalues, the spectral decomposition, and positive definite matrices

Hansen (2022), §§A.9–A.10 and A.12, pp. 964–966: the characteristic equation, Theorem A.2
(properties of eigenvalues), Theorem A.3 (spectral decomposition), the spectral form of `A⁻¹`,
Theorem A.4 (positive semi-definite matrices, parts 1–6; part 7 is in `MoorePenrose`), and
singular values.

The spectral API used by the later modules is set up here for a real symmetric
(`IsHermitian`) matrix `A`:
* `eigenH hA`, the orthonormal matrix `H` whose columns are eigenvectors, with
  `H'H = HH' = I` (`eigen_H_orthonormal`) and `A = HΛH'` (`theorem_A_3`);
* the quadratic form in the eigenbasis, `x'Ax = ∑ᵢ λᵢ (H'x)ᵢ²` and `x'x = ∑ᵢ (H'x)ᵢ²`
  (`eigen_quadForm`, `eigen_dotProduct_self`);
* ordered eigenvalues `λ₁ ≥ ⋯ ≥ λₖ` are Mathlib's `eigenvalues₀`, attached to the index
  `eigenIdx` (`eigen_eigenvalues_eigenIdx`).

For a general (non-symmetric) real matrix the eigenvalues are the complex roots of the
characteristic polynomial; Theorem A.2 is stated with the roots of the characteristic polynomial
over `ℂ` (parts 1–3), with root multiplicities over any field for part 4 (`AB` and `BA` may be
rectangular products), and as equality of characteristic polynomials for part 5. For real symmetric
`A` every root is real (`eigen_roots_real`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix Polynomial

variable {k : Type*} [Fintype k] [DecidableEq k]

/-! ### The characteristic equation and Theorem A.2 -/

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §A.9, p. 964: `μ` solves the characteristic equation `det(μI − A) = 0` exactly when
there is a nonzero `h` with `Ah = hμ` (over any field, in particular `ℂ`). -/
theorem eigen_det_eq_zero_iff {K : Type*} [Field K] [Fintype k] [DecidableEq k]
    (A : Matrix k k K) (μ : K) : (μ • (1 : Matrix k k K) - A).det = 0 ↔
      ∃ h : k → K, h ≠ 0 ∧ A *ᵥ h = μ • h := by
  rw [← exists_mulVec_eq_zero_iff]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- The complexification of a real matrix. -/
noncomputable abbrev eigenC {r s : Type*} (A : Matrix r s ℝ) : Matrix r s ℂ :=
  A.map (algebraMap ℝ ℂ)

/-- **Theorem A.2.1** (Hansen, p. 964): `det A = ∏ᵢ λᵢ`, the product of the (complex) roots of
the characteristic polynomial, with multiplicity. -/
theorem theorem_A_2_1 (A : Matrix k k ℝ) :
    ((A.det : ℝ) : ℂ) = (eigenC A).charpoly.roots.prod := by
  rw [← det_eq_prod_roots_charpoly]
  exact (RingHom.map_det (algebraMap ℝ ℂ) A)

/-- **Theorem A.2.2** (Hansen, p. 964): `tr A = ∑ᵢ λᵢ`. -/
theorem theorem_A_2_2 (A : Matrix k k ℝ) :
    ((A.trace : ℝ) : ℂ) = (eigenC A).charpoly.roots.sum := by
  rw [← trace_eq_sum_roots_charpoly]
  exact (AddMonoidHom.map_trace (algebraMap ℝ ℂ).toAddMonoidHom A)

/-- **Theorem A.2.3** (Hansen, p. 964): `A` is nonsingular if and only if all its eigenvalues are
nonzero. -/
theorem theorem_A_2_3 (A : Matrix k k ℝ) :
    A.det ≠ 0 ↔ ∀ μ ∈ (eigenC A).charpoly.roots, μ ≠ 0 := by
  rw [Ne, ← Complex.ofReal_eq_zero, theorem_A_2_1, Multiset.prod_eq_zero_iff]
  constructor
  · intro h μ hμ e
    exact h (e ▸ hμ)
  · intro h h0
    exact h 0 h0 rfl

omit [Fintype k] [DecidableEq k] in
/-- **Theorem A.2.4** (Hansen, p. 964): the nonzero eigenvalues of `AB` and `BA` are identical,
with multiplicity, for `k × r` `A` and `r × k` `B` (over any field, e.g. `ℝ` or `ℂ`). -/
theorem theorem_A_2_4 {K : Type*} [Field K] [DecidableEq K] [Fintype k] [DecidableEq k]
    {r : Type*} [Fintype r] [DecidableEq r] (A : Matrix k r K) (B : Matrix r k K) (μ : K)
    (hμ : μ ≠ 0) :
    (A * B).charpoly.roots.count μ = (B * A).charpoly.roots.count μ := by
  have h := charpoly_mul_comm' A B
  have hX : ∀ n : ℕ, rootMultiplicity μ ((X : K[X]) ^ n) = 0 := by
    intro n
    exact rootMultiplicity_eq_zero (by simp [hμ])
  have hm := congrArg (rootMultiplicity μ) h
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    hX, hX, zero_add, zero_add] at hm
  rw [count_roots, count_roots, hm]

/-- **Theorem A.2.5** (Hansen, p. 964): if `B` is nonsingular, `A` and `B⁻¹AB` have the same
characteristic polynomial, hence the same eigenvalues. -/
theorem theorem_A_2_5 (A B : Matrix k k ℝ) (hB : B.det ≠ 0) :
    (B⁻¹ * A * B).charpoly = A.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
    Matrix.one_mul]

/-- **Theorem A.2.6** (Hansen, p. 964): if `Ah = hλ` then `(I − A)h = h(1 − λ)`. -/
theorem theorem_A_2_6 (A : Matrix k k ℝ) (h : k → ℝ) (μ : ℝ) (hA : A *ᵥ h = μ • h) :
    (1 - A) *ᵥ h = (1 - μ) • h := by
  rw [sub_mulVec, one_mulVec, hA, sub_smul, one_smul]

/-! ### Real symmetric matrices: the spectral decomposition -/

/-- Hansen, §A.9, p. 965: the eigenvector matrix `H = [h₁ ⋯ hₖ]` of a real symmetric `A`. -/
noncomputable def eigenH {A : Matrix k k ℝ} (hA : A.IsHermitian) : Matrix k k ℝ :=
  (hA.eigenvectorUnitary : Matrix k k ℝ)

/-- Hansen, §A.9, p. 965: the eigenvector matrix of a real symmetric matrix is orthonormal,
`H'H = Iₖ` and `HH' = Iₖ`. -/
theorem eigen_H_orthonormal {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    (eigenH hA)ᵀ * eigenH hA = 1 ∧ eigenH hA * (eigenH hA)ᵀ = 1 := by
  have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    at h1 h2
  exact ⟨h1, h2⟩

/-- The `j`-th column of `H` is an eigenvector: `A hⱼ = λⱼ hⱼ`. -/
theorem eigen_mulVec_col {A : Matrix k k ℝ} (hA : A.IsHermitian) (j : k) :
    A *ᵥ (fun i => eigenH hA i j) = hA.eigenvalues j • (fun i => eigenH hA i j) := by
  have := hA.mulVec_eigenvectorBasis j
  simpa [eigenH] using this

/-- **Theorem A.3** (Hansen, p. 965), the spectral decomposition: a real symmetric `A` equals
`HΛH'` with `H'H = Iₖ` and `Λ` the diagonal matrix of its (real) eigenvalues. -/
theorem theorem_A_3 {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    A = eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ ∧ (eigenH hA)ᵀ * eigenH hA = 1 := by
  refine ⟨?_, (eigen_H_orthonormal hA).1⟩
  conv_lhs => rw [hA.spectral_theorem]
  simp [eigenH, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- Hansen, §A.9, p. 965: the spectral decomposition written as `H'AH = Λ`. -/
theorem eigen_HtAH {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    (eigenH hA)ᵀ * A * eigenH hA = diagonal hA.eigenvalues := by
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hA
  calc (eigenH hA)ᵀ * A * eigenH hA
      = (eigenH hA)ᵀ * (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ) * eigenH hA := by
        rw [← (theorem_A_3 hA).1]
    _ = diagonal hA.eigenvalues := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (eigenH hA)ᵀ (eigenH hA), h₁, Matrix.one_mul, Matrix.mul_one]

/-- The quadratic form in the eigenbasis: `x'Ax = ∑ᵢ λᵢ (H'x)ᵢ²`. -/
theorem eigen_quadForm {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i * ((eigenH hA)ᵀ *ᵥ x) i ^ 2 := by
  conv_lhs => rw [(theorem_A_3 hA).1]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Parseval in the eigenbasis: `x'x = ∑ᵢ (H'x)ᵢ²`. -/
theorem eigen_dotProduct_self {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) :
    x ⬝ᵥ x = ∑ i, ((eigenH hA)ᵀ *ᵥ x) i ^ 2 := by
  have hH := eigen_H_orthonormal hA
  calc x ⬝ᵥ x = x ⬝ᵥ ((eigenH hA * (eigenH hA)ᵀ) *ᵥ x) := by rw [hH.2, one_mulVec]
    _ = ((eigenH hA)ᵀ *ᵥ x) ⬝ᵥ ((eigenH hA)ᵀ *ᵥ x) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ i, ((eigenH hA)ᵀ *ᵥ x) i ^ 2 := by simp only [dotProduct, sq]

/-! ### Ordered eigenvalues and eigenvectors -/

/-- The ordering bijection: `eigenIdx k j` is the index of the `(j+1)`-th largest eigenvalue
(Mathlib's `eigenvalues₀` lists the eigenvalues in decreasing order). -/
noncomputable def eigenIdx (k : Type*) [Fintype k] : Fin (Fintype.card k) ≃ k :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- `λ_{eigenIdx j} = λ₍ⱼ₎`, the `j`-th ordered eigenvalue; the ordered eigenvalues decrease. -/
theorem eigen_eigenvalues_eigenIdx {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card k)) :
    hA.eigenvalues (eigenIdx k j) = hA.eigenvalues₀ j ∧ Antitone hA.eigenvalues₀ := by
  refine ⟨?_, hA.eigenvalues₀_antitone⟩
  simp [IsHermitian.eigenvalues, eigenIdx]

/-- The ordered eigenvector `hⱼ` (the column of `H` for the `j`-th largest eigenvalue). -/
noncomputable def eigenVec {A : Matrix k k ℝ} (hA : A.IsHermitian) (j : Fin (Fintype.card k)) :
    k → ℝ :=
  fun i => eigenH hA i (eigenIdx k j)

/-- `A hⱼ = λ₍ⱼ₎ hⱼ`. -/
theorem eigen_eigenVec_mulVec {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card k)) : A *ᵥ eigenVec hA j = hA.eigenvalues₀ j • eigenVec hA j := by
  unfold eigenVec
  rw [eigen_mulVec_col, (eigen_eigenvalues_eigenIdx hA j).1]

/-- The columns of `H` are orthonormal: `hₐ'h_b = δₐ_b`. -/
theorem eigen_col_dotProduct {A : Matrix k k ℝ} (hA : A.IsHermitian) (a b : k) :
    (fun i => eigenH hA i a) ⬝ᵥ (fun i => eigenH hA i b) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (eigen_H_orthonormal hA).1 a) b
  rw [mul_apply, one_apply] at h
  rw [← h]
  rfl

/-- The ordered eigenvectors are orthonormal. -/
theorem eigen_eigenVec_dotProduct {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (i j : Fin (Fintype.card k)) :
    eigenVec hA i ⬝ᵥ eigenVec hA j = if i = j then 1 else 0 := by
  unfold eigenVec
  rw [eigen_col_dotProduct]
  simp only [(eigenIdx k).injective.eq_iff]

/-- Hansen, §A.9, p. 964: a normalised eigenvector `h` (`h'h = 1`) satisfies `λ = h'Ah`. -/
theorem eigen_eigenVec_quad {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (j : Fin (Fintype.card k)) : eigenVec hA j ⬝ᵥ (A *ᵥ eigenVec hA j) = hA.eigenvalues₀ j := by
  rw [eigen_eigenVec_mulVec, dotProduct_smul, eigen_eigenVec_dotProduct]
  simp

/-- Hansen, §A.9, p. 965: the eigenvalues of a real symmetric matrix are real — every complex root
of its characteristic polynomial is real. -/
theorem eigen_roots_real {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    ∀ μ ∈ (eigenC A).charpoly.roots, μ.im = 0 := by
  have hAc : (eigenC A).IsHermitian := by
    rw [IsHermitian] at hA ⊢
    rw [eigenC, ← conjTranspose_map _ (fun x => by simp), hA]
  intro μ hμ
  rw [hAc.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hμ
  obtain ⟨i, -, rfl⟩ := hμ
  simp

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Idempotent matrices, projections and annihilators

Hansen (2022), §A.11, pp. 965–966, and the projection–annihilator API for an `n × k` data matrix
`X` of full column rank used throughout both books (Hansen Ch 3, Hayashi Ch 1).

From §A.11: the example `[1/2 −1/2; −1/2 1/2]`; the scalar case; for symmetric idempotent `A`
the eigenvalues are `0` or `1` (`idem_eigenvalues`), the spectral form (A.4) (`eq_A_4`),
`tr A = rank A` (`idem_rank_eq_trace`), `A ≥ 0`; `I − A` is idempotent; and (A.5)–(A.6).

Correction: (A.5)–(A.6) (`c'Ac ≤ c'c`, `c'(I − A)c ≤ c'c`) are stated for every idempotent `A`
and proved by "idempotent ⇒ positive semi-definite"; both need `A` symmetric. The corrected
statements are `eq_A_5`, `eq_A_6`; `eq_A_5_printed_false` and `eq_A_6_printed_false` give the
counterexample `A = [1 5; 0 0]`.

Projection API (for `X` with `X'X` nonsingular, equivalently rank `X` = `k`,
`idem_gram_det_ne_zero_iff`): `projMat X = X(X'X)⁻¹X'` and `annMat X = I − projMat X` are
symmetric and idempotent, `PX = X`, `MX = 0`, `PM = 0`, `tr P = k`, `tr M = n − k`,
`rank P = k`, `rank M = n − k`, eigenvalues in `{0, 1}`, both are positive semi-definite,
`y'y = y'Py + y'My`, `X'My = 0`, and `P` is unchanged by a nonsingular reparametrisation
`X ↦ XG`. Hayashi's (A.10) use on p. 73 (Frisch–Waugh): the lower-right block of `(X'X)⁻¹` for
`X = [X₁ X₂]` is `(X₂'M₁X₂)⁻¹` (`idem_fwl_inv_block`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### §A.11 Idempotent matrices -/

/-- Hansen, §A.11, p. 965: the matrix `[1/2 −1/2; −1/2 1/2]` is idempotent. -/
theorem idem_example : (!![1/2, -1/2; -1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![1/2, -1/2; -1/2, 1/2] = !![1/2, -1/2; -1/2, 1/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Hansen, §A.11, p. 965: when `k = 1` the only idempotent numbers are `0` and `1`. -/
theorem idem_scalar (a : ℝ) : a * a = a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have : a * (a - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> simp

omit [Fintype n] [DecidableEq n] in
/-- Hansen, §A.11, p. 966: if `A` is idempotent then so is `I − A` (no symmetry needed). -/
theorem idem_one_sub [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A * A = A) :
    (1 - A) * (1 - A) = 1 - A := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hA, sub_self, sub_zero]

/-- Hansen, §A.11, p. 966: the eigenvalues of a symmetric idempotent matrix are `0` or `1`. -/
theorem idem_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) (i : n) :
    hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1 := by
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hA
  have hD := eigen_HtAH hA
  have hDD : diagonal hA.eigenvalues * diagonal hA.eigenvalues = diagonal hA.eigenvalues := by
    rw [← hD]
    calc (eigenH hA)ᵀ * A * eigenH hA * ((eigenH hA)ᵀ * A * eigenH hA)
        = (eigenH hA)ᵀ * A * (eigenH hA * (eigenH hA)ᵀ) * A * eigenH hA := by
          simp only [Matrix.mul_assoc]
      _ = (eigenH hA)ᵀ * A * eigenH hA := by
          rw [h₂, Matrix.mul_one, Matrix.mul_assoc ((eigenH hA)ᵀ) A A, hAA]
  rw [diagonal_mul_diagonal] at hDD
  have := congrFun (congrFun hDD i) i
  simp only [diagonal_apply_eq] at this
  exact (idem_scalar _).mp this

/-- Hansen, §A.11, p. 966, the trace and rank of a symmetric idempotent matrix are equal:
`rank A = tr A`, and both equal the number of unit eigenvalues. -/
theorem idem_rank_eq_trace {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) :
    (A.rank : ℝ) = A.trace ∧ A.rank = Fintype.card {i // hA.eigenvalues i = 1} := by
  have hcard : A.rank = Fintype.card {i // hA.eigenvalues i = 1} := by
    rw [hA.rank_eq_card_non_zero_eigs]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rcases idem_eigenvalues hA hAA i with h | h <;> simp [h])
  refine ⟨?_, hcard⟩
  rw [hA.trace_eq_sum_eigenvalues, hcard, Fintype.card_subtype]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases idem_eigenvalues hA hAA i with h | h <;> simp [h]

/-- Hansen, (A.4), p. 966: a symmetric idempotent matrix of rank `r` has the spectral form
`A = HΛH'` with `H'H = I`, every eigenvalue `0` or `1`, and exactly `r` of them equal to `1`
(the book's `Λ = diag(Iᵣ, 0)` after ordering). -/
theorem eq_A_4 {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) :
    A = eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ ∧ (eigenH hA)ᵀ * eigenH hA = 1 ∧
      (∀ i, hA.eigenvalues i = 0 ∨ hA.eigenvalues i = 1) ∧
      Fintype.card {i // hA.eigenvalues i = 1} = A.rank :=
  ⟨(theorem_A_3 hA).1, (theorem_A_3 hA).2, idem_eigenvalues hA hAA,
    (idem_rank_eq_trace hA hAA).2.symm⟩

omit [DecidableEq n] in
/-- Hansen, §A.11, p. 966: a symmetric idempotent matrix is positive semi-definite;
indeed `c'Ac = (Ac)'(Ac)`. -/
theorem idem_posSemidef {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) :
    A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  have hsymm : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have : star x ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [star_trivial]
    conv_lhs => rw [← hAA, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm]
  rw [this]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

omit [DecidableEq n] in
/-- Hansen, (A.5), p. 966, corrected: for a **symmetric** idempotent `A`, `c'Ac ≤ c'c`. -/
theorem eq_A_5 {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) (c : n → ℝ) :
    c ⬝ᵥ (A *ᵥ c) ≤ c ⬝ᵥ c := by
  classical
  have hI : (1 - A).IsHermitian := isHermitian_one.sub hA
  have h := (idem_posSemidef hI (idem_one_sub A hAA)).dotProduct_mulVec_nonneg c
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h
  linarith

/-- Hansen, (A.6), p. 966, corrected: for a **symmetric** idempotent `A`, `c'(I − A)c ≤ c'c`. -/
theorem eq_A_6 {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) (c : n → ℝ) :
    c ⬝ᵥ ((1 - A) *ᵥ c) ≤ c ⬝ᵥ c := by
  have h := (idem_posSemidef hA hAA).dotProduct_mulVec_nonneg c
  rw [star_trivial] at h
  rw [sub_mulVec, one_mulVec, dotProduct_sub]
  linarith

/-- Hansen, (A.5), p. 966, as printed (every idempotent `A`) is false: `A = [1 5; 0 0]` is
idempotent and `c = (1, 1)` gives `c'Ac = 6 > 2 = c'c`. -/
theorem eq_A_5_printed_false :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A * A = A → ∀ c : Fin 2 → ℝ, c ⬝ᵥ (A *ᵥ c) ≤ c ⬝ᵥ c := by
  intro h
  have hid : (!![1, 5; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 5; 0, 0] = !![1, 5; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  have := h _ hid ![1, 1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at this

/-- Hansen, (A.6), p. 966, as printed (every idempotent `A`) is false: for `A = [1 5; 0 0]` and
`c = (1, −1)`, `c'(I − A)c = 6 > 2 = c'c`. -/
theorem eq_A_6_printed_false :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), A * A = A →
      ∀ c : Fin 2 → ℝ, c ⬝ᵥ ((1 - A) *ᵥ c) ≤ c ⬝ᵥ c := by
  intro h
  have hid : (!![1, 5; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 5; 0, 0] = !![1, 5; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  have := h _ hid ![1, -1]
  simp [dotProduct, mulVec, Fin.sum_univ_two] at this

/-! ### The projection and the annihilator of a data matrix -/

/-- The projection matrix `P = X(X'X)⁻¹X'` of an `n × k` data matrix `X`. -/
noncomputable def projMat (X : Matrix n k ℝ) : Matrix n n ℝ := X * (Xᵀ * X)⁻¹ * Xᵀ

/-- The annihilator matrix `M = Iₙ − X(X'X)⁻¹X'`. -/
noncomputable def annMat (X : Matrix n k ℝ) : Matrix n n ℝ := 1 - projMat X

omit [DecidableEq n] in
/-- `X'X` is nonsingular exactly when `X` has full column rank `k`. -/
theorem idem_gram_det_ne_zero_iff (X : Matrix n k ℝ) :
    (Xᵀ * X).det ≠ 0 ↔ X.rank = Fintype.card k := by
  rw [← basic_rank_eq_card_iff, rank_transpose_mul_self]

omit [DecidableEq n] in
/-- `P` is symmetric. -/
theorem idem_projMat_transpose (X : Matrix n k ℝ) : (projMat X)ᵀ = projMat X := by
  simp only [projMat, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    Matrix.mul_assoc]

omit [DecidableEq n] in
/-- `P` is symmetric (as `IsHermitian`). -/
theorem idem_projMat_isHermitian (X : Matrix n k ℝ) : (projMat X).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, idem_projMat_transpose]

omit [DecidableEq n] in
/-- `PX = X`. -/
theorem idem_projMat_mul_self (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    projMat X * X = X := by
  rw [projMat, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX),
    Matrix.mul_one]

omit [DecidableEq n] in
/-- `P` is idempotent. -/
theorem idem_projMat_idempotent (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    projMat X * projMat X = projMat X := by
  simp only [projMat, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ X, ← Matrix.mul_assoc (Xᵀ * X)⁻¹ (Xᵀ * X),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]

/-- `M` is symmetric. -/
theorem idem_annMat_transpose (X : Matrix n k ℝ) : (annMat X)ᵀ = annMat X := by
  rw [annMat, transpose_sub, transpose_one, idem_projMat_transpose]

/-- `M` is symmetric (as `IsHermitian`). -/
theorem idem_annMat_isHermitian (X : Matrix n k ℝ) : (annMat X).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, idem_annMat_transpose]

/-- `M` is idempotent. -/
theorem idem_annMat_idempotent (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    annMat X * annMat X = annMat X :=
  idem_one_sub _ (idem_projMat_idempotent X hX)

/-- `MX = 0`. -/
theorem idem_annMat_mul_self (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    annMat X * X = 0 := by
  rw [annMat, Matrix.sub_mul, Matrix.one_mul, idem_projMat_mul_self X hX, sub_self]

/-- `X'M = 0`. -/
theorem idem_transpose_mul_annMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    Xᵀ * annMat X = 0 := by
  rw [← transpose_transpose (Xᵀ * annMat X), transpose_mul, idem_annMat_transpose,
    transpose_transpose, idem_annMat_mul_self X hX, transpose_zero]

/-- `PM = MP = 0`. -/
theorem idem_projMat_mul_annMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    projMat X * annMat X = 0 ∧ annMat X * projMat X = 0 := by
  constructor
  · rw [annMat, Matrix.mul_sub, Matrix.mul_one, idem_projMat_idempotent X hX, sub_self]
  · rw [annMat, Matrix.sub_mul, Matrix.one_mul, idem_projMat_idempotent X hX, sub_self]

omit [DecidableEq n] in
/-- `tr P = k`. -/
theorem idem_trace_projMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (projMat X).trace = Fintype.card k := by
  rw [projMat, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
  simp

/-- `tr M = n − k`. -/
theorem idem_trace_annMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (annMat X).trace = Fintype.card n - Fintype.card k := by
  rw [annMat, trace_sub, idem_trace_projMat X hX, trace_one]

omit [DecidableEq n] in
/-- `rank P = k`. -/
theorem idem_rank_projMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (projMat X).rank = Fintype.card k := by
  classical
  have h := (idem_rank_eq_trace (idem_projMat_isHermitian X) (idem_projMat_idempotent X hX)).1
  rw [idem_trace_projMat X hX] at h
  exact_mod_cast h

/-- `rank M = n − k`. -/
theorem idem_rank_annMat (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    ((annMat X).rank : ℝ) = Fintype.card n - Fintype.card k := by
  rw [(idem_rank_eq_trace (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX)).1,
    idem_trace_annMat X hX]

/-- The eigenvalues of `P` and of `M` lie in `{0, 1}`. -/
theorem idem_projMat_annMat_eigenvalues (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    ((idem_projMat_isHermitian X).eigenvalues i = 0 ∨
        (idem_projMat_isHermitian X).eigenvalues i = 1) ∧
      ((idem_annMat_isHermitian X).eigenvalues i = 0 ∨
        (idem_annMat_isHermitian X).eigenvalues i = 1) :=
  ⟨idem_eigenvalues (idem_projMat_isHermitian X) (idem_projMat_idempotent X hX) i,
    idem_eigenvalues (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX) i⟩

/-- `P ≥ 0` and `M ≥ 0`. -/
theorem idem_projMat_annMat_posSemidef (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (projMat X).PosSemidef ∧ (annMat X).PosSemidef :=
  ⟨idem_posSemidef (idem_projMat_isHermitian X) (idem_projMat_idempotent X hX),
    idem_posSemidef (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX)⟩

/-- The fitted values: `Py = Xb` with `b = (X'X)⁻¹X'y`, and the residual `My = y − Xb`
satisfies the normal equations `X'(My) = 0`. -/
theorem idem_fitted_residual (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    projMat X *ᵥ y = X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) ∧ Xᵀ *ᵥ (annMat X *ᵥ y) = 0 := by
  refine ⟨by simp only [projMat, mulVec_mulVec, Matrix.mul_assoc], ?_⟩
  rw [mulVec_mulVec, idem_transpose_mul_annMat X hX, zero_mulVec]

/-- The orthogonal decomposition `y'y = y'Py + y'My`, with `y'Py = (Py)'(Py)` and
`y'My = (My)'(My)`. -/
theorem idem_sum_of_squares (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    y ⬝ᵥ y = y ⬝ᵥ (projMat X *ᵥ y) + y ⬝ᵥ (annMat X *ᵥ y) ∧
      y ⬝ᵥ (annMat X *ᵥ y) = (annMat X *ᵥ y) ⬝ᵥ (annMat X *ᵥ y) := by
  constructor
  · rw [annMat, sub_mulVec, one_mulVec, dotProduct_sub]
    ring
  · conv_lhs => rw [← idem_annMat_idempotent X hX, ← mulVec_mulVec]
    rw [dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose]

omit [DecidableEq n] in
/-- `Pv = v` exactly when `v` lies in the column space of `X`. -/
theorem idem_projMat_mulVec_eq_self_iff (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (v : n → ℝ) : projMat X *ᵥ v = v ↔ ∃ b : k → ℝ, v = X *ᵥ b := by
  classical
  constructor
  · intro h
    exact ⟨(Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ v), by rw [← (idem_fitted_residual X hX v).1, h]⟩
  · rintro ⟨b, rfl⟩
    rw [mulVec_mulVec, idem_projMat_mul_self X hX]

/-- `Mv = v` exactly when `v` is orthogonal to the columns of `X`, `X'v = 0`. -/
theorem idem_annMat_mulVec_eq_self_iff (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (v : n → ℝ) : annMat X *ᵥ v = v ↔ Xᵀ *ᵥ v = 0 := by
  constructor
  · intro h
    rw [← h]
    exact (idem_fitted_residual X hX v).2
  · intro h
    rw [annMat, sub_mulVec, one_mulVec, projMat, ← mulVec_mulVec, h, mulVec_zero, sub_zero]

omit [DecidableEq n] in
/-- The projection is invariant to a nonsingular reparametrisation: `P_{XG} = P_X`. -/
theorem idem_projMat_mul_right (X : Matrix n k ℝ) (G : Matrix k k ℝ) (hG : G.det ≠ 0) :
    projMat (X * G) = projMat X := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hGtu : IsUnit Gᵀ.det := by rwa [det_transpose]
  simp only [projMat, transpose_mul]
  rw [show Gᵀ * Xᵀ * (X * G) = Gᵀ * (Xᵀ * X) * G by simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc X G G⁻¹, mul_nonsing_inv G hGu, Matrix.mul_one,
    Matrix.mul_assoc _ Gᵀ⁻¹ Gᵀ, nonsing_inv_mul Gᵀ hGtu, Matrix.mul_one]

/-- Hayashi, (A.10), as used on p. 73 (Analytical Exercise 1.4(b), Frisch–Waugh): for
`X = [X₁ X₂]` with `X₁'X₁` nonsingular, `X'X = [X₁'X₁ X₁'X₂; X₂'X₁ X₂'X₂]` and the lower-right
block of `(X'X)⁻¹` is `(X₂'M₁X₂)⁻¹`, where `M₁` is the annihilator of `X₁`. -/
theorem idem_fwl_inv_block {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] (X₁ : Matrix n k ℝ)
    (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0) (h₂ : (X₂ᵀ * annMat X₁ * X₂).det ≠ 0) :
    (fromCols X₁ X₂)ᵀ * fromCols X₁ X₂ =
        fromBlocks (X₁ᵀ * X₁) (X₁ᵀ * X₂) (X₂ᵀ * X₁) (X₂ᵀ * X₂) ∧
      ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂)⁻¹.toBlocks₂₂ = (X₂ᵀ * annMat X₁ * X₂)⁻¹ := by
  have hXX : (fromCols X₁ X₂)ᵀ * fromCols X₁ X₂ =
      fromBlocks (X₁ᵀ * X₁) (X₁ᵀ * X₂) (X₂ᵀ * X₁) (X₂ᵀ * X₂) := by
    rw [transpose_fromCols, fromRows_mul_fromCols]
  have hS : X₂ᵀ * X₂ - X₂ᵀ * X₁ * (X₁ᵀ * X₁)⁻¹ * (X₁ᵀ * X₂) = X₂ᵀ * annMat X₁ * X₂ := by
    simp only [annMat, projMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
  refine ⟨hXX, ?_⟩
  rw [hXX, part_inv_block_22 _ _ _ _ h₁ (by rwa [hS]), hS]

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Moore–Penrose inverse and generalised inverses

Hansen (2022), §A.6, p. 962 (definition, existence, uniqueness, the block example), Theorem A.4.7
(p. 965), §A.11 (`A⁻ = A` for symmetric idempotent `A`), and the generalised-inverse facts used
by Hansen's Hausman statistic (§9.15, p. 236). Mathlib has no pseudoinverse; this module is new
infrastructure.

* `IsMoorePenrose A X`: the four Penrose equations `AXA = A`, `XAX = X`, `(AX)' = AX`,
  `(XA)' = XA`. Uniqueness: `mp_unique`.
* Existence, via the spectral theorem: for symmetric `A`, `symPinv hA = HΛ⁻H'` with
  `Λ⁻ = diag(λᵢ⁻¹)` (`0⁻¹ = 0`) is the Moore–Penrose inverse (`theorem_A_4_7`); for general `A`,
  `pinv A = (A'A)⁻A'` (`mp_pinv_isMoorePenrose`).
* Examples: the block example `[A₁₁ 0; 0 0]⁻ = [A₁₁⁻¹ 0; 0 0]` (`mp_block_example`),
  `A⁻ = A` for symmetric idempotent `A` (`mp_idempotent`), `(aa')⁻ = aa'/(a'a)²`
  (`mp_vecMulVec`), and `A⁻ = A⁻¹` for nonsingular `A`.
* Generalised inverses `AGA = A` (`IsGenInverse`): `x'Gx` is the same for every generalised
  inverse when `x` lies in the column space of symmetric `A` (`mp_quadForm_invariant`).

Correction (Hansen, p. 236): `(VR(R'VR)⁻¹R'V)⁻ = R(R'VR)⁻¹R'` is false for the Moore–Penrose
inverse (`mp_hausman_printed_false`, with `V = diag(1, 2)`, `R = (1, 1)'`); `R(R'VR)⁻¹R'` is a
reflexive generalised inverse (`mp_hausman_reflexive`), and the Hausman quadratic form is the same
for it as for the Moore–Penrose inverse (`mp_hausman_quadForm`), so the statistic `H` is right.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Hansen, §A.6, p. 962: `X` is the Moore–Penrose generalised inverse of `A` when
`AXA = A`, `XAX = X`, and `AX` and `XA` are symmetric. -/
def IsMoorePenrose (A : Matrix m n ℝ) (X : Matrix n m ℝ) : Prop :=
  A * X * A = A ∧ X * A * X = X ∧ (A * X)ᵀ = A * X ∧ (X * A)ᵀ = X * A

/-- A generalised inverse (`{1}`-inverse) of `A`: `AGA = A`. -/
def IsGenInverse (A : Matrix m n ℝ) (G : Matrix n m ℝ) : Prop := A * G * A = A

omit [DecidableEq m] [DecidableEq n] in
/-- Hansen, §A.6, p. 962: the Moore–Penrose inverse is unique. -/
theorem mp_unique {A : Matrix m n ℝ} {X Y : Matrix n m ℝ} (hX : IsMoorePenrose A X)
    (hY : IsMoorePenrose A Y) : X = Y := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := hX
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have e1 : X = X * A * Y := by
    calc X = X * (A * X) := by rw [← Matrix.mul_assoc, hX2]
      _ = X * (A * X)ᵀ := by rw [hX3]
      _ = X * ((A * Y * A) * X)ᵀ := by rw [hY1]
      _ = X * ((A * X)ᵀ * (A * Y)ᵀ) := by
          rw [show A * Y * A * X = (A * Y) * (A * X) by simp only [Matrix.mul_assoc],
            transpose_mul]
      _ = X * (A * X * (A * Y)) := by rw [hX3, hY3]
      _ = X * A * Y := by
          simp only [← Matrix.mul_assoc]
          rw [hX2]
  have e2 : Y = X * A * Y := by
    calc Y = (Y * A) * Y := by rw [hY2]
      _ = (Y * A)ᵀ * Y := by rw [hY4]
      _ = (Y * (A * X * A))ᵀ * Y := by rw [hX1]
      _ = ((X * A)ᵀ * (Y * A)ᵀ) * Y := by
          rw [show Y * (A * X * A) = (Y * A) * (X * A) by simp only [Matrix.mul_assoc],
            transpose_mul]
      _ = (X * A * (Y * A)) * Y := by rw [hX4, hY4]
      _ = X * A * Y := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Y A Y, hY2]
  rw [e1, ← e2]

/-- The Moore–Penrose inverse of a real symmetric matrix through its spectral decomposition,
`HΛ⁻H'` with `Λ⁻ = diag(λᵢ⁻¹)` (`0⁻¹ = 0`). -/
noncomputable def symPinv {A : Matrix n n ℝ} (hA : A.IsHermitian) : Matrix n n ℝ :=
  eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ

omit [Fintype n] [DecidableEq n] in
/-- `x x⁻¹ x = x` for every real `x`. -/
theorem mp_mul_inv_mul (x : ℝ) : x * x⁻¹ * x = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

omit [Fintype n] [DecidableEq n] in
/-- `x⁻¹ x x⁻¹ = x⁻¹` for every real `x`. -/
theorem mp_inv_mul_inv (x : ℝ) : x⁻¹ * x * x⁻¹ = x⁻¹ := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- The Penrose equations from a factorisation: if `A = HDH'` with `H'H = I`, `DED = D`,
`EDE = E` and `DE`, `ED` symmetric, then `HEH'` is the Moore–Penrose inverse of `A`. -/
theorem mp_of_decomp (A H D E : Matrix n n ℝ) (h₁ : Hᵀ * H = 1) (hAe : A = H * D * Hᵀ)
    (hDED : D * E * D = D) (hEDE : E * D * E = E) (hDE : (D * E)ᵀ = D * E)
    (hED : (E * D)ᵀ = E * D) : IsMoorePenrose A (H * E * Hᵀ) := by
  subst hAe
  have hH : ∀ X : Matrix n n ℝ, Hᵀ * (H * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have hDED' : ∀ X : Matrix n n ℝ, D * (E * (D * X)) = D * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDED]
  have hEDE' : ∀ X : Matrix n n ℝ, E * (D * (E * X)) = E * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEDE]
  have eAX : H * D * Hᵀ * (H * E * Hᵀ) = H * (D * E) * Hᵀ := by
    simp only [Matrix.mul_assoc, hH]
  have eXA : H * E * Hᵀ * (H * D * Hᵀ) = H * (E * D) * Hᵀ := by
    simp only [Matrix.mul_assoc, hH]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, hH, hDED']
  · simp only [Matrix.mul_assoc, hH, hEDE']
  · rw [eAX, transpose_mul, transpose_mul, transpose_transpose, hDE]
    simp only [Matrix.mul_assoc]
  · rw [eXA, transpose_mul, transpose_mul, transpose_transpose, hED]
    simp only [Matrix.mul_assoc]

/-- **Theorem A.4.7** (Hansen, p. 965): for real symmetric `A` (in the book `A ≥ 0` of rank `r`),
the Moore–Penrose inverse is `A⁻ = HΛ⁻H'` with `Λ⁻ = diag(λ₁⁻¹, …, λᵣ⁻¹, 0, …, 0)`: the
reciprocals of the nonzero eigenvalues and zeros elsewhere. -/
theorem theorem_A_4_7 {A : Matrix n n ℝ} (hA : A.IsHermitian) : IsMoorePenrose A (symPinv hA) :=
  mp_of_decomp A (eigenH hA) (diagonal hA.eigenvalues) (diagonal fun i => (hA.eigenvalues i)⁻¹)
    (eigen_H_orthonormal hA).1 (theorem_A_3 hA).1
    (by simp only [diagonal_mul_diagonal, mp_mul_inv_mul])
    (by simp only [diagonal_mul_diagonal, mp_inv_mul_inv])
    (by rw [diagonal_mul_diagonal, diagonal_transpose])
    (by rw [diagonal_mul_diagonal, diagonal_transpose])

/-- Hansen, Theorem A.4.7, p. 965: the diagonal of `Λ⁻` is zero exactly where `λᵢ = 0`, so the
number of nonzero entries of `Λ⁻` is `rank A`. -/
theorem mp_symPinv_diag_rank {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    Fintype.card {i // (hA.eigenvalues i)⁻¹ ≠ 0} = A.rank := by
  rw [hA.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_congr inv_eq_zero)

/-- `symPinv hA` is symmetric. -/
theorem mp_symPinv_transpose {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (symPinv hA)ᵀ = symPinv hA := by
  rw [symPinv, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- `A'A` is symmetric. -/
theorem mp_gram_isHermitian (A : Matrix m n ℝ) : (Aᵀ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

/-- The Moore–Penrose inverse of a general real matrix, `A⁻ = (A'A)⁻A'`. -/
noncomputable def pinv (A : Matrix m n ℝ) : Matrix n m ℝ := symPinv (mp_gram_isHermitian A) * Aᵀ

omit [DecidableEq m] in
/-- Hansen, §A.6, p. 962: for any real matrix `A` the Moore–Penrose generalised inverse exists:
`pinv A = (A'A)⁻A'` satisfies the four Penrose equations. -/
theorem mp_pinv_isMoorePenrose (A : Matrix m n ℝ) : IsMoorePenrose A (pinv A) := by
  have hS := mp_gram_isHermitian A
  obtain ⟨s1, s2, -, s4⟩ := theorem_A_4_7 hS
  have hT : (symPinv hS)ᵀ = symPinv hS := mp_symPinv_transpose hS
  have hAM : Aᵀ * (A * (symPinv hS * (Aᵀ * A)) - A) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc (Aᵀ * A), s1, sub_self]
  have hAP : A * (symPinv hS * (Aᵀ * A)) = A := by
    have hMt : (A * (symPinv hS * (Aᵀ * A)) - A)ᵀ =
        (symPinv hS * (Aᵀ * A))ᵀ * Aᵀ - Aᵀ := by rw [transpose_sub, transpose_mul]
    have h0 : (A * (symPinv hS * (Aᵀ * A)) - A)ᴴ * (A * (symPinv hS * (Aᵀ * A)) - A) = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, hMt, Matrix.sub_mul,
        Matrix.mul_assoc (symPinv hS * (Aᵀ * A))ᵀ Aᵀ, hAM, Matrix.mul_zero, sub_zero]
    exact sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change A * (symPinv hS * Aᵀ) * A = A
    rw [Matrix.mul_assoc, Matrix.mul_assoc (symPinv hS) Aᵀ A]
    exact hAP
  · change symPinv hS * Aᵀ * A * (symPinv hS * Aᵀ) = symPinv hS * Aᵀ
    calc symPinv hS * Aᵀ * A * (symPinv hS * Aᵀ)
        = (symPinv hS * (Aᵀ * A) * symPinv hS) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = symPinv hS * Aᵀ := by rw [s2]
  · change (A * (symPinv hS * Aᵀ))ᵀ = A * (symPinv hS * Aᵀ)
    rw [transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  · change (symPinv hS * Aᵀ * A)ᵀ = symPinv hS * Aᵀ * A
    rw [Matrix.mul_assoc]
    exact s4

omit [DecidableEq m] in
/-- `pinv A` is the Moore–Penrose inverse: any `X` satisfying the Penrose equations equals it. -/
theorem mp_eq_pinv {A : Matrix m n ℝ} {X : Matrix n m ℝ} (hX : IsMoorePenrose A X) :
    X = pinv A :=
  mp_unique hX (mp_pinv_isMoorePenrose A)

/-- Hansen, §A.6, p. 962: the Moore–Penrose inverse of a nonsingular matrix is its inverse. -/
theorem mp_of_det_ne_zero (A : Matrix n n ℝ) (hA : A.det ≠ 0) : IsMoorePenrose A A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_nonsing_inv A hu, Matrix.one_mul]
  · rw [nonsing_inv_mul A hu, Matrix.one_mul]
  · rw [mul_nonsing_inv A hu, transpose_one]
  · rw [nonsing_inv_mul A hu, transpose_one]

omit [DecidableEq n] in
/-- Hansen, §A.6, p. 962, the example: if `A₁₁` is nonsingular,
`[A₁₁ 0; 0 0]⁻ = [A₁₁⁻¹ 0; 0 0]`. -/
theorem mp_block_example (A₁₁ : Matrix m m ℝ) (h₁₁ : A₁₁.det ≠ 0) :
    IsMoorePenrose (fromBlocks A₁₁ 0 0 (0 : Matrix n n ℝ)) (fromBlocks A₁₁⁻¹ 0 0 0) := by
  classical
  have hu : IsUnit A₁₁.det := isUnit_iff_ne_zero.mpr h₁₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, fromBlocks_transpose, mul_nonsing_inv A₁₁ hu,
      nonsing_inv_mul A₁₁ hu]

omit [DecidableEq n] in
/-- Hansen, §A.11, p. 966: a symmetric idempotent matrix is its own Moore–Penrose inverse,
`A⁻ = A`. -/
theorem mp_idempotent {A : Matrix n n ℝ} (hA : A.IsHermitian) (hAA : A * A = A) :
    IsMoorePenrose A A := by
  have hsymm : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hAA, hsymm]

omit [DecidableEq n] in
/-- The Moore–Penrose inverse of a rank-one `aa'` (`a ≠ 0`) is `aa'/(a'a)²` (used for Hansen,
Exercise 13.26). -/
theorem mp_vecMulVec (a : n → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    IsMoorePenrose (vecMulVec a a) (((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) := by
  have hsq : vecMulVec a a * vecMulVec a a = (a ⬝ᵥ a) • vecMulVec a a := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hcube : vecMulVec a a * vecMulVec a a * vecMulVec a a =
      (a ⬝ᵥ a) ^ 2 • vecMulVec a a := by
    rw [hsq, Matrix.smul_mul, hsq, smul_smul, sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ha),
      one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hcube, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [Matrix.mul_smul, hsq, transpose_smul, transpose_smul, transpose_vecMulVec]
  · rw [Matrix.smul_mul, hsq, transpose_smul, transpose_smul, transpose_vecMulVec]

/-! ### Generalised inverses -/

omit [DecidableEq m] [DecidableEq n] in
/-- A Moore–Penrose inverse is a generalised inverse. -/
theorem mp_isGenInverse {A : Matrix m n ℝ} {X : Matrix n m ℝ} (hX : IsMoorePenrose A X) :
    IsGenInverse A X := hX.1

omit [DecidableEq n] in
/-- The quadratic form `x'Gx` does not depend on the generalised inverse `G` of a square `A` when
`x` lies in both the column space and the row space of `A`: if `x = Ay = A'z` then
`x'Gx = z'Ay`. -/
theorem mp_quadForm_invariant_general {A G : Matrix n n ℝ} (hG : IsGenInverse A G)
    (x y z : n → ℝ) (hy : x = A *ᵥ y) (hz : x = Aᵀ *ᵥ z) : x ⬝ᵥ (G *ᵥ x) = z ⬝ᵥ (A *ᵥ y) := by
  have e : x ⬝ᵥ (G *ᵥ x) = (Aᵀ *ᵥ z) ⬝ᵥ (G *ᵥ (A *ᵥ y)) := by rw [← hz, ← hy]
  rw [e, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hG]

omit [DecidableEq n] in
/-- Hansen, §9.15, p. 236 (the step behind the Hausman statistic): for symmetric `A` and `x` in
its column space, `x'Gx` is the same for every generalised inverse `G` of `A`. -/
theorem mp_quadForm_invariant {A : Matrix n n ℝ} (hA : Aᵀ = A) {G₁ G₂ : Matrix n n ℝ}
    (h₁ : IsGenInverse A G₁) (h₂ : IsGenInverse A G₂) (x : n → ℝ) (hx : ∃ y, x = A *ᵥ y) :
    x ⬝ᵥ (G₁ *ᵥ x) = x ⬝ᵥ (G₂ *ᵥ x) := by
  obtain ⟨y, rfl⟩ := hx
  have hz : A *ᵥ y = Aᵀ *ᵥ y := by rw [hA]
  rw [mp_quadForm_invariant_general h₁ _ y y rfl hz,
    mp_quadForm_invariant_general h₂ _ y y rfl hz]

omit [DecidableEq n] in
/-- Hansen, §9.15, p. 236: for `V > 0` and `R` with `R'VR` nonsingular, `R(R'VR)⁻¹R'` is a
reflexive generalised inverse of `A = VR(R'VR)⁻¹R'V`: `AGA = A` and `GAG = G`. -/
theorem mp_hausman_reflexive {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix n n ℝ)
    (R : Matrix n q ℝ) (hR : (Rᵀ * V * R).det ≠ 0) :
    IsGenInverse (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) (R * (Rᵀ * V * R)⁻¹ * Rᵀ) ∧
      R * (Rᵀ * V * R)⁻¹ * Rᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) * (R * (Rᵀ * V * R)⁻¹ * Rᵀ) =
        R * (Rᵀ * V * R)⁻¹ * Rᵀ := by
  have hu : IsUnit (Rᵀ * V * R).det := isUnit_iff_ne_zero.mpr hR
  have key : (Rᵀ * V * R)⁻¹ * (Rᵀ * V * R) = 1 := nonsing_inv_mul _ hu
  constructor
  · change V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * (R * (Rᵀ * V * R)⁻¹ * Rᵀ) *
        (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) = V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V
    calc _ = V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) *
          (Rᵀ * V * R)⁻¹ * Rᵀ * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, Matrix.mul_one, Matrix.mul_one]
  · calc _ = R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) *
          (Rᵀ * V * R)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, Matrix.mul_one, Matrix.mul_one]

/-- Hansen, §9.15, p. 236, as printed: "(VR(R'VR)⁻¹R'V)⁻ = R(R'VR)⁻¹R'" with `⁻` the
Moore–Penrose inverse is false: for `V = diag(1, 2)` and `R = (1, 1)'` the product `AG` is not
symmetric. -/
theorem mp_hausman_printed_false :
    ¬ ∀ (V : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 1) ℝ), V.PosDef →
      (Rᵀ * V * R).det ≠ 0 →
      IsMoorePenrose (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) (R * (Rᵀ * V * R)⁻¹ * Rᵀ) := by
  intro h
  set V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2] with hVdef
  set R : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1] with hRdef
  have hRVR : Rᵀ * V * R = !![3] := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, R, mul_apply, Fin.sum_univ_two, diagonal_apply]
    norm_num
  have hinv : (Rᵀ * V * R)⁻¹ = !![1 / 3] := by
    rw [hRVR]
    apply inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hVpd : V.PosDef := by
    rw [hVdef, posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  have hdet : (Rᵀ * V * R).det ≠ 0 := by
    rw [hRVR]
    simp
  have h3 := (h V R hVpd hdet).2.2.1
  rw [hinv] at h3
  have e := congrFun (congrFun h3 0) 1
  simp [V, R, mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct] at e
  norm_num at e

/-- Hansen, §9.15, p. 236: the Hausman quadratic form is unaffected — for symmetric `V`, `x` in
the column space of `A = VR(R'VR)⁻¹R'V`, `x'R(R'VR)⁻¹R'x = x'A⁻x` with `A⁻` the
Moore–Penrose inverse. -/
theorem mp_hausman_quadForm {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix n n ℝ)
    (hV : Vᵀ = V) (R : Matrix n q ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (x : n → ℝ)
    (hx : ∃ y, x = (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ y) :
    x ⬝ᵥ ((R * (Rᵀ * V * R)⁻¹ * Rᵀ) *ᵥ x) =
      x ⬝ᵥ (pinv (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ x) := by
  have hsymm : (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V)ᵀ = V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
    simp only [transpose_mul, transpose_transpose, hV, transpose_nonsing_inv, Matrix.mul_assoc]
  exact mp_quadForm_invariant hsymm (mp_hausman_reflexive V R hR).1
    (mp_pinv_isMoorePenrose _).1 x hx

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Positive definite matrices, the square root, and the Loewner order

Hansen (2022), Theorem A.4 parts 1–6 (§A.10, p. 965), the matrix square root (§A.13, p. 967),
and the Loewner-order facts both books use (new infrastructure).

`A ≥ B` (Loewner) is written `(A − B).PosSemidef`; Mathlib's order `A ≤ B` under
`open scoped MatrixOrder` is the same relation (`loewner_le_iff`).

* Theorem A.4: `G'BG ≥ 0` for `B ≥ 0`, and `> 0` when `G` has full column rank and `B > 0`
  (`theorem_A_4_1`); `A > 0` is nonsingular with `A⁻¹ > 0` (`theorem_A_4_2`); `A > 0` iff
  symmetric with positive eigenvalues (`theorem_A_4_3`); the spectral form with nonnegative
  (positive) eigenvalues (`theorem_A_4_4`); `rank A` = number of positive eigenvalues
  (`theorem_A_4_5`); `A⁻¹ = HΛ⁻¹H'` (`theorem_A_4_6`).
* The square root `psdSqrt hA = HΛ^{1/2}H'` of `A ≥ 0`: symmetric, `≥ 0`, squares to `A`
  (`loewner_sqrt_mul_self`), and nonsingular when `A > 0`.
* The Loewner order: congruence `A ≥ B ⇒ C'AC ≥ C'BC` (`loewner_congr`); inverse antitone
  `A ≥ B > 0 ⇔ B⁻¹ ≥ A⁻¹` (`loewner_inv_antitone`, `loewner_inv_le_iff`), by Schur complements
  of `[A I; I B⁻¹]`; determinant monotone `A ≥ B > 0 ⇒ det A ≥ det B` (`loewner_det_mono`);
  trace monotone; and the efficient-weight sandwich
  `(G'WG)⁻¹G'WΩWG(G'WG)⁻¹ ≥ (G'Ω⁻¹G)⁻¹` (`loewner_sandwich`), with Hayashi's use on p. 171
  (`W = I`; `loewner_ols_gls`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k r : Type*} [Fintype k] [Fintype r] [DecidableEq k] [DecidableEq r]

omit [Fintype k] [DecidableEq k] in
/-- For real matrices, symmetric (`IsHermitian`) means `A' = A`. -/
theorem loewner_isHermitian_iff (A : Matrix k k ℝ) : A.IsHermitian ↔ Aᵀ = A := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-! ### Theorem A.4 -/

omit [Fintype k] [DecidableEq k] [DecidableEq r] in
/-- Full column rank (rank `= r`) of a `k × r` matrix means `Gc = 0 ⇒ c = 0`. -/
theorem loewner_rank_eq_card_iff_injective [Finite k] (G : Matrix k r ℝ) :
    G.rank = Fintype.card r ↔ Function.Injective G.mulVec := by
  classical
  have := Fintype.ofFinite k
  rw [← rank_transpose_mul_self, basic_rank_eq_card_iff, ← isUnit_iff_ne_zero,
    ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h c d hcd
    apply h
    rw [← mulVec_mulVec, ← mulVec_mulVec, hcd]
  · intro h c d hcd
    have h0 : (Gᵀ * G) *ᵥ (c - d) = 0 := by rw [mulVec_sub, hcd, sub_self]
    have hq : (G *ᵥ (c - d)) ⬝ᵥ (G *ᵥ (c - d)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0, zero_dotProduct]
    have hG0 : G *ᵥ (c - d) = G *ᵥ 0 := by
      rw [dotProduct_self_eq_zero.mp hq, mulVec_zero]
    exact sub_eq_zero.mp (h hG0)

omit [DecidableEq k] [DecidableEq r] in
/-- **Theorem A.4.1** (Hansen, p. 965): if `B ≥ 0` then `A = G'BG ≥ 0`; if moreover `G` has full
column rank and `B > 0`, then `A > 0`. -/
theorem theorem_A_4_1 (B : Matrix k k ℝ) (G : Matrix k r ℝ) :
    (B.PosSemidef → (Gᵀ * B * G).PosSemidef) ∧
      (B.PosDef → G.rank = Fintype.card r → (Gᵀ * B * G).PosDef) := by
  classical
  refine ⟨fun hB => ?_, fun hB hG => ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same G
  · have := hB.conjTranspose_mul_mul_same ((loewner_rank_eq_card_iff_injective G).mp hG)
    simpa [conjTranspose_eq_transpose_of_trivial] using this

/-- **Theorem A.4.2** (Hansen, p. 965): if `A > 0` then `A` is nonsingular and `A⁻¹ > 0`. -/
theorem theorem_A_4_2 {A : Matrix k k ℝ} (hA : A.PosDef) : A.det ≠ 0 ∧ A⁻¹.PosDef :=
  ⟨(hA.det_pos).ne', hA.inv⟩

/-- **Theorem A.4.3** (Hansen, p. 965): `A > 0` if and only if `A` is symmetric and all its
eigenvalues are positive. -/
theorem theorem_A_4_3 (A : Matrix k k ℝ) :
    A.PosDef ↔ ∃ hA : A.IsHermitian, ∀ i, 0 < hA.eigenvalues i :=
  ⟨fun h => ⟨h.isHermitian, h.eigenvalues_pos⟩,
    fun ⟨hA, h⟩ => hA.posDef_iff_eigenvalues_pos.mpr h⟩

/-- **Theorem A.4.4** (Hansen, p. 965): for `A ≥ 0`, `A = HΛH'` with `H'H = I` and the diagonal of
`Λ` nonnegative; all of them are positive if and only if `A > 0`. -/
theorem theorem_A_4_4 {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    A = eigenH hA.isHermitian * diagonal hA.isHermitian.eigenvalues * (eigenH hA.isHermitian)ᵀ ∧
      (eigenH hA.isHermitian)ᵀ * eigenH hA.isHermitian = 1 ∧
      (∀ i, 0 ≤ hA.isHermitian.eigenvalues i) ∧
      ((∀ i, 0 < hA.isHermitian.eigenvalues i) ↔ A.PosDef) :=
  ⟨(theorem_A_3 hA.isHermitian).1, (theorem_A_3 hA.isHermitian).2, hA.eigenvalues_nonneg,
    hA.isHermitian.posDef_iff_eigenvalues_pos.symm⟩

/-- **Theorem A.4.5** (Hansen, p. 965): the rank of `A ≥ 0` equals the number of strictly positive
eigenvalues. -/
theorem theorem_A_4_5 {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    A.rank = Fintype.card {i // 0 < hA.isHermitian.eigenvalues i} := by
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun h => lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm h), fun h => h.ne'⟩)

/-- Hansen, §A.9, p. 965: for symmetric nonsingular `A`, `A⁻¹ = HΛ⁻¹H'`, so `A⁻¹` has the
eigenvectors of `A` and eigenvalues `λᵢ⁻¹`. -/
theorem loewner_inv_spectral {A : Matrix k k ℝ} (hA : A.IsHermitian) (hdet : A.det ≠ 0) :
    A⁻¹ = eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ := by
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hA
  have hAe := (theorem_A_3 hA).1
  have hne : ∀ i, hA.eigenvalues i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hA.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  apply inv_eq_right_inv
  calc A * (eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ)
      = eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ *
          (eigenH hA * diagonal (fun i => (hA.eigenvalues i)⁻¹) * (eigenH hA)ᵀ) := by
        rw [← hAe]
    _ = eigenH hA * (diagonal hA.eigenvalues * ((eigenH hA)ᵀ * eigenH hA) *
          diagonal (fun i => (hA.eigenvalues i)⁻¹)) * (eigenH hA)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [h₁, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => hA.eigenvalues i * (hA.eigenvalues i)⁻¹) = 1 := by
          funext i
          exact mul_inv_cancel₀ (hne i)
        have hd : diagonal (1 : k → ℝ) = 1 := diagonal_one
        rw [this, hd, Matrix.mul_one, h₂]

/-- **Theorem A.4.6** (Hansen, p. 965): if `A > 0` then `A⁻¹ = HΛ⁻¹H'`. -/
theorem theorem_A_4_6 {A : Matrix k k ℝ} (hA : A.PosDef) :
    A⁻¹ = eigenH hA.isHermitian * diagonal (fun i => (hA.isHermitian.eigenvalues i)⁻¹) *
      (eigenH hA.isHermitian)ᵀ :=
  loewner_inv_spectral hA.isHermitian hA.det_pos.ne'

/-! ### The matrix square root -/

/-- Hansen, §A.13, p. 967: the symmetric square root `A^{1/2} = HΛ^{1/2}H'` of a real symmetric
`A` (meaningful for `A ≥ 0`). -/
noncomputable def psdSqrt {A : Matrix k k ℝ} (hA : A.IsHermitian) : Matrix k k ℝ :=
  eigenH hA * diagonal (fun i => Real.sqrt (hA.eigenvalues i)) * (eigenH hA)ᵀ

/-- The square root is symmetric. -/
theorem loewner_sqrt_transpose {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    (psdSqrt hA)ᵀ = psdSqrt hA := by
  rw [psdSqrt, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- Hansen, §A.13, p. 967: for `A ≥ 0`, `A^{1/2}A^{1/2} = A`. -/
theorem loewner_sqrt_mul_self {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    psdSqrt hA.isHermitian * psdSqrt hA.isHermitian = A := by
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hA.isHermitian
  conv_rhs => rw [(theorem_A_3 hA.isHermitian).1]
  rw [psdSqrt]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (eigenH hA.isHermitian), h₁, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  congr 3
  funext i
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

/-- Hansen, §A.13, p. 967: the square root of `A ≥ 0` is `≥ 0`, and `> 0` when `A > 0`. -/
theorem loewner_sqrt_posSemidef {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA.isHermitian).PosSemidef := by
  have hD : (diagonal (fun i => Real.sqrt (hA.isHermitian.eigenvalues i))).PosSemidef :=
    PosSemidef.diagonal (fun i => Real.sqrt_nonneg _)
  have := hD.mul_mul_conjTranspose_same (eigenH hA.isHermitian)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- The determinant of the square root: `det A^{1/2} = ∏ √λᵢ`, so `(det A^{1/2})² = det A`. -/
theorem loewner_det_sqrt {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    (psdSqrt hA.isHermitian).det ^ 2 = A.det := by
  rw [sq, ← det_mul, loewner_sqrt_mul_self hA]

/-- For `A > 0` the square root is nonsingular. -/
theorem loewner_sqrt_det_ne_zero {A : Matrix k k ℝ} (hA : A.PosDef) :
    (psdSqrt hA.isHermitian).det ≠ 0 := by
  intro h
  have := loewner_det_sqrt hA.posSemidef
  rw [h] at this
  exact hA.det_pos.ne' (by rw [← this]; ring)

/-! ### The Loewner order -/

omit [Fintype k] [DecidableEq k] in
open scoped MatrixOrder in
/-- Mathlib's matrix order is the Loewner order: `A ≤ B ↔ B − A ≥ 0`. -/
theorem loewner_le_iff (A B : Matrix k k ℝ) : A ≤ B ↔ (B - A).PosSemidef := Matrix.le_iff

omit [Fintype r] [DecidableEq k] [DecidableEq r] in
/-- Congruence preserves the Loewner order: `A ≥ B ⇒ C'AC ≥ C'BC`. -/
theorem loewner_congr [Finite r] {A B : Matrix k k ℝ} (h : (A - B).PosSemidef) (C : Matrix k r ℝ) :
    (Cᵀ * A * C - Cᵀ * B * C).PosSemidef := by
  have := Fintype.ofFinite r
  have := h.conjTranspose_mul_mul_same C
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at this
  exact this

omit [DecidableEq k] in
/-- The Loewner order is monotone for the trace: `A ≥ B ⇒ tr A ≥ tr B`. -/
theorem loewner_trace_mono {A B : Matrix k k ℝ} (h : (A - B).PosSemidef) :
    B.trace ≤ A.trace := by
  have := h.trace_nonneg
  rw [trace_sub] at this
  linarith

omit [Fintype k] [DecidableEq k] in
/-- A positive definite plus a positive semi-definite matrix is positive definite. -/
theorem loewner_posDef_add {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).PosDef := hA.add_posSemidef hB

/-- The inverse is antitone in the Loewner order: if `A ≥ B > 0` then `B⁻¹ ≥ A⁻¹`. The proof uses
the two Schur complements of `[A I; I B⁻¹]`. -/
theorem loewner_inv_antitone {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : (A - B).PosSemidef) : (B⁻¹ - A⁻¹).PosSemidef := by
  let : Invertible A := invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  let : Invertible B⁻¹ :=
    invertibleOfIsUnitDet B⁻¹ (isUnit_iff_ne_zero.mpr hB.inv.det_pos.ne')
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have h₂ := PosDef.fromBlocks₂₂ A (1 : Matrix k k ℝ) hB.inv
  have h₁ := PosDef.fromBlocks₁₁ (1 : Matrix k k ℝ) B⁻¹ hA
  rw [conjTranspose_one, Matrix.mul_one, nonsing_inv_nonsing_inv B hBu, Matrix.one_mul] at h₂
  rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul] at h₁
  exact h₁.mp (h₂.mpr h)

/-- Hansen/Hayashi, the Loewner order and inverses: for `A, B > 0`, `A ≥ B ⇔ B⁻¹ ≥ A⁻¹`. -/
theorem loewner_inv_le_iff {A B : Matrix k k ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A - B).PosSemidef ↔ (B⁻¹ - A⁻¹).PosSemidef := by
  refine ⟨loewner_inv_antitone hA hB, fun h => ?_⟩
  have := loewner_inv_antitone hB.inv hA.inv h
  rwa [nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    nonsing_inv_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')] at this

/-- The determinant is monotone in the Loewner order: if `A ≥ B > 0` then `det A ≥ det B`. -/
theorem loewner_det_mono {A B : Matrix k k ℝ} (hB : B.PosDef) (h : (A - B).PosSemidef) :
    B.det ≤ A.det := by
  have hBh := hB.isHermitian
  have hSt : (psdSqrt hBh)ᵀ = psdSqrt hBh := loewner_sqrt_transpose hBh
  have hSS : psdSqrt hBh * psdSqrt hBh = B := loewner_sqrt_mul_self hB.posSemidef
  have hSdet : (psdSqrt hBh).det ≠ 0 := loewner_sqrt_det_ne_zero hB
  have hSu : IsUnit (psdSqrt hBh).det := isUnit_iff_ne_zero.mpr hSdet
  have hTBT : (psdSqrt hBh)⁻¹ * B * (psdSqrt hBh)⁻¹ = 1 := by
    have e : (psdSqrt hBh)⁻¹ * (psdSqrt hBh * psdSqrt hBh) * (psdSqrt hBh)⁻¹ = 1 := by
      rw [← Matrix.mul_assoc (psdSqrt hBh)⁻¹, nonsing_inv_mul _ hSu, Matrix.one_mul,
        mul_nonsing_inv _ hSu]
    rwa [hSS] at e
  have hCI : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹ - 1).PosSemidef := by
    have := h.conjTranspose_mul_mul_same (psdSqrt hBh)⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSt, Matrix.mul_sub,
      Matrix.sub_mul, hTBT] at this
  have hAh : Aᵀ = A := by
    have := h.isHermitian.add hB.isHermitian
    rw [sub_add_cancel, loewner_isHermitian_iff] at this
    exact this
  have hCh : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).IsHermitian := by
    rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_nonsing_inv, hSt, hAh,
      Matrix.mul_assoc]
  have hlam : ∀ i, 1 ≤ hCh.eigenvalues i := by
    intro i
    have h2 := (hCI.conjTranspose_mul_mul_same (eigenH hCh)).diag_nonneg (i := i)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, eigen_HtAH hCh,
      Matrix.mul_one, (eigen_H_orthonormal hCh).1] at h2
    simp only [Matrix.sub_apply, diagonal_apply_eq, one_apply_eq] at h2
    linarith
  have hdetC : ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).det = A.det / B.det := by
    have hdB : B.det = (psdSqrt hBh).det * (psdSqrt hBh).det := by rw [← det_mul, hSS]
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hdB]
    field_simp
  have hdetC1 : 1 ≤ ((psdSqrt hBh)⁻¹ * A * (psdSqrt hBh)⁻¹).det := by
    rw [hCh.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id]
    exact Finset.one_le_prod₀ fun i _ => hlam i
  rw [hdetC, le_div_iff₀ hB.det_pos] at hdetC1
  linarith

/-- The efficient-weight sandwich lemma: for `Ω > 0`, symmetric `W`, and `G'WG`, `G'Ω⁻¹G`
nonsingular, `(G'WG)⁻¹G'WΩWG(G'WG)⁻¹ ≥ (G'Ω⁻¹G)⁻¹` (GMM with weight `W` versus the efficient
weight `Ω⁻¹`; the difference is `DΩD'` with `D = (G'WG)⁻¹G'W − (G'Ω⁻¹G)⁻¹G'Ω⁻¹`). -/
theorem loewner_sandwich {Ω W : Matrix k k ℝ} (hΩ : Ω.PosDef) (hW : Wᵀ = W) (G : Matrix k r ℝ)
    (hGW : (Gᵀ * W * G).det ≠ 0) (hGΩ : (Gᵀ * Ω⁻¹ * G).det ≠ 0) :
    ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * Ω * W * G) * (Gᵀ * W * G)⁻¹ -
      (Gᵀ * Ω⁻¹ * G)⁻¹).PosSemidef := by
  have hΩu : IsUnit Ω.det := isUnit_iff_ne_zero.mpr hΩ.det_pos.ne'
  have hPu : IsUnit (Gᵀ * W * G).det := isUnit_iff_ne_zero.mpr hGW
  have hQu : IsUnit (Gᵀ * Ω⁻¹ * G).det := isUnit_iff_ne_zero.mpr hGΩ
  have hΩt : Ωᵀ = Ω := (loewner_isHermitian_iff Ω).mp hΩ.isHermitian
  have hOt : Ω⁻¹ᵀ = Ω⁻¹ := by rw [transpose_nonsing_inv, hΩt]
  have hPt : (Gᵀ * W * G)⁻¹ᵀ = (Gᵀ * W * G)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hW,
      Matrix.mul_assoc]
  have hQt : (Gᵀ * Ω⁻¹ * G)⁻¹ᵀ = (Gᵀ * Ω⁻¹ * G)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hOt,
      Matrix.mul_assoc]
  have e3 : ∀ X : Matrix r r ℝ, (Gᵀ * W * G)⁻¹ * (Gᵀ * (W * (G * X))) = X := fun X => by
    rw [show Gᵀ * (W * (G * X)) = Gᵀ * W * G * X by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, nonsing_inv_mul _ hPu, Matrix.one_mul]
  have e4 : Gᵀ * (W * (G * (Gᵀ * W * G)⁻¹)) = 1 := by
    rw [show Gᵀ * (W * (G * (Gᵀ * W * G)⁻¹)) = Gᵀ * W * G * (Gᵀ * W * G)⁻¹ by
      simp only [Matrix.mul_assoc], mul_nonsing_inv _ hPu]
  have e5 : ∀ X : Matrix r r ℝ, (Gᵀ * Ω⁻¹ * G)⁻¹ * (Gᵀ * (Ω⁻¹ * (G * X))) = X := fun X => by
    rw [show Gᵀ * (Ω⁻¹ * (G * X)) = Gᵀ * Ω⁻¹ * G * X by simp only [Matrix.mul_assoc],
      ← Matrix.mul_assoc, nonsing_inv_mul _ hQu, Matrix.one_mul]
  set P := (Gᵀ * W * G)⁻¹ with hP
  set Q := (Gᵀ * Ω⁻¹ * G)⁻¹ with hQ
  set Oi := Ω⁻¹ with hOi
  have e1 : ∀ X : Matrix k r ℝ, Ω * (Oi * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOi, mul_nonsing_inv Ω hΩu, Matrix.one_mul]
  have e2 : ∀ X : Matrix k r ℝ, Oi * (Ω * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOi, nonsing_inv_mul Ω hΩu, Matrix.one_mul]
  set D := P * Gᵀ * W - Q * Gᵀ * Oi with hD
  have hDt : Dᴴ = W * G * P - Oi * G * Q := by
    rw [conjTranspose_eq_transpose_of_trivial, hD, transpose_sub]
    simp only [transpose_mul, transpose_transpose, hW, hOt, hPt, hQt, Matrix.mul_assoc]
  have hPSD := hΩ.posSemidef.mul_mul_conjTranspose_same D
  have key : D * Ω * Dᴴ = P * (Gᵀ * W * Ω * W * G) * P - Q := by
    rw [hDt, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, e5,
      Matrix.mul_one]
    abel
  rw [← key]
  exact hPSD

/-- Hayashi, Analytical Exercise 2.7, p. 171, (∗): for `V > 0` and `X` with `X'X` nonsingular,
`(X'X)⁻¹(X'VX)(X'X)⁻¹ ≥ (X'V⁻¹X)⁻¹` (OLS against GLS; `W = I` in `loewner_sandwich`). -/
theorem loewner_ols_gls {V : Matrix k k ℝ} (hV : V.PosDef) (X : Matrix k r ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) :
    ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have := loewner_sandwich hV transpose_one X (by rwa [Matrix.mul_one]) hXV
  simpa only [Matrix.mul_one] using this

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Extrema of quadratic forms: Rayleigh quotients and Ky Fan

Hansen (2022), §A.15, p. 969, first four bullets: for real symmetric `A` with ordered eigenvalues
`λ₁ ≥ ⋯ ≥ λₖ` (Mathlib's `eigenvalues₀`) and ordered eigenvectors `hⱼ` (`eigenVec`),

* `max_{x'x=1} x'Ax = max_x x'Ax/x'x = λ₁`, attained at `h₁` (`extrema_rayleigh_max`), and
  `min = λₖ` at `hₖ` (`extrema_rayleigh_min`);
* Ky Fan: `max_{X'X=I_ℓ} tr(X'AX) = λ₁ + ⋯ + λ_ℓ`, attained at `[h₁ ⋯ h_ℓ]`
  (`extrema_kyFan_max`), and `min = λ_{k−ℓ+1} + ⋯ + λₖ` at the last `ℓ` eigenvectors
  (`extrema_kyFan_min`); with the unnormalised form `tr((X'X)⁻¹X'AX)` over full-column-rank `X`
  (`extrema_kyFan_ratio`).

The book cites Magnus and Neudecker (2019, Thm 11.13); the proofs here are self-contained:
`tr(X'AX) = ∑ᵢ λᵢ wᵢ` with weights `wᵢ = ((H'X)(H'X)')ᵢᵢ ∈ [0, 1]` summing to `ℓ` (the diagonal
of a symmetric idempotent matrix, `extrema_diag_le_one`), and an elementary rearrangement bound
(`extrema_weighted_sum_le`, `extrema_weighted_sum_ge`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `x'x > 0` for `x ≠ 0`. -/
theorem extrema_dot_self_pos {x : k → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- The basic Rayleigh bounds: if every eigenvalue lies in `[lo, hi]` then
`lo·x'x ≤ x'Ax ≤ hi·x'x`. -/
theorem extrema_quad_bounds {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (lo hi : ℝ)
    (hlo : ∀ i, lo ≤ hA.eigenvalues i) (hhi : ∀ i, hA.eigenvalues i ≤ hi) :
    lo * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧ x ⬝ᵥ (A *ᵥ x) ≤ hi * (x ⬝ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (sq_nonneg _)

/-- Every eigenvalue lies between the smallest and the largest ordered eigenvalue. -/
theorem extrema_eigenvalues_le {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (hk : 0 < Fintype.card k) (i : k) :
    hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ hA.eigenvalues i ∧
      hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, hk⟩ := by
  obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
  rw [(eigen_eigenvalues_eigenIdx hA j).1]
  exact ⟨hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)),
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩

/-- Hansen, §A.15, p. 969, first bullet: `max_{x'x=1} x'Ax = max_{x≠0} x'Ax/x'x = λ₁`, with
solution `x = h₁`. -/
theorem extrema_rayleigh_max {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)} (hA.eigenvalues₀ ⟨0, hk⟩) ∧
      (∀ x : k → ℝ, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x) ≤ hA.eigenvalues₀ ⟨0, hk⟩) ∧
      eigenVec hA ⟨0, hk⟩ ⬝ᵥ eigenVec hA ⟨0, hk⟩ = 1 ∧
      eigenVec hA ⟨0, hk⟩ ⬝ᵥ (A *ᵥ eigenVec hA ⟨0, hk⟩) = hA.eigenvalues₀ ⟨0, hk⟩ := by
  have hb := fun x => (extrema_quad_bounds hA x _ _ (fun i => (extrema_eigenvalues_le hA hk i).1)
    (fun i => (extrema_eigenvalues_le hA hk i).2)).2
  have hv1 : eigenVec hA ⟨0, hk⟩ ⬝ᵥ eigenVec hA ⟨0, hk⟩ = 1 := by
    simp [eigen_eigenVec_dotProduct]
  refine ⟨⟨⟨_, hv1, (eigen_eigenVec_quad hA _).symm⟩, ?_⟩, ?_, hv1, eigen_eigenVec_quad hA _⟩
  · rintro q ⟨x, hx, rfl⟩
    have := hb x
    rwa [hx, mul_one] at this
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := extrema_dot_self_pos hx
    rw [div_le_iff₀ hpos]
    exact hb x

/-- Hansen, §A.15, p. 969, second bullet: `min_{x'x=1} x'Ax = min_{x≠0} x'Ax/x'x = λₖ`, with
solution `x = hₖ`. -/
theorem extrema_rayleigh_min {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsLeast {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)}
        (hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩) ∧
      (∀ x : k → ℝ, x ≠ 0 →
        hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ x)) ∧
      eigenVec hA ⟨Fintype.card k - 1, by omega⟩ ⬝ᵥ
          (A *ᵥ eigenVec hA ⟨Fintype.card k - 1, by omega⟩) =
        hA.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ := by
  have hb := fun x => (extrema_quad_bounds hA x _ _ (fun i => (extrema_eigenvalues_le hA hk i).1)
    (fun i => (extrema_eigenvalues_le hA hk i).2)).1
  have hv1 : eigenVec hA ⟨Fintype.card k - 1, by omega⟩ ⬝ᵥ
      eigenVec hA ⟨Fintype.card k - 1, by omega⟩ = 1 := by
    simp [eigen_eigenVec_dotProduct]
  refine ⟨⟨⟨_, hv1, (eigen_eigenVec_quad hA _).symm⟩, ?_⟩, ?_, eigen_eigenVec_quad hA _⟩
  · rintro q ⟨x, hx, rfl⟩
    have := hb x
    rwa [hx, mul_one] at this
  · intro x hx
    have hpos : 0 < x ⬝ᵥ x := extrema_dot_self_pos hx
    rw [le_div_iff₀ hpos]
    exact hb x

/-! ### Ky Fan -/

/-- The first `ℓ` indices of `Fin m` number `ℓ`. -/
theorem extrema_card_filter_lt {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    (Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ)).card = ℓ := by
  have : Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ) =
      Finset.univ.map (Fin.castLEEmb hℓ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h
      exact ⟨⟨j, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The rearrangement bound behind Ky Fan: for decreasing `λ` and weights `wⱼ ∈ [0, 1]` with
`∑ wⱼ = ℓ`, `∑ⱼ λⱼwⱼ ≤ λ₁ + ⋯ + λ_ℓ`. -/
theorem extrema_weighted_sum_le {m ℓ : ℕ} (hℓ : ℓ ≤ m) (lam : Fin m → ℝ) (hlam : Antitone lam)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hsum : ∑ j, w j = ℓ) :
    ∑ j, lam j * w j ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ), lam j := by
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · subst h0
    have hw : ∀ j, w j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp (by simpa using hsum) j
        (Finset.mem_univ j)
      exact this
    simp [hw]
  · set t := lam ⟨ℓ - 1, by omega⟩
    have hind : ∑ j : Fin m, (if (j : ℕ) < ℓ then (1 : ℝ) else 0) = ℓ := by
      rw [← Finset.sum_filter, Finset.sum_const, extrema_card_filter_lt hℓ, nsmul_eq_mul,
        mul_one]
    have hterm : ∀ j : Fin m, lam j * w j ≤
        (if (j : ℕ) < ℓ then lam j else 0) + t * (w j - if (j : ℕ) < ℓ then 1 else 0) := by
      intro j
      split_ifs with hj
      · have : t ≤ lam j := hlam (Fin.mk_le_mk.mpr (by omega))
        nlinarith [hw1 j]
      · have : lam j ≤ t := hlam (Fin.mk_le_mk.mpr (by omega))
        nlinarith [hw0 j]
    calc ∑ j, lam j * w j
        ≤ ∑ j : Fin m, ((if (j : ℕ) < ℓ then lam j else 0) +
            t * (w j - if (j : ℕ) < ℓ then 1 else 0)) := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ), lam j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hind,
          sub_self, mul_zero, add_zero, Finset.sum_filter]

/-- The lower rearrangement bound: for decreasing `λ` and weights `wⱼ ∈ [0, 1]` with
`∑ wⱼ = ℓ`, `∑ⱼ λⱼwⱼ ≥ λ_{m−ℓ+1} + ⋯ + λₘ`. -/
theorem extrema_weighted_sum_ge {m ℓ : ℕ} (hℓ : ℓ ≤ m) (lam : Fin m → ℝ) (hlam : Antitone lam)
    (w : Fin m → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (hsum : ∑ j, w j = ℓ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)), lam j ≤ ∑ j, lam j * w j := by
  have h := extrema_weighted_sum_le (Nat.sub_le m ℓ) lam hlam (fun j => 1 - w j)
    (fun j => by linarith [hw1 j]) (fun j => by linarith [hw0 j])
    (by rw [Finset.sum_sub_distrib, hsum]; simp [Nat.cast_sub hℓ])
  have hsplit : ∑ j, lam j = ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < m - ℓ), lam j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)), lam j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < m - ℓ)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
  linarith

omit [DecidableEq k] in
/-- The diagonal of a symmetric idempotent matrix lies in `[0, 1]`. -/
theorem extrema_diag_le_one {P : Matrix k k ℝ} (hP : P.IsHermitian) (hPP : P * P = P) (i : k) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  classical
  have h1 := eq_A_5 hP hPP (Pi.single i 1)
  have h0 := (idem_posSemidef hP hPP).diag_nonneg (i := i)
  refine ⟨h0, ?_⟩
  simpa [mulVec_single, dotProduct_single] using h1

/-- Ky Fan's identity: for `X'X = I_ℓ`, `tr(X'AX) = ∑ᵢ λᵢ wᵢ` with
`wᵢ = ∑ⱼ (H'X)ᵢⱼ² ∈ [0, 1]` and `∑ᵢ wᵢ = ℓ`. -/
theorem extrema_trace_weights {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    (Xᵀ * A * X).trace = ∑ i, hA.eigenvalues i * ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ∧
      (∀ i, 0 ≤ ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ∧ ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 ≤ 1) ∧
      ∑ i, ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 = ℓ := by
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hA
  set Y := (eigenH hA)ᵀ * X with hY
  have hYY : Yᵀ * Y = 1 := by
    rw [hY, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (eigenH hA),
      h₂, Matrix.one_mul, hX]
  have hdiag : ∀ i, (Y * Yᵀ) i i = ∑ j, Y i j ^ 2 := by
    intro i
    simp [mul_apply, sq]
  have hP : (Y * Yᵀ).IsHermitian := by
    rw [loewner_isHermitian_iff, transpose_mul, transpose_transpose]
  have hPP : Y * Yᵀ * (Y * Yᵀ) = Y * Yᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, hYY, Matrix.one_mul]
  refine ⟨?_, fun i => by rw [← hdiag]; exact extrema_diag_le_one hP hPP i, ?_⟩
  · have hAe := (theorem_A_3 hA).1
    calc (Xᵀ * A * X).trace
        = (Xᵀ * (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ) * X).trace := by
          rw [← hAe]
      _ = (Yᵀ * diagonal hA.eigenvalues * Y).trace := by
          rw [hY, transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = ∑ i, hA.eigenvalues i * ∑ j, Y i j ^ 2 := by
          simp only [trace, diag, mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  · have := congrArg trace hYY
    rw [trace_mul_comm, trace_one, Fintype.card_fin] at this
    rw [← this]
    simp only [trace, diag]
    exact Finset.sum_congr rfl fun i _ => (hdiag i).symm

omit [DecidableEq k] in
/-- A diagonal entry of `X'AX` is the quadratic form in the corresponding column of `X`. -/
theorem extrema_quad_entry {l : Type*} (A : Matrix k k ℝ) (X : Matrix k l ℝ)
    (j : l) : (Xᵀ * A * X) j j = (fun a => X a j) ⬝ᵥ (A *ᵥ fun a => X a j) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The matrix of selected ordered eigenvectors `X = [h_{f(1)} ⋯ h_{f(ℓ)}]` (for injective `f`)
satisfies `X'X = I_ℓ` and `tr(X'AX) = ∑ⱼ λ_{f(j)}`. -/
theorem extrema_eigvec_matrix {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (f : Fin ℓ → Fin (Fintype.card k)) (hf : Function.Injective f) :
    (Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * (Matrix.of fun i j => eigenVec hA (f j) i) = 1 ∧
      ((Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * A *
        (Matrix.of fun i j => eigenVec hA (f j) i)).trace = ∑ j, hA.eigenvalues₀ (f j) := by
  constructor
  · ext a b
    rw [mul_apply, one_apply]
    have := eigen_eigenVec_dotProduct hA (f a) (f b)
    simp only [hf.eq_iff] at this
    rw [← this]
    rfl
  · simp only [trace, diag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extrema_quad_entry]
    exact eigen_eigenVec_quad hA (f j)

/-- The first `ℓ` indices of `Fin m` are the image of `Fin ℓ`. -/
theorem extrema_filter_lt_eq_map {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    Finset.univ.filter (fun j : Fin m => (j : ℕ) < ℓ) = Finset.univ.map (Fin.castLEEmb hℓ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
  constructor
  · intro h
    exact ⟨⟨j, h⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact i.isLt

/-- The shift `j ↦ m − ℓ + j` of `Fin ℓ` onto the last `ℓ` indices of `Fin m`. -/
def extremaShift {m ℓ : ℕ} (hℓ : ℓ ≤ m) : Fin ℓ ↪ Fin m :=
  ⟨fun j => ⟨m - ℓ + j, by have := j.isLt; omega⟩, by
    intro a b h
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

omit [Fintype k] [DecidableEq k] in
/-- The value of the shift. -/
theorem extrema_extremaShift_val {m ℓ : ℕ} (hℓ : ℓ ≤ m) (j : Fin ℓ) :
    ((extremaShift hℓ j : Fin m) : ℕ) = m - ℓ + j := rfl

/-- The last `ℓ` indices of `Fin m` are the image of `Fin ℓ` under `j ↦ m − ℓ + j`. -/
theorem extrema_filter_ge_eq_map {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    Finset.univ.filter (fun j : Fin m => m - ℓ ≤ (j : ℕ)) =
      Finset.univ.map (extremaShift hℓ) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    refine ⟨⟨j - (m - ℓ), by omega⟩, Fin.ext ?_⟩
    rw [extrema_extremaShift_val]
    simp only
    omega
  · rintro ⟨i, rfl⟩
    rw [extrema_extremaShift_val]
    omega

/-- Ky Fan's two bounds for any `X'X = I_ℓ`. -/
theorem extrema_kyFan_bounds {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j ≤ (Xᵀ * A * X).trace ∧
      (Xᵀ * A * X).trace ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          hA.eigenvalues₀ j := by
  obtain ⟨htr, hw, hsum⟩ := extrema_trace_weights hA X hX
  set w := fun i => ∑ j, ((eigenH hA)ᵀ * X) i j ^ 2 with hwdef
  have htr' : (Xᵀ * A * X).trace = ∑ j, hA.eigenvalues₀ j * w (eigenIdx k j) := by
    rw [htr, ← Equiv.sum_comp (eigenIdx k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(eigen_eigenvalues_eigenIdx hA j).1]
  have hsum' : ∑ j, w (eigenIdx k j) = ℓ := by
    rw [Equiv.sum_comp (eigenIdx k) w]
    exact hsum
  rw [htr']
  exact ⟨extrema_weighted_sum_ge hℓ _ hA.eigenvalues₀_antitone _ (fun j => (hw _).1)
      (fun j => (hw _).2) hsum',
    extrema_weighted_sum_le hℓ _ hA.eigenvalues₀_antitone _ (fun j => (hw _).1)
      (fun j => (hw _).2) hsum'⟩

/-- Hansen, §A.15, p. 969, third bullet (Ky Fan): for `ℓ ≤ k`,
`max_{X'X=I_ℓ} tr(X'AX) = λ₁ + ⋯ + λ_ℓ`, attained at `X = [h₁ ⋯ h_ℓ]`. -/
theorem extrema_kyFan_max {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        hA.eigenvalues₀ j) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := extrema_eigvec_matrix hA (Fin.castLE hℓ) (Fin.castLE_injective hℓ)
    refine ⟨_, h1, ?_⟩
    rw [h2, extrema_filter_lt_eq_map hℓ, Finset.sum_map]
    rfl
  · rintro q ⟨X, hX, rfl⟩
    exact (extrema_kyFan_bounds hA hℓ X hX).2

/-- Hansen, §A.15, p. 969, fourth bullet (Ky Fan): for `ℓ ≤ k`,
`min_{X'X=I_ℓ} tr(X'AX) = λ_{k−ℓ+1} + ⋯ + λₖ`, attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. -/
theorem extrema_kyFan_min {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2⟩ := extrema_eigvec_matrix hA (extremaShift hℓ) (extremaShift hℓ).injective
    refine ⟨_, h1, ?_⟩
    rw [h2, extrema_filter_ge_eq_map hℓ, Finset.sum_map]
  · rintro q ⟨X, hX, rfl⟩
    exact (extrema_kyFan_bounds hA hℓ X hX).1

/-- Hansen, §A.15, p. 969, the unnormalised Ky Fan forms: for `X` with `X'X` nonsingular,
`tr((X'X)⁻¹X'AX)` lies between the sums of the bottom and the top `ℓ` eigenvalues (and the
bounds are attained by the normalised maximisers of `extrema_kyFan_max`/`min`). -/
theorem extrema_kyFan_ratio {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (hℓ : ℓ ≤ Fintype.card k) (X : Matrix k (Fin ℓ) ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.eigenvalues₀ j ≤ ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace ∧
      ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          hA.eigenvalues₀ j := by
  have hinj : Function.Injective X.mulVec := by
    intro a b hab
    apply (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hX)))
    rw [← mulVec_mulVec, ← mulVec_mulVec, hab]
  have hS : (Xᵀ * X).PosDef := by
    have := (theorem_A_4_1 (1 : Matrix k k ℝ) X).2 PosDef.one
      ((loewner_rank_eq_card_iff_injective X).mpr hinj)
    simpa using this
  set R := psdSqrt hS.isHermitian with hR
  have hRt : Rᵀ = R := loewner_sqrt_transpose _
  have hRR : R * R = Xᵀ * X := loewner_sqrt_mul_self hS.posSemidef
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr (loewner_sqrt_det_ne_zero hS)
  set Y := X * R⁻¹ with hY
  have hYY : Yᵀ * Y = 1 := by
    rw [hY, transpose_mul, transpose_nonsing_inv, hRt, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ,
      ← hRR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul R hRu, Matrix.one_mul,
      mul_nonsing_inv R hRu]
  have htr : ((Xᵀ * X)⁻¹ * (Xᵀ * A * X)).trace = (Yᵀ * A * Y).trace := by
    rw [hY, ← hRR, Matrix.mul_inv_rev, transpose_mul, transpose_nonsing_inv, hRt]
    rw [show R⁻¹ * R⁻¹ * (Xᵀ * A * X) = R⁻¹ * (R⁻¹ * (Xᵀ * A * X)) by
      rw [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  exact extrema_kyFan_bounds hA hℓ Y hYY

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Generalised eigenvalues

Hansen (2022), §A.14 and Theorem A.5, pp. 967–968, and the generalised-eigenvalue extrema of
§A.15, pp. 969–970 (used by reduced-rank regression, Johansen's procedure and LIML).

For symmetric `A` and `B > 0`, with `S = B^{1/2}` (`psdSqrt`) and `T = S⁻¹`, the generalised
eigenvalues of `A` with respect to `B` are the eigenvalues of the symmetric matrix
`genC hB A = TAT` (`genEig hB A`, in decreasing order), and the generalised eigenvectors are
`V = TH` (`genVecMat`): `AV = BVΛ`, `V'BV = I` (`geneig_reduction`). Every root of
`det(μB − A) = 0` is one of them (`geneig_det_eq_zero_iff`).

Corrections:
* "If `A` and `B` are real and symmetric then the generalised eigenvalues are real" is false
  without `B` definite: `A = [0 1; 1 0]`, `B = diag(1, −1)` gives `det(μB − A) = −(μ² + 1)`
  (`geneig_real_printed_false`). With `B > 0` it holds (`geneig_roots_real`).
* Theorem A.5's displayed chain omits the factor `μ^{p−r}`: the correct identity is
  `μʳ det C det(μB − AC⁻¹A') = μᵖ det B det(μC − A'B⁻¹A)` (`theorem_A_5_det`); the printed
  `det(μB − AC⁻¹A') = (det B/det C) det(μC − A'B⁻¹A)` fails when `p ≠ r`
  (`theorem_A_5_printed_false`). The conclusions survive: the nonzero roots coincide
  (`theorem_A_5`) and `w = μ^{−1/2}C⁻¹A'v` solves (A.12) with `w'Cw = 1` (`theorem_A_5_vec`).
* §A.15: "max_{x'Bx=1} x'Ax = max_x x'Ax/x'x = μ₁" has the wrong denominator; it is `x'Bx`
  (`geneig_rayleigh_max`, `geneig_rayleigh_min`; `geneig_rayleigh_printed_false` with `k = 1`,
  `A = 1`, `B = 2`).

Also: the generalised Ky Fan maximum (`geneig_kyFan_max`) and the change of variables for the
determinant ratios (`geneig_change_vars_det`); the remaining generalised extrema are in `MinMax`.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §A.14, p. 967: `μ` solves the generalised characteristic equation
`det(μB − A) = 0` exactly when there is a nonzero `v` with `Av = Bvμ` (over any field). -/
theorem geneig_det_iff {K : Type*} [Field K] [Fintype k] [DecidableEq k] (A B : Matrix k k K)
    (μ : K) : (μ • B - A).det = 0 ↔ ∃ v : k → K, v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v) := by
  rw [← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]

omit [DecidableEq k] in
/-- Hansen, §A.14, p. 967: with the normalisation `v'Bv = 1`, `μ = v'Av`. -/
theorem geneig_normalised (A B : Matrix k k ℝ) (v : k → ℝ) (μ : ℝ)
    (hv : A *ᵥ v = μ • (B *ᵥ v)) (hn : v ⬝ᵥ (B *ᵥ v) = 1) : μ = v ⬝ᵥ (A *ᵥ v) := by
  rw [hv, dotProduct_smul, hn, smul_eq_mul, mul_one]

omit [DecidableEq k] in
/-- Hansen, §A.14, p. 968: if `Av = Bvμ` then `(B − A)v = Bv(1 − μ)`. -/
theorem geneig_one_sub (A B : Matrix k k ℝ) (v : k → ℝ) (μ : ℝ)
    (hv : A *ᵥ v = μ • (B *ᵥ v)) : (B - A) *ᵥ v = (1 - μ) • (B *ᵥ v) := by
  rw [sub_mulVec, hv, sub_smul, one_smul]

/-- The symmetric matrix `B^{-1/2}AB^{-1/2}` whose eigenvalues are the generalised eigenvalues. -/
noncomputable def genC {B : Matrix k k ℝ} (hB : B.PosDef) (A : Matrix k k ℝ) : Matrix k k ℝ :=
  (psdSqrt hB.isHermitian)⁻¹ * A * (psdSqrt hB.isHermitian)⁻¹

/-- Basic facts on `S = B^{1/2}`: `S' = S`, `SS = B`, `S⁻¹BS⁻¹ = I`, `S` nonsingular. -/
theorem geneig_sqrt_facts {B : Matrix k k ℝ} (hB : B.PosDef) :
    (psdSqrt hB.isHermitian)ᵀ = psdSqrt hB.isHermitian ∧
      psdSqrt hB.isHermitian * psdSqrt hB.isHermitian = B ∧
      (psdSqrt hB.isHermitian)⁻¹ * B * (psdSqrt hB.isHermitian)⁻¹ = 1 ∧
      IsUnit (psdSqrt hB.isHermitian).det := by
  have hSS := loewner_sqrt_mul_self hB.posSemidef
  have hSu : IsUnit (psdSqrt hB.isHermitian).det :=
    isUnit_iff_ne_zero.mpr (loewner_sqrt_det_ne_zero hB)
  refine ⟨loewner_sqrt_transpose _, hSS, ?_, hSu⟩
  have e : (psdSqrt hB.isHermitian)⁻¹ * (psdSqrt hB.isHermitian * psdSqrt hB.isHermitian) *
      (psdSqrt hB.isHermitian)⁻¹ = 1 := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul, mul_nonsing_inv _ hSu]
  rwa [hSS] at e

/-- `genC hB A` is symmetric when `A` is. -/
theorem geneig_genC_isHermitian {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) : (genC hB A).IsHermitian := by
  rw [loewner_isHermitian_iff] at hA ⊢
  rw [genC, transpose_mul, transpose_mul, transpose_nonsing_inv, (geneig_sqrt_facts hB).1, hA,
    Matrix.mul_assoc]

/-- The generalised eigenvalues `μ₁ ≥ ⋯ ≥ μₖ` of `A` with respect to `B > 0`. -/
noncomputable def genEig {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) : Fin (Fintype.card k) → ℝ :=
  (geneig_genC_isHermitian hB hA).eigenvalues₀

/-- The generalised eigenvector matrix `V = B^{-1/2}H`. -/
noncomputable def genVecMat {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) : Matrix k k ℝ :=
  (psdSqrt hB.isHermitian)⁻¹ * eigenH (geneig_genC_isHermitian hB hA)

/-- Hansen, §A.14, p. 968, the reduction to an ordinary eigenproblem: for symmetric `A` and
`B > 0`, `V = B^{-1/2}H` (with `H` the eigenvectors of `B^{-1/2}AB^{-1/2}`, eigenvalues `Λ`)
satisfies `AV = BVΛ` and `V'BV = I`. -/
theorem geneig_reduction {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) :
    A * genVecMat hB hA =
        B * genVecMat hB hA * diagonal (geneig_genC_isHermitian hB hA).eigenvalues ∧
      (genVecMat hB hA)ᵀ * B * genVecMat hB hA = 1 := by
  obtain ⟨hSt, hSS, hTBT, hSu⟩ := geneig_sqrt_facts hB
  have hC := geneig_genC_isHermitian hB hA
  obtain ⟨h₁, h₂⟩ := eigen_H_orthonormal hC
  have hCH : genC hB A * eigenH hC = eigenH hC * diagonal hC.eigenvalues := by
    have hD := eigen_HtAH hC
    calc genC hB A * eigenH hC = eigenH hC * ((eigenH hC)ᵀ * genC hB A * eigenH hC) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂, Matrix.one_mul]
      _ = eigenH hC * diagonal hC.eigenvalues := by rw [hD]
  set S := psdSqrt hB.isHermitian
  set H := eigenH hC
  constructor
  · -- `A S⁻¹ H = S (S⁻¹ A S⁻¹) H = S H Λ = B S⁻¹ H Λ`
    have hgC : genC hB A = S⁻¹ * A * S⁻¹ := rfl
    have e1 : A * (S⁻¹ * H) = S * (genC hB A * H) := by
      rw [hgC]
      simp only [← Matrix.mul_assoc, mul_nonsing_inv S hSu, Matrix.one_mul]
    have e2 : B * (S⁻¹ * H) = S * H := by
      rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hSu,
        Matrix.one_mul]
    change A * (S⁻¹ * H) = B * (S⁻¹ * H) * diagonal hC.eigenvalues
    rw [e1, hCH, e2, Matrix.mul_assoc]
  · change (S⁻¹ * H)ᵀ * B * (S⁻¹ * H) = 1
    rw [transpose_mul, transpose_nonsing_inv, hSt]
    calc Hᵀ * S⁻¹ * B * (S⁻¹ * H) = Hᵀ * (S⁻¹ * B * S⁻¹) * H := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hTBT, Matrix.mul_one, h₁]

/-- The generalised characteristic determinant factors through `genC`:
`det(μB − A) = det B · det(μI − B^{-1/2}AB^{-1/2})`. -/
theorem geneig_det_factor {B : Matrix k k ℝ} (hB : B.PosDef) (A : Matrix k k ℝ) (μ : ℝ) :
    (μ • B - A).det = B.det * (μ • (1 : Matrix k k ℝ) - genC hB A).det := by
  obtain ⟨-, hSS, -, hSu⟩ := geneig_sqrt_facts hB
  set S := psdSqrt hB.isHermitian
  have e : μ • B - A = S * (μ • (1 : Matrix k k ℝ) - genC hB A) * S := by
    rw [genC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hSS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv S hSu, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul S hSu, Matrix.mul_one]
  have hdB : B.det = S.det * S.det := by rw [← det_mul, hSS]
  rw [e, det_mul, det_mul, hdB]
  ring

/-- Hansen, §A.14, p. 968: the real roots of `det(μB − A) = 0` are exactly the generalised
eigenvalues `μ₁, …, μₖ` (the eigenvalues of `B^{-1/2}AB^{-1/2}`). -/
theorem geneig_det_eq_zero_iff {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (μ : ℝ) :
    (μ • B - A).det = 0 ↔ ∃ j, genEig hB hA j = μ := by
  rw [geneig_det_factor hB A μ, mul_eq_zero, or_iff_right hB.det_pos.ne']
  have hC := geneig_genC_isHermitian hB hA
  have hsc : (scalar k μ : Matrix k k ℝ) = μ • 1 := by
    ext a b
    simp [scalar_apply, diagonal_apply, one_apply]
  have e : (μ • (1 : Matrix k k ℝ) - genC hB A).det = ∏ i, (μ - hC.eigenvalues i) := by
    rw [← hsc, ← eval_charpoly, hC.charpoly_eq, Polynomial.eval_prod]
    simp
  rw [e, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, -, hi⟩
    obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    exact ⟨j, by rw [genEig, ← (eigen_eigenvalues_eigenIdx hC j).1]; linarith⟩
  · rintro ⟨j, hj⟩
    refine ⟨eigenIdx k j, Finset.mem_univ _, ?_⟩
    rw [(eigen_eigenvalues_eigenIdx hC j).1]
    rw [genEig] at hj
    linarith

/-- Hansen, §A.14, p. 968, corrected: for real symmetric `A` and `B > 0` every complex root of
`det(μB − A) = 0` is real. -/
theorem geneig_roots_real {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (μ : ℂ) (hμ : (μ • eigenC B - eigenC A).det = 0) : μ.im = 0 := by
  obtain ⟨-, hSS, -, hSu⟩ := geneig_sqrt_facts hB
  set S := psdSqrt hB.isHermitian
  have hC := geneig_genC_isHermitian hB hA
  have e : μ • eigenC B - eigenC A =
      eigenC S * (μ • (1 : Matrix k k ℂ) - eigenC (genC hB A)) * eigenC S := by
    have hA' : A = S * genC hB A * S := by
      rw [genC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv S hSu, Matrix.one_mul,
        Matrix.mul_assoc, nonsing_inv_mul S hSu, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Matrix.map_mul, hSS, ← Matrix.map_mul, ← Matrix.map_mul, ← hA']
  rw [e, det_mul, det_mul] at hμ
  have hSc : (eigenC S).det ≠ 0 := by
    have h := RingHom.map_det (algebraMap ℝ ℂ) S
    rw [RingHom.mapMatrix_apply] at h
    rw [eigenC, ← h]
    exact (map_ne_zero _).mpr (isUnit_iff_ne_zero.mp hSu)
  have hroot : (μ • (1 : Matrix k k ℂ) - eigenC (genC hB A)).det = 0 := by
    rcases mul_eq_zero.mp hμ with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hSc
      · exact h'
    · exact absurd h hSc
  have hmem : μ ∈ (eigenC (genC hB A)).charpoly.roots := by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly]
    rw [show (scalar k μ : Matrix k k ℂ) = μ • 1 by
      ext a b; simp [scalar_apply, diagonal_apply, one_apply]]
    exact hroot
  exact eigen_roots_real hC μ hmem

/-- Hansen, §A.14, p. 968, as printed ("if `A` and `B` are real and symmetric then the generalised
eigenvalues are real") is false: for `A = [0 1; 1 0]` and `B = diag(1, −1)`, `μ = i` solves
`det(μB − A) = 0`. -/
theorem geneig_real_printed_false :
    ¬ ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ), A.IsHermitian → B.IsHermitian →
      ∀ μ : ℂ, (μ • eigenC B - eigenC A).det = 0 → μ.im = 0 := by
  intro h
  have hA : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have hB : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have := h _ _ hA hB Complex.I (by
    rw [det_fin_two]
    simp [eigenC])
  simp at this

/-! ### Theorem A.5 -/

/-- **Theorem A.5** (Hansen, p. 968), the determinant identity behind it, corrected: for
nonsingular `p × p` `B`, `r × r` `C` and `p × r` `A`,
`μʳ det C · det(μB − AC⁻¹A') = μᵖ det B · det(μC − A'B⁻¹A)`. (The book's display omits the factor
`μ^{p−r}`.) -/
theorem theorem_A_5_det {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    (B : Matrix p p ℝ) (C : Matrix r r ℝ) (A : Matrix p r ℝ) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    μ ^ Fintype.card r * C.det * (μ • B - A * C⁻¹ * Aᵀ).det =
      μ ^ Fintype.card p * B.det * (μ • C - Aᵀ * B⁻¹ * A).det := by
  have hμB : (μ • B).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hμ) hB
  have h1 := theorem_A_1_8 (μ • B) A Aᵀ C hμB hC
  have hinv : (μ • B)⁻¹ = μ⁻¹ • B⁻¹ := by
    apply inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul,
      mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)]
  have h2 : (C - Aᵀ * (μ • B)⁻¹ * A) = μ⁻¹ • (μ • C - Aᵀ * B⁻¹ * A) := by
    rw [hinv, smul_sub, smul_smul, inv_mul_cancel₀ hμ, one_smul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [h1, h2, det_smul, det_smul]
  have hpow : μ ^ Fintype.card r * μ⁻¹ ^ Fintype.card r = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hμ, one_pow]
  calc μ ^ Fintype.card r * C.det * (μ ^ Fintype.card p * B.det / C.det *
        (μ⁻¹ ^ Fintype.card r * (μ • C - Aᵀ * B⁻¹ * A).det))
      = (μ ^ Fintype.card r * μ⁻¹ ^ Fintype.card r) * (C.det / C.det) *
          (μ ^ Fintype.card p * B.det * (μ • C - Aᵀ * B⁻¹ * A).det) := by ring
    _ = _ := by rw [hpow, div_self hC]; ring

/-- **Theorem A.5** (Hansen, p. 968): for nonsingular `B` (`p × p`) and `C` (`r × r`), the
generalised eigenvalue problems `det(μB − AC⁻¹A') = 0` (A.8) and `det(μC − A'B⁻¹A) = 0` (A.9)
have the same nonzero roots. -/
theorem theorem_A_5 {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    (B : Matrix p p ℝ) (C : Matrix r r ℝ) (A : Matrix p r ℝ) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    (μ • B - A * C⁻¹ * Aᵀ).det = 0 ↔ (μ • C - Aᵀ * B⁻¹ * A).det = 0 := by
  have h := theorem_A_5_det B C A hB hC μ hμ
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hμ) hB)
    · exact h
  · intro h0
    rw [h0, mul_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (mul_ne_zero (pow_ne_zero _ hμ) hC)
    · exact h

/-- **Theorem A.5** (Hansen, p. 968), the eigenvectors (A.10)–(A.12): for nonsingular `B` and
`C` and `μ > 0`, if `Bvμ = AC⁻¹A'v` (A.11) with `v'Bv = 1`, then `w = μ^{−1/2}C⁻¹A'v` (A.10)
satisfies `Cwμ = A'B⁻¹Aw` (A.12) and `w'Cw = 1`. -/
theorem theorem_A_5_vec {p r : Type*} [Fintype p] [Fintype r] [DecidableEq p] [DecidableEq r]
    (B : Matrix p p ℝ) (C : Matrix r r ℝ) (A : Matrix p r ℝ) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (μ : ℝ) (hμ : 0 < μ) (v : p → ℝ)
    (hv : μ • (B *ᵥ v) = (A * C⁻¹ * Aᵀ) *ᵥ v) (hn : v ⬝ᵥ (B *ᵥ v) = 1) :
    μ • (C *ᵥ ((Real.sqrt μ)⁻¹ • (C⁻¹ *ᵥ (Aᵀ *ᵥ v)))) =
        (Aᵀ * B⁻¹ * A) *ᵥ ((Real.sqrt μ)⁻¹ • (C⁻¹ *ᵥ (Aᵀ *ᵥ v))) ∧
      ((Real.sqrt μ)⁻¹ • (C⁻¹ *ᵥ (Aᵀ *ᵥ v))) ⬝ᵥ
        (C *ᵥ ((Real.sqrt μ)⁻¹ • (C⁻¹ *ᵥ (Aᵀ *ᵥ v)))) = 1 := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hss : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hCC : C *ᵥ (C⁻¹ *ᵥ (Aᵀ *ᵥ v)) = Aᵀ *ᵥ v := by
    rw [mulVec_mulVec, mul_nonsing_inv C hCu, one_mulVec]
  have hBB : B⁻¹ *ᵥ (B *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul B hBu, one_mulVec]
  constructor
  · rw [mulVec_smul, hCC]
    have e : (Aᵀ * B⁻¹ * A) *ᵥ ((Real.sqrt μ)⁻¹ • (C⁻¹ *ᵥ (Aᵀ *ᵥ v))) =
        (Real.sqrt μ)⁻¹ • (Aᵀ *ᵥ (B⁻¹ *ᵥ ((A * C⁻¹ * Aᵀ) *ᵥ v))) := by
      rw [mulVec_smul]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e, ← hv, mulVec_smul, mulVec_smul, hBB, smul_comm]
  · rw [mulVec_smul, hCC, smul_dotProduct, dotProduct_smul, smul_smul]
    have hq : (C⁻¹ *ᵥ (Aᵀ *ᵥ v)) ⬝ᵥ (Aᵀ *ᵥ v) = μ := by
      calc (C⁻¹ *ᵥ (Aᵀ *ᵥ v)) ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ (C⁻¹ *ᵥ (Aᵀ *ᵥ v))) := by
            rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
        _ = v ⬝ᵥ (μ • (B *ᵥ v)) := by
            rw [hv]
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = μ := by rw [dotProduct_smul, hn, smul_eq_mul, mul_one]
    rw [hq, smul_eq_mul, ← mul_inv, hss, inv_mul_cancel₀ hμ.ne']

/-- Hansen, Theorem A.5, p. 968, the printed identity `det(μB − AC⁻¹A') =
(det B/det C) det(μC − A'B⁻¹A)` is false when `p ≠ r`: with `p = 2`, `r = 1`, `B = I₂`, `C = 1`,
`A = (1, 0)'` and `μ = 2` the two sides are `2` and `1`. -/
theorem theorem_A_5_printed_false :
    ¬ ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
      (A : Matrix (Fin 2) (Fin 1) ℝ) (μ : ℝ), B.det ≠ 0 → C.det ≠ 0 → μ ≠ 0 →
      (μ • B - A * C⁻¹ * Aᵀ).det = B.det / C.det * (μ • C - Aᵀ * B⁻¹ * A).det := by
  intro h
  have := h 1 1 !![1; 0] 2 (by simp) (by simp) (by norm_num)
  simp [det_fin_two, det_unique, mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at this
  norm_num at this

/-! ### Generalised extrema -/

/-- The change of variables `x = B^{-1/2}y`: `x'Bx = y'y` and `x'Ax = y'(B^{-1/2}AB^{-1/2})y`. -/
theorem geneig_change_vars {B : Matrix k k ℝ} (hB : B.PosDef) (A : Matrix k k ℝ) (y : k → ℝ) :
    ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y) ⬝ᵥ (B *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y)) = y ⬝ᵥ y ∧
      ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y) ⬝ᵥ (A *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y)) =
        y ⬝ᵥ (genC hB A *ᵥ y) := by
  obtain ⟨hSt, -, hTBT, -⟩ := geneig_sqrt_facts hB
  have key : ∀ M : Matrix k k ℝ, ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y) ⬝ᵥ
      (M *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y)) =
      y ⬝ᵥ (((psdSqrt hB.isHermitian)⁻¹ * M * (psdSqrt hB.isHermitian)⁻¹) *ᵥ y) := by
    intro M
    have hT : ((psdSqrt hB.isHermitian)⁻¹)ᵀ = (psdSqrt hB.isHermitian)⁻¹ := by
      rw [transpose_nonsing_inv, hSt]
    calc ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y))
        = (y ᵥ* ((psdSqrt hB.isHermitian)⁻¹)ᵀ) ⬝ᵥ
            (M *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y)) := by rw [vecMul_transpose]
      _ = y ⬝ᵥ (((psdSqrt hB.isHermitian)⁻¹)ᵀ *ᵥ (M *ᵥ ((psdSqrt hB.isHermitian)⁻¹ *ᵥ y))) :=
            (dotProduct_mulVec _ _ _).symm
      _ = _ := by
            rw [hT]
            simp only [mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨?_, key A⟩
  rw [key B, hTBT, one_mulVec]

/-- Hansen, §A.15, p. 969 (generalised, corrected denominator): for symmetric `A` and `B > 0`,
`max_{x'Bx=1} x'Ax = max_{x≠0} x'Ax/x'Bx = μ₁`, attained at `x = B^{-1/2}h₁`. -/
theorem geneig_rayleigh_max {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ (B *ᵥ x) = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)} (genEig hB hA ⟨0, hk⟩) ∧
      ∀ x : k → ℝ, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ (B *ᵥ x)) ≤ genEig hB hA ⟨0, hk⟩ := by
  obtain ⟨-, -, -, hSu⟩ := geneig_sqrt_facts hB
  have hC := geneig_genC_isHermitian hB hA
  obtain ⟨⟨⟨y0, hy0, hq0⟩, hub⟩, hratio, -, -⟩ := extrema_rayleigh_max hC hk
  have hTS : ∀ x, (psdSqrt hB.isHermitian)⁻¹ *ᵥ (psdSqrt hB.isHermitian *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hSu, one_mulVec]
  refine ⟨⟨⟨(psdSqrt hB.isHermitian)⁻¹ *ᵥ y0, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [(geneig_change_vars hB A y0).1, hy0]
  · rw [(geneig_change_vars hB A y0).2]
    exact hq0
  · rintro q ⟨x, hx, rfl⟩
    have h1 := geneig_change_vars hB A (psdSqrt hB.isHermitian *ᵥ x)
    rw [hTS] at h1
    rw [h1.2]
    exact hub ⟨_, by rw [← h1.1]; exact hx, rfl⟩
  · intro x hx
    have h1 := geneig_change_vars hB A (psdSqrt hB.isHermitian *ᵥ x)
    rw [hTS] at h1
    rw [h1.1, h1.2]
    apply hratio
    intro h0
    apply hx
    rw [← hTS x, h0, mulVec_zero]

/-- Hansen, §A.15, p. 969 (generalised, corrected denominator): for symmetric `A` and `B > 0`,
`min_{x'Bx=1} x'Ax = min_{x≠0} x'Ax/x'Bx = μₖ`. -/
theorem geneig_rayleigh_min {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (hk : 0 < Fintype.card k) :
    IsLeast {q | ∃ x : k → ℝ, x ⬝ᵥ (B *ᵥ x) = 1 ∧ q = x ⬝ᵥ (A *ᵥ x)}
        (genEig hB hA ⟨Fintype.card k - 1, by omega⟩) ∧
      ∀ x : k → ℝ, x ≠ 0 →
        genEig hB hA ⟨Fintype.card k - 1, by omega⟩ ≤ x ⬝ᵥ (A *ᵥ x) / (x ⬝ᵥ (B *ᵥ x)) := by
  obtain ⟨-, -, -, hSu⟩ := geneig_sqrt_facts hB
  have hC := geneig_genC_isHermitian hB hA
  obtain ⟨⟨⟨y0, hy0, hq0⟩, hlb⟩, hratio, -⟩ := extrema_rayleigh_min hC hk
  have hTS : ∀ x, (psdSqrt hB.isHermitian)⁻¹ *ᵥ (psdSqrt hB.isHermitian *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hSu, one_mulVec]
  refine ⟨⟨⟨(psdSqrt hB.isHermitian)⁻¹ *ᵥ y0, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [(geneig_change_vars hB A y0).1, hy0]
  · rw [(geneig_change_vars hB A y0).2]
    exact hq0
  · rintro q ⟨x, hx, rfl⟩
    have h1 := geneig_change_vars hB A (psdSqrt hB.isHermitian *ᵥ x)
    rw [hTS] at h1
    rw [h1.2]
    exact hlb ⟨_, by rw [← h1.1]; exact hx, rfl⟩
  · intro x hx
    have h1 := geneig_change_vars hB A (psdSqrt hB.isHermitian *ᵥ x)
    rw [hTS] at h1
    rw [h1.1, h1.2]
    apply hratio
    intro h0
    apply hx
    rw [← hTS x, h0, mulVec_zero]

/-- Hansen, §A.15, p. 969, the generalised extremum as printed, `max_{x'Bx=1} x'Ax =
max_x x'Ax/x'x`, is false: for `k = 1`, `A = 1`, `B = 2` the first maximum is `1/2` and the
second is `1`, so no number is both. -/
theorem geneig_rayleigh_printed_false :
    ¬ ∃ μ : ℝ, IsGreatest {q | ∃ x : Fin 1 → ℝ, x ⬝ᵥ (!![(2 : ℝ)] *ᵥ x) = 1 ∧
        q = x ⬝ᵥ (!![(1 : ℝ)] *ᵥ x)} μ ∧
      IsGreatest {q | ∃ x : Fin 1 → ℝ, x ≠ 0 ∧
        q = x ⬝ᵥ (!![(1 : ℝ)] *ᵥ x) / (x ⬝ᵥ x)} μ := by
  rintro ⟨μ, ⟨⟨x, hx, rfl⟩, -⟩, -, h2⟩
  have hone : (1 : ℝ) ∈ {q | ∃ x : Fin 1 → ℝ, x ≠ 0 ∧
      q = x ⬝ᵥ (!![(1 : ℝ)] *ᵥ x) / (x ⬝ᵥ x)} := by
    refine ⟨fun _ => 1, fun h => by simpa using congrFun h 0, ?_⟩
    simp [dotProduct]
  have := h2 hone
  simp [dotProduct, mulVec] at hx this
  nlinarith [hx, this]

/-- Hansen, §A.15, p. 970 (generalised Ky Fan): for symmetric `A`, `B > 0` and `ℓ ≤ k`,
`max_{X'BX=I_ℓ} tr(X'AX) = μ₁ + ⋯ + μ_ℓ`. -/
theorem geneig_kyFan_max {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        genEig hB hA j) := by
  obtain ⟨hSt, -, hTBT, hSu⟩ := geneig_sqrt_facts hB
  have hC := geneig_genC_isHermitian hB hA
  obtain ⟨⟨Y0, hY0, hq0⟩, hub⟩ := extrema_kyFan_max hC hℓ
  set T := (psdSqrt hB.isHermitian)⁻¹
  set S := psdSqrt hB.isHermitian
  have hT : Tᵀ = T := by rw [transpose_nonsing_inv, hSt]
  have key : ∀ (Y : Matrix k (Fin ℓ) ℝ) (M : Matrix k k ℝ),
      (T * Y)ᵀ * M * (T * Y) = Yᵀ * (T * M * T) * Y := by
    intro Y M
    rw [transpose_mul, hT]
    simp only [Matrix.mul_assoc]
  have hTS : ∀ X : Matrix k (Fin ℓ) ℝ, T * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul]
  refine ⟨⟨T * Y0, by rw [key, hTBT, Matrix.mul_one, hY0], ?_⟩, ?_⟩
  · rw [key]
    exact hq0
  · rintro q ⟨X, hX, rfl⟩
    have e := key (S * X)
    rw [hTS] at e
    rw [e A]
    exact hub ⟨_, by rw [← hX, e B, hTBT, Matrix.mul_one], rfl⟩

/-- Hansen, §A.15, p. 970, the change of variables: for nonsingular symmetric `C`,
`{det(X'CACX)/det(X'CBCX)} = {det(X'AX)/det(X'BX)}` as `X` ranges over all `k × ℓ` matrices, so
their maxima and minima agree. -/
theorem geneig_change_vars_det {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ] (A B C : Matrix k k ℝ)
    (hC : C.det ≠ 0) (hCs : Cᵀ = C) :
    {q | ∃ X : Matrix k ℓ ℝ, q = (Xᵀ * C * A * C * X).det / (Xᵀ * C * B * C * X).det} =
      {q | ∃ X : Matrix k ℓ ℝ, q = (Xᵀ * A * X).det / (Xᵀ * B * X).det} := by
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  ext q
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨C * X, ?_⟩
    rw [transpose_mul, hCs]
    simp only [Matrix.mul_assoc]
  · rintro ⟨X, rfl⟩
    refine ⟨C⁻¹ * X, ?_⟩
    have hCi : (C⁻¹)ᵀ = C⁻¹ := by rw [transpose_nonsing_inv, hCs]
    rw [transpose_mul, hCi]
    have e : ∀ M : Matrix k k ℝ, Xᵀ * C⁻¹ * C * M * C * (C⁻¹ * X) = Xᵀ * M * X := by
      intro M
      rw [Matrix.mul_assoc Xᵀ C⁻¹ C, nonsing_inv_mul C hCu, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ C C⁻¹, mul_nonsing_inv C hCu, Matrix.mul_one]
    rw [e A, e B]

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Courant–Fischer, Poincaré separation, and determinant extrema

Hansen (2022), §A.15, pp. 969–970, the determinant bullets (cited by the book to Magnus and
Neudecker 2019, Thm 11.15), proved here through the Poincaré separation theorem.

* A dimension count (`minmax_exists_kernel`): fewer linear constraints than free coordinates
  leave a nonzero solution.
* Courant–Fischer bounds on restricted supports (`minmax_quad_le`, `minmax_quad_ge`).
* **Poincaré separation** (`minmax_poincare`): for `X'X = I_ℓ` the ordered eigenvalues `μⱼ` of
  `X'AX` satisfy `λ_{k−ℓ+j} ≤ μⱼ ≤ λⱼ`.
* Determinant extrema for `A > 0` (`minmax_det_max`, `minmax_det_min`):
  `max_{X'X=I_ℓ} det(X'AX) = λ₁⋯λ_ℓ`, `min = λ_{k−ℓ+1}⋯λₖ`, attained at the corresponding
  eigenvectors.
* The `I − A` bullets (`minmax_det_one_sub_max`, `minmax_det_one_sub_min`): with `A ≥ 0` and
  `I − A ≥ 0`, `max det(X'(I − A)X) = ∏(1 − λ_{k−ℓ+j})` and `min = ∏(1 − λⱼ)`. Hansen states
  them under `A > 0` only; they need `I − A ≥ 0` (otherwise the factors `1 − λ` can be negative
  and the product order reverses) — the setting of canonical correlations, where they are used.
  Counterexample: `A = diag(3, 3, 1/2)`, `ℓ = 2` (`minmax_det_one_sub_printed_false`).
* The generalised versions (p. 970) by the change of variables `X = B^{-1/2}Y`
  (`minmax_gen_transfer`): `max/min_{X'BX=I} det(X'AX)` (`minmax_gen_det`), the Ky Fan minimum
  (`minmax_gen_kyFan_min`), and the `I − A` bullets, which must read `B − A`
  (`minmax_gen_det_one_sub`; counterexample `minmax_gen_det_one_sub_printed_false`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- The dimension count: for a matrix `N` (rows `U`, columns `l`) and a set `T` of columns with
`|U| < |T|`, there is a nonzero `c` supported on `T` with `Nc = 0`. -/
theorem minmax_exists_kernel {l : Type*} [Fintype l] (N : Matrix k l ℝ)
    (T : Finset l) (U : Finset k) (hTU : U.card < T.card) :
    ∃ c : l → ℝ, c ≠ 0 ∧ (∀ t ∉ T, c t = 0) ∧ ∀ u ∈ U, (N *ᵥ c) u = 0 := by
  classical
  set M : Matrix U T ℝ := fun u t => N u t
  have hlt : Module.finrank ℝ (U → ℝ) < Module.finrank ℝ (T → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hTU
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  rw [LinearMap.mem_ker, mulVecLin_apply] at hd
  refine ⟨fun t => if h : t ∈ T then d ⟨t, h⟩ else 0, ?_, ?_, ?_⟩
  · intro h0
    apply hd0
    ext ⟨t, ht⟩
    have := congrFun h0 t
    simp only [ht, dite_true, Pi.zero_apply] at this
    exact this
  · intro t ht
    simp [ht]
  · intro u hu
    have hsum : (N *ᵥ fun t => if h : t ∈ T then d ⟨t, h⟩ else 0) u =
        ∑ t : T, N u t * d t := by
      simp only [mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun t _ ht => by simp [ht]),
        ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [t.2]
    rw [hsum]
    exact congrFun hd ⟨u, hu⟩

/-- Courant–Fischer on a restricted support: if `(H'x)ₘ = 0` for `m ∈ U` and `λₘ ≤ c` off `U`,
then `x'Ax ≤ c·x'x`. -/
theorem minmax_quad_le {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (U : Finset k)
    (hx : ∀ m ∈ U, ((eigenH hA)ᵀ *ᵥ x) m = 0) (c : ℝ) (hc : ∀ m ∉ U, hA.eigenvalues m ≤ c) :
    x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : m ∈ U
  · rw [hx m hm]; simp
  · exact mul_le_mul_of_nonneg_right (hc m hm) (sq_nonneg _)

/-- Courant–Fischer on a restricted support: if `(H'x)ₘ = 0` for `m ∈ U` and `λₘ ≥ c` off `U`,
then `x'Ax ≥ c·x'x`. -/
theorem minmax_quad_ge {A : Matrix k k ℝ} (hA : A.IsHermitian) (x : k → ℝ) (U : Finset k)
    (hx : ∀ m ∈ U, ((eigenH hA)ᵀ *ᵥ x) m = 0) (c : ℝ) (hc : ∀ m ∉ U, c ≤ hA.eigenvalues m) :
    c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [eigen_quadForm hA, eigen_dotProduct_self hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hm : m ∈ U
  · rw [hx m hm]; simp
  · exact mul_le_mul_of_nonneg_right (hc m hm) (sq_nonneg _)

omit [DecidableEq k] in
/-- An orthonormal `k × ℓ` matrix has `ℓ ≤ k`. -/
theorem minmax_card_le {ℓ : ℕ} (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) :
    ℓ ≤ Fintype.card k := by
  have h := rank_transpose_mul_self X
  rw [hX, rank_one, Fintype.card_fin] at h
  rw [h]
  exact rank_le_card_height X

omit [DecidableEq k] in
/-- Transport of quadratic forms: `y'(M'AM)y = (My)'A(My)`. -/
theorem minmax_quad_transport {l : Type*} [Fintype l] (M : Matrix k l ℝ) (A : Matrix k k ℝ)
    (y : l → ℝ) : y ⬝ᵥ ((Mᵀ * A * M) *ᵥ y) = (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

omit [DecidableEq k] in
/-- Counting through a bijection: `|{b : p(e⁻¹b)}| = |{a : p a}|`. -/
theorem minmax_card_filter_equiv {α : Type*} [Fintype α] (e : α ≃ k) (p : α → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun b => p (e.symm b))).card = (Finset.univ.filter p).card := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]

/-- The indices `a ≥ i` of `Fin n` number `n − i`. -/
theorem minmax_card_filter_ge {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter (fun a : Fin n => i ≤ (a : ℕ))).card = n - i := by
  have e : Finset.univ.filter (fun a : Fin n => i ≤ (a : ℕ)) =
      Finset.univ.filter (fun a : Fin n => n - (n - i) ≤ (a : ℕ)) :=
    Finset.filter_congr fun a _ => by rw [Nat.sub_sub_self hi]
  rw [e, extrema_filter_ge_eq_map (Nat.sub_le n i), Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- **Poincaré separation** (the core of Hansen's §A.15 determinant bullets): for symmetric `A`
and `X'X = I_ℓ`, the ordered eigenvalues `μ₁ ≥ ⋯ ≥ μ_ℓ` of `X'AX` satisfy
`λ_{k−ℓ+j} ≤ μⱼ ≤ λⱼ`. -/
theorem minmax_poincare {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (X : Matrix k (Fin ℓ) ℝ) (hX : Xᵀ * X = 1) (hB : (Xᵀ * A * X).IsHermitian)
    (j : Fin (Fintype.card (Fin ℓ))) :
    hA.eigenvalues₀ ⟨Fintype.card k - ℓ + j,
        by have := minmax_card_le X hX; have := j.isLt; simp at this; omega⟩ ≤
        hB.eigenvalues₀ j ∧
      hB.eigenvalues₀ j ≤ hA.eigenvalues₀ ⟨j,
        by have := minmax_card_le X hX; have := j.isLt; simp at this; omega⟩ := by
  have hℓ := minmax_card_le X hX
  have hcard : Fintype.card (Fin ℓ) = ℓ := Fintype.card_fin ℓ
  have hj : (j : ℕ) < ℓ := by have := j.isLt; omega
  obtain ⟨hG1, -⟩ := eigen_H_orthonormal hB
  set G := eigenH hB with hGdef
  set H := eigenH hA with hHdef
  -- the common step: from a nonzero `c` with the right support to an inequality
  have step : ∀ (T : Finset (Fin ℓ)) (U : Finset k) (lo hi : ℝ), U.card < T.card →
      (∀ t ∈ T, lo ≤ hB.eigenvalues t) → (∀ m ∉ U, hA.eigenvalues m ≤ hi) → lo ≤ hi := by
    intro T U lo hi hTU hT hU
    obtain ⟨c, hc0, hcT, hcU⟩ := minmax_exists_kernel (Hᵀ * X * G) T U hTU
    have hGc : Gᵀ *ᵥ (G *ᵥ c) = c := by rw [mulVec_mulVec, hG1, one_mulVec]
    have hyy : (G *ᵥ c) ⬝ᵥ (G *ᵥ c) = c ⬝ᵥ c := by
      have := minmax_quad_transport G 1 c
      rw [Matrix.mul_one, hG1, one_mulVec, one_mulVec] at this
      exact this.symm
    have hxx : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (X *ᵥ (G *ᵥ c)) = c ⬝ᵥ c := by
      have := minmax_quad_transport X 1 (G *ᵥ c)
      rw [Matrix.mul_one, hX, one_mulVec, one_mulVec] at this
      rw [← this, hyy]
    have hpos : 0 < c ⬝ᵥ c := extrema_dot_self_pos hc0
    have h1 : lo * (c ⬝ᵥ c) ≤ (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) := by
      rw [← minmax_quad_transport, ← hyy]
      refine minmax_quad_ge hB (G *ᵥ c) Tᶜ (fun m hm => ?_) lo (fun m hm => ?_)
      · rw [hGc]; exact hcT m (Finset.mem_compl.mp hm)
      · exact hT m (by simpa using hm)
    have h2 : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) ≤ hi * (c ⬝ᵥ c) := by
      rw [← hxx]
      refine minmax_quad_le hA _ U (fun m hm => ?_) hi hU
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hcU m hm
    exact le_of_mul_le_mul_right (h1.trans h2) hpos
  have step2 : ∀ (T : Finset (Fin ℓ)) (U : Finset k) (lo hi : ℝ), U.card < T.card →
      (∀ t ∈ T, hB.eigenvalues t ≤ hi) → (∀ m ∉ U, lo ≤ hA.eigenvalues m) → lo ≤ hi := by
    intro T U lo hi hTU hT hU
    obtain ⟨c, hc0, hcT, hcU⟩ := minmax_exists_kernel (Hᵀ * X * G) T U hTU
    have hGc : Gᵀ *ᵥ (G *ᵥ c) = c := by rw [mulVec_mulVec, hG1, one_mulVec]
    have hyy : (G *ᵥ c) ⬝ᵥ (G *ᵥ c) = c ⬝ᵥ c := by
      have := minmax_quad_transport G 1 c
      rw [Matrix.mul_one, hG1, one_mulVec, one_mulVec] at this
      exact this.symm
    have hxx : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (X *ᵥ (G *ᵥ c)) = c ⬝ᵥ c := by
      have := minmax_quad_transport X 1 (G *ᵥ c)
      rw [Matrix.mul_one, hX, one_mulVec, one_mulVec] at this
      rw [← this, hyy]
    have hpos : 0 < c ⬝ᵥ c := extrema_dot_self_pos hc0
    have h1 : (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) ≤ hi * (c ⬝ᵥ c) := by
      rw [← minmax_quad_transport, ← hyy]
      refine minmax_quad_le hB (G *ᵥ c) Tᶜ (fun m hm => ?_) hi (fun m hm => ?_)
      · rw [hGc]; exact hcT m (Finset.mem_compl.mp hm)
      · exact hT m (by simpa using hm)
    have h2 : lo * (c ⬝ᵥ c) ≤ (X *ᵥ (G *ᵥ c)) ⬝ᵥ (A *ᵥ (X *ᵥ (G *ᵥ c))) := by
      rw [← hxx]
      refine minmax_quad_ge hA _ U (fun m hm => ?_) lo hU
      rw [mulVec_mulVec, mulVec_mulVec]
      exact hcU m hm
    exact le_of_mul_le_mul_right (h2.trans h1) hpos
  have eA : ∀ m, hA.eigenvalues m = hA.eigenvalues₀ ((eigenIdx k).symm m) := fun m => rfl
  have eB : ∀ t, hB.eigenvalues t = hB.eigenvalues₀ ((eigenIdx (Fin ℓ)).symm t) := fun t => rfl
  constructor
  · -- lower bound: `T = {μ-indices ≥ j}`, `U = {λ-indices > k − ℓ + j}`
    refine step2 (Finset.univ.filter fun t => (j : ℕ) ≤ ((eigenIdx (Fin ℓ)).symm t : ℕ))
      (Finset.univ.filter fun m => Fintype.card k - ℓ + j + 1 ≤ ((eigenIdx k).symm m : ℕ))
      _ _ ?_ ?_ ?_
    · rw [minmax_card_filter_equiv (eigenIdx (Fin ℓ)) (fun a => (j : ℕ) ≤ (a : ℕ)),
        minmax_card_filter_equiv (eigenIdx k)
          (fun a => Fintype.card k - ℓ + j + 1 ≤ (a : ℕ)),
        minmax_card_filter_ge (by omega), minmax_card_filter_ge (by omega)]
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [eB]
      exact hB.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr ht)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm
      rw [eA]
      exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp; omega))
  · -- upper bound: `T = {μ-indices ≤ j}`, `U = {λ-indices < j}`
    refine step (Finset.univ.filter fun t => ((eigenIdx (Fin ℓ)).symm t : ℕ) < j + 1)
      (Finset.univ.filter fun m => ((eigenIdx k).symm m : ℕ) < j) _ _ ?_ ?_ ?_
    · rw [minmax_card_filter_equiv (eigenIdx (Fin ℓ)) (fun a => (a : ℕ) < j + 1),
        minmax_card_filter_equiv (eigenIdx k) (fun a => (a : ℕ) < j),
        extrema_card_filter_lt (by omega), extrema_card_filter_lt (by omega)]
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [eB]
      exact hB.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by omega))
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      rw [eA]
      exact hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (by simp; omega))

/-- The determinant of a symmetric matrix is the product of its ordered eigenvalues. -/
theorem minmax_det_eq_prod₀ {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) : B.det = ∏ j, hB.eigenvalues₀ j := by
  rw [hB.det_eq_prod_eigenvalues, ← Equiv.prod_comp (eigenIdx n)]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact Finset.prod_congr rfl fun j _ => (eigen_eigenvalues_eigenIdx hB j).1

/-- `det(I − B) = ∏(1 − μⱼ)` for symmetric `B`. -/
theorem minmax_det_one_sub {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ}
    (hB : B.IsHermitian) : (1 - B).det = ∏ j, (1 - hB.eigenvalues₀ j) := by
  obtain ⟨-, h₂⟩ := eigen_H_orthonormal hB
  have hd : diagonal (fun i => 1 - hB.eigenvalues i) = 1 - diagonal hB.eigenvalues := by
    ext a b
    by_cases h : a = b <;> simp [one_apply, h]
  have e : 1 - B = eigenH hB * diagonal (fun i => 1 - hB.eigenvalues i) * (eigenH hB)ᵀ := by
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h₂, ← (theorem_A_3 hB).1]
  have hdet1 : (eigenH hB).det * (eigenH hB)ᵀ.det = 1 := by
    rw [← det_mul, h₂, det_one]
  rw [e, det_mul, det_mul, det_diagonal]
  calc (eigenH hB).det * (∏ i, (1 - hB.eigenvalues i)) * (eigenH hB)ᵀ.det
      = ((eigenH hB).det * (eigenH hB)ᵀ.det) * ∏ i, (1 - hB.eigenvalues i) := by ring
    _ = ∏ j, (1 - hB.eigenvalues₀ j) := by
      rw [hdet1, one_mul, ← Equiv.prod_comp (eigenIdx n)]
      exact Finset.prod_congr rfl fun j _ => by rw [(eigen_eigenvalues_eigenIdx hB j).1]

omit [DecidableEq k] in
/-- An off-diagonal entry of `X'AX`: `(X'AX)ₐ_b = xₐ'Ax_b` for the columns of `X`. -/
theorem minmax_entry {l : Type*} (A : Matrix k k ℝ) (X : Matrix k l ℝ) (a b : l) :
    (Xᵀ * A * X) a b = (fun i => X i a) ⬝ᵥ (A *ᵥ fun i => X i b) := by
  simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Selected ordered eigenvectors diagonalise `A`: for injective `f`,
`[h_{f(1)} ⋯ h_{f(ℓ)}]' A [h_{f(1)} ⋯ h_{f(ℓ)}] = diag(λ_{f(j)})`. -/
theorem minmax_eigvec_diag {A : Matrix k k ℝ} (hA : A.IsHermitian) {ℓ : ℕ}
    (f : Fin ℓ → Fin (Fintype.card k)) (hf : Function.Injective f) :
    (Matrix.of fun i j => eigenVec hA (f j) i)ᵀ * A * (Matrix.of fun i j => eigenVec hA (f j) i) =
      diagonal fun j => hA.eigenvalues₀ (f j) := by
  ext a b
  rw [minmax_entry]
  simp only [of_apply]
  rw [show (fun i => eigenVec hA (f b) i) = eigenVec hA (f b) from rfl, eigen_eigenVec_mulVec,
    dotProduct_smul, show (fun i => eigenVec hA (f a) i) = eigenVec hA (f a) from rfl,
    eigen_eigenVec_dotProduct, diagonal_apply]
  simp only [hf.eq_iff, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- Hansen, §A.15, p. 969, fifth bullet: for `A > 0` and `ℓ ≤ k`,
`max_{X'X=I_ℓ} det(X'AX) = λ₁⋯λ_ℓ`, attained at `X = [h₁ ⋯ h_ℓ]`. -/
theorem minmax_det_max {A : Matrix k k ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        hA.isHermitian.eigenvalues₀ j) := by
  have hAh := hA.isHermitian
  have hP : ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
      hAh.eigenvalues₀ j = ∏ j : Fin ℓ, hAh.eigenvalues₀ (Fin.castLE hℓ j) := by
    rw [extrema_filter_lt_eq_map hℓ, Finset.prod_map]
    rfl
  rw [hP]
  refine ⟨⟨_, (extrema_eigvec_matrix hAh _ (Fin.castLE_injective hℓ)).1, ?_⟩, ?_⟩
  · rw [minmax_eigvec_diag hAh _ (Fin.castLE_injective hℓ), det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      rw [loewner_isHermitian_iff] at hAh ⊢
      rw [transpose_mul, transpose_mul, transpose_transpose, hAh, Matrix.mul_assoc]
    have hBpsd : (Xᵀ * A * X).PosSemidef := (theorem_A_4_1 A X).1 hA.posSemidef
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_det_eq_prod₀ hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · rw [← (eigen_eigenvalues_eigenIdx hB _).1]
      exact hBpsd.eigenvalues_nonneg _
    · have := (minmax_poincare hAh X hX hB (i.cast hcard)).2
      refine this.trans (le_of_eq ?_)
      congr 1

/-- Hansen, §A.15, p. 969, sixth bullet: for `A > 0` and `ℓ ≤ k`,
`min_{X'X=I_ℓ} det(X'AX) = λ_{k−ℓ+1}⋯λₖ`, attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. -/
theorem minmax_det_min {A : Matrix k k ℝ} (hA : A.PosDef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * A * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        hA.isHermitian.eigenvalues₀ j) := by
  have hAh := hA.isHermitian
  have hP : ∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), hAh.eigenvalues₀ j =
      ∏ j : Fin ℓ, hAh.eigenvalues₀ (extremaShift hℓ j) := by
    rw [extrema_filter_ge_eq_map hℓ, Finset.prod_map]
  rw [hP]
  refine ⟨⟨_, (extrema_eigvec_matrix hAh _ (extremaShift hℓ).injective).1, ?_⟩, ?_⟩
  · rw [minmax_eigvec_diag hAh _ (extremaShift hℓ).injective, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      rw [loewner_isHermitian_iff] at hAh ⊢
      rw [transpose_mul, transpose_mul, transpose_transpose, hAh, Matrix.mul_assoc]
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_det_eq_prod₀ hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · rw [← (eigen_eigenvalues_eigenIdx hAh _).1]
      exact (hA.eigenvalues_pos _).le
    · have := (minmax_poincare hAh X hX hB (i.cast hcard)).1
      refine (le_of_eq ?_).trans this
      congr 1

/-- `X'(I − A)X = I − X'AX` for `X'X = I`. -/
theorem minmax_one_sub_congr {ℓ : ℕ} (A : Matrix k k ℝ) (X : Matrix k (Fin ℓ) ℝ)
    (hX : Xᵀ * X = 1) : Xᵀ * (1 - A) * X = 1 - Xᵀ * A * X := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hX]

/-- `I − diag(d) = diag(1 − d)`. -/
theorem minmax_one_sub_diagonal {n : Type*} [DecidableEq n] (d : n → ℝ) :
    1 - diagonal d = diagonal fun i => 1 - d i := by
  ext a b
  by_cases h : a = b <;> simp [one_apply, h]

/-- Hansen, §A.15, p. 969, seventh bullet, corrected: for symmetric `A` with `I − A ≥ 0` and
`ℓ ≤ k`, `max_{X'X=I_ℓ} det(X'(I − A)X) = ∏ (1 − λ_{k−ℓ+j})` over the `ℓ` smallest eigenvalues,
attained at `X = [h_{k−ℓ+1} ⋯ hₖ]`. (Hansen assumes `A > 0`; the bound needs `I − A ≥ 0`.) -/
theorem minmax_det_one_sub_max {A : Matrix k k ℝ} (hA : A.IsHermitian) (hIA : (1 - A).PosSemidef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        (1 - hA.eigenvalues₀ j)) := by
  have hP : ∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), (1 - hA.eigenvalues₀ j) =
      ∏ j : Fin ℓ, (1 - hA.eigenvalues₀ (extremaShift hℓ j)) := by
    rw [extrema_filter_ge_eq_map hℓ, Finset.prod_map]
  rw [hP]
  obtain ⟨h1, -⟩ := extrema_eigvec_matrix hA _ (extremaShift hℓ).injective
  refine ⟨⟨_, h1, ?_⟩, ?_⟩
  · rw [minmax_one_sub_congr A _ h1, minmax_eigvec_diag hA _ (extremaShift hℓ).injective,
      minmax_one_sub_diagonal, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      have hAs := (loewner_isHermitian_iff A).mp hA
      rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_transpose, hAs,
        Matrix.mul_assoc]
    have hIB : (1 - Xᵀ * A * X).PosSemidef := by
      rw [← minmax_one_sub_congr A X hX]
      exact (theorem_A_4_1 (1 - A) X).1 hIA
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_one_sub_congr A X hX, minmax_det_one_sub hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · have h0 := hIB.dotProduct_mulVec_nonneg (eigenVec hB (i.cast hcard))
      rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, eigen_eigenVec_quad,
        eigen_eigenVec_dotProduct] at h0
      simpa using h0
    · have := (minmax_poincare hA X hX hB (i.cast hcard)).1
      have e : hA.eigenvalues₀ (extremaShift hℓ i) = hA.eigenvalues₀ ⟨Fintype.card k - ℓ +
          (i.cast hcard : ℕ), by have := i.isLt; simp; omega⟩ := by
        congr 1
      rw [e]
      linarith

/-- Hansen, §A.15, p. 969, eighth bullet, corrected: for symmetric `A` with `I − A ≥ 0` and
`ℓ ≤ k`, `min_{X'X=I_ℓ} det(X'(I − A)X) = ∏ (1 − λⱼ)` over the `ℓ` largest eigenvalues, attained
at `X = [h₁ ⋯ h_ℓ]`. -/
theorem minmax_det_one_sub_min {A : Matrix k k ℝ} (hA : A.IsHermitian) (hIA : (1 - A).PosSemidef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
      (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
        (1 - hA.eigenvalues₀ j)) := by
  have hP : ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
      (1 - hA.eigenvalues₀ j) = ∏ j : Fin ℓ, (1 - hA.eigenvalues₀ (Fin.castLE hℓ j)) := by
    rw [extrema_filter_lt_eq_map hℓ, Finset.prod_map]
    rfl
  rw [hP]
  obtain ⟨h1, -⟩ := extrema_eigvec_matrix hA _ (Fin.castLE_injective hℓ)
  refine ⟨⟨_, h1, ?_⟩, ?_⟩
  · rw [minmax_one_sub_congr A _ h1, minmax_eigvec_diag hA _ (Fin.castLE_injective hℓ),
      minmax_one_sub_diagonal, det_diagonal]
  · rintro q ⟨X, hX, rfl⟩
    have hB : (Xᵀ * A * X).IsHermitian := by
      have hAs := (loewner_isHermitian_iff A).mp hA
      rw [loewner_isHermitian_iff, transpose_mul, transpose_mul, transpose_transpose, hAs,
        Matrix.mul_assoc]
    have hcard : ℓ = Fintype.card (Fin ℓ) := (Fintype.card_fin ℓ).symm
    rw [minmax_one_sub_congr A X hX, minmax_det_one_sub hB, ← Fin.prod_congr' _ hcard]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · have h0 := hIA.dotProduct_mulVec_nonneg (eigenVec hA (Fin.castLE hℓ i))
      rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, eigen_eigenVec_quad,
        eigen_eigenVec_dotProduct] at h0
      simpa using h0
    · have := (minmax_poincare hA X hX hB (i.cast hcard)).2
      have e : hA.eigenvalues₀ (Fin.castLE hℓ i) = hA.eigenvalues₀ ⟨(i.cast hcard : ℕ),
          by have := i.isLt; simp; omega⟩ := by
        congr 1
      rw [e]
      linarith

/-! ### Generalised determinant extrema -/

/-- The change of variables `X = B^{-1/2}Y`: for `B > 0` and any function `F` of `X'AX`,
`{F(X'AX) : X'BX = I} = {F(Y'CY) : Y'Y = I}` with `C = B^{-1/2}AB^{-1/2}`. -/
theorem minmax_gen_transfer {B : Matrix k k ℝ} (hB : B.PosDef) (A : Matrix k k ℝ) {ℓ : ℕ}
    (F : Matrix (Fin ℓ) (Fin ℓ) ℝ → ℝ) :
    {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = F (Xᵀ * A * X)} =
      {q | ∃ Y : Matrix k (Fin ℓ) ℝ, Yᵀ * Y = 1 ∧ q = F (Yᵀ * genC hB A * Y)} := by
  obtain ⟨hSt, -, hTBT, hSu⟩ := geneig_sqrt_facts hB
  set T := (psdSqrt hB.isHermitian)⁻¹
  set S := psdSqrt hB.isHermitian
  have hT : Tᵀ = T := by rw [transpose_nonsing_inv, hSt]
  have key : ∀ (Y : Matrix k (Fin ℓ) ℝ) (M : Matrix k k ℝ),
      (T * Y)ᵀ * M * (T * Y) = Yᵀ * (T * M * T) * Y := by
    intro Y M
    rw [transpose_mul, hT]
    simp only [Matrix.mul_assoc]
  have hTS : ∀ X : Matrix k (Fin ℓ) ℝ, T * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul]
  ext q
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨S * X, ?_, ?_⟩
    · have e := key (S * X) B
      rw [hTS, hTBT, Matrix.mul_one] at e
      rw [← e, hX]
    · have e := key (S * X) A
      rw [hTS] at e
      rw [e]
      rfl
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨T * Y, by rw [key, hTBT, Matrix.mul_one, hY], by rw [key]; rfl⟩

/-- `B^{-1/2}AB^{-1/2} > 0` when `A > 0`. -/
theorem minmax_genC_posDef {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.PosDef) : (genC hB A).PosDef := by
  obtain ⟨hSt, -, -, hSu⟩ := geneig_sqrt_facts hB
  have hT : ((psdSqrt hB.isHermitian)⁻¹)ᵀ = (psdSqrt hB.isHermitian)⁻¹ := by
    rw [transpose_nonsing_inv, hSt]
  have hTu : IsUnit ((psdSqrt hB.isHermitian)⁻¹).det := by
    rw [det_nonsing_inv]; exact hSu.ringInverse
  have := (theorem_A_4_1 A (psdSqrt hB.isHermitian)⁻¹).2 hA
    ((basic_rank_eq_card_iff _).mpr (isUnit_iff_ne_zero.mp hTu))
  rwa [hT] at this

/-- Hansen, §A.15, p. 970 (generalised determinant extrema): for `A > 0`, `B > 0` and `ℓ ≤ k`,
`max_{X'BX=I_ℓ} det(X'AX) = μ₁⋯μ_ℓ` and `min = μ_{k−ℓ+1}⋯μₖ` (the generalised eigenvalues). -/
theorem minmax_gen_det {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ} (hA : A.PosDef)
    {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          genEig hB hA.isHermitian j) ∧
      IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
          genEig hB hA.isHermitian j) := by
  rw [minmax_gen_transfer hB A (fun M => M.det)]
  exact ⟨minmax_det_max (minmax_genC_posDef hB hA) hℓ, minmax_det_min (minmax_genC_posDef hB hA) hℓ⟩

/-- Hansen, §A.15, p. 969, seventh bullet as printed (under `A > 0` only) is false: for
`A = diag(3, 3, 1/2)`, `k = 3`, `ℓ = 2`, the claimed maximum `(1 − λ₂)(1 − λ₃) = −1` is exceeded
by `X = [e₁ e₂]`, which gives `det(X'(I − A)X) = 4`. -/
theorem minmax_det_one_sub_printed_false :
    ¬ ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef),
      IsGreatest {q | ∃ X : Matrix (Fin 3) (Fin 2) ℝ, Xᵀ * X = 1 ∧ q = (Xᵀ * (1 - A) * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) => 3 - 2 ≤ (j : ℕ)),
          (1 - hA.isHermitian.eigenvalues₀ j)) := by
  intro h
  set A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![3, 3, 1 / 2] with hAdef
  have hApd : A.PosDef := by
    rw [hAdef, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hAh := hApd.isHermitian
  -- every eigenvalue is a diagonal entry
  have hmem : ∀ i, hAh.eigenvalues i = 3 ∨ hAh.eigenvalues i = 1 / 2 := by
    intro i
    have hv := eigen_mulVec_col hAh i
    have hne : (fun m => eigenH hAh m i) ≠ 0 := by
      intro h0
      have := eigen_col_dotProduct hAh i i
      rw [h0] at this
      simp at this
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    have := congrFun hv m
    simp only [hAdef, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    have e : ![(3 : ℝ), 3, 1 / 2] m = hAh.eigenvalues i := mul_right_cancel₀ hm this
    fin_cases m <;> simp at e <;> [left; left; right] <;> linarith
  have htr : ∑ i, hAh.eigenvalues i = 13 / 2 := by
    have := hAh.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id] at this
    rw [← this, hAdef, trace_diagonal, Fin.sum_univ_three]
    norm_num
  set l := hAh.eigenvalues₀ with hl
  have hmem₀ : ∀ j, l j = 3 ∨ l j = 1 / 2 := fun j => by
    rw [hl, ← (eigen_eigenvalues_eigenIdx hAh j).1]; exact hmem _
  have hsum₀ : l 0 + l 1 + l 2 = 13 / 2 := by
    rw [← htr, ← Equiv.sum_comp (eigenIdx (Fin 3))]
    simp only [(eigen_eigenvalues_eigenIdx hAh _).1]
    exact (Fin.sum_univ_three _).symm
  have h01 : l 1 ≤ l 0 := hAh.eigenvalues₀_antitone (by decide)
  have h12 : l 2 ≤ l 1 := hAh.eigenvalues₀_antitone (by decide)
  have hl1 : l 1 = 3 := by
    rcases hmem₀ 0 with h0 | h0 <;> rcases hmem₀ 1 with h1 | h1 <;>
      rcases hmem₀ 2 with h2 | h2 <;> linarith
  have hl2 : l 2 = 1 / 2 := by
    rcases hmem₀ 0 with h0 | h0 <;> rcases hmem₀ 1 with h1 | h1 <;>
      rcases hmem₀ 2 with h2 | h2 <;> linarith
  have hclaim := (h A hApd).2
  have hval : (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin 3)) => 3 - 2 ≤ (j : ℕ)),
      (1 - hApd.isHermitian.eigenvalues₀ j)) = -1 := by
    rw [Finset.prod_filter]
    change (∏ j : Fin 3, if 3 - 2 ≤ (j : ℕ) then 1 - l j else 1) = -1
    rw [Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    have e : (1 - l 1) * (1 - l 2) = -1 := by rw [hl1, hl2]; norm_num
    exact e
  set X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0] with hX
  have hXX : Xᵀ * X = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hX, mul_apply, Fin.sum_univ_three]
  have hdet : (Xᵀ * (1 - A) * X).det = 4 := by
    rw [det_fin_two]
    simp [hX, hAdef, mul_apply, Fin.sum_univ_three, Matrix.one_apply, diagonal_apply]
    norm_num
  have := hclaim ⟨X, hXX, hdet.symm⟩
  rw [hval] at this
  norm_num at this

/-- Hansen, §A.15, p. 970 (generalised Ky Fan, minimum): for symmetric `A`, `B > 0` and `ℓ ≤ k`,
`min_{X'BX=I_ℓ} tr(X'AX) = μ_{k−ℓ+1} + ⋯ + μₖ`. -/
theorem minmax_gen_kyFan_min {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * A * X).trace}
      (∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)),
        genEig hB hA j) := by
  rw [minmax_gen_transfer hB A (fun M => M.trace)]
  exact extrema_kyFan_min (geneig_genC_isHermitian hB hA) hℓ

/-- Hansen, §A.15, p. 970, the generalised `I − A` bullets, corrected: the matrix in the
determinant must be `B − A`, not `I − A`. For symmetric `A`, `B > 0` with `B − A ≥ 0` and
`ℓ ≤ k`, `max_{X'BX=I_ℓ} det(X'(B − A)X) = ∏(1 − μ_{k−ℓ+j})` and `min = ∏(1 − μⱼ)`. -/
theorem minmax_gen_det_one_sub {B : Matrix k k ℝ} (hB : B.PosDef) {A : Matrix k k ℝ}
    (hA : A.IsHermitian) (hBA : (B - A).PosSemidef) {ℓ : ℕ} (hℓ : ℓ ≤ Fintype.card k) :
    IsGreatest {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card k) => Fintype.card k - ℓ ≤ (j : ℕ)), (1 - genEig hB hA j)) ∧
      IsLeast {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det}
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card k) => (j : ℕ) < ℓ),
          (1 - genEig hB hA j)) := by
  have hC := geneig_genC_isHermitian hB hA
  have hset : {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det} =
      {q | ∃ Y : Matrix k (Fin ℓ) ℝ, Yᵀ * Y = 1 ∧ q = (Yᵀ * (1 - genC hB A) * Y).det} := by
    have e1 : {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (Xᵀ * (B - A) * X).det} =
        {q | ∃ X : Matrix k (Fin ℓ) ℝ, Xᵀ * B * X = 1 ∧ q = (1 - Xᵀ * A * X).det} := by
      ext q
      constructor
      · rintro ⟨X, hX, rfl⟩
        exact ⟨X, hX, by rw [Matrix.mul_sub, Matrix.sub_mul, hX]⟩
      · rintro ⟨X, hX, rfl⟩
        exact ⟨X, hX, by rw [Matrix.mul_sub, Matrix.sub_mul, hX]⟩
    rw [e1, minmax_gen_transfer hB A (fun M => (1 - M).det)]
    ext q
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y, hY, by rw [minmax_one_sub_congr _ Y hY]⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Y, hY, by rw [minmax_one_sub_congr _ Y hY]⟩
  have hIC : (1 - genC hB A).PosSemidef := by
    obtain ⟨hSt, -, hTBT, -⟩ := geneig_sqrt_facts hB
    have hT : ((psdSqrt hB.isHermitian)⁻¹)ᵀ = (psdSqrt hB.isHermitian)⁻¹ := by
      rw [transpose_nonsing_inv, hSt]
    have := (theorem_A_4_1 (B - A) (psdSqrt hB.isHermitian)⁻¹).1 hBA
    rw [hT, Matrix.mul_sub, Matrix.sub_mul, hTBT] at this
    exact this
  rw [hset]
  exact ⟨minmax_det_one_sub_max hC hIC hℓ, minmax_det_one_sub_min hC hIC hℓ⟩

/-- Hansen, §A.15, p. 970, the generalised `I − A` bullet as printed is false: for `k = ℓ = 1`,
`B = 2`, `A = 1`, the only feasible value of `det(x'(I − A)x)` is `0`, while the printed maximum
`1 − μ₁` equals `1/2` (`μ₁ = 1/2` solves `det(2μ − 1) = 0`). -/
theorem minmax_gen_det_one_sub_printed_false :
    ¬ ∀ (B A : Matrix (Fin 1) (Fin 1) ℝ) (hB : B.PosDef) (hA : A.IsHermitian),
      IsGreatest {q | ∃ X : Matrix (Fin 1) (Fin 1) ℝ, Xᵀ * B * X = 1 ∧
          q = (Xᵀ * (1 - A) * X).det}
        (∏ j ∈ Finset.univ.filter
          (fun j : Fin (Fintype.card (Fin 1)) => Fintype.card (Fin 1) - 1 ≤ (j : ℕ)),
          (1 - genEig hB hA j)) := by
  intro h
  have hB : (!![(2 : ℝ)]).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext a b; fin_cases a; fin_cases b; simp
    · have : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; simpa using h0)
      simp [dotProduct, mulVec]
      have := mul_self_pos.mpr this
      nlinarith
  have hA : (!![(1 : ℝ)]).IsHermitian := by ext a b; fin_cases a; fin_cases b; simp
  obtain ⟨⟨X, -, hq⟩, -⟩ := h _ _ hB hA
  have hμ : (genEig hB hA 0 • !![(2 : ℝ)] - !![(1 : ℝ)]).det = 0 :=
    (geneig_det_eq_zero_iff hB hA _).mpr ⟨0, rfl⟩
  rw [det_unique] at hμ
  simp only [Fin.isValue, smul_of, smul_cons, smul_eq_mul, smul_empty, Fin.default_eq_zero,
    Matrix.sub_apply, of_apply, cons_val', cons_val_fin_one] at hμ
  have hμ' : genEig hB hA 0 = 1 / 2 := by linarith
  have hzero : (Xᵀ * (1 - !![(1 : ℝ)]) * X).det = 0 := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) - !![1] = 0 by ext a b; fin_cases a; fin_cases b; simp,
      Matrix.mul_zero, Matrix.zero_mul, det_unique]
    simp
  rw [hzero] at hq
  have hprod : (∏ j ∈ Finset.univ.filter
      (fun j : Fin (Fintype.card (Fin 1)) => Fintype.card (Fin 1) - 1 ≤ (j : ℕ)),
      (1 - genEig hB hA j)) = 1 - genEig hB hA 0 := by
    rw [Finset.prod_filter]
    change (∏ j : Fin 1, if 1 - 1 ≤ (j : ℕ) then 1 - genEig hB hA j else 1) =
      1 - genEig hB hA 0
    rw [Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, le_refl, ↓reduceIte, Nat.sub_self]
    rfl
  rw [hprod, hμ'] at hq
  norm_num at hq

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vector and matrix norms

Hansen (2022), §§A.22–A.23, pp. 976–978.

* The Euclidean norm `‖a‖ = (a'a)^{1/2}` (`vnorm`) is a norm (`norms_vnorm_norm_axioms`); the
  `p`-norms, the 1-norm and the sup-norm all equal `|a|` for `m = 1` (`norms_scalar_case`).
* The Frobenius norm `‖A‖_F = ‖vec A‖ = (tr A'A)^{1/2}` (`fnorm`, `norms_fnorm_eq`); for
  symmetric `A`, `‖A‖_F = (∑ λ²)^{1/2}` (`eq_A_16`); `‖ab'‖_F = ‖a‖‖b‖` and `‖aa'‖_F = ‖a‖²`
  (`eq_A_17`).
* The spectral norm `‖A‖ = λ_max(A'A)^{1/2}` (`snorm`): it is the norm induced by the Euclidean
  norm, `‖A‖ = max_{x'x=1} ‖Ax‖` (`norms_snorm_induced`); `‖Ax‖ ≤ ‖A‖‖x‖`
  (`norms_snorm_consistent`); the triangle inequality and sub-multiplicativity
  (`norms_snorm_add_le`, `norms_snorm_mul_le`); `‖A‖ ≤ ‖A‖_F` (`eq_A_18`) and
  `‖A‖_F ≤ √r ‖A‖` with `r = rank A` (`eq_A_19`); `‖ab'‖ = ‖a‖‖b‖ = ‖ab'‖_F` for rank one
  (`norms_snorm_vecMulVec`); for symmetric `A`, `‖A‖ = max|λⱼ|`, and `‖A'A‖ = ‖A‖²`
  (`norms_snorm_symmetric`).
* Singular values (§A.12): `σⱼ = λⱼ(A'A)^{1/2} ≥ 0`, the number of nonzero ones is `rank A`
  (`norms_singular_values`), the nonzero ones of `A` and `A'` agree with multiplicity
  (`norms_singular_values_transpose`), and for `A ≥ 0` they are the eigenvalues
  (`norms_singular_values_psd`).

The spectral norm is defined for `k ≥ 1` columns (for `k = 0` it is `0`).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Hansen, §A.22, p. 977: the Euclidean norm `‖a‖ = (a'a)^{1/2}`. -/
noncomputable def vnorm {n : Type*} [Fintype n] (a : n → ℝ) : ℝ := Real.sqrt (a ⬝ᵥ a)

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- The Euclidean norm is the norm of `EuclideanSpace`. -/
theorem norms_vnorm_eq {n : Type*} [Fintype n] (a : n → ℝ) :
    vnorm a = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ n)‖ := by
  rw [EuclideanSpace.norm_eq, vnorm]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `‖a‖² = a'a` and `‖a‖ ≥ 0`. -/
theorem norms_vnorm_sq {n : Type*} [Fintype n] (a : n → ℝ) :
    vnorm a ^ 2 = a ⬝ᵥ a ∧ 0 ≤ vnorm a :=
  ⟨Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)), Real.sqrt_nonneg _⟩

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- Hansen, §A.22, p. 976: the Euclidean norm is a norm: `‖ca‖ = |c|‖a‖`, the triangle inequality
`‖a + b‖ ≤ ‖a‖ + ‖b‖`, and `‖a‖ = 0 ⇒ a = 0`. -/
theorem norms_vnorm_norm_axioms {n : Type*} [Fintype n] (c : ℝ) (a b : n → ℝ) :
    vnorm (c • a) = |c| * vnorm a ∧ vnorm (a + b) ≤ vnorm a + vnorm b ∧
      (vnorm a = 0 → a = 0) := by
  simp only [norms_vnorm_eq]
  refine ⟨by rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs], ?_, fun h => ?_⟩
  · rw [WithLp.toLp_add]
    exact norm_add_le _ _
  · have := norm_eq_zero.mp h
    exact (WithLp.toLp_eq_zero 2).mp this

/-- Hansen, §A.22, p. 977: for `m = 1` the `p`-norms (`p ≥ 1`), the 1-norm, the Euclidean norm and
the sup-norm all coincide with `|a|`. -/
theorem norms_scalar_case (a : Fin 1 → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    (∑ i, |a i| ^ p) ^ (1 / p) = |a 0| ∧ ∑ i, |a i| = |a 0| ∧ vnorm a = |a 0| ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i => |a i|) = |a 0| := by
  refine ⟨?_, by simp, ?_, by simp⟩
  · rw [Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by linarith),
      Real.rpow_one]
  · rw [vnorm, dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]

omit [DecidableEq k] in
/-- `vec A` has squared length `∑ᵢⱼ aᵢⱼ²`. -/
theorem norms_vec_dot (A : Matrix m k ℝ) : vec A ⬝ᵥ vec A = ∑ i, ∑ j, A i j ^ 2 := by
  rw [vec_dotProduct_vec]
  simp only [trace, diag, mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- Hansen, §A.23, p. 977: the Frobenius norm `‖A‖_F = (∑ᵢⱼ aᵢⱼ²)^{1/2}`. -/
noncomputable def fnorm (A : Matrix m k ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, A i j ^ 2)

omit [DecidableEq k] in
/-- Hansen, §A.23, p. 977: `‖A‖_F = ‖vec(A)‖ = (tr(A'A))^{1/2}`. -/
theorem norms_fnorm_eq (A : Matrix m k ℝ) :
    fnorm A = vnorm (vec A) ∧ fnorm A = Real.sqrt (Aᵀ * A).trace := by
  refine ⟨by rw [fnorm, vnorm, norms_vec_dot], ?_⟩
  rw [fnorm, ← norms_vec_dot, vec_dotProduct_vec]

/-- Hansen, (A.16), p. 977: for real symmetric `A`, `‖A‖_F = (∑ λ²)^{1/2}`. -/
theorem eq_A_16 {A : Matrix k k ℝ} (hA : A.IsHermitian) :
    fnorm A = Real.sqrt (∑ i, hA.eigenvalues i ^ 2) := by
  rw [(norms_fnorm_eq A).2]
  congr 1
  have hsymm : Aᵀ = A := (loewner_isHermitian_iff A).mp hA
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hA
  have hAe := (theorem_A_3 hA).1
  calc (Aᵀ * A).trace = (A * A).trace := by rw [hsymm]
    _ = (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ *
          (eigenH hA * diagonal hA.eigenvalues * (eigenH hA)ᵀ)).trace := by rw [← hAe]
    _ = (eigenH hA * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) *
          (eigenH hA)ᵀ).trace := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (eigenH hA)ᵀ (eigenH hA), h₁, Matrix.one_mul]
    _ = (diagonal hA.eigenvalues * diagonal hA.eigenvalues *
          ((eigenH hA)ᵀ * eigenH hA)).trace := by
        rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ i, hA.eigenvalues i ^ 2 := by
        rw [h₁, Matrix.mul_one, diagonal_mul_diagonal, trace_diagonal]
        simp only [sq]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `‖uv'‖_F = ‖u‖‖v‖` for vectors of any lengths. -/
theorem norms_fnorm_vecMulVec {p q : Type*} [Fintype p] [Fintype q] (u : p → ℝ) (v : q → ℝ) :
    fnorm (vecMulVec u v) = vnorm u * vnorm v := by
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  rw [fnorm, vnorm, vnorm, ← Real.sqrt_mul hu]
  congr 1
  rw [dotProduct, dotProduct, Finset.sum_mul_sum]
  simp only [vecMulVec_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq k] in
/-- Hansen, (A.17), p. 977: `‖ab'‖_F = ‖a‖‖b‖`, and in particular `‖aa'‖_F = ‖a‖²`. -/
theorem eq_A_17 (a : m → ℝ) (b : k → ℝ) (c : m → ℝ) :
    fnorm (vecMulVec a b) = vnorm a * vnorm b ∧ fnorm (vecMulVec c c) = vnorm c ^ 2 :=
  ⟨norms_fnorm_vecMulVec a b, by rw [norms_fnorm_vecMulVec, sq]⟩

/-! ### The spectral norm -/

/-- Hansen, §A.23, p. 977: the spectral norm `‖A‖ = λ_max(A'A)^{1/2}` (for `k ≥ 1` columns). -/
noncomputable def snorm (A : Matrix m k ℝ) : ℝ :=
  if h : 0 < Fintype.card k then Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, h⟩) else 0

/-- The spectral norm for `k ≥ 1` columns. -/
theorem norms_snorm_def (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    snorm A = Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩) := by
  simp [snorm, hk]

/-- The spectral norm is `0` when there are no columns. -/
theorem norms_snorm_of_card (A : Matrix m k ℝ) (hk : ¬ 0 < Fintype.card k) : snorm A = 0 := by
  simp [snorm, hk]

omit [Fintype m] [Fintype k] [DecidableEq k] in
/-- `x'A'Ax = ‖Ax‖²`. -/
theorem norms_gram_quad [Fintype m] [Fintype k] (A : Matrix m k ℝ) (x : k → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = vnorm (A *ᵥ x) ^ 2 := by
  rw [(norms_vnorm_sq _).1, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, dotProduct_comm]

/-- Hansen, §A.23, p. 978: the spectral norm is the norm induced by the Euclidean norm,
`‖A‖ = max_{x'x=1} ‖Ax‖`, and `‖A‖² = λ_max(A'A)`. -/
theorem norms_snorm_induced (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = vnorm (A *ᵥ x)} (snorm A) ∧
      snorm A ^ 2 = (mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩ := by
  obtain ⟨⟨⟨x0, hx0, hq0⟩, hub⟩, -, -, -⟩ := extrema_rayleigh_max (mp_gram_isHermitian A) hk
  have hs : snorm A = Real.sqrt ((mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩) := by
    rw [norms_snorm_def A hk]
  have hnn : 0 ≤ (mp_gram_isHermitian A).eigenvalues₀ ⟨0, hk⟩ := by
    rw [hq0, norms_gram_quad]; positivity
  refine ⟨⟨⟨x0, hx0, ?_⟩, ?_⟩, by rw [hs, Real.sq_sqrt hnn]⟩
  · rw [hs, hq0, norms_gram_quad, Real.sqrt_sq (norms_vnorm_sq _).2]
  · rintro q ⟨x, hx, rfl⟩
    rw [hs, ← Real.sqrt_sq (norms_vnorm_sq (A *ᵥ x)).2]
    exact Real.sqrt_le_sqrt (by rw [← norms_gram_quad]; exact hub ⟨x, hx, rfl⟩)

/-- Hansen, §A.23, p. 978, consistency: `‖Ax‖ ≤ ‖A‖‖x‖`. -/
theorem norms_snorm_consistent (A : Matrix m k ℝ) (hk : 0 < Fintype.card k) (x : k → ℝ) :
    vnorm (A *ᵥ x) ≤ snorm A * vnorm x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vnorm]
  · have hpos : 0 < vnorm x := Real.sqrt_pos.mpr (extrema_dot_self_pos hx)
    set u := (vnorm x)⁻¹ • x with hu
    have hu1 : u ⬝ᵥ u = 1 := by
      rw [hu, smul_dotProduct, dotProduct_smul, smul_smul, ← (norms_vnorm_sq x).1, smul_eq_mul]
      field_simp
    have h := (norms_snorm_induced A hk).1.2 ⟨u, hu1, rfl⟩
    have hAu : vnorm (A *ᵥ u) = (vnorm x)⁻¹ * vnorm (A *ᵥ x) := by
      rw [hu, mulVec_smul, (norms_vnorm_norm_axioms _ _ 0).1, abs_of_pos (inv_pos.mpr hpos)]
    rw [hAu, inv_mul_le_iff₀ hpos] at h
    linarith

/-- Hansen, §A.23, p. 978: the spectral norm satisfies the triangle inequality. -/
theorem norms_snorm_add_le (A B : Matrix m k ℝ) (hk : 0 < Fintype.card k) :
    snorm (A + B) ≤ snorm A + snorm B := by
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A + B) hk).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  rw [hq, add_mulVec]
  calc vnorm (A *ᵥ x + B *ᵥ x) ≤ vnorm (A *ᵥ x) + vnorm (B *ᵥ x) :=
        (norms_vnorm_norm_axioms 1 _ _).2.1
    _ ≤ snorm A * vnorm x + snorm B * vnorm x :=
        add_le_add (norms_snorm_consistent A hk x) (norms_snorm_consistent B hk x)
    _ = snorm A + snorm B := by rw [hx1, mul_one, mul_one]

/-- Hansen, §A.23, p. 978: the spectral norm is sub-multiplicative, `‖AB‖ ≤ ‖A‖‖B‖`. -/
theorem norms_snorm_mul_le {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix m k ℝ)
    (B : Matrix k p ℝ) (hk : 0 < Fintype.card k) (hp : 0 < Fintype.card p) :
    snorm (A * B) ≤ snorm A * snorm B := by
  obtain ⟨⟨x, hx, hq⟩, -⟩ := (norms_snorm_induced (A * B) hp).1
  have hx1 : vnorm x = 1 := by rw [vnorm, hx, Real.sqrt_one]
  have hA0 : 0 ≤ snorm A := by
    rw [norms_snorm_def A hk]; exact Real.sqrt_nonneg _
  rw [hq, ← mulVec_mulVec]
  calc vnorm (A *ᵥ (B *ᵥ x)) ≤ snorm A * vnorm (B *ᵥ x) := norms_snorm_consistent A hk _
    _ ≤ snorm A * (snorm B * vnorm x) :=
        mul_le_mul_of_nonneg_left (norms_snorm_consistent B hp x) hA0
    _ = snorm A * snorm B := by rw [hx1, mul_one]

/-- The eigenvalues of `A'A` are nonnegative, and `tr(A'A)` is their sum. -/
theorem norms_gram_eigen (A : Matrix m k ℝ) :
    (∀ i, 0 ≤ (mp_gram_isHermitian A).eigenvalues i) ∧
      (Aᵀ * A).trace = ∑ i, (mp_gram_isHermitian A).eigenvalues i := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := (eigenIdx k).surjective i
    rw [(eigen_eigenvalues_eigenIdx _ j).1, ← eigen_eigenVec_quad, norms_gram_quad]
    positivity
  · rw [(mp_gram_isHermitian A).trace_eq_sum_eigenvalues]
    simp

/-- Hansen, (A.18), p. 978: `‖A‖ ≤ ‖A‖_F`. -/
theorem eq_A_18 (A : Matrix m k ℝ) : snorm A ≤ fnorm A := by
  by_cases hk : 0 < Fintype.card k
  · obtain ⟨hnn, htr⟩ := norms_gram_eigen A
    rw [(norms_fnorm_eq A).2, norms_snorm_def A hk, htr]
    apply Real.sqrt_le_sqrt
    rw [← (eigen_eigenvalues_eigenIdx (mp_gram_isHermitian A) ⟨0, hk⟩).1]
    exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ _)
  · rw [norms_snorm_of_card A hk]
    exact Real.sqrt_nonneg _

/-- Hansen, (A.19), p. 978: for `A` of rank `r`, `‖A‖_F ≤ √r ‖A‖`. -/
theorem eq_A_19 (A : Matrix m k ℝ) : fnorm A ≤ Real.sqrt A.rank * snorm A := by
  by_cases hk : 0 < Fintype.card k
  · have hG := mp_gram_isHermitian A
    obtain ⟨hnn, htr⟩ := norms_gram_eigen A
    have hle : ∀ i, hG.eigenvalues i ≤ hG.eigenvalues₀ ⟨0, hk⟩ :=
      fun i => (extrema_eigenvalues_le hG hk i).2
    have hrank : A.rank = (Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0)).card := by
      rw [← rank_transpose_mul_self, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsum : ∑ i, hG.eigenvalues i ≤ A.rank * hG.eigenvalues₀ ⟨0, hk⟩ := by
      rw [← Finset.sum_filter_ne_zero, hrank, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => hle i
    rw [(norms_fnorm_eq A).2, norms_snorm_def A hk, htr, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hsum
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    simp [fnorm, snorm]

/-- Hansen, §A.23, p. 978: for rank one the two norms agree, `‖ab'‖ = ‖a‖‖b‖ = ‖ab'‖_F`. -/
theorem norms_snorm_vecMulVec (a : m → ℝ) (b : k → ℝ) (hk : 0 < Fintype.card k) :
    snorm (vecMulVec a b) = vnorm a * vnorm b := by
  refine le_antisymm ((eq_A_18 _).trans (eq_A_17 a b a).1.le) ?_
  rcases eq_or_ne b 0 with rfl | hb
  · simp [vnorm, snorm, hk]
  · have hpos : 0 < vnorm b := Real.sqrt_pos.mpr (extrema_dot_self_pos hb)
    have h := norms_snorm_consistent (vecMulVec a b) hk b
    rw [vecMulVec_mulVec] at h
    have e : vnorm (MulOpposite.op (b ⬝ᵥ b) • a) = vnorm b ^ 2 * vnorm a := by
      rw [show (MulOpposite.op (b ⬝ᵥ b) • a) = (b ⬝ᵥ b) • a by ext; simp [mul_comm],
        (norms_vnorm_norm_axioms _ _ 0).1, ← (norms_vnorm_sq b).1,
        abs_of_nonneg (sq_nonneg _)]
    rw [e] at h
    nlinarith [(norms_vnorm_sq a).2]

/-! ### Singular values (§A.12) -/

/-- Hansen, §A.12, p. 966: the singular values `σⱼ = λⱼ(A'A)^{1/2}` are real and nonnegative,
and their number of nonzero ones is `rank A`. -/
theorem norms_singular_values (A : Matrix m k ℝ) :
    (∀ j, 0 ≤ Real.sqrt ((mp_gram_isHermitian A).eigenvalues j)) ∧
      Fintype.card {j // Real.sqrt ((mp_gram_isHermitian A).eigenvalues j) ≠ 0} = A.rank := by
  refine ⟨fun j => Real.sqrt_nonneg _, ?_⟩
  rw [← rank_transpose_mul_self, (mp_gram_isHermitian A).rank_eq_card_non_zero_eigs]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by
    rw [Ne, Real.sqrt_eq_zero ((norms_gram_eigen A).1 j)])

omit [DecidableEq k] in
/-- Hansen, §A.12, p. 966: the nonzero singular values of `A` and `A'` are the same: for `μ ≠ 0`
the multiplicities of `μ` as an eigenvalue of `A'A` and of `AA'` agree. -/
theorem norms_singular_values_transpose [DecidableEq m] [DecidableEq k] (A : Matrix m k ℝ)
    (μ : ℝ) (hμ : μ ≠ 0) :
    (Aᵀ * A).charpoly.roots.count μ = (A * Aᵀ).charpoly.roots.count μ :=
  theorem_A_2_4 Aᵀ A μ hμ

/-- Hansen, §A.12, p. 966: for `A ≥ 0` the singular values are the eigenvalues: the multisets
`{λᵢ(A'A)^{1/2}}` and `{λᵢ(A)}` agree. -/
theorem norms_singular_values_psd {A : Matrix k k ℝ} (hA : A.PosSemidef) :
    Finset.univ.val.map (fun i => Real.sqrt ((mp_gram_isHermitian A).eigenvalues i)) =
      Finset.univ.val.map hA.isHermitian.eigenvalues := by
  have hAh := hA.isHermitian
  have hsymm : Aᵀ = A := (loewner_isHermitian_iff A).mp hAh
  obtain ⟨h₁, -⟩ := eigen_H_orthonormal hAh
  have hr : ∀ f : k → ℝ, (∏ i, (Polynomial.X - Polynomial.C (f i))).roots =
      Finset.univ.val.map f := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : (Finset.univ.val.map fun i => Polynomial.X - Polynomial.C (f i)) =
        (Finset.univ.val.map f).map (fun a => Polynomial.X - Polynomial.C a) := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have h1 : (Aᵀ * A).charpoly = ∏ i, (Polynomial.X -
      Polynomial.C ((mp_gram_isHermitian A).eigenvalues i)) := by
    simpa using (mp_gram_isHermitian A).charpoly_eq
  have h2 : (Aᵀ * A).charpoly = ∏ i, (Polynomial.X -
      Polynomial.C (hAh.eigenvalues i ^ 2)) := by
    have hAe := (theorem_A_3 hAh).1
    have e : Aᵀ * A = eigenH hAh * (diagonal hAh.eigenvalues * diagonal hAh.eigenvalues *
        (eigenH hAh)ᵀ) := by
      calc Aᵀ * A = A * A := by rw [hsymm]
        _ = eigenH hAh * diagonal hAh.eigenvalues * (eigenH hAh)ᵀ *
            (eigenH hAh * diagonal hAh.eigenvalues * (eigenH hAh)ᵀ) := by rw [← hAe]
        _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (eigenH hAh)ᵀ (eigenH hAh), h₁, Matrix.one_mul]
    rw [e, charpoly_mul_comm, Matrix.mul_assoc, h₁, Matrix.mul_one, diagonal_mul_diagonal,
      charpoly_diagonal]
    simp only [sq]
  have hroots := congrArg Polynomial.roots (h1.symm.trans h2)
  rw [hr, hr] at hroots
  have e : Finset.univ.val.map (fun i => Real.sqrt ((mp_gram_isHermitian A).eigenvalues i)) =
      (Finset.univ.val.map (mp_gram_isHermitian A).eigenvalues).map Real.sqrt := by
    rw [Multiset.map_map]; rfl
  rw [e, hroots, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact Real.sqrt_sq (hA.eigenvalues_nonneg i)

/-- Hansen, §A.23, p. 978: for symmetric `A`, `‖A‖ = maxⱼ |λⱼ|`; and `λ_max(A'A) = ‖A'A‖`, i.e.
`‖A'A‖ = ‖A‖²` for every `A`. -/
theorem norms_snorm_symmetric {A : Matrix k k ℝ} (hA : A.IsHermitian) (hk : 0 < Fintype.card k)
    (B : Matrix m k ℝ) :
    snorm A = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hk))
        (fun i => |hA.eigenvalues i|) ∧
      snorm (Bᵀ * B) = snorm B ^ 2 := by
  have hne : (Finset.univ : Finset k).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hk)
  -- the symmetric case
  have hsym : ∀ {C : Matrix k k ℝ} (hC : C.IsHermitian), snorm C =
      Finset.univ.sup' hne (fun i => |hC.eigenvalues i|) := by
    intro C hC
    set M := Finset.univ.sup' hne (fun i => |hC.eigenvalues i|) with hM
    obtain ⟨h₁, -⟩ := eigen_H_orthonormal hC
    have hM0 : 0 ≤ M := by
      obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hk
      exact (abs_nonneg _).trans (Finset.le_sup' (fun i => |hC.eigenvalues i|)
        (Finset.mem_univ i0))
    have hHv : ∀ v : k → ℝ, vnorm (eigenH hC *ᵥ v) ^ 2 = v ⬝ᵥ v := by
      intro v
      rw [← norms_gram_quad, h₁, one_mulVec]
    have hCx : ∀ x : k → ℝ, C *ᵥ x = eigenH hC *ᵥ (diagonal hC.eigenvalues *ᵥ
        ((eigenH hC)ᵀ *ᵥ x)) := by
      intro x
      conv_lhs => rw [(theorem_A_3 hC).1]
      rw [← mulVec_mulVec, ← mulVec_mulVec]
    have hG : IsGreatest {q | ∃ x : k → ℝ, x ⬝ᵥ x = 1 ∧ q = vnorm (C *ᵥ x)} M := by
      refine ⟨?_, ?_⟩
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => |hC.eigenvalues i|)
        refine ⟨fun a => eigenH hC a i, ?_, ?_⟩
        · have := eigen_col_dotProduct hC i i
          simpa using this
        · rw [eigen_mulVec_col, (norms_vnorm_norm_axioms _ _ 0).1, hM, hi]
          have := eigen_col_dotProduct hC i i
          simp only [↓reduceIte] at this
          rw [vnorm, this, Real.sqrt_one, mul_one]
      · rintro q ⟨x, hx, rfl⟩
        rw [← Real.sqrt_sq (norms_vnorm_sq _).2, ← Real.sqrt_sq hM0]
        apply Real.sqrt_le_sqrt
        rw [hCx, hHv, ← sq_abs M]
        have hy := eigen_dotProduct_self hC x
        rw [hx] at hy
        simp only [dotProduct, mulVec_diagonal]
        calc ∑ i, hC.eigenvalues i * ((eigenH hC)ᵀ *ᵥ x) i *
              (hC.eigenvalues i * ((eigenH hC)ᵀ *ᵥ x) i)
            ≤ ∑ i, M ^ 2 * ((eigenH hC)ᵀ *ᵥ x) i ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hle : |hC.eigenvalues i| ≤ M := Finset.le_sup' (fun i => |hC.eigenvalues i|)
                (Finset.mem_univ i)
              have : hC.eigenvalues i ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
              nlinarith [sq_nonneg (((eigenH hC)ᵀ *ᵥ x) i)]
          _ = |M| ^ 2 := by rw [← Finset.mul_sum, ← hy, mul_one, sq_abs]
    exact (norms_snorm_induced C hk).1.unique hG
  refine ⟨hsym hA, ?_⟩
  have hG := mp_gram_isHermitian B
  rw [hsym hG, (norms_snorm_induced B hk).2]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [abs_of_nonneg ((norms_gram_eigen B).1 i)]
    exact (extrema_eigenvalues_le hG hk i).2
  · rw [← (eigen_eigenvalues_eigenIdx hG ⟨0, hk⟩).1]
    exact (le_abs_self _).trans (Finset.le_sup' (fun i => |hG.eigenvalues i|)
      (Finset.mem_univ _))

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matrix decompositions

Hansen (2022), §A.13 (pp. 967), §A.16 (Cholesky, pp. 970–971) and §A.17 (QR, pp. 971–972).

* The spectral decomposition is `theorem_A_3`.
* Eigendecomposition: if `A` has `k` eigenvectors with distinct eigenvalues, the eigenvector
  matrix `P` is nonsingular, `A = PΛP⁻¹` and `P⁻¹AP = Λ` (`decomp_eigendecomposition`).
* The square root `A = BB'`, `B = HΛ^{1/2}H'` symmetric and positive definite (`decomp_sqrt`).
* Cholesky: every `A > 0` is `LL'` with `L` lower triangular with positive diagonal
  (`decomp_cholesky`, from Mathlib's LDL decomposition); the `3 × 3` formulas of §A.16
  (`decomp_cholesky_three`) and their uniqueness (`decomp_cholesky_three_unique`), which is the
  book's own (algorithmic) argument.
* QR from Cholesky: for `A` of full column rank, `Q = A(L')⁻¹`, `R = L'` give `A = QR`,
  `Q'Q = I`, `R` upper triangular with positive diagonal (`decomp_qr`).
* Correction (Jordan form, §A.13): the book's `J = diag{J₁, …, J_r}` with one block per distinct
  eigenvalue, of size equal to its multiplicity, is false: `I₂` has the single eigenvalue `1` of
  multiplicity `2`, and is not similar to the `2 × 2` Jordan block (`decomp_jordan_printed_false`);
  there is one block per independent eigenvector.

Not formalised (deferred, see the source map): existence of the singular value decomposition
for a general `k × r` matrix and of the Jordan form (neither is in Mathlib, and no later project
of the programme needs them; the spectral decomposition covers all symmetric uses).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, §A.13, p. 967, the eigendecomposition: if the columns `pⱼ` of `P` are eigenvectors
of `A`, `Apⱼ = λⱼpⱼ`, `pⱼ ≠ 0`, with distinct eigenvalues `λⱼ`, then `P` is nonsingular,
`A = PΛP⁻¹` and `P⁻¹AP = Λ`. -/
theorem decomp_eigendecomposition (A P : Matrix k k ℝ) (d : k → ℝ)
    (hd : Function.Injective d) (hP : ∀ j, A *ᵥ P.col j = d j • P.col j)
    (hP0 : ∀ j, P.col j ≠ 0) :
    P.det ≠ 0 ∧ A = P * diagonal d * P⁻¹ ∧ P⁻¹ * A * P = diagonal d := by
  have hli : LinearIndependent ℝ P.col := by
    refine Module.End.eigenvectors_linearIndependent' (toLin' A) d hd P.col fun j => ?_
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hP0 j⟩
    rw [toLin'_apply]
    exact hP j
  have hu : IsUnit P := linearIndependent_cols_iff_isUnit.mp hli
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hu
  have hAP : A * P = P * diagonal d := by
    ext i j
    have := congrFun (hP j) i
    simp only [mulVec, dotProduct, col_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, mul_diagonal, this]
    ring
  refine ⟨isUnit_iff_ne_zero.mp hdet, ?_, ?_⟩
  · rw [← hAP, Matrix.mul_assoc, mul_nonsing_inv P hdet, Matrix.mul_one]
  · rw [Matrix.mul_assoc, hAP, ← Matrix.mul_assoc, nonsing_inv_mul P hdet, Matrix.one_mul]

/-- Hansen, §A.13, p. 967, the matrix square root: for `A > 0`, `B = HΛ^{1/2}H'` is symmetric,
positive definite, and `A = BB' = BB`. -/
theorem decomp_sqrt {A : Matrix k k ℝ} (hA : A.PosDef) :
    (psdSqrt hA.isHermitian)ᵀ = psdSqrt hA.isHermitian ∧ (psdSqrt hA.isHermitian).PosDef ∧
      A = psdSqrt hA.isHermitian * (psdSqrt hA.isHermitian)ᵀ := by
  have hS := loewner_sqrt_posSemidef hA.posSemidef
  have hSt := loewner_sqrt_transpose hA.isHermitian
  refine ⟨hSt, ?_, by rw [hSt, loewner_sqrt_mul_self hA.posSemidef]⟩
  exact hS.posDef_iff_det_ne_zero.mpr (loewner_sqrt_det_ne_zero hA)

/-- Hansen, §A.16, p. 970, **Cholesky decomposition**: every `A > 0` (indexed by a well-ordered
finite type, e.g. `Fin k`) is `A = LL'` with `L` lower triangular with strictly positive
diagonal. -/
theorem decomp_cholesky {n : Type*} [Fintype n] [LinearOrder n] [WellFoundedLT n]
    [LocallyFiniteOrderBot n] {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ L : Matrix n n ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ A = L * Lᵀ := by
  classical
  have hinv : Invertible (LDL.lowerInv hA) := LDL.invertibleLowerInv hA
  have hlow : (LDL.lower hA).IsLowerTriangular := LDL.isLowerTriangular_lower hA
  have hLDL : LDL.lower hA * LDL.diag hA * (LDL.lower hA)ᵀ = A := by
    have := LDL.lower_conj_diag hA
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hDpd : (LDL.diag hA).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj]
    exact hA.mul_mul_conjTranspose_same
      (vecMul_injective_iff_isUnit.mpr (isUnit_of_invertible _))
  have hLodet : (LDL.lower hA).det ≠ 0 := by
    have hu : IsUnit (LDL.lowerInv hA).det := isUnit_det_of_invertible _
    have : (LDL.lower hA).det = Ring.inverse (LDL.lowerInv hA).det := det_nonsing_inv _
    rw [this]
    exact (hu.ringInverse).ne_zero
  generalize LDL.lower hA = Lo at hlow hLDL hLodet
  have hDdef : LDL.diag hA = diagonal (LDL.diagEntries hA) := rfl
  rw [hDdef] at hLDL hDpd
  generalize LDL.diagEntries hA = d at hLDL hDpd
  have hd : ∀ j, 0 < d j := fun j => by
    have := hDpd.diag_pos (i := j)
    simpa using this
  have hdiag : ∀ j, Lo j j ≠ 0 := by
    intro j hj
    apply hLodet
    rw [det_of_isLowerTriangular Lo hlow]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  set s : n → ℝ := fun j => if 0 < Lo j j then 1 else -1 with hs
  have hs2 : ∀ j, s j * s j = 1 := fun j => by simp only [hs]; split_ifs <;> norm_num
  refine ⟨Lo * diagonal (fun j => s j * Real.sqrt (d j)), ?_, ?_, ?_⟩
  · intro i j hij
    rw [mul_diagonal, hlow hij, zero_mul]
  · intro j
    rw [mul_diagonal]
    have hsq := Real.sqrt_pos.mpr (hd j)
    simp only [hs]
    split_ifs with h
    · rw [one_mul]; exact mul_pos h hsq
    · have : Lo j j < 0 := lt_of_le_of_ne (not_lt.mp h) (hdiag j)
      nlinarith
  · have e : diagonal (fun j => s j * Real.sqrt (d j)) *
        (diagonal fun j => s j * Real.sqrt (d j))ᵀ = diagonal d := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1
      funext j
      rw [show s j * Real.sqrt (d j) * (s j * Real.sqrt (d j)) =
        (s j * s j) * (Real.sqrt (d j) * Real.sqrt (d j)) by ring, hs2, one_mul,
        Real.mul_self_sqrt (hd j).le]
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Lo, e, hLDL]

/-- Hansen, §A.16, p. 971, the `3 × 3` Cholesky formulas: with `L₁₁ = √A₁₁`,
`L₂₁ = A₂₁/L₁₁`, `L₃₁ = A₃₁/L₁₁`, `L₂₂ = √(A₂₂ − L₂₁²)`, `L₃₂ = (A₃₂ − L₃₁L₂₁)/L₂₂`,
`L₃₃ = √(A₃₃ − L₃₁² − L₃₂²)`, the six equations of `LL' = A` hold:
`L₁₁² = A₁₁`, `L₁₁L₂₁ = A₂₁`, `L₁₁L₃₁ = A₃₁`, `L₂₁² + L₂₂² = A₂₂`,
`L₃₁L₂₁ + L₃₂L₂₂ = A₃₂`, `L₃₁² + L₃₂² + L₃₃² = A₃₃`, whenever the three radicands are positive
(as they are for `A > 0`). -/
theorem decomp_cholesky_three (A₁₁ A₂₁ A₃₁ A₂₂ A₃₂ A₃₃ : ℝ) (h1 : 0 < A₁₁)
    (h2 : 0 < A₂₂ - (A₂₁ / Real.sqrt A₁₁) ^ 2)
    (h3 : 0 < A₃₃ - (A₃₁ / Real.sqrt A₁₁) ^ 2 -
      ((A₃₂ - A₃₁ / Real.sqrt A₁₁ * (A₂₁ / Real.sqrt A₁₁)) /
        Real.sqrt (A₂₂ - (A₂₁ / Real.sqrt A₁₁) ^ 2)) ^ 2) :
    let L₁₁ := Real.sqrt A₁₁
    let L₂₁ := A₂₁ / L₁₁
    let L₃₁ := A₃₁ / L₁₁
    let L₂₂ := Real.sqrt (A₂₂ - L₂₁ ^ 2)
    let L₃₂ := (A₃₂ - L₃₁ * L₂₁) / L₂₂
    let L₃₃ := Real.sqrt (A₃₃ - L₃₁ ^ 2 - L₃₂ ^ 2)
    L₁₁ ^ 2 = A₁₁ ∧ L₁₁ * L₂₁ = A₂₁ ∧ L₁₁ * L₃₁ = A₃₁ ∧ L₂₁ ^ 2 + L₂₂ ^ 2 = A₂₂ ∧
      L₃₁ * L₂₁ + L₃₂ * L₂₂ = A₃₂ ∧ L₃₁ ^ 2 + L₃₂ ^ 2 + L₃₃ ^ 2 = A₃₃ ∧
      0 < L₁₁ ∧ 0 < L₂₂ ∧ 0 < L₃₃ := by
  intro L₁₁ L₂₁ L₃₁ L₂₂ L₃₂ L₃₃
  have e1 : L₁₁ ^ 2 = A₁₁ := Real.sq_sqrt h1.le
  have e2 : L₂₂ ^ 2 = A₂₂ - L₂₁ ^ 2 := Real.sq_sqrt h2.le
  have e3 : L₃₃ ^ 2 = A₃₃ - L₃₁ ^ 2 - L₃₂ ^ 2 := Real.sq_sqrt h3.le
  have p1 : 0 < L₁₁ := Real.sqrt_pos.mpr h1
  have p2 : 0 < L₂₂ := Real.sqrt_pos.mpr h2
  have p3 : 0 < L₃₃ := Real.sqrt_pos.mpr h3
  refine ⟨e1, ?_, ?_, by linarith, ?_, by linarith, p1, p2, p3⟩
  · change L₁₁ * (A₂₁ / L₁₁) = A₂₁
    field_simp
  · change L₁₁ * (A₃₁ / L₁₁) = A₃₁
    field_simp
  · change L₃₁ * L₂₁ + (A₃₂ - L₃₁ * L₂₁) / L₂₂ * L₂₂ = A₃₂
    field_simp
    ring

/-- Hansen, §A.16, p. 970, uniqueness of the Cholesky factor for `k = 3` (the book's argument):
a lower triangular `L` with positive diagonal and `LL' = A` is forced to be the factor of
`decomp_cholesky_three`: `L₁₁ = √A₁₁`, `L₂₁ = A₂₁/L₁₁`, `L₃₁ = A₃₁/L₁₁`,
`L₂₂ = √(A₂₂ − L₂₁²)`, `L₃₂ = (A₃₂ − L₃₁L₂₁)/L₂₂`, `L₃₃ = √(A₃₃ − L₃₁² − L₃₂²)`. -/
theorem decomp_cholesky_three_unique (L₁₁ L₂₁ L₃₁ L₂₂ L₃₂ L₃₃ A₁₁ A₂₁ A₃₁ A₂₂ A₃₂ A₃₃ : ℝ)
    (p1 : 0 < L₁₁) (p2 : 0 < L₂₂) (p3 : 0 < L₃₃) (e1 : L₁₁ ^ 2 = A₁₁) (e21 : L₁₁ * L₂₁ = A₂₁)
    (e31 : L₁₁ * L₃₁ = A₃₁) (e22 : L₂₁ ^ 2 + L₂₂ ^ 2 = A₂₂)
    (e32 : L₃₁ * L₂₁ + L₃₂ * L₂₂ = A₃₂) (e33 : L₃₁ ^ 2 + L₃₂ ^ 2 + L₃₃ ^ 2 = A₃₃) :
    L₁₁ = Real.sqrt A₁₁ ∧ L₂₁ = A₂₁ / L₁₁ ∧ L₃₁ = A₃₁ / L₁₁ ∧
      L₂₂ = Real.sqrt (A₂₂ - L₂₁ ^ 2) ∧ L₃₂ = (A₃₂ - L₃₁ * L₂₁) / L₂₂ ∧
      L₃₃ = Real.sqrt (A₃₃ - L₃₁ ^ 2 - L₃₂ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e1, Real.sqrt_sq p1.le]
  · field_simp; linarith
  · field_simp; linarith
  · rw [show A₂₂ - L₂₁ ^ 2 = L₂₂ ^ 2 by linarith, Real.sqrt_sq p2.le]
  · field_simp; linarith
  · rw [show A₃₃ - L₃₁ ^ 2 - L₃₂ ^ 2 = L₃₃ ^ 2 by linarith, Real.sqrt_sq p3.le]

omit [DecidableEq k] in
/-- Hansen, §A.17, p. 971, the **QR decomposition** via Cholesky: for `k × r` `A` of rank `r`,
with `A'A = LL'`, `Q = A(L')⁻¹` and `R = L'` give `A = QR`, `Q'Q = I_r`, and `R` upper triangular
with positive diagonal. -/
theorem decomp_qr {r : Type*} [Fintype r] [DecidableEq r] [LinearOrder r] [WellFoundedLT r]
    [LocallyFiniteOrderBot r] (A : Matrix k r ℝ) (hA : A.rank = Fintype.card r) :
    ∃ (Q : Matrix k r ℝ) (R : Matrix r r ℝ), A = Q * R ∧ Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧
      ∀ i, 0 < R i i := by
  classical
  have hpd : (Aᵀ * A).PosDef := by
    have := (theorem_A_4_1 (1 : Matrix k k ℝ) A).2 PosDef.one hA
    simpa using this
  obtain ⟨L, hL, hLd, hLL⟩ := decomp_cholesky hpd
  have hLdet : IsUnit Lᵀ.det := by
    rw [det_transpose, det_of_isLowerTriangular L hL]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hLd i).ne')
  have hLdet' : IsUnit L.det := by rwa [det_transpose] at hLdet
  refine ⟨A * Lᵀ⁻¹, Lᵀ, ?_, ?_, hL.transpose, fun i => hLd i⟩
  · rw [Matrix.mul_assoc, nonsing_inv_mul _ hLdet, Matrix.mul_one]
  · rw [transpose_mul, transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᵀ, hLL, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hLdet', Matrix.one_mul, mul_nonsing_inv _ hLdet]

/-- Hansen, §A.13, p. 967, the Jordan form as printed — one block per distinct eigenvalue, of size
equal to its multiplicity — is false: `I₂` has the single eigenvalue `1` of multiplicity `2`, but
it is not similar to the `2 × 2` Jordan block `[1 1; 0 1]`. -/
theorem decomp_jordan_printed_false :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) = P * !![1, 1; 0, 1] * P⁻¹ := by
  rintro ⟨P, hP, h⟩
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hJ : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    calc (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
        = P⁻¹ * (P * !![1, 1; 0, 1] * P⁻¹) * P := by
          simp only [Matrix.mul_assoc, nonsing_inv_mul P hu, Matrix.mul_one]
          rw [← Matrix.mul_assoc, nonsing_inv_mul P hu, Matrix.one_mul]
      _ = 1 := by rw [← h, Matrix.mul_one, nonsing_inv_mul P hu]
  have := congrFun (congrFun hJ 0) 1
  simp at this

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Solving linear systems and inverting matrices

Hansen (2022), §§A.18–A.19, pp. 972–974: the system `Ab = c` (A.13), its solution by row
operations (Gauss–Jordan, (A.14)–(A.15)), by the QR decomposition with back substitution, and by
the Cholesky decomposition with forward and back substitution; and the three inversion methods.

What is proved is the mathematics the algorithms rest on: uniqueness `b = A⁻¹c`
(`linsys_unique`); invariance of the solution under row operations and reading off the solution
from `[I | d]` (`linsys_row_ops`); the QR and Cholesky reductions (`linsys_qr`,
`linsys_cholesky`); back and forward substitution for triangular systems
(`linsys_back_substitution`, `linsys_forward_substitution`); and the three inversion methods
(`linsys_inverse_methods`). Numerical behaviour (stability, efficiency) is not formalised.

Corrections:
* §A.18 (1): the Gauss–Jordan steps divide by the current diagonal element `aᵣᵣ`; without row
  interchanges this fails for nonsingular matrices such as `[0 1; 1 0]`, whose first pivot is
  `0` (`linsys_gauss_jordan_zero_pivot`). The claim that the algorithm "obtains the solution for
  any pair (A.14) such that A is full rank" needs pivoting.
* §A.18 (2), p. 973: in the displayed triangular system the terms `r₁,ₖ₋₁bₖ₋₂`, `r₂,ₖ₋₁bₖ₋₂`,
  `rₖ₋₁,ₖ₋₁bₖ₋₂` should read `…bₖ₋₁` (a misprint; `linsys_back_substitution` is the correct
  general row equation).
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, (A.13), p. 972: if `A` is nonsingular the solution of `Ab = c` is unique,
`b = A⁻¹c`. -/
theorem linsys_unique (A : Matrix k k ℝ) (hA : A.det ≠ 0) (b c : k → ℝ) :
    A *ᵥ b = c ↔ b = A⁻¹ *ᵥ c := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  constructor
  · rintro rfl
    rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]

/-- Hansen, (A.14)–(A.15), p. 972: row operations (left multiplication by a nonsingular `E`) do not
change the solution of `Ab = c`; if they bring `[A | c]` to `[I | d]`, the solution is `b = d`. -/
theorem linsys_row_ops (A E : Matrix k k ℝ) (hE : E.det ≠ 0) (b c : k → ℝ) :
    (A *ᵥ b = c ↔ (E * A) *ᵥ b = E *ᵥ c) ∧ (E * A = 1 → A *ᵥ b = c → b = E *ᵥ c) := by
  have hu : IsUnit E.det := isUnit_iff_ne_zero.mpr hE
  refine ⟨⟨fun h => by rw [← mulVec_mulVec, h], fun h => ?_⟩, fun hEA h => ?_⟩
  · have := congrArg (fun v => E⁻¹ *ᵥ v) h
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul E hu, Matrix.one_mul,
      one_mulVec] at this
    exact this
  · rw [← h, mulVec_mulVec, hEA, one_mulVec]

/-- Hansen, §A.18 (1), p. 972: the Gauss–Jordan step "divide row `r` by `aᵣᵣ`" needs a nonzero
pivot, which a nonsingular matrix need not have without row interchanges: `[0 1; 1 0]` is
nonsingular with `a₁₁ = 0`. -/
theorem linsys_gauss_jordan_zero_pivot :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
  constructor
  · rw [det_fin_two]
    simp
  · simp

omit [DecidableEq k] in
/-- Hansen, §A.18 (2), p. 973, back substitution: for upper triangular `R` with nonzero diagonal,
`Rb = d` holds exactly when `bᵢ = (dᵢ − ∑_{j>i} rᵢⱼbⱼ)/rᵢᵢ` for every `i`. -/
theorem linsys_back_substitution [LinearOrder k] (R : Matrix k k ℝ) (hR : R.IsUpperTriangular)
    (hdiag : ∀ i, R i i ≠ 0) (b d : k → ℝ) :
    R *ᵥ b = d ↔ ∀ i, b i = (d i - ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j * b j) /
      R i i := by
  classical
  have hrow : ∀ i, (R *ᵥ b) i = R i i * b i +
      ∑ j ∈ Finset.univ.filter (fun j => i < j), R i j * b j := by
    intro i
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => i < j)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      rw [hR (lt_of_le_of_ne hj hji), zero_mul]
    · intro hi
      simp at hi
  constructor
  · intro h i
    rw [eq_div_iff (hdiag i), ← h, hrow]
    ring
  · intro h
    ext i
    rw [hrow, h i]
    field_simp [hdiag i]
    ring

omit [DecidableEq k] in
/-- Hansen, §A.18 (3), p. 973, forward substitution: for lower triangular `L` with nonzero
diagonal, `Ld = c` holds exactly when `dᵢ = (cᵢ − ∑_{j<i} lᵢⱼdⱼ)/lᵢᵢ` for every `i`. -/
theorem linsys_forward_substitution [LinearOrder k] (L : Matrix k k ℝ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0) (d c : k → ℝ) :
    L *ᵥ d = c ↔ ∀ i, d i = (c i - ∑ j ∈ Finset.univ.filter (fun j => j < i), L i j * d j) /
      L i i := by
  classical
  have hrow : ∀ i, (L *ᵥ d) i = L i i * d i +
      ∑ j ∈ Finset.univ.filter (fun j => j < i), L i j * d j := by
    intro i
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      rw [hL (OrderDual.toDual_lt_toDual.mpr (lt_of_le_of_ne hj (Ne.symm hji))), zero_mul]
    · intro hi
      simp at hi
  constructor
  · intro h i
    rw [eq_div_iff (hdiag i), ← h, hrow]
    ring
  · intro h
    ext i
    rw [hrow, h i]
    field_simp [hdiag i]
    ring

/-- Hansen, §A.18 (2), p. 973: with `A = QR` and `Q'Q = I` (square `Q`), `Ab = c` is the
triangular system `Rb = Q'c`. -/
theorem linsys_qr (A Q R : Matrix k k ℝ) (hQ : Qᵀ * Q = 1) (hA : A = Q * R) (b c : k → ℝ) :
    A *ᵥ b = c ↔ R *ᵥ b = Qᵀ *ᵥ c := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  subst hA
  constructor
  · intro h
    rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  · intro h
    rw [← mulVec_mulVec, h, mulVec_mulVec, hQ', one_mulVec]

omit [DecidableEq k] in
/-- Hansen, §A.18 (3), p. 973: with `A = LR`, `R = L'`, `Ab = c` holds exactly when `Ld = c` and
`Rb = d` for `d = Rb` (forward then back substitution). -/
theorem linsys_cholesky (A L : Matrix k k ℝ) (hA : A = L * Lᵀ) (b c : k → ℝ) :
    A *ᵥ b = c ↔ ∃ d, L *ᵥ d = c ∧ Lᵀ *ᵥ b = d := by
  subst hA
  constructor
  · intro h
    exact ⟨Lᵀ *ᵥ b, by rw [mulVec_mulVec, h], rfl⟩
  · rintro ⟨d, hd, rfl⟩
    rw [← mulVec_mulVec, hd]

/-- Hansen, §A.19, p. 974, the three inversion methods: if `AB = I` then `B = A⁻¹`; with
`A = QR`, `Q'Q = I`, the inverse solves `RB = Q'`; with `A = LL'`, it solves `LC = I`, `L'B = C`. -/
theorem linsys_inverse_methods (A B Q R L : Matrix k k ℝ) :
    (A * B = 1 → B = A⁻¹) ∧ (Qᵀ * Q = 1 → A = Q * R → A.det ≠ 0 → R * A⁻¹ = Qᵀ) ∧
      (A = L * Lᵀ → A.det ≠ 0 → ∃ C, L * C = 1 ∧ Lᵀ * A⁻¹ = C) := by
  refine ⟨fun h => (inv_eq_right_inv h).symm, fun hQ hA hdet => ?_, fun hA hdet => ?_⟩
  · have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hR : R = Qᵀ * A := by rw [hA, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    rw [hR, Matrix.mul_assoc, mul_nonsing_inv A hu, Matrix.mul_one]
  · have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    refine ⟨Lᵀ * A⁻¹, ?_, rfl⟩
    rw [← Matrix.mul_assoc, ← hA, mul_nonsing_inv A hu]

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matrix calculus

Hansen (2022), §A.20 and Theorem A.6, pp. 974–975, and the log-determinant facts used for
maximum likelihood (Hayashi Ch 8, Hansen Ch 11).

Derivatives are stated entrywise, as in the book: `∂g/∂xⱼ` is the derivative of
`t ↦ g(x + t eⱼ)` at `0`, and `∂g/∂aᵢⱼ` that of `t ↦ g(A + t Eᵢⱼ)` (`Eᵢⱼ = Matrix.single i j 1`).

* Theorem A.6.1–A.6.4: `∂(a'x)/∂x = ∂(x'a)/∂x = a`, `∂(x'A)/∂x = A`, `∂(Ax)/∂x' = A`,
  `∂(x'Ax)/∂x = (A + A')x`, `∂²(x'Ax)/∂x∂x' = A + A'`.
* Theorem A.6.5: `∂tr(BA)/∂A = B'`.
* Theorem A.6.6, corrected: for `det A > 0`, `∂ log det A/∂A = (A⁻¹)'` (`theorem_A_6_6`). The book
  writes `(A⁻)'` in the statement and ends the proof with `(det A)⁻¹C = A⁻¹`, which inherits the
  misprint of Theorem A.1.12 (the cofactor matrix needs a transpose). The proof's conclusion
  `∂ log det A/∂A = A⁻¹` is false for non-symmetric `A` (`theorem_A_6_6_printed_false`, with
  `A = [1 1; 0 1]`); for symmetric `A > 0` both agree (`calc_logdet_posDef`).
* The rank-one determinant expansion `det(A + tEᵢⱼ) = det A (1 + t(A⁻¹)ⱼᵢ)`.
* Maximisation of `log det A − tr(AB)` over `A > 0`: for `B > 0` the maximum is
  `−log det B − k`, attained at `A = B⁻¹` (`calc_logdet_trace_max`), via
  `log x − x ≤ −1` on the eigenvalues of `B^{1/2}AB^{1/2}`.
-/

namespace Econometrics.MatrixAlgebra

open Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The derivative at `0` of a quadratic `t ↦ a + bt + ct²` is `b`. -/
theorem calc_hasDerivAt_quadratic (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => a + b * t + c * t ^ 2) b 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c)
  convert h using 1
  · funext t
    simp only [Pi.add_apply, id]
  · simp

/-- **Theorem A.6.1** (Hansen, p. 974): `∂(a'x)/∂xⱼ = ∂(x'a)/∂xⱼ = aⱼ`. -/
theorem theorem_A_6_1 (a x : k → ℝ) (j : k) :
    HasDerivAt (fun t : ℝ => a ⬝ᵥ (x + t • Pi.single j 1)) (a j) 0 ∧
      HasDerivAt (fun t : ℝ => (x + t • Pi.single j 1) ⬝ᵥ a) (a j) 0 := by
  have e1 : (fun t : ℝ => a ⬝ᵥ (x + t • Pi.single j 1)) =
      fun t => a ⬝ᵥ x + a j * t + 0 * t ^ 2 := by
    funext t
    rw [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul]
    ring
  have e2 : (fun t : ℝ => (x + t • Pi.single j 1) ⬝ᵥ a) =
      fun t => a ⬝ᵥ x + a j * t + 0 * t ^ 2 := by
    funext t
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul, dotProduct_comm]
    ring
  rw [e1, e2]
  exact ⟨calc_hasDerivAt_quadratic _ _ _, calc_hasDerivAt_quadratic _ _ _⟩

/-- **Theorem A.6.2** (Hansen, p. 974): `∂(x'A)/∂x = A` (the derivative of the `l`-th entry of
`x'A` in `xⱼ` is `aⱼₗ`) and `∂(Ax)/∂x' = A` (that of the `i`-th entry of `Ax` is `aᵢⱼ`). -/
theorem theorem_A_6_2 {m : Type*} (A : Matrix k m ℝ) (B : Matrix m k ℝ)
    (x : k → ℝ) (j : k) (l : m) :
    HasDerivAt (fun t : ℝ => ((x + t • Pi.single j 1) ᵥ* A) l) (A j l) 0 ∧
      HasDerivAt (fun t : ℝ => (B *ᵥ (x + t • Pi.single j 1)) l) (B l j) 0 := by
  have e1 : (fun t : ℝ => ((x + t • Pi.single j 1) ᵥ* A) l) =
      fun t => (x ᵥ* A) l + A j l * t + 0 * t ^ 2 := by
    funext t
    simp only [add_vecMul, smul_vecMul, single_one_vecMul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [show A.row j l = A j l from rfl]
    ring
  have e2 : (fun t : ℝ => (B *ᵥ (x + t • Pi.single j 1)) l) =
      fun t => (B *ᵥ x) l + B l j * t + 0 * t ^ 2 := by
    funext t
    simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [show B.col j l = B l j from rfl]
    ring
  rw [e1, e2]
  exact ⟨calc_hasDerivAt_quadratic _ _ _, calc_hasDerivAt_quadratic _ _ _⟩

/-- **Theorem A.6.3** (Hansen, p. 974): `∂(x'Ax)/∂xⱼ = ((A + A')x)ⱼ`. -/
theorem theorem_A_6_3 (A : Matrix k k ℝ) (x : k → ℝ) (j : k) :
    HasDerivAt (fun t : ℝ => (x + t • Pi.single j 1) ⬝ᵥ (A *ᵥ (x + t • Pi.single j 1)))
      (((A + Aᵀ) *ᵥ x) j) 0 := by
  have hx : x ⬝ᵥ (A *ᵥ Pi.single j 1) = (Aᵀ *ᵥ x) j := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]
  have hy : Pi.single j 1 ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) j := by rw [single_dotProduct, one_mul]
  have hz : Pi.single j 1 ⬝ᵥ (A *ᵥ Pi.single j 1) = A j j := by
    rw [single_dotProduct, one_mul, mulVec_single_one]
    rfl
  have e : (fun t : ℝ => (x + t • Pi.single j 1) ⬝ᵥ (A *ᵥ (x + t • Pi.single j 1))) =
      fun t => x ⬝ᵥ (A *ᵥ x) + ((A + Aᵀ) *ᵥ x) j * t + A j j * t ^ 2 := by
    funext t
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hx, hy, hz, add_mulVec, Pi.add_apply]
    ring
  rw [e]
  exact calc_hasDerivAt_quadratic _ _ _

/-- **Theorem A.6.4** (Hansen, p. 974): `∂²(x'Ax)/∂x∂x' = A + A'`: the derivative in `xᵢ` of the
`j`-th entry of the gradient `(A + A')x` is `(A + A')ⱼᵢ`. -/
theorem theorem_A_6_4 (A : Matrix k k ℝ) (x : k → ℝ) (i j : k) :
    HasDerivAt (fun t : ℝ => ((A + Aᵀ) *ᵥ (x + t • Pi.single i 1)) j) ((A + Aᵀ) j i) 0 :=
  (theorem_A_6_2 (A + Aᵀ) (A + Aᵀ) x i j).2

/-- **Theorem A.6.5** (Hansen, p. 974): `∂tr(BA)/∂aᵢⱼ = bⱼᵢ`, i.e. `∂tr(BA)/∂A = B'`. -/
theorem theorem_A_6_5 {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m k ℝ)
    (A : Matrix k m ℝ) (i : k) (j : m) :
    HasDerivAt (fun t : ℝ => (B * (A + t • single i j 1)).trace) (Bᵀ i j) 0 := by
  have e : (fun t : ℝ => (B * (A + t • single i j 1)).trace) =
      fun t => (B * A).trace + B j i * t + 0 * t ^ 2 := by
    funext t
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, smul_eq_mul]
    simp only [MulOpposite.op_one, one_smul]
    ring
  rw [e, transpose_apply]
  exact calc_hasDerivAt_quadratic _ _ _

/-- The rank-one determinant expansion `det(A + tEᵢⱼ) = det A · (1 + t(A⁻¹)ⱼᵢ)` for nonsingular
`A`. -/
theorem calc_det_add_single (A : Matrix k k ℝ) (hA : A.det ≠ 0) (i j : k) (t : ℝ) :
    (A + t • single i j 1).det = A.det * (1 + t * A⁻¹ j i) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have e : t • single i j (1 : ℝ) =
      replicateCol Unit (t • (Pi.single i (1 : ℝ) : k → ℝ)) *
        replicateRow Unit (Pi.single j (1 : ℝ) : k → ℝ) := by
    ext a b
    simp [single_apply, Pi.single_apply, replicateCol, replicateRow, mul_apply]
    split_ifs <;> simp_all
  rw [e, det_add_mul _ _ hu]
  congr 1
  rw [det_unique]
  simp [mul_apply, replicateRow, replicateCol, Pi.single_apply]
  ring

/-- **Theorem A.6.6** (Hansen, p. 974), corrected: for `det A > 0`,
`∂ log det A/∂aᵢⱼ = ((A⁻¹)')ᵢⱼ = (A⁻¹)ⱼᵢ`, i.e. `∂ log det A/∂A = (A⁻¹)'`. -/
theorem theorem_A_6_6 (A : Matrix k k ℝ) (hA : 0 < A.det) (i j : k) :
    HasDerivAt (fun t : ℝ => Real.log (A + t • single i j 1).det) (A⁻¹ᵀ i j) 0 := by
  have e : (fun t : ℝ => Real.log (A + t • single i j 1).det) =
      fun t => Real.log (A.det * (1 + t * A⁻¹ j i)) := by
    funext t
    rw [calc_det_add_single A hA.ne' i j t]
  rw [e, transpose_apply]
  have h : HasDerivAt (fun t : ℝ => A.det * (1 + t * A⁻¹ j i)) (A.det * A⁻¹ j i) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (A⁻¹ j i)).const_add 1).const_mul A.det
    simpa using this
  convert h.log (by simp [hA.ne']) using 1
  field_simp
  ring

/-- Hansen, Theorem A.6.6, the proof's conclusion `∂ log det A/∂A = A⁻¹` (without the transpose)
is false for non-symmetric `A`: for `A = [1 1; 0 1]`, `∂ log det A/∂a₁₂ = 0` while
`(A⁻¹)₁₂ = −1`. -/
theorem theorem_A_6_6_printed_false :
    ¬ ∀ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det →
      HasDerivAt (fun t : ℝ => Real.log (A + t • single 0 1 1).det) (A⁻¹ 0 1) 0 := by
  intro h
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1] with hAdef
  have hdet : A.det = 1 := by rw [det_fin_two]; simp [A]
  have hinv : A⁻¹ = !![1, -1; 0, 1] := by
    apply inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [A, mul_apply, Fin.sum_univ_two]
  have h1 := h A (by rw [hdet]; norm_num)
  have h2 := theorem_A_6_6 A (by rw [hdet]; norm_num) 0 1
  have := h1.unique h2
  rw [transpose_apply, hinv] at this
  simp at this

/-- For symmetric `A > 0` the gradient of `log det A` is `A⁻¹` itself:
`∂ log det A/∂aᵢⱼ = (A⁻¹)ᵢⱼ`. -/
theorem calc_logdet_posDef {A : Matrix k k ℝ} (hA : A.PosDef) (i j : k) :
    HasDerivAt (fun t : ℝ => Real.log (A + t • single i j 1).det) (A⁻¹ i j) 0 := by
  have h := theorem_A_6_6 A hA.det_pos i j
  have hs : A⁻¹ᵀ = A⁻¹ := by
    rw [transpose_nonsing_inv, (loewner_isHermitian_iff A).mp hA.isHermitian]
  rwa [hs] at h

/-- `log det C − tr C ≤ −k` for `C > 0` (the sum over eigenvalues of `log c − c ≤ −1`). -/
theorem calc_logdet_sub_trace_le {C : Matrix k k ℝ} (hC : C.PosDef) :
    Real.log C.det - C.trace ≤ -(Fintype.card k : ℝ) := by
  rw [hC.isHermitian.det_eq_prod_eigenvalues, hC.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [Real.log_prod (fun i _ => (hC.eigenvalues_pos i).ne'), ← Finset.sum_sub_distrib]
  have : ∀ i, Real.log (hC.isHermitian.eigenvalues i) - hC.isHermitian.eigenvalues i ≤ -1 :=
    fun i => by linarith [Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)]
  calc ∑ i, (Real.log (hC.isHermitian.eigenvalues i) - hC.isHermitian.eigenvalues i)
      ≤ ∑ _i : k, (-1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = -(Fintype.card k : ℝ) := by simp

/-- Maximisation of `log det A − tr(AB)` over `A > 0` (Gaussian likelihood; Hayashi Ch 8,
Hansen Ch 11): for `B > 0`, `log det A − tr(AB) ≤ −log det B − k` with equality at `A = B⁻¹`. -/
theorem calc_logdet_trace_max {B : Matrix k k ℝ} (hB : B.PosDef) :
    IsGreatest {v | ∃ A : Matrix k k ℝ, A.PosDef ∧ v = Real.log A.det - (A * B).trace}
      (-Real.log B.det - Fintype.card k) := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  refine ⟨⟨B⁻¹, hB.inv, ?_⟩, ?_⟩
  · rw [nonsing_inv_mul B hBu, trace_one, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  · rintro v ⟨A, hA, rfl⟩
    have hBh := hB.isHermitian
    set S := psdSqrt hBh with hS
    have hSt : Sᵀ = S := loewner_sqrt_transpose hBh
    have hSS : S * S = B := loewner_sqrt_mul_self hB.posSemidef
    have hSdet : S.det ≠ 0 := loewner_sqrt_det_ne_zero hB
    have hC : (S * A * S).PosDef := by
      have := hA.conjTranspose_mul_mul_same (B := S) ?_
      · rwa [conjTranspose_eq_transpose_of_trivial, hSt] at this
      · exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
          (isUnit_iff_ne_zero.mpr hSdet))
    have htr : (A * B).trace = (S * A * S).trace := by
      rw [← hSS, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    have hdet : (S * A * S).det = A.det * B.det := by
      rw [det_mul, det_mul, ← hSS, det_mul]
      ring
    have hlog : Real.log (S * A * S).det = Real.log A.det + Real.log B.det := by
      rw [hdet, Real.log_mul hA.det_pos.ne' hB.det_pos.ne']
    have := calc_logdet_sub_trace_le hC
    rw [hlog, ← htr] at this
    linarith

end Econometrics.MatrixAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Econometrics.MatrixAlgebra.basic_add_comm_assoc
#print axioms Econometrics.MatrixAlgebra.basic_dotProduct_comm
#print axioms Econometrics.MatrixAlgebra.basic_mul_apply
#print axioms Econometrics.MatrixAlgebra.basic_mul_assoc_distrib
#print axioms Econometrics.MatrixAlgebra.basic_mul_eq_sum_vecMulVec
#print axioms Econometrics.MatrixAlgebra.basic_mul_one_one_mul
#print axioms Econometrics.MatrixAlgebra.basic_trace_rules
#print axioms Econometrics.MatrixAlgebra.eq_A_1
#print axioms Econometrics.MatrixAlgebra.basic_trace_mul_eq_sum
#print axioms Econometrics.MatrixAlgebra.basic_det_ne_zero_iff
#print axioms Econometrics.MatrixAlgebra.basic_rank_eq_card_iff
#print axioms Econometrics.MatrixAlgebra.basic_inverse_unique
#print axioms Econometrics.MatrixAlgebra.basic_inv_transpose_mul
#print axioms Econometrics.MatrixAlgebra.basic_inv_add
#print axioms Econometrics.MatrixAlgebra.basic_inv_sub_inv_add
#print axioms Econometrics.MatrixAlgebra.basic_woodbury
#print axioms Econometrics.MatrixAlgebra.basic_det_add_smul_vecMulVec
#print axioms Econometrics.MatrixAlgebra.basic_inv_add_smul_vecMulVec
#print axioms Econometrics.MatrixAlgebra.basic_sherman_morrison
#print axioms Econometrics.MatrixAlgebra.eq_A_2
#print axioms Econometrics.MatrixAlgebra.basic_orthonormal_square
#print axioms Econometrics.MatrixAlgebra.basic_orthonormal_rank
#print axioms Econometrics.MatrixAlgebra.part_fromBlocks_mul
#print axioms Econometrics.MatrixAlgebra.part_fromCols_mul_fromRows
#print axioms Econometrics.MatrixAlgebra.part_push_12
#print axioms Econometrics.MatrixAlgebra.part_push_21
#print axioms Econometrics.MatrixAlgebra.part_inv_two_forms
#print axioms Econometrics.MatrixAlgebra.eq_A_3
#print axioms Econometrics.MatrixAlgebra.part_inv_alt_11
#print axioms Econometrics.MatrixAlgebra.part_inv_alt_22
#print axioms Econometrics.MatrixAlgebra.part_inv_alt_12
#print axioms Econometrics.MatrixAlgebra.part_inv_alt_21
#print axioms Econometrics.MatrixAlgebra.part_inv_block_22
#print axioms Econometrics.MatrixAlgebra.part_bordered_inv
#print axioms Econometrics.MatrixAlgebra.partBlock
#print axioms Econometrics.MatrixAlgebra.partVec
#print axioms Econometrics.MatrixAlgebra.part_block_mul
#print axioms Econometrics.MatrixAlgebra.part_mulVec_block
#print axioms Econometrics.MatrixAlgebra.part_block_blockDiagonal_self
#print axioms Econometrics.MatrixAlgebra.part_block_blockDiagonal_ne
#print axioms Econometrics.MatrixAlgebra.part_blockDiagonal_mulVec
#print axioms Econometrics.MatrixAlgebra.part_blockDiagonal_mul
#print axioms Econometrics.MatrixAlgebra.part_block_diag_mul_diag
#print axioms Econometrics.MatrixAlgebra.part_blockDiagonal_inv
#print axioms Econometrics.MatrixAlgebra.part_stacked_transpose_mul
#print axioms Econometrics.MatrixAlgebra.determ_leibniz
#print axioms Econometrics.MatrixAlgebra.determ_two
#print axioms Econometrics.MatrixAlgebra.determCofactor
#print axioms Econometrics.MatrixAlgebra.determ_laplace
#print axioms Econometrics.MatrixAlgebra.determ_cofactor_eq_adjugate
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_1
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_2
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_3
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_4
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_5
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_6
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_7
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_8
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_9
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_10
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_11
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_12
#print axioms Econometrics.MatrixAlgebra.theorem_A_1_12_printed_false
#print axioms Econometrics.MatrixAlgebra.eigen_det_eq_zero_iff
#print axioms Econometrics.MatrixAlgebra.eigenC
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_1
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_2
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_3
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_4
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_5
#print axioms Econometrics.MatrixAlgebra.theorem_A_2_6
#print axioms Econometrics.MatrixAlgebra.eigenH
#print axioms Econometrics.MatrixAlgebra.eigen_H_orthonormal
#print axioms Econometrics.MatrixAlgebra.eigen_mulVec_col
#print axioms Econometrics.MatrixAlgebra.theorem_A_3
#print axioms Econometrics.MatrixAlgebra.eigen_HtAH
#print axioms Econometrics.MatrixAlgebra.eigen_quadForm
#print axioms Econometrics.MatrixAlgebra.eigen_dotProduct_self
#print axioms Econometrics.MatrixAlgebra.eigenIdx
#print axioms Econometrics.MatrixAlgebra.eigen_eigenvalues_eigenIdx
#print axioms Econometrics.MatrixAlgebra.eigenVec
#print axioms Econometrics.MatrixAlgebra.eigen_eigenVec_mulVec
#print axioms Econometrics.MatrixAlgebra.eigen_col_dotProduct
#print axioms Econometrics.MatrixAlgebra.eigen_eigenVec_dotProduct
#print axioms Econometrics.MatrixAlgebra.eigen_eigenVec_quad
#print axioms Econometrics.MatrixAlgebra.eigen_roots_real
#print axioms Econometrics.MatrixAlgebra.idem_example
#print axioms Econometrics.MatrixAlgebra.idem_scalar
#print axioms Econometrics.MatrixAlgebra.idem_one_sub
#print axioms Econometrics.MatrixAlgebra.idem_eigenvalues
#print axioms Econometrics.MatrixAlgebra.idem_rank_eq_trace
#print axioms Econometrics.MatrixAlgebra.eq_A_4
#print axioms Econometrics.MatrixAlgebra.idem_posSemidef
#print axioms Econometrics.MatrixAlgebra.eq_A_5
#print axioms Econometrics.MatrixAlgebra.eq_A_6
#print axioms Econometrics.MatrixAlgebra.eq_A_5_printed_false
#print axioms Econometrics.MatrixAlgebra.eq_A_6_printed_false
#print axioms Econometrics.MatrixAlgebra.projMat
#print axioms Econometrics.MatrixAlgebra.annMat
#print axioms Econometrics.MatrixAlgebra.idem_gram_det_ne_zero_iff
#print axioms Econometrics.MatrixAlgebra.idem_projMat_transpose
#print axioms Econometrics.MatrixAlgebra.idem_projMat_isHermitian
#print axioms Econometrics.MatrixAlgebra.idem_projMat_mul_self
#print axioms Econometrics.MatrixAlgebra.idem_projMat_idempotent
#print axioms Econometrics.MatrixAlgebra.idem_annMat_transpose
#print axioms Econometrics.MatrixAlgebra.idem_annMat_isHermitian
#print axioms Econometrics.MatrixAlgebra.idem_annMat_idempotent
#print axioms Econometrics.MatrixAlgebra.idem_annMat_mul_self
#print axioms Econometrics.MatrixAlgebra.idem_transpose_mul_annMat
#print axioms Econometrics.MatrixAlgebra.idem_projMat_mul_annMat
#print axioms Econometrics.MatrixAlgebra.idem_trace_projMat
#print axioms Econometrics.MatrixAlgebra.idem_trace_annMat
#print axioms Econometrics.MatrixAlgebra.idem_rank_projMat
#print axioms Econometrics.MatrixAlgebra.idem_rank_annMat
#print axioms Econometrics.MatrixAlgebra.idem_projMat_annMat_eigenvalues
#print axioms Econometrics.MatrixAlgebra.idem_projMat_annMat_posSemidef
#print axioms Econometrics.MatrixAlgebra.idem_fitted_residual
#print axioms Econometrics.MatrixAlgebra.idem_sum_of_squares
#print axioms Econometrics.MatrixAlgebra.idem_projMat_mulVec_eq_self_iff
#print axioms Econometrics.MatrixAlgebra.idem_annMat_mulVec_eq_self_iff
#print axioms Econometrics.MatrixAlgebra.idem_projMat_mul_right
#print axioms Econometrics.MatrixAlgebra.idem_fwl_inv_block
#print axioms Econometrics.MatrixAlgebra.IsMoorePenrose
#print axioms Econometrics.MatrixAlgebra.IsGenInverse
#print axioms Econometrics.MatrixAlgebra.mp_unique
#print axioms Econometrics.MatrixAlgebra.symPinv
#print axioms Econometrics.MatrixAlgebra.mp_mul_inv_mul
#print axioms Econometrics.MatrixAlgebra.mp_inv_mul_inv
#print axioms Econometrics.MatrixAlgebra.mp_of_decomp
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_7
#print axioms Econometrics.MatrixAlgebra.mp_symPinv_diag_rank
#print axioms Econometrics.MatrixAlgebra.mp_symPinv_transpose
#print axioms Econometrics.MatrixAlgebra.mp_gram_isHermitian
#print axioms Econometrics.MatrixAlgebra.pinv
#print axioms Econometrics.MatrixAlgebra.mp_pinv_isMoorePenrose
#print axioms Econometrics.MatrixAlgebra.mp_eq_pinv
#print axioms Econometrics.MatrixAlgebra.mp_of_det_ne_zero
#print axioms Econometrics.MatrixAlgebra.mp_block_example
#print axioms Econometrics.MatrixAlgebra.mp_idempotent
#print axioms Econometrics.MatrixAlgebra.mp_vecMulVec
#print axioms Econometrics.MatrixAlgebra.mp_isGenInverse
#print axioms Econometrics.MatrixAlgebra.mp_quadForm_invariant_general
#print axioms Econometrics.MatrixAlgebra.mp_quadForm_invariant
#print axioms Econometrics.MatrixAlgebra.mp_hausman_reflexive
#print axioms Econometrics.MatrixAlgebra.mp_hausman_printed_false
#print axioms Econometrics.MatrixAlgebra.mp_hausman_quadForm
#print axioms Econometrics.MatrixAlgebra.loewner_isHermitian_iff
#print axioms Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_1
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_2
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_3
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_4
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_5
#print axioms Econometrics.MatrixAlgebra.loewner_inv_spectral
#print axioms Econometrics.MatrixAlgebra.theorem_A_4_6
#print axioms Econometrics.MatrixAlgebra.psdSqrt
#print axioms Econometrics.MatrixAlgebra.loewner_sqrt_transpose
#print axioms Econometrics.MatrixAlgebra.loewner_sqrt_mul_self
#print axioms Econometrics.MatrixAlgebra.loewner_sqrt_posSemidef
#print axioms Econometrics.MatrixAlgebra.loewner_det_sqrt
#print axioms Econometrics.MatrixAlgebra.loewner_sqrt_det_ne_zero
#print axioms Econometrics.MatrixAlgebra.loewner_le_iff
#print axioms Econometrics.MatrixAlgebra.loewner_congr
#print axioms Econometrics.MatrixAlgebra.loewner_trace_mono
#print axioms Econometrics.MatrixAlgebra.loewner_posDef_add
#print axioms Econometrics.MatrixAlgebra.loewner_inv_antitone
#print axioms Econometrics.MatrixAlgebra.loewner_inv_le_iff
#print axioms Econometrics.MatrixAlgebra.loewner_det_mono
#print axioms Econometrics.MatrixAlgebra.loewner_sandwich
#print axioms Econometrics.MatrixAlgebra.loewner_ols_gls
#print axioms Econometrics.MatrixAlgebra.extrema_dot_self_pos
#print axioms Econometrics.MatrixAlgebra.extrema_quad_bounds
#print axioms Econometrics.MatrixAlgebra.extrema_eigenvalues_le
#print axioms Econometrics.MatrixAlgebra.extrema_rayleigh_max
#print axioms Econometrics.MatrixAlgebra.extrema_rayleigh_min
#print axioms Econometrics.MatrixAlgebra.extrema_card_filter_lt
#print axioms Econometrics.MatrixAlgebra.extrema_weighted_sum_le
#print axioms Econometrics.MatrixAlgebra.extrema_weighted_sum_ge
#print axioms Econometrics.MatrixAlgebra.extrema_diag_le_one
#print axioms Econometrics.MatrixAlgebra.extrema_trace_weights
#print axioms Econometrics.MatrixAlgebra.extrema_quad_entry
#print axioms Econometrics.MatrixAlgebra.extrema_eigvec_matrix
#print axioms Econometrics.MatrixAlgebra.extrema_filter_lt_eq_map
#print axioms Econometrics.MatrixAlgebra.extremaShift
#print axioms Econometrics.MatrixAlgebra.extrema_extremaShift_val
#print axioms Econometrics.MatrixAlgebra.extrema_filter_ge_eq_map
#print axioms Econometrics.MatrixAlgebra.extrema_kyFan_bounds
#print axioms Econometrics.MatrixAlgebra.extrema_kyFan_max
#print axioms Econometrics.MatrixAlgebra.extrema_kyFan_min
#print axioms Econometrics.MatrixAlgebra.extrema_kyFan_ratio
#print axioms Econometrics.MatrixAlgebra.geneig_det_iff
#print axioms Econometrics.MatrixAlgebra.geneig_normalised
#print axioms Econometrics.MatrixAlgebra.geneig_one_sub
#print axioms Econometrics.MatrixAlgebra.genC
#print axioms Econometrics.MatrixAlgebra.geneig_sqrt_facts
#print axioms Econometrics.MatrixAlgebra.geneig_genC_isHermitian
#print axioms Econometrics.MatrixAlgebra.genEig
#print axioms Econometrics.MatrixAlgebra.genVecMat
#print axioms Econometrics.MatrixAlgebra.geneig_reduction
#print axioms Econometrics.MatrixAlgebra.geneig_det_factor
#print axioms Econometrics.MatrixAlgebra.geneig_det_eq_zero_iff
#print axioms Econometrics.MatrixAlgebra.geneig_roots_real
#print axioms Econometrics.MatrixAlgebra.geneig_real_printed_false
#print axioms Econometrics.MatrixAlgebra.theorem_A_5_det
#print axioms Econometrics.MatrixAlgebra.theorem_A_5
#print axioms Econometrics.MatrixAlgebra.theorem_A_5_vec
#print axioms Econometrics.MatrixAlgebra.theorem_A_5_printed_false
#print axioms Econometrics.MatrixAlgebra.geneig_change_vars
#print axioms Econometrics.MatrixAlgebra.geneig_rayleigh_max
#print axioms Econometrics.MatrixAlgebra.geneig_rayleigh_min
#print axioms Econometrics.MatrixAlgebra.geneig_rayleigh_printed_false
#print axioms Econometrics.MatrixAlgebra.geneig_kyFan_max
#print axioms Econometrics.MatrixAlgebra.geneig_change_vars_det
#print axioms Econometrics.MatrixAlgebra.minmax_exists_kernel
#print axioms Econometrics.MatrixAlgebra.minmax_quad_le
#print axioms Econometrics.MatrixAlgebra.minmax_quad_ge
#print axioms Econometrics.MatrixAlgebra.minmax_card_le
#print axioms Econometrics.MatrixAlgebra.minmax_quad_transport
#print axioms Econometrics.MatrixAlgebra.minmax_card_filter_equiv
#print axioms Econometrics.MatrixAlgebra.minmax_card_filter_ge
#print axioms Econometrics.MatrixAlgebra.minmax_poincare
#print axioms Econometrics.MatrixAlgebra.minmax_det_eq_prod₀
#print axioms Econometrics.MatrixAlgebra.minmax_det_one_sub
#print axioms Econometrics.MatrixAlgebra.minmax_entry
#print axioms Econometrics.MatrixAlgebra.minmax_eigvec_diag
#print axioms Econometrics.MatrixAlgebra.minmax_det_max
#print axioms Econometrics.MatrixAlgebra.minmax_det_min
#print axioms Econometrics.MatrixAlgebra.minmax_one_sub_congr
#print axioms Econometrics.MatrixAlgebra.minmax_one_sub_diagonal
#print axioms Econometrics.MatrixAlgebra.minmax_det_one_sub_max
#print axioms Econometrics.MatrixAlgebra.minmax_det_one_sub_min
#print axioms Econometrics.MatrixAlgebra.minmax_gen_transfer
#print axioms Econometrics.MatrixAlgebra.minmax_genC_posDef
#print axioms Econometrics.MatrixAlgebra.minmax_gen_det
#print axioms Econometrics.MatrixAlgebra.minmax_det_one_sub_printed_false
#print axioms Econometrics.MatrixAlgebra.minmax_gen_kyFan_min
#print axioms Econometrics.MatrixAlgebra.minmax_gen_det_one_sub
#print axioms Econometrics.MatrixAlgebra.minmax_gen_det_one_sub_printed_false
#print axioms Econometrics.MatrixAlgebra.vnorm
#print axioms Econometrics.MatrixAlgebra.norms_vnorm_eq
#print axioms Econometrics.MatrixAlgebra.norms_vnorm_sq
#print axioms Econometrics.MatrixAlgebra.norms_vnorm_norm_axioms
#print axioms Econometrics.MatrixAlgebra.norms_scalar_case
#print axioms Econometrics.MatrixAlgebra.norms_vec_dot
#print axioms Econometrics.MatrixAlgebra.fnorm
#print axioms Econometrics.MatrixAlgebra.norms_fnorm_eq
#print axioms Econometrics.MatrixAlgebra.eq_A_16
#print axioms Econometrics.MatrixAlgebra.norms_fnorm_vecMulVec
#print axioms Econometrics.MatrixAlgebra.eq_A_17
#print axioms Econometrics.MatrixAlgebra.snorm
#print axioms Econometrics.MatrixAlgebra.norms_snorm_def
#print axioms Econometrics.MatrixAlgebra.norms_snorm_of_card
#print axioms Econometrics.MatrixAlgebra.norms_gram_quad
#print axioms Econometrics.MatrixAlgebra.norms_snorm_induced
#print axioms Econometrics.MatrixAlgebra.norms_snorm_consistent
#print axioms Econometrics.MatrixAlgebra.norms_snorm_add_le
#print axioms Econometrics.MatrixAlgebra.norms_snorm_mul_le
#print axioms Econometrics.MatrixAlgebra.norms_gram_eigen
#print axioms Econometrics.MatrixAlgebra.eq_A_18
#print axioms Econometrics.MatrixAlgebra.eq_A_19
#print axioms Econometrics.MatrixAlgebra.norms_snorm_vecMulVec
#print axioms Econometrics.MatrixAlgebra.norms_singular_values
#print axioms Econometrics.MatrixAlgebra.norms_singular_values_transpose
#print axioms Econometrics.MatrixAlgebra.norms_singular_values_psd
#print axioms Econometrics.MatrixAlgebra.norms_snorm_symmetric
#print axioms Econometrics.MatrixAlgebra.decomp_eigendecomposition
#print axioms Econometrics.MatrixAlgebra.decomp_sqrt
#print axioms Econometrics.MatrixAlgebra.decomp_cholesky
#print axioms Econometrics.MatrixAlgebra.decomp_cholesky_three
#print axioms Econometrics.MatrixAlgebra.decomp_cholesky_three_unique
#print axioms Econometrics.MatrixAlgebra.decomp_qr
#print axioms Econometrics.MatrixAlgebra.decomp_jordan_printed_false
#print axioms Econometrics.MatrixAlgebra.linsys_unique
#print axioms Econometrics.MatrixAlgebra.linsys_row_ops
#print axioms Econometrics.MatrixAlgebra.linsys_gauss_jordan_zero_pivot
#print axioms Econometrics.MatrixAlgebra.linsys_back_substitution
#print axioms Econometrics.MatrixAlgebra.linsys_forward_substitution
#print axioms Econometrics.MatrixAlgebra.linsys_qr
#print axioms Econometrics.MatrixAlgebra.linsys_cholesky
#print axioms Econometrics.MatrixAlgebra.linsys_inverse_methods
#print axioms Econometrics.MatrixAlgebra.calc_hasDerivAt_quadratic
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_1
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_2
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_3
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_4
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_5
#print axioms Econometrics.MatrixAlgebra.calc_det_add_single
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_6
#print axioms Econometrics.MatrixAlgebra.theorem_A_6_6_printed_false
#print axioms Econometrics.MatrixAlgebra.calc_logdet_posDef
#print axioms Econometrics.MatrixAlgebra.calc_logdet_sub_trace_le
#print axioms Econometrics.MatrixAlgebra.calc_logdet_trace_max
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_1
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_2
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_3
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_4
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_5
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_6
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_7
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_8
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_9
#print axioms Econometrics.MatrixAlgebra.theorem_A_7_10
#print axioms Econometrics.MatrixAlgebra.kron_defs
#print axioms Econometrics.MatrixAlgebra.kron_block
#print axioms Econometrics.MatrixAlgebra.kron_one_transpose_mulVec
#print axioms Econometrics.MatrixAlgebra.kron_sandwich
#print axioms Econometrics.MatrixAlgebra.kron_gls_identical_regressors
#print axioms Econometrics.MatrixAlgebra.kron_comm
#print axioms Econometrics.MatrixAlgebra.kron_one_mulVec_vec
