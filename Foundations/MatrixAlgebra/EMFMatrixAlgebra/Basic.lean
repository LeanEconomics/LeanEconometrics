/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic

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
