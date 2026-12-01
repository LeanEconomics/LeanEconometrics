/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Basic.Real.Basic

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
