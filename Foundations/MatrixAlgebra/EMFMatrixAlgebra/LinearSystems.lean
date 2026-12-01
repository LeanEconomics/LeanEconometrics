/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Basic.Real.Basic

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
