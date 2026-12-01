/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Loewner
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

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
