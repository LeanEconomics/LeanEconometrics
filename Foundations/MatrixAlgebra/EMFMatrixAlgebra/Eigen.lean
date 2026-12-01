/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic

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
