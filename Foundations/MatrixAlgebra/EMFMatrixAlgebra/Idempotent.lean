/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Basic
import EMFMatrixAlgebra.Partitioned
import EMFMatrixAlgebra.Eigen
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Star.Real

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
