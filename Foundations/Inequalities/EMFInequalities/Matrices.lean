/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFInequalities.Vectors
import Mathlib.Analysis.Matrix.PosDef

/-!
# Inequalities for matrices

Hansen (2022), Appendix B.3, p. 981, with the proofs of §B.5, pp. 986–988.

The Frobenius norm `‖A‖_F` is F1's `fnorm` and the spectral norm `‖A‖` is F1's `snorm`
(`Econometrics.MatrixAlgebra`).

* The Schwarz matrix inequality `‖AB‖ ≤ ‖A‖‖B‖` in both norms (`eq_B_15_frobenius`,
  `eq_B_15_spectral`), for any conformable `m × k` and `k × p` matrices (the book states it for
  `m × k` and `k × m`; the proof is general).
* The triangle inequality in both norms (`eq_B_16_frobenius`, `eq_B_16_spectral`).
* The trace inequality `tr(AB) ≤ ‖A‖ tr(B)` for symmetric `A` and `B ≥ 0` (`eq_B_17`), by the
  spectral decomposition as in the book; the quadratic inequality `b'Ab ≤ ‖A‖ b'b` (`eq_B_18`,
  from (B.17) with `B = bb'`).
* The strong Schwarz inequality `‖AB‖_F ≤ ‖A‖ ‖B‖_F` (`eq_B_19`), by the book's trace route.
* Norm equivalence `‖A‖ ≤ ‖A‖_F ≤ √r ‖A‖` (`eq_B_20`), F1's (A.18)–(A.19).
* The eigenvalue product inequality (`eq_B_21`): for symmetric `A, B ≥ 0`, every eigenvalue of
  `AB` is real and lies in `[λ_min(A)λ_min(B), λ_max(A)λ_max(B)]`. The book cites Zhang and
  Zhang (2006); the proof here writes a complex eigenpair `(a + ib, x + iy)` of `AB` in real
  form, shows `b · (x'Bx + y'By) = 0` and `a · (x'Bx + y'By) = u'Au + w'Aw` with `u = Bx`,
  `w = By`, and bounds both sides by Rayleigh quotients (`matrices_eigen_real_form`); the
  complex-eigenvector statement is `eq_B_21`.
-/

namespace Econometrics.Inequalities

open Finset Matrix Econometrics.MatrixAlgebra

variable {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]

/-- Hansen, (B.15), p. 981, **Schwarz matrix inequality**, Frobenius norm:
`‖AB‖_F ≤ ‖A‖_F ‖B‖_F` (proof as in the book: the Schwarz inequality entry by entry). -/
theorem eq_B_15_frobenius (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    fnorm (A * B) ≤ fnorm A * fnorm B := by
  have hA : 0 ≤ ∑ i, ∑ j, A i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [fnorm, fnorm, fnorm, ← Real.sqrt_mul hA]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ∑ l, (A * B) i l ^ 2
      ≤ ∑ i, ∑ l, (∑ j, A i j ^ 2) * (∑ j, B j l ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
        rw [mul_apply]
        exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ l, ∑ j, B j l ^ 2 := by
        rw [sum_mul_sum]
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, ∑ l, B j l ^ 2 := by
        congr 1
        exact sum_comm

/-- Hansen, (B.15), p. 981, **Schwarz matrix inequality**, spectral norm: `‖AB‖ ≤ ‖A‖‖B‖`
(the spectral norm is an induced norm). -/
theorem eq_B_15_spectral [DecidableEq k] [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    snorm (A * B) ≤ snorm A * snorm B := by
  have hnnA : 0 ≤ snorm A := by
    by_cases hq : 0 < Fintype.card k
    · rw [norms_snorm_def A hq]; exact Real.sqrt_nonneg _
    · rw [norms_snorm_of_card A hq]
  have hnnB : 0 ≤ snorm B := by
    by_cases hq : 0 < Fintype.card p
    · rw [norms_snorm_def B hq]; exact Real.sqrt_nonneg _
    · rw [norms_snorm_of_card B hq]
  by_cases hk : 0 < Fintype.card k
  · by_cases hp : 0 < Fintype.card p
    · exact norms_snorm_mul_le A B hk hp
    · rw [norms_snorm_of_card _ hp]
      exact mul_nonneg hnnA hnnB
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 : A * B = 0 := by ext i j; simp [mul_apply]
    have hF : fnorm (A * B) = 0 := by rw [h0]; simp [fnorm]
    exact ((eq_A_18 _).trans hF.le).trans (mul_nonneg hnnA hnnB)

/-- Hansen, (B.16), p. 981, **triangle inequality**, Frobenius norm (proof as in the book:
`‖A + B‖_F = ‖vec(A) + vec(B)‖` and (B.14)). -/
theorem eq_B_16_frobenius (A B : Matrix m k ℝ) : fnorm (A + B) ≤ fnorm A + fnorm B := by
  rw [(norms_fnorm_eq _).1, (norms_fnorm_eq A).1, (norms_fnorm_eq B).1, vec_add]
  exact eq_B_14 _ _

/-- Hansen, (B.16), p. 981, **triangle inequality**, spectral norm. -/
theorem eq_B_16_spectral [DecidableEq k] (A B : Matrix m k ℝ) :
    snorm (A + B) ≤ snorm A + snorm B := by
  by_cases hk : 0 < Fintype.card k
  · exact norms_snorm_add_le A B hk
  · simp [norms_snorm_of_card _ hk]

/-- `|λᵢ| ≤ ‖A‖` for every eigenvalue of a symmetric `A`. -/
theorem matrices_abs_eigenvalue_le [DecidableEq k] {A : Matrix k k ℝ} (hA : A.IsHermitian)
    (i : k) : |hA.eigenvalues i| ≤ snorm A := by
  have hk : 0 < Fintype.card k := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [(norms_snorm_symmetric hA hk (1 : Matrix k k ℝ)).1]
  exact Finset.le_sup' (fun i => |hA.eigenvalues i|) (Finset.mem_univ i)

/-- Hansen, (B.17), p. 981, **trace inequality**: for symmetric `A` and `B ≥ 0`,
`tr(AB) ≤ ‖A‖ tr(B)`. Proof as in the book: `A = HΛH'`, `C = H'BH` has `Cⱼⱼ ≥ 0`, and
`tr(AB) = ∑ λⱼCⱼⱼ ≤ maxⱼ|λⱼ| tr(C) = ‖A‖ tr(B)`. -/
theorem eq_B_17 [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.IsHermitian) (hB : B.PosSemidef) :
    (A * B).trace ≤ snorm A * B.trace := by
  set H := eigenH hA
  set C := Hᵀ * B * H with hC
  obtain ⟨hdec, hHH⟩ := theorem_A_3 hA
  have hHH' : H * Hᵀ = 1 := (eigen_H_orthonormal hA).2
  have hCdiag : ∀ j, 0 ≤ C j j := fun j => by
    have := hB.conjTranspose_mul_mul_same H
    simpa [conjTranspose_eq_transpose_of_trivial] using this.diag_nonneg (i := j)
  have htrC : C.trace = B.trace := by
    rw [hC, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hHH', Matrix.mul_one]
  have htrAB : (A * B).trace = ∑ j, hA.eigenvalues j * C j j := by
    have hAB : A * B = H * (diagonal hA.eigenvalues * Hᵀ * B) := by
      conv_lhs => rw [hdec]
      simp only [Matrix.mul_assoc, H]
    calc (A * B).trace = (H * (diagonal hA.eigenvalues * Hᵀ * B)).trace := by rw [hAB]
      _ = (diagonal hA.eigenvalues * Hᵀ * B * H).trace := trace_mul_comm _ _
      _ = (diagonal hA.eigenvalues * C).trace := by simp only [C, Matrix.mul_assoc]
      _ = ∑ j, hA.eigenvalues j * C j j := by simp [trace, diagonal_mul]
  rw [htrAB, ← htrC, trace, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [diag_apply]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (matrices_abs_eigenvalue_le hA j))
    (hCdiag j)

/-- Hansen, (B.18), p. 981, **quadratic inequality**: for symmetric `A`, `b'Ab ≤ ‖A‖ b'b`
(proof as in the book: (B.17) with `B = bb'`). -/
theorem eq_B_18 [DecidableEq k] {A : Matrix k k ℝ} (hA : A.IsHermitian) (b : k → ℝ) :
    b ⬝ᵥ (A *ᵥ b) ≤ snorm A * (b ⬝ᵥ b) := by
  have hB : (vecMulVec b b).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star b
  have h := eq_B_17 hA hB
  have h1 : (A * vecMulVec b b).trace = b ⬝ᵥ (A *ᵥ b) := by
    rw [trace, dotProduct]
    refine sum_congr rfl fun i _ => ?_
    simp only [diag_apply, mul_apply, vecMulVec_apply, mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h2 : (vecMulVec b b).trace = b ⬝ᵥ b := by
    simp [trace, vecMulVec_apply, dotProduct]
  rwa [h1, h2] at h

/-- Hansen, (B.19), p. 981, **strong Schwarz matrix inequality**: `‖AB‖_F ≤ ‖A‖ ‖B‖_F`. Proof as
in the book: `‖AB‖_F² = tr(A'A BB') ≤ ‖A'A‖ tr(BB') = ‖A‖² ‖B‖_F²` by (B.17). -/
theorem eq_B_19 [DecidableEq k] (A : Matrix m k ℝ) (B : Matrix k p ℝ) :
    fnorm (A * B) ≤ snorm A * fnorm B := by
  by_cases hk : 0 < Fintype.card k
  · have hAA : (Aᵀ * A).IsHermitian := mp_gram_isHermitian A
    have hBB : (B * Bᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
    have h := eq_B_17 hAA hBB
    rw [(norms_snorm_symmetric hAA hk A).2] at h
    have hS0 : 0 ≤ snorm A := by rw [norms_snorm_def A hk]; exact Real.sqrt_nonneg _
    have hlhs : (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A * B) := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    have htr1 : ((A * B)ᵀ * (A * B)).trace = (Aᵀ * A * (B * Bᵀ)).trace := by
      rw [hlhs, trace_mul_comm, ← Matrix.mul_assoc]
    have htr2 : (B * Bᵀ).trace = (Bᵀ * B).trace := trace_mul_comm _ _
    rw [(norms_fnorm_eq (A * B)).2, (norms_fnorm_eq B).2, htr1]
    rw [htr2] at h
    calc Real.sqrt ((Aᵀ * A * (B * Bᵀ)).trace)
        ≤ Real.sqrt (snorm A ^ 2 * (Bᵀ * B).trace) := Real.sqrt_le_sqrt h
      _ = snorm A * Real.sqrt (Bᵀ * B).trace := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS0]
  · have : IsEmpty k := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 : A * B = 0 := by ext i j; simp [mul_apply]
    rw [h0]
    simp only [fnorm, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_const_zero, Real.sqrt_zero]
    rw [norms_snorm_of_card A hk, zero_mul]

/-- Hansen, (B.20), p. 981, **norm equivalence**: for `A` of rank `r`,
`‖A‖ ≤ ‖A‖_F ≤ √r ‖A‖` (proved as F1's (A.18) and (A.19), as the book says). -/
theorem eq_B_20 [DecidableEq k] (A : Matrix m k ℝ) :
    snorm A ≤ fnorm A ∧ fnorm A ≤ Real.sqrt A.rank * snorm A :=
  ⟨eq_A_18 A, eq_A_19 A⟩

/-- For `B ≥ 0` with eigenvalues in `[lo, hi]`, `lo ≥ 0`:
`lo · x'Bx ≤ (Bx)'(Bx) ≤ hi · x'Bx`. -/
theorem matrices_sq_quad_bounds [DecidableEq k] {B : Matrix k k ℝ} (hB : B.PosSemidef)
    (x : k → ℝ) (lo hi : ℝ) (hlo : ∀ i, lo ≤ hB.1.eigenvalues i)
    (hhi : ∀ i, hB.1.eigenvalues i ≤ hi) :
    lo * (x ⬝ᵥ (B *ᵥ x)) ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ∧
      (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ hi * (x ⬝ᵥ (B *ᵥ x)) := by
  have hB1 := hB.1
  set H := eigenH hB1
  set z := Hᵀ *ᵥ x
  obtain ⟨hdec, hHH⟩ := theorem_A_3 hB1
  have hHBx : Hᵀ *ᵥ (B *ᵥ x) = diagonal hB1.eigenvalues *ᵥ z := by
    conv_lhs => rw [hdec]
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHH,
      Matrix.one_mul, ← mulVec_mulVec]
  have hsq : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = ∑ i, hB1.eigenvalues i ^ 2 * z i ^ 2 := by
    rw [eigen_dotProduct_self hB1 (B *ᵥ x), hHBx]
    simp only [mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  have hq : x ⬝ᵥ (B *ᵥ x) = ∑ i, hB1.eigenvalues i * z i ^ 2 := eigen_quadForm hB1 x
  have hnn : ∀ i, 0 ≤ hB1.eigenvalues i := fun i => hB.eigenvalues_nonneg i
  rw [hsq, hq, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    have : lo * hB1.eigenvalues i ≤ hB1.eigenvalues i ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hlo i) (hnn i)
    nlinarith [sq_nonneg (z i)]
  · refine sum_le_sum fun i _ => ?_
    have : hB1.eigenvalues i ^ 2 ≤ hi * hB1.eigenvalues i := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hhi i) (hnn i)
    nlinarith [sq_nonneg (z i)]

/-- Hansen, (B.21), p. 981, in real form: if `x + iy ≠ 0` is an eigenvector of `AB` with
eigenvalue `a + ib`, i.e. `ABx = ax - by` and `ABy = bx + ay`, where `A, B ≥ 0` are symmetric,
then `b = 0` and `λ_min(A)λ_min(B) ≤ a ≤ λ_max(A)λ_max(B)`. -/
theorem matrices_eigen_real_form [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hk : 0 < Fintype.card k) {a b : ℝ} {x y : k → ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) (h1 : (A * B) *ᵥ x = a • x - b • y)
    (h2 : (A * B) *ᵥ y = b • x + a • y) :
    b = 0 ∧ hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ *
        hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ a ∧
      a ≤ hA.1.eigenvalues₀ ⟨0, hk⟩ * hB.1.eigenvalues₀ ⟨0, hk⟩ := by
  set loA := hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩
  set loB := hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩
  set hiA := hA.1.eigenvalues₀ ⟨0, hk⟩
  set hiB := hB.1.eigenvalues₀ ⟨0, hk⟩
  have hAs : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA.1.eq
  have hBs : Bᵀ = B := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hB.1.eq
  have hq : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v) := fun v => by
    simpa using hB.dotProduct_mulVec_nonneg v
  have hqA : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v) := fun v => by
    simpa using hA.dotProduct_mulVec_nonneg v
  -- symmetric bilinear identities
  have hsymB : ∀ v z : k → ℝ, v ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (B *ᵥ v) := fun v z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hBs, dotProduct_comm]
  have hsymA : ∀ v z : k → ℝ, v ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (A *ᵥ v) := fun v z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAs, dotProduct_comm]
  have hBAB : ∀ v z : k → ℝ, v ⬝ᵥ (B *ᵥ ((A * B) *ᵥ z)) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ z)) := by
    intro v z
    rw [← mulVec_mulVec, dotProduct_mulVec v B, ← mulVec_transpose, hBs]
  set Q := x ⬝ᵥ (B *ᵥ x) + y ⬝ᵥ (B *ᵥ y)
  set R := (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) + (B *ᵥ y) ⬝ᵥ (A *ᵥ (B *ᵥ y))
  have hQ0 : 0 ≤ Q := add_nonneg (hq x) (hq y)
  -- `a Q = R`
  have haQ : a * Q = R := by
    have e1 := hBAB x x
    have e2 := hBAB y y
    rw [h1, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul] at e1
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul] at e2
    simp only [smul_eq_mul] at e1 e2
    have hxy' := hsymB x y
    simp only [Q, R]
    linear_combination e1 + e2 + b * hxy'
  -- `b Q = 0`
  have hbQ : b * Q = 0 := by
    have e1 := hBAB x y
    have e2 := hBAB y x
    rw [h2, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul] at e1
    rw [h1, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul] at e2
    simp only [smul_eq_mul] at e1 e2
    have hxy' := hsymB x y
    have hA' := hsymA (B *ᵥ x) (B *ᵥ y)
    simp only [Q]
    linear_combination e1 - e2 + hA' - a * hxy'
  -- eigenvalue bounds
  have hlA : ∀ i, loA ≤ hA.1.eigenvalues i := fun i => (extrema_eigenvalues_le hA.1 hk i).1
  have hhA : ∀ i, hA.1.eigenvalues i ≤ hiA := fun i => (extrema_eigenvalues_le hA.1 hk i).2
  have hlB : ∀ i, loB ≤ hB.1.eigenvalues i := fun i => (extrema_eigenvalues_le hB.1 hk i).1
  have hhB : ∀ i, hB.1.eigenvalues i ≤ hiB := fun i => (extrema_eigenvalues_le hB.1 hk i).2
  have hloB0 : 0 ≤ loB := by
    simp only [loB]
    rw [← (eigen_eigenvalues_eigenIdx hB.1 _).1]
    exact hB.eigenvalues_nonneg _
  have hloA0 : 0 ≤ loA := by
    simp only [loA]
    rw [← (eigen_eigenvalues_eigenIdx hA.1 _).1]
    exact hA.eigenvalues_nonneg _
  have hhiA0 : 0 ≤ hiA := hloA0.trans (hlA _ |>.trans (hhA (eigenIdx k ⟨0, hk⟩)))
  have hhiB0 : 0 ≤ hiB := hloB0.trans (hlB _ |>.trans (hhB (eigenIdx k ⟨0, hk⟩)))
  rcases hQ0.eq_or_lt with hQ | hQ
  · -- `Q = 0`: then `Bx = By = 0`, so `a = b = 0`, and `B` is singular
    have hx0 : x ⬝ᵥ (B *ᵥ x) = 0 := by linarith [hq x, hq y]
    have hy0 : y ⬝ᵥ (B *ᵥ y) = 0 := by linarith [hq x, hq y]
    have hBx : B *ᵥ x = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simpa using hx0)
    have hBy : B *ᵥ y = 0 := hB.dotProduct_mulVec_zero_iff.mp (by simpa using hy0)
    have e1 : a • x - b • y = 0 := by rw [← h1, ← mulVec_mulVec, hBx, mulVec_zero]
    have e2 : b • x + a • y = 0 := by rw [← h2, ← mulVec_mulVec, hBy, mulVec_zero]
    have hab : a = 0 ∧ b = 0 := by
      have hx2 : (a ^ 2 + b ^ 2) • x = 0 := by
        have : (a ^ 2 + b ^ 2) • x = a • (a • x - b • y) + b • (b • x + a • y) := by
          ext i; simp [smul_eq_mul]; ring
        rw [this, e1, e2]; simp
      have hy2 : (a ^ 2 + b ^ 2) • y = 0 := by
        have : (a ^ 2 + b ^ 2) • y = a • (b • x + a • y) - b • (a • x - b • y) := by
          ext i; simp [smul_eq_mul]; ring
        rw [this, e1, e2]; simp
      have hs : a ^ 2 + b ^ 2 = 0 := by
        rcases hxy with hx | hy
        · exact (smul_eq_zero.mp hx2).resolve_right hx
        · exact (smul_eq_zero.mp hy2).resolve_right hy
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    -- `λ_min(B) = 0`
    have hloB : loB = 0 := by
      obtain ⟨v, hv, hBv⟩ : ∃ v : k → ℝ, v ≠ 0 ∧ B *ᵥ v = 0 := by
        rcases hxy with hx | hy
        · exact ⟨x, hx, hBx⟩
        · exact ⟨y, hy, hBy⟩
      have hmin := (extrema_rayleigh_min hB.1 hk).2.1 v hv
      rw [hBv, dotProduct_zero, zero_div] at hmin
      exact le_antisymm hmin hloB0
    refine ⟨hab.2, ?_, ?_⟩
    · rw [hab.1, hloB, mul_zero]
    · rw [hab.1]; exact mul_nonneg hhiA0 hhiB0
  · refine ⟨by
      rcases mul_eq_zero.mp hbQ with h | h
      · exact h
      · exact absurd h hQ.ne', ?_, ?_⟩
    · -- lower bound
      have hu := (extrema_quad_bounds hA.1 (B *ᵥ x) loA hiA hlA hhA).1
      have hw := (extrema_quad_bounds hA.1 (B *ᵥ y) loA hiA hlA hhA).1
      have hu' := (matrices_sq_quad_bounds hB x loB hiB hlB hhB).1
      have hw' := (matrices_sq_quad_bounds hB y loB hiB hlB hhB).1
      have hR : loA * loB * Q ≤ R := by
        have := mul_le_mul_of_nonneg_left (add_le_add hu' hw') hloA0
        simp only [Q, R]
        nlinarith
      rw [← haQ] at hR
      exact le_of_mul_le_mul_right hR hQ
    · have hu := (extrema_quad_bounds hA.1 (B *ᵥ x) loA hiA hlA hhA).2
      have hw := (extrema_quad_bounds hA.1 (B *ᵥ y) loA hiA hlA hhA).2
      have hu' := (matrices_sq_quad_bounds hB x loB hiB hlB hhB).2
      have hw' := (matrices_sq_quad_bounds hB y loB hiB hlB hhB).2
      have hR : R ≤ hiA * hiB * Q := by
        have := mul_le_mul_of_nonneg_left (add_le_add hu' hw') hhiA0
        simp only [Q, R]
        nlinarith
      rw [← haQ] at hR
      exact le_of_mul_le_mul_right hR hQ

/-- Hansen, (B.21), p. 981, **eigenvalue product inequality**: for real symmetric `A ≥ 0` and
`B ≥ 0`, every (complex) eigenvalue `λ` of `AB` is real and
`λ_min(A)λ_min(B) ≤ λ ≤ λ_max(A)λ_max(B)`. -/
theorem eq_B_21 [DecidableEq k] {A B : Matrix k k ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hk : 0 < Fintype.card k) {lam : ℂ} {v : k → ℂ} (hv : v ≠ 0)
    (hAB : (A * B).map (fun r : ℝ => (r : ℂ)) *ᵥ v = lam • v) :
    lam.im = 0 ∧ hA.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ *
        hB.1.eigenvalues₀ ⟨Fintype.card k - 1, by omega⟩ ≤ lam.re ∧
      lam.re ≤ hA.1.eigenvalues₀ ⟨0, hk⟩ * hB.1.eigenvalues₀ ⟨0, hk⟩ := by
  set x : k → ℝ := fun i => (v i).re
  set y : k → ℝ := fun i => (v i).im
  have hcomp : ∀ i, (((A * B).map (fun r : ℝ => (r : ℂ))) *ᵥ v) i =
      (((A * B) *ᵥ x) i : ℂ) + (((A * B) *ᵥ y) i : ℂ) * Complex.I := by
    intro i
    simp only [mulVec, dotProduct, map_apply, x, y]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    funext i
    apply Complex.ext
    · simpa [x] using congrFun hcon.1 i
    · simpa [y] using congrFun hcon.2 i
  have h1 : (A * B) *ᵥ x = lam.re • x - lam.im • y := by
    ext i
    have := congrArg Complex.re (hcomp i)
    rw [hAB] at this
    simp [x, y] at this
    simp [x, y, this]
  have h2 : (A * B) *ᵥ y = lam.im • x + lam.re • y := by
    ext i
    have := congrArg Complex.im (hcomp i)
    rw [hAB] at this
    simp [x, y] at this
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [x, y]
    linarith
  exact matrices_eigen_real_form hA hB hk hxy h1 h2

end Econometrics.Inequalities
