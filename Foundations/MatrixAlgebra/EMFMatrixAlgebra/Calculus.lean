/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Loewner
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basis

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
