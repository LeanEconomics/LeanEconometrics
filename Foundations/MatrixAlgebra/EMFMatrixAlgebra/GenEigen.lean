/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Rayleigh
import EMFMatrixAlgebra.Determinant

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
