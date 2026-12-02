/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Loewner
import HAYFiniteSampleOLS.Moments
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Factor models

Hansen, *Econometrics* (2022), §11.13, pp. 322–324. The factor model `X = ΛF + u` (11.23) with
`k × r` loadings `Λ`, `E[FF'] = Iᵣ`, `E[Fu'] = 0`, `E[uu'] = Ψ` is represented through the stacked
mean-zero vector `ε = (F, u)` (index `r ⊕ k`) with covariance `diag(Iᵣ, Ψ)`: `X = [Λ Iₖ]ε`.

Proved:
* (11.24) `Σ = E[XX'] = ΛΛ' + Ψ` (`eq_11_24`); `E[FX'] = Λ'` (`factor_cov_FX`);
* rotations `(Λ, F) ↦ (ΛG, G'F)`, `GG' = I`, leave `ΛF` and `ΛΛ'` unchanged (`factor_rotation`);
* the idealised Bartlett scores `F̂ = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹X = F + (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u`
  (`factor_bartlett_eq`) are unbiased with error variance `(Λ'Ψ⁻¹Λ)⁻¹` (`factor_bartlett_var`);
* regression scoring: the projection coefficient of `F` on `X` is `A = Λ'Σ⁻¹` (`factor_proj_coef`),
  `E[F*|F] = Λ'Σ⁻¹ΛF` (`factor_regscore_bias`), and the error `F* − F` of `F* = Λ'Σ⁻¹X` has
  covariance (mean squared error) `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ` (`factor_regscore_mse`), which equals
  `(Iᵣ + Λ'Ψ⁻¹Λ)⁻¹` (`factor_woodbury`) and is below the Bartlett error variance
  `(Λ'Ψ⁻¹Λ)⁻¹` in the Loewner order (`factor_mse_compare`).
-/

namespace Hansen.MultivariateRegression

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {r k : Type*} [Fintype r] [DecidableEq r] [Fintype k] [DecidableEq k]

omit [DecidableEq r] [DecidableEq k] in
/-- `[Λ I] diag(I, Ψ) [Λ I]' = ΛΛ' + Ψ`. -/
theorem factor_block_sandwich (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ) [DecidableEq r]
    [DecidableEq k] :
    fromCols Λ (1 : Matrix k k ℝ) * fromBlocks (1 : Matrix r r ℝ) 0 0 Ψ *
      (fromCols Λ (1 : Matrix k k ℝ))ᵀ = Λ * Λᵀ + Ψ := by
  rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp

/-- **Hansen, (11.24)** (p. 323): if `X = ΛF + u` with `E[FF'] = Iᵣ`, `E[Fu'] = 0`, `E[uu'] = Ψ`
(all mean zero), then `Σ = E[XX'] = ΛΛ' + Ψ`. -/
theorem eq_11_24 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    varMat P (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) = Λ * Λᵀ + Ψ := by
  have e := moments_varMat_affine hε 0 (fromCols Λ (1 : Matrix k k ℝ))
  simp only [zero_add] at e
  rw [e, hV, factor_block_sandwich]

/-- Hansen, p. 324: in the factor model `E[FX'] = E[FF']Λ' + E[Fu'] = Λ'`. -/
theorem factor_cov_FX {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    crossCov P (fun ω => fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ) *ᵥ ε ω)
      (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) = Λᵀ := by
  have e := moments_crossCov_affine hε 0 (fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ)) 0
    (fromCols Λ (1 : Matrix k k ℝ))
  simp only [zero_add] at e
  rw [e, hV, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 324: rotations are not identified: for `GG' = Iᵣ`, `(ΛG)(G'F) = ΛF` and
`(ΛG)(ΛG)' = ΛΛ'`. -/
theorem factor_rotation (Λ : Matrix k r ℝ) (G : Matrix r r ℝ) (hG : G * Gᵀ = 1) (f : r → ℝ) :
    (Λ * G) *ᵥ (Gᵀ *ᵥ f) = Λ *ᵥ f ∧ (Λ * G) * (Λ * G)ᵀ = Λ * Λᵀ := by
  constructor
  · rw [mulVec_mulVec, Matrix.mul_assoc, hG, Matrix.mul_one]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hG, Matrix.one_mul]

/-- Hansen, p. 323: the idealised Bartlett scores satisfy
`F̂ = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹(ΛF + u) = F + (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u`. -/
theorem factor_bartlett_eq (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ)
    (hd : (Λᵀ * Ψ⁻¹ * Λ).det ≠ 0) (f : r → ℝ) (u : k → ℝ) :
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ (Λ *ᵥ f + u) =
      f + ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u := by
  rw [mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

/-- Hansen, pp. 323–324: the error `F̂ − F = (Λ'Ψ⁻¹Λ)⁻¹Λ'Ψ⁻¹u` of the idealised Bartlett scores has
mean zero and variance `(Λ'Ψ⁻¹Λ)⁻¹` when `E u = 0`, `E[uu'] = Ψ > 0`. -/
theorem factor_bartlett_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (h0 : ∀ i, ∫ ω, u ω i ∂P = 0) (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosDef)
    (hV : varMat P u = Ψ) (hd : (Λᵀ * Ψ⁻¹ * Λ).det ≠ 0) :
    meanVec P (fun ω => ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u ω) = 0 ∧
      varMat P (fun ω => ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹)) *ᵥ u ω) = (Λᵀ * Ψ⁻¹ * Λ)⁻¹ := by
  have hm := moments_meanVec_affine (fun i => (hu i).integrable one_le_two) 0
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹))
  have hv := moments_varMat_affine hu 0 ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ * (Λᵀ * Ψ⁻¹))
  simp only [zero_add] at hm hv
  have hmu : meanVec P u = 0 := funext h0
  refine ⟨by rw [hm, hmu, mulVec_zero], ?_⟩
  rw [hv, hV, gls_AVAt Λ hΨ hd]

omit [DecidableEq r] [Fintype k] [DecidableEq k] in
/-- `Σ = ΛΛ' + Ψ` is symmetric when `Ψ` is. -/
theorem factor_sigma_transpose (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨt : Ψᵀ = Ψ) :
    (Λ * Λᵀ + Ψ)ᵀ = Λ * Λᵀ + Ψ := by
  rw [transpose_add, transpose_mul, transpose_transpose, hΨt]

/-- Hansen, p. 324: the projection coefficient of `F` on `X` is
`A = E[FX']E[XX']⁻¹ = Λ'Σ⁻¹`, `Σ = ΛΛ' + Ψ`. -/
theorem factor_proj_coef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (Λ : Matrix k r ℝ)
    (Ψ : Matrix k k ℝ) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    crossCov P (fun ω => fromCols (1 : Matrix r r ℝ) (0 : Matrix r k ℝ) *ᵥ ε ω)
        (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω) *
      (varMat P (fun ω => fromCols Λ (1 : Matrix k k ℝ) *ᵥ ε ω))⁻¹ = Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ := by
  rw [factor_cov_FX hε Λ Ψ hV, eq_11_24 hε Λ Ψ hV]

omit [DecidableEq r] in
/-- Hansen, p. 324: the idealised regression scores `F* = Λ'Σ⁻¹X` satisfy
`E[F* | F] = Λ'Σ⁻¹ΛF` (for `E[u | F] = 0`): the map `F ↦ Λ'Σ⁻¹ΛF`. -/
theorem factor_regscore_bias (Λ : Matrix k r ℝ) (Ψ : Matrix k k ℝ) (f : r → ℝ) (v : k → ℝ)
    (hv : v = 0) :
    (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹) *ᵥ (Λ *ᵥ f + v) = (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ) *ᵥ f := by
  rw [hv, add_zero, mulVec_mulVec]

/-- Hansen, p. 324: the error `F* − F = (Λ'Σ⁻¹Λ − I)F + Λ'Σ⁻¹u` of the regression scores has
covariance (mean squared error) `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ`. -/
theorem factor_regscore_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : Ω → r ⊕ k → ℝ} (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P)
    (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨt : Ψᵀ = Ψ)
    (hS : (Λ * Λᵀ + Ψ).det ≠ 0) (hV : varMat P ε = fromBlocks 1 0 0 Ψ) :
    varMat P (fun ω => fromCols (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ - 1) (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹) *ᵥ ε ω) =
      1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ := by
  have e := moments_varMat_affine hε 0
    (fromCols (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ - 1) (Λᵀ * (Λ * Λᵀ + Ψ)⁻¹))
  simp only [zero_add] at e
  rw [e, hV, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  set S := Λ * Λᵀ + Ψ
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hSit : S⁻¹ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, factor_sigma_transpose Λ hΨt]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
    transpose_sub, transpose_one, transpose_mul, transpose_transpose, hSit]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hSS : S * (S⁻¹ * Λ) = Λ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul]
  have key : Λᵀ * (S⁻¹ * (Λ * (Λᵀ * (S⁻¹ * Λ)))) + Λᵀ * (S⁻¹ * (Ψ * (S⁻¹ * Λ))) =
      Λᵀ * (S⁻¹ * Λ) := by
    calc _ = Λᵀ * (S⁻¹ * (S * (S⁻¹ * Λ))) := by
          simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by rw [hSS]
  rw [eq_sub_of_add_eq key]
  abel

/-- Hansen, p. 324: `Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ = (Iᵣ + Λ'Ψ⁻¹Λ)⁻¹` (Woodbury). -/
theorem factor_woodbury (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.det ≠ 0)
    (hS : (Λ * Λᵀ + Ψ).det ≠ 0) :
    1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ = (1 + Λᵀ * Ψ⁻¹ * Λ)⁻¹ := by
  symm
  refine inv_eq_right_inv ?_
  set S := Λ * Λᵀ + Ψ
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have hΨu : IsUnit Ψ.det := isUnit_iff_ne_zero.mpr hΨ
  have h : Λᵀ * Ψ⁻¹ * Λ * (Λᵀ * S⁻¹ * Λ) = Λᵀ * Ψ⁻¹ * (S - Ψ) * S⁻¹ * Λ := by
    simp only [S, add_sub_cancel_right, Matrix.mul_assoc]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (Λᵀ * Ψ⁻¹) S, mul_nonsing_inv _ hSu,
    Matrix.mul_one, Matrix.mul_assoc Λᵀ Ψ⁻¹ Ψ, nonsing_inv_mul _ hΨu, Matrix.mul_one]
  abel

/-- Hansen, p. 324: the mean squared error of the regression scores is no larger (in the
positive semidefinite sense) than that of the Bartlett scores:
`(Λ'Ψ⁻¹Λ)⁻¹ − (Iᵣ − Λ'(ΛΛ' + Ψ)⁻¹Λ) ≥ 0`, for `Ψ > 0` and `Λ` of full column rank. -/
theorem factor_mse_compare (Λ : Matrix k r ℝ) {Ψ : Matrix k k ℝ} (hΨ : Ψ.PosDef)
    (hΛ : Function.Injective Λ.mulVec) :
    ((Λᵀ * Ψ⁻¹ * Λ)⁻¹ - (1 - Λᵀ * (Λ * Λᵀ + Ψ)⁻¹ * Λ)).PosSemidef := by
  have hM : (Λᵀ * Ψ⁻¹ * Λ).PosDef := by
    have h := hΨ.inv.conjTranspose_mul_mul_same hΛ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hLL : (Λ * Λᵀ).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose Λ
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hS : (Λ * Λᵀ + Ψ).PosDef := PosDef.posSemidef_add hLL hΨ
  have h1M : (1 + Λᵀ * Ψ⁻¹ * Λ).PosDef := PosDef.one.add_posSemidef hM.posSemidef
  rw [factor_woodbury Λ hΨ.det_pos.ne' hS.det_pos.ne']
  refine loewner_inv_antitone h1M hM ?_
  simp only [add_sub_cancel_right]
  exact PosSemidef.one

end Hansen.MultivariateRegression
