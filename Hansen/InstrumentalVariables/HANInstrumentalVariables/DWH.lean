/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Estimators

/-!
# The Durbin–Wu–Hausman statistic equals the control-function Wald statistic (Hansen §12.29)

Hansen, *Econometrics* (2022), §12.29, pp. 373–375. Data matrices: instruments `Z`, the included
exogenous regressors `X₁ = ZS`, the endogenous regressors `X₂`, `X = [X₁, X₂]`; `P = P_Z`,
`P₁ = P_{X₁}`, `M₁ = I − P₁`, `X̃₂ = M₁X₂`, `Q = P_{X̃₂}` and `M_X = I − P_X = I − P₁ − Q`
(`est_projMat_split`). The OLS and 2SLS coefficients on `X₂` are
`β̂₂ = (X̃₂'X̃₂)⁻¹X̃₂'Y` and `β̃₂ = (X₂'(P − P₁)X₂)⁻¹X₂'(P − P₁)Y` (`est_tsls_fwl`).

* `dwh_delta` (p. 375): `Δ = X₂'(P − P₁)X₂(β̃₂ − β̂₂) = X₂'PM_XY`;
* `dwh_qstar` (p. 375): `Q* = X₂'(P − P₁)X₂((X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹)X₂'(P − P₁)X₂ =
  X₂'PM_XPX₂`;
* `dwh_T_eq` (p. 375): `σ̂²T = (β̂₂ − β̃₂)'((X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹)⁻¹(β̂₂ − β̃₂) =
  Y'M_XPX₂(X₂'PM_XPX₂)⁻¹X₂'PM_XY`, the numerator of the homoskedastic Wald statistic for `α = 0`
  in (12.63) (`dwh_wald_eq`: `M_XÛ₂ = −M_XPX₂`), so `T = W⁰` (12.64) with the same `σ̂²`.
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra

variable {m l k₁ k₂ : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
  [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

/-- The projection facts used in the derivation: `PP₁ = P₁ = P₁P`, `QP₁ = 0 = P₁Q`, and
`(P − P₁)X₂ = (P − P₁)X̃₂`. -/
theorem dwh_facts (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) :
    projMat Z * projMat (Z * S) = projMat (Z * S) ∧
      projMat (Z * S) * projMat Z = projMat (Z * S) ∧
      projMat (annMat (Z * S) * X2) * projMat (Z * S) = 0 ∧
      projMat (Z * S) * projMat (annMat (Z * S) * X2) = 0 ∧
      (projMat Z - projMat (Z * S)) * X2 =
        (projMat Z - projMat (Z * S)) * (annMat (Z * S) * X2) := by
  obtain ⟨hPP1, hP1P⟩ := est_projMat_nested Z hZ S
  set X1 := Z * S
  set Xt := annMat X1 * X2
  have hXtX1 : Xtᵀ * X1 = 0 := by
    rw [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, idem_annMat_mul_self X1 h1,
      Matrix.mul_zero]
  have hQP1 : projMat Xt * projMat X1 = 0 := by
    rw [show projMat Xt * projMat X1 =
      Xt * (Xtᵀ * Xt)⁻¹ * (Xtᵀ * X1) * (X1ᵀ * X1)⁻¹ * X1ᵀ by simp only [projMat, Matrix.mul_assoc],
      hXtX1]
    simp
  have hP1Q : projMat X1 * projMat Xt = 0 := by
    have h := congrArg transpose hQP1
    rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose, transpose_zero] at h
  refine ⟨hPP1, hP1P, hQP1, hP1Q, ?_⟩
  have hPP : (projMat Z - projMat X1) * projMat X1 = 0 := by
    rw [Matrix.sub_mul, hPP1, idem_projMat_idempotent X1 h1, sub_self]
  have hX2 : X2 - Xt = projMat X1 * X2 := by
    simp only [Xt, annMat, Matrix.sub_mul, Matrix.one_mul]
    abel
  rw [← sub_eq_zero, ← Matrix.mul_sub, hX2, ← Matrix.mul_assoc, hPP, Matrix.zero_mul]

/-- Hansen, p. 375: `Δ = X₂'(P − P₁)X₂(β̃₂ − β̂₂) = X₂'PM_XY`, where `β̃₂` is the 2SLS and
`β̂₂ = (X̃₂'X̃₂)⁻¹X̃₂'Y` the OLS coefficient on `X₂`, and `M_X = I − P₁ − Q`. -/
theorem dwh_delta (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) *ᵥ
        ((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
          ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y) -
        ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ
          ((annMat (Z * S) * X2)ᵀ *ᵥ y)) =
      (X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y := by
  obtain ⟨hPP1, -, -, hP1Q, hcol⟩ := dwh_facts Z hZ S h1 X2
  set X1 := Z * S
  set Xt := annMat X1 * X2
  set D := X2ᵀ * (projMat Z - projMat X1) * X2
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have hDXt : D = X2ᵀ * (projMat Z - projMat X1) * Xt := by
    simp only [D, Matrix.mul_assoc, hcol]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mulVec]
  conv_lhs => rw [show D = X2ᵀ * (projMat Z - projMat X1) * Xt from hDXt]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show X2ᵀ * (projMat Z - projMat X1) * Xt * (Xtᵀ * Xt)⁻¹ * Xtᵀ =
      X2ᵀ * (projMat Z - projMat X1) * projMat Xt by simp only [projMat, Matrix.mul_assoc],
    ← Matrix.sub_mulVec]
  congr 1
  have hin : (projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt =
      projMat Z * (1 - projMat X1 - projMat Xt) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP1, hP1Q]
    abel
  calc X2ᵀ * (projMat Z - projMat X1) - X2ᵀ * (projMat Z - projMat X1) * projMat Xt
      = X2ᵀ * ((projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt) := by
        rw [Matrix.mul_assoc X2ᵀ _ (projMat Xt)]
        exact (Matrix.mul_sub _ _ _).symm
    _ = X2ᵀ * projMat Z * (1 - projMat X1 - projMat Xt) := by rw [hin, Matrix.mul_assoc]

/-- Hansen, p. 375: `Q* = D(D⁻¹ − (X₂'M₁X₂)⁻¹)D = X₂'PM_XPX₂` with `D = X₂'(P − P₁)X₂`. -/
theorem dwh_qstar (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) * ((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ -
        ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹) *
        (X2ᵀ * (projMat Z - projMat (Z * S)) * X2) =
      X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
        projMat Z * X2 := by
  obtain ⟨hPP1, hP1P, hQP1, hP1Q, hcol⟩ := dwh_facts Z hZ S h1 X2
  set X1 := Z * S
  set Xt := annMat X1 * X2
  set D := X2ᵀ * (projMat Z - projMat X1) * X2
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have hsym : (projMat Z - projMat X1)ᵀ = projMat Z - projMat X1 := by
    rw [transpose_sub, idem_projMat_transpose, idem_projMat_transpose]
  have hcolt : X2ᵀ * (projMat Z - projMat X1) = Xtᵀ * (projMat Z - projMat X1) := by
    have h := congrArg transpose hcol
    rwa [transpose_mul, transpose_mul, hsym] at h
  have hDXt : D = X2ᵀ * (projMat Z - projMat X1) * Xt := by
    simp only [D, Matrix.mul_assoc, hcol]
  have hDXt' : D = Xtᵀ * (projMat Z - projMat X1) * X2 := by
    simp only [D, hcolt]
  have e1 : D * (D⁻¹ - (Xtᵀ * Xt)⁻¹) * D = D - D * (Xtᵀ * Xt)⁻¹ * D := by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hDu, Matrix.sub_mul, Matrix.one_mul]
  have e2 : D * (Xtᵀ * Xt)⁻¹ * D =
      X2ᵀ * (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) * X2 := by
    conv_lhs => rw [show D * (Xtᵀ * Xt)⁻¹ * D = D * (Xtᵀ * Xt)⁻¹ * D from rfl]
    rw [show D * (Xtᵀ * Xt)⁻¹ * D = (X2ᵀ * (projMat Z - projMat X1) * Xt) * (Xtᵀ * Xt)⁻¹ *
        (Xtᵀ * (projMat Z - projMat X1) * X2) by rw [← hDXt, ← hDXt']]
    simp only [projMat, Matrix.mul_assoc]
  rw [e1, e2]
  have hin : (projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt *
      (projMat Z - projMat X1) =
      projMat Z * (1 - projMat X1 - projMat Xt) * projMat Z := by
    have hPi := idem_projMat_idempotent Z hZ
    have e : (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) =
        projMat Z * projMat Xt * projMat Z := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      rw [Matrix.mul_assoc (projMat Z) (projMat Xt) (projMat X1), hQP1, hP1Q]
      simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    rw [e]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPi, hPP1, hP1P]
  have hD' : D - X2ᵀ * (projMat Z - projMat X1) * projMat Xt * (projMat Z - projMat X1) * X2 =
      X2ᵀ * ((projMat Z - projMat X1) - (projMat Z - projMat X1) * projMat Xt *
        (projMat Z - projMat X1)) * X2 := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hD', hin]
  simp only [Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype k₁] [DecidableEq k₁] in
/-- `(Dd)'(DVD)⁻¹(Dd) = d'V⁻¹d` for symmetric nonsingular `D`. -/
theorem dwh_quad (D V : Matrix k₂ k₂ ℝ) (hD : D.det ≠ 0) (hDt : Dᵀ = D) (d : k₂ → ℝ) :
    (D *ᵥ d) ⬝ᵥ ((D * V * D)⁻¹ *ᵥ (D *ᵥ d)) = d ⬝ᵥ (V⁻¹ *ᵥ d) := by
  have hu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have key : ∀ (A B : Matrix k₂ k₂ ℝ) (u v : k₂ → ℝ),
      (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((Aᵀ * B) *ᵥ v) := by
    intro A B u v
    rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [Matrix.mulVec_mulVec, key, hDt, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  congr 2
  calc D * (D⁻¹ * (V⁻¹ * D⁻¹) * D) = (D * D⁻¹) * V⁻¹ * (D⁻¹ * D) := by
        simp only [Matrix.mul_assoc]
    _ = V⁻¹ := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
        Matrix.mul_one]

/-- Hansen, (12.64), p. 375: the Durbin–Wu–Hausman quadratic form in the coefficient contrast
`β̂₂ − β̃₂` (OLS minus 2SLS), with `V = (X₂'(P − P₁)X₂)⁻¹ − (X₂'M₁X₂)⁻¹`, equals
`Y'M_XPX₂(X₂'PM_XPX₂)⁻¹X₂'PM_XY`, `M_X = I − P₁ − Q`: `σ̂²T = Δ'Q*⁻¹Δ`. -/
theorem dwh_T_eq (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (h1 : ((Z * S)ᵀ * (Z * S)).det ≠ 0) (X2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hD : (X2ᵀ * (projMat Z - projMat (Z * S)) * X2).det ≠ 0) :
    (((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y) -
        (X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
          ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y)) ⬝ᵥ
      (((X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ -
          ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹)⁻¹ *ᵥ
        (((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y) -
          (X2ᵀ * (projMat Z - projMat (Z * S)) * X2)⁻¹ *ᵥ
            ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y))) =
      ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y) ⬝ᵥ
        ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
          projMat Z * X2)⁻¹ *ᵥ
          ((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y)) := by
  set D := X2ᵀ * (projMat Z - projMat (Z * S)) * X2
  set V := D⁻¹ - ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹
  set b := ((annMat (Z * S) * X2)ᵀ * (annMat (Z * S) * X2))⁻¹ *ᵥ ((annMat (Z * S) * X2)ᵀ *ᵥ y)
  set c := D⁻¹ *ᵥ ((X2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y)
  have hDt : Dᵀ = D := by
    simp only [D, transpose_mul, transpose_transpose, transpose_sub, idem_projMat_transpose,
      Matrix.mul_assoc]
  have hdel : D *ᵥ (b - c) =
      -((X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2))) *ᵥ y) := by
    rw [← dwh_delta Z hZ S h1 X2 y hD, ← Matrix.mulVec_neg, neg_sub]
  have hq : D * V * D = X2ᵀ * projMat Z * (1 - projMat (Z * S) - projMat (annMat (Z * S) * X2)) *
      projMat Z * X2 := dwh_qstar Z hZ S h1 X2 hD
  have h := dwh_quad D V hD hDt (b - c)
  rw [hdel, hq, Matrix.mulVec_neg, neg_dotProduct_neg] at h
  exact h.symm

end Hansen.InstrumentalVariables
