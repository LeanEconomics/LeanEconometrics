/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANInstrumentalVariables.Asymptotics
import HANInstrumentalVariables.Estimators

/-!
# Generated regressors (Hansen §12.26)

Hansen, *Econometrics* (2022), §12.26, pp. 364–367. The model (12.48) `Y = W'β + v`,
`W = A'Z`, `E[Zv] = 0`, with the generated regressors `Ŵᵢ = Â'Zᵢ` and the least squares
estimator `β̂ = (Σ ŴᵢŴᵢ')⁻¹Σ ŴᵢYᵢ` (12.49) (data form: `olsCoef Ŵ Y`).

* (12.50) (`eq_12_50`): `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'((W − Ŵ)β + v)`; when only the coefficients on the
  generated regressors vanish, `β = (β₁, 0)` with `Ŵ = (W₁, Ŵ₂)`, the generated-regressor term
  drops out: `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'v` (`gen_beta2_zero`; printed with `β̂ − β̂` on the left,
  corrections).
* Least squares first step (p. 366, (12.54)–(12.55), `gen_ls`): with `Ŵ = ZÂ`,
  `Â = (Z'Z)⁻¹Z'X`, `X = ZA + U`, `β̂ − β = (Â'Z'ZÂ)⁻¹Â'Z'e`, `e = v − Uβ = Y − Xβ`; and the
  covariance estimator (12.57) is the 2SLS one (12.40) (`gen_vhat_eq`).
* **Theorem 12.11** (`theorem_12_11`): with a least squares `Â`, `β̂` is 2SLS of `Y` on `X` with
  instruments `Z` (`eq_12_29`), so `√n(β̂ − β) →d N(0, V_β)`,
  `V_β = (A'E[ZZ']A)⁻¹(A'E[ZZ'e²]A)(A'E[ZZ']A)⁻¹` (12.56) (`gen_vbeta_eq`), and `V̂_β →p V_β`
  (Theorems 12.2–12.3), under Assumption 12.2 for `(Y, X, Z)` and `E[ZX'] = E[ZZ']A`
  (`E[Zu'] = 0` in (12.54)).
* **Theorem 12.10** (`theorem_12_10`): exact `F` and `t` laws conditional on the regressors
  (Hansen Ch 5).
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Econometrics.SamplingDistributions
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hayashi.FiniteSampleOLS

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- Hansen, (12.50), p. 365: if `Y = Wβ + v` then `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'((W − Ŵ)β + v)` for the
least squares coefficient on the generated regressors `Ŵ` (`Ŵ'Ŵ` nonsingular). -/
theorem eq_12_50 (W What : Matrix m k ℝ) (β : k → ℝ) (v : m → ℝ)
    (hW : (Whatᵀ * What).det ≠ 0) :
    olsCoef What (W *ᵥ β + v) - β =
      (Whatᵀ * What)⁻¹ *ᵥ (Whatᵀ *ᵥ ((W - What) *ᵥ β + v)) := by
  have hu : IsUnit (Whatᵀ * What).det := isUnit_iff_ne_zero.2 hW
  have e : W *ᵥ β + v = What *ᵥ β + ((W - What) *ᵥ β + v) := by
    rw [Matrix.sub_mulVec]; abel
  rw [olsCoef, e, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec,
    add_sub_cancel_left]

/-- Hansen, p. 365: if the coefficients on the generated regressors are zero, `β = (β₁, 0)`, with
`W = (W₁, W₂)` and `Ŵ = (W₁, Ŵ₂)`, then `(W − Ŵ)β = 0` and `β̂ − β = (Ŵ'Ŵ)⁻¹Ŵ'v`. -/
theorem gen_beta2_zero {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (W1 : Matrix m k₁ ℝ) (W2 What2 : Matrix m k₂ ℝ) (β₁ : k₁ → ℝ)
    (v : m → ℝ) (hW : ((fromCols W1 What2)ᵀ * fromCols W1 What2).det ≠ 0) :
    olsCoef (fromCols W1 What2) (fromCols W1 W2 *ᵥ Sum.elim β₁ 0 + v) - Sum.elim β₁ 0 =
      ((fromCols W1 What2)ᵀ * fromCols W1 What2)⁻¹ *ᵥ ((fromCols W1 What2)ᵀ *ᵥ v) := by
  rw [eq_12_50 _ _ _ _ hW]
  congr 2
  rw [Matrix.sub_mulVec, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim]
  simp

/-- Hansen, (12.54)–(12.55), p. 366: with a least squares first step `Â = (Z'Z)⁻¹Z'X`, `X = ZA + U`,
`Ŵ = ZÂ`, `W = ZA` and `Y = Wβ + v`: `β̂ − β = (Â'Z'ZÂ)⁻¹Â'Z'e` with `e = v − Uβ = Y − Xβ`. -/
theorem gen_ls (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (A : Matrix l k ℝ)
    (U : Matrix m k ℝ) (β : k → ℝ) (v : m → ℝ)
    (hW : ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ *
      (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))).det ≠ 0) :
    olsCoef (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)))) ((Z * A) *ᵥ β + v) - β =
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)))))⁻¹ *ᵥ
          ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U))))ᵀ *ᵥ (v - U *ᵥ β)) ∧
      (Z * A) *ᵥ β + v - (Z * A + U) *ᵥ β = v - U *ᵥ β := by
  set Ah := (Zᵀ * Z)⁻¹ * (Zᵀ * (Z * A + U)) with hAh
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hkey : (Z * Ah)ᵀ * (Z * A - Z * Ah) = -((Z * Ah)ᵀ * U) := by
    have e1 : Zᵀ * (Z * Ah) = Zᵀ * (Z * A + U) := by
      rw [← Matrix.mul_assoc, hAh, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZu,
        Matrix.one_mul]
    rw [transpose_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc, e1,
      Matrix.mul_add, ← Matrix.mul_assoc Zᵀ Z A]
    simp only [Matrix.mul_assoc, Matrix.mul_add]
    abel
  refine ⟨?_, by rw [Matrix.add_mulVec]; abel⟩
  rw [eq_12_50 _ _ _ _ hW]
  congr 1
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hkey, Matrix.neg_mulVec, Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec]
  abel

/-- Hansen, p. 367: the covariance estimator (12.57) with `Ŵ = ZÂ`, `Â = (Z'Z)⁻¹Z'X`, is the 2SLS
estimator (12.40): `(Ŵ'Ŵ)⁻¹(Ŵ'DŴ)(Ŵ'Ŵ)⁻¹` (`D = diag(êᵢ²)`, any `D`) is Hayashi's
`sandwich (Z'X) (Z'Z)⁻¹ (Z'DZ)` (the scaling by `n` cancels). -/
theorem gen_vhat_eq (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (X : Matrix m k ℝ) (D : Matrix m m ℝ) :
    ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))))⁻¹ *
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * D * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))) *
        ((Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))))⁻¹ =
      sandwich (Zᵀ * X) (Zᵀ * Z)⁻¹ (Zᵀ * D * Z) := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hsym : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  have ht : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ = (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * Zᵀ := by
    rw [transpose_mul, transpose_mul, hsym, Matrix.mul_assoc]
  have hG : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))) =
      (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [ht]
    calc (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))
        = (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * ((Zᵀ * Z) * (Zᵀ * Z)⁻¹) * (Zᵀ * X) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one]
  have hM : (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))ᵀ * D * (Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X))) =
      (Zᵀ * X)ᵀ * (Zᵀ * Z)⁻¹ * (Zᵀ * D * Z) * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [ht]
    simp only [Matrix.mul_assoc]
  rw [hG, hM, sandwich]

omit [Fintype m] in
/-- Hansen, (12.56), p. 366: with `E[ZX'] = E[ZZ']A` (`Q = E[ZZ']` symmetric and nonsingular), the
2SLS asymptotic variance is `(A'QA)⁻¹(A'ΩA)(A'QA)⁻¹`. -/
theorem gen_vbeta_eq (Q Om : Matrix l l ℝ) (hQ : Q.det ≠ 0) (hQt : Qᵀ = Q)
    (A : Matrix l k ℝ) :
    sandwich (Q * A) Q⁻¹ Om = (Aᵀ * Q * A)⁻¹ * (Aᵀ * Om * A) * (Aᵀ * Q * A)⁻¹ := by
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have h1 : (Q * A)ᵀ * Q⁻¹ * (Q * A) = Aᵀ * Q * A := by
    rw [transpose_mul, hQt]
    calc Aᵀ * Q * Q⁻¹ * (Q * A) = Aᵀ * (Q * Q⁻¹) * Q * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * Q * A := by rw [Matrix.mul_nonsing_inv _ hQu, Matrix.mul_one]
  have h2 : (Q * A)ᵀ * Q⁻¹ * Om * Q⁻¹ * (Q * A) = Aᵀ * Om * A := by
    rw [transpose_mul, hQt]
    calc Aᵀ * Q * Q⁻¹ * Om * Q⁻¹ * (Q * A) = Aᵀ * (Q * Q⁻¹) * Om * (Q⁻¹ * Q) * A := by
          simp only [Matrix.mul_assoc]
      _ = Aᵀ * Om * A := by
          rw [Matrix.mul_nonsing_inv _ hQu, Matrix.nonsing_inv_mul _ hQu, Matrix.mul_one,
            Matrix.mul_one]
  rw [sandwich, h1, h2]

/-- Hansen, **Theorem 12.11** (p. 367): with the least squares first step, the generated
regressor estimator is 2SLS (`eq_12_29`), and under Assumption 12.2 for `(Y, X, Z)` with
`E[ZX'] = E[ZZ']A` ((12.54) with `E[Zu'] = 0`): `√n(β̂ − β) →d N(0, V_β)`,
`V_β = (A'E[ZZ']A)⁻¹(A'E[ZZ'e²]A)(A'E[ZZ']A)⁻¹` (12.56), `e = Y − X'β` (12.55), and
`V̂_β →p V_β` ((12.57) = (12.40)). -/
theorem theorem_12_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l}
    {β : EuclideanSpace ℝ k} (h : Assumption122 P y X Z β) (A : Matrix l k ℝ)
    (hA : sigmaXZ P Z X = sigmaXX P Z * A) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 ((Aᵀ * sigmaXX P Z * A)⁻¹ *
          (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹)) ∧
      PlimMat P (vHatTsls y X Z) ((Aᵀ * sigmaXX P Z * A)⁻¹ *
          (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹) := by
  have hV : sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
      (Aᵀ * sigmaXX P Z * A)⁻¹ * (Aᵀ * smatG P y X Z β * A) * (Aᵀ * sigmaXX P Z * A)⁻¹ := by
    rw [hA]
    exact gen_vbeta_eq _ _ h.base.posDef.det_pos.ne' h.base.posDef.isHermitian A
  rw [← hV]
  exact ⟨theorem_12_2 h, (theorem_12_3 h).1⟩

end Hansen.InstrumentalVariables
