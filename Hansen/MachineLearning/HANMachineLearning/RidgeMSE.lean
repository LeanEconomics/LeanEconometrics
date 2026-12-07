/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Ridge
import HANLeastSquaresRegression.Exercises

/-!
# Statistical properties of ridge regression (Hansen, §29.6)

Hansen, *Econometrics* (2022), §29.6, pp. 928–929, and the proof of Theorem 29.2, p. 951.

**Setting.** Conditionally on the regressors (as in Hansen Ch 4 and Hayashi Ch 1): a fixed
`n × p` matrix `X`, `Y = Xβ + e` with a random error `e` that has finite second moments, mean
zero and covariance matrix `var[e | X] = D` (`D = diag{σ²(X₁), …, σ²(Xₙ)}` under random
sampling). The MSE matrix of an estimator `β̂` is `mse[β̂ | X] = E[(β̂ − β)(β̂ − β)']`
(`mseMat`).

Proved:
* for an affine estimator `β̂ = a + Me`, `mse = MDM' + (a − β)(a − β)'`, i.e. variance plus
  squared bias (`rmse_affine`);
* (29.8) `bias[β̂_ridge | X] = −λ(X'X + λIₚ)⁻¹β` (Hansen Ch 4 `exercise_4_23` for the mean),
  (29.9) `var[β̂_ridge | X] = (X'X + λIₚ)⁻¹X'DX(X'X + λIₚ)⁻¹`, the ridge and OLS MSE matrices
  (`eq_29_8`, `eq_29_9`, `rmse_ridge`, `rmse_ols`);
* the exact form of (29.28): `mse_ols − mse_ridge = λ(X'X + λI)⁻¹A(X'X + λI)⁻¹` with
  `A = Q⁻¹S + SQ⁻¹ + λQ⁻¹SQ⁻¹ − λββ'`, `Q = X'X`, `S = X'DX` (Hansen drops the PSD term
  `λQ⁻¹SQ⁻¹`) (`eq_29_28`);
* **Theorem 29.2** is false as printed: with heteroskedastic errors and
  `σ̲² = minₓ σ²(x)`, the condition `0 < λ < 2σ̲²/β'β` does not imply
  `mse[β̂_ridge | X] < mse[β̂_ols | X]` (`theorem_29_2_printed_false`, with the instance
  `rmse_gaussian_instance`); the step
  `λ_min(A) = 2 min α'(X'X)^{−1/2}X'DX(X'X)^{−1/2}α − λβ'β` of the proof is invalid;
* **Theorem 29.2** under homoskedasticity `D = σ²Iₙ` (Theobald 1974): for `0 < λ` with
  `λβ'β < 2σ²`, `mse[β̂_ols | X] − mse[β̂_ridge | X]` is positive definite
  (`theorem_29_2`);
* the pseudo-true value `β* = (X'X + λIₚ)⁻¹X'Xβ` is the mean of `β̂_ridge`, and the HC3 and
  homoskedastic covariance estimators (29.10) (`rmse_pseudo_true`, `ridgeVarHC3`,
  `ridgeVarHom`).
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 928: the MSE matrix `mse[β̂ | X] = E[(β̂ − β)(β̂ − β)' | X]` of an estimator
`β̂ : Ω → ℝᵖ` (conditional on `X`, the regressors being fixed). -/
noncomputable def mseMat (P : Measure Ω) (b : Ω → k → ℝ) (β : k → ℝ) : Matrix k k ℝ :=
  Matrix.of fun i j => ∫ ω, (b ω i - β i) * (b ω j - β j) ∂P

omit [Fintype k] [DecidableEq k] in
/-- Coordinates of an affine map of a square-integrable vector are square integrable. -/
theorem rmse_memLp_affine {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (a : k → ℝ) (M : Matrix k n ℝ) (i : k) :
    MemLp (fun ω => (a + M *ᵥ e ω) i) 2 P := by
  have h : (fun ω => (a + M *ᵥ e ω) i) = fun ω => a i + ∑ t, M i t * e ω t := by
    funext ω; simp only [Pi.add_apply, mulVec, dotProduct]
  rw [h]
  refine MemLp.add (memLp_const (a i)) ?_
  exact memLp_finsetSum univ fun t _ => (hL t).const_mul (M i t)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 951: for an affine estimator `β̂ = a + Me` with `E[e] = 0` and `var[e] = D`,
`mse[β̂ | X] = MDM' + (a − β)(a − β)'` (variance plus squared bias). -/
theorem rmse_affine {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D)
    (a : k → ℝ) (M : Matrix k n ℝ) (β : k → ℝ) :
    mseMat P (fun ω => a + M *ᵥ e ω) β = M * D * Mᵀ + vecMulVec (a - β) (a - β) := by
  have hcov := moments_crossCov_affine hL (a - β) M (a - β) M
  rw [hD] at hcov
  have hmean := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) (a - β) M
  rw [show meanVec P e = 0 from funext h0, mulVec_zero, add_zero] at hmean
  ext i j
  have hc := congrFun (congrFun hcov i) j
  simp only [crossCov, of_apply] at hc
  rw [covariance_eq_sub (rmse_memLp_affine hL (a - β) M i)
    (rmse_memLp_affine hL (a - β) M j)] at hc
  have hmi := congrFun hmean i
  have hmj := congrFun hmean j
  simp only [meanVec] at hmi hmj
  rw [hmi, hmj] at hc
  simp only [mseMat, of_apply, Matrix.add_apply, vecMulVec_apply]
  have e1 : ∀ ω, (a + M *ᵥ e ω) i - β i = (a - β + M *ᵥ e ω) i := fun ω => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have e2 : ∀ ω, (a + M *ᵥ e ω) j - β j = (a - β + M *ᵥ e ω) j := fun ω => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [e1, e2]
  have : ∫ ω, (a - β + M *ᵥ e ω) i * (a - β + M *ᵥ e ω) j ∂P =
      ∫ ω, ((fun ω => (a - β + M *ᵥ e ω) i) * fun ω => (a - β + M *ᵥ e ω) j) ω ∂P := rfl
  rw [this]
  linarith

omit [MeasurableSpace Ω] in
/-- The ridge estimator in the regression `Y = Xβ + e` is affine in `e`:
`β̂_ridge = (X'X + λIₚ)⁻¹X'Xβ + (X'X + λIₚ)⁻¹X'e`. -/
theorem rmse_ridge_affine (X : Matrix n k ℝ) (lam : ℝ) (β : k → ℝ) (e : Ω → n → ℝ) :
    (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) = fun ω =>
      (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) + ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ) *ᵥ e ω := by
  funext ω
  simp only [ridgeCoef, mulVec_add, mulVec_mulVec]

omit [Fintype n] in
/-- The ridge bias algebra `(X'X + λIₚ)⁻¹X'Xβ − β = −λ(X'X + λIₚ)⁻¹β`. -/
theorem rmse_bias_alg (Q : Matrix k k ℝ) {lam : ℝ} (hu : IsUnit (Q + lam • 1).det)
    (β : k → ℝ) : (Q + lam • 1)⁻¹ *ᵥ (Q *ᵥ β) - β = -lam • ((Q + lam • 1)⁻¹ *ᵥ β) := by
  rw [show Q *ᵥ β = (Q + lam • 1) *ᵥ β - lam • β by
      rw [add_mulVec, smul_mulVec, one_mulVec]; abel,
    mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul,
    sub_sub_cancel_left, neg_smul]

/-- Hansen, (29.8), p. 928: `bias[β̂_ridge | X] = E[β̂_ridge | X] − β = −λ(X'X + λIₚ)⁻¹β`
(the mean is Hansen Ch 4 `exercise_4_23`). -/
theorem eq_29_8 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) - β =
      -lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ β) := by
  have hm := (Hansen.LeastSquaresRegression.exercise_4_23 (P := P) X hlam β hint h0).1
  have hpd := ridge_posDef X (ridge_smul_one_posDef (k := k) hlam)
  have hu : IsUnit (Xᵀ * X + lam • 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  simp only [ridgeCoef]
  rw [hm, rmse_bias_alg _ hu]

/-- Hansen, (29.9), p. 928: `var[β̂_ridge | X] = (X'X + λIₚ)⁻¹(X'DX)(X'X + λIₚ)⁻¹`. -/
theorem eq_29_9 (X : Matrix n k ℝ) (lam : ℝ) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) =
      (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X + lam • 1)⁻¹ := by
  rw [rmse_ridge_affine, moments_varMat_affine hL, hD, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
    transpose_one]
  simp only [Matrix.mul_assoc]

/-- Hansen, proof of Theorem 29.2, p. 951: `mse[β̂_ridge | X] =
(X'X + λIₚ)⁻¹(X'DX + λ²ββ')(X'X + λIₚ)⁻¹`. -/
theorem rmse_ridge (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β =
      (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * D * X + lam ^ 2 • vecMulVec β β) * (Xᵀ * X + lam • 1)⁻¹ := by
  set A := Xᵀ * X + lam • (1 : Matrix k k ℝ) with hA
  have hpd := ridge_posDef X (ridge_smul_one_posDef (k := k) hlam)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hAt : Aᵀ = A := by
    rw [hA, transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_one]
  have hAit : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  have hbias : A⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) - β = -lam • (A⁻¹ *ᵥ β) := rmse_bias_alg _ hu β
  have hv : vecMulVec (A⁻¹ *ᵥ β) (A⁻¹ *ᵥ β) = A⁻¹ * vecMulVec β β * A⁻¹ := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hAit]
  have hs : vecMulVec (-lam • (A⁻¹ *ᵥ β)) (-lam • (A⁻¹ *ᵥ β)) =
      lam ^ 2 • vecMulVec (A⁻¹ *ᵥ β) (A⁻¹ *ᵥ β) := by
    ext i j; simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
  rw [rmse_ridge_affine, rmse_affine hL h0 hD, hbias, hs, hv, transpose_mul, transpose_transpose,
    hAit, ← hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Hansen, proof of Theorem 29.2, p. 951 (Hansen Ch 4 Theorem 4.2 with unbiasedness):
`mse[β̂_ols | X] = (X'X)⁻¹(X'DX)(X'X)⁻¹`. -/
theorem rmse_ols (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β = (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ := by
  have hQt : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine X hX β e, rmse_affine hL h0 hD, sub_self, zero_vecMulVec, add_zero,
    transpose_mul, transpose_transpose, hQt]
  simp only [Matrix.mul_assoc]

/-- Hansen, (29.28), p. 951, exact form: with `Q = X'X`, `S = X'DX` and `A = Q + λIₚ` invertible,
`Q⁻¹SQ⁻¹ − A⁻¹(S + λ²ββ')A⁻¹ = λA⁻¹(Q⁻¹S + SQ⁻¹ + λQ⁻¹SQ⁻¹ − λββ')A⁻¹`. -/
theorem eq_29_28 (Q S B : Matrix k k ℝ) (hQ : Q.det ≠ 0) (lam : ℝ)
    (hA : (Q + lam • 1).det ≠ 0) :
    Q⁻¹ * S * Q⁻¹ - (Q + lam • 1)⁻¹ * (S + lam ^ 2 • B) * (Q + lam • 1)⁻¹ =
      lam • ((Q + lam • 1)⁻¹ * (Q⁻¹ * S + S * Q⁻¹ + lam • (Q⁻¹ * S * Q⁻¹) - lam • B) *
        (Q + lam • 1)⁻¹) := by
  set A := Q + lam • (1 : Matrix k k ℝ) with hAdef
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have h1 : A⁻¹ * (1 + lam • Q⁻¹) = Q⁻¹ := by
    have : (1 : Matrix k k ℝ) + lam • Q⁻¹ = A * Q⁻¹ := by
      rw [hAdef, Matrix.add_mul, mul_nonsing_inv _ hQu, Matrix.smul_mul, Matrix.one_mul]
    rw [this, ← Matrix.mul_assoc, nonsing_inv_mul _ hAu, Matrix.one_mul]
  have h2 : (1 + lam • Q⁻¹) * A⁻¹ = Q⁻¹ := by
    have : (1 : Matrix k k ℝ) + lam • Q⁻¹ = Q⁻¹ * A := by
      rw [hAdef, Matrix.mul_add, nonsing_inv_mul _ hQu, Matrix.mul_smul, Matrix.mul_one]
    rw [this, Matrix.mul_assoc, mul_nonsing_inv _ hAu, Matrix.mul_one]
  calc Q⁻¹ * S * Q⁻¹ - A⁻¹ * (S + lam ^ 2 • B) * A⁻¹ =
        (A⁻¹ * (1 + lam • Q⁻¹)) * S * ((1 + lam • Q⁻¹) * A⁻¹) -
          A⁻¹ * (S + lam ^ 2 • B) * A⁻¹ := by rw [h1, h2]
    _ = _ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_sub,
        smul_smul]
      module

/-- The matrix `2σ²Iₚ + λσ²Q⁻¹ − λββ'` is positive definite when `λβ'β < 2σ²`, `λ > 0` and
`Q > 0` (Theobald's condition). -/
theorem rmse_theobald_posDef {Q : Matrix k k ℝ} (hQ : Q.PosDef) {σ2 lam : ℝ} (hσ : 0 < σ2)
    (hlam : 0 < lam) (β : k → ℝ) (hb : lam * (β ⬝ᵥ β) < 2 * σ2) :
    ((2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ - lam • vecMulVec β β).PosDef := by
  have hQi : Q⁻¹.PosDef := hQ.inv
  have hherm : ((2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ -
      lam • vecMulVec β β).IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    have h := hQi.isHermitian.apply i j
    simp only [star_trivial] at h ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, h,
      smul_eq_mul, one_apply, eq_comm (a := j)]
    ring
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (by simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  have hq : 0 ≤ x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
    have := hQi.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hbb : x ⬝ᵥ (vecMulVec β β *ᵥ x) = (β ⬝ᵥ x) ^ 2 := by
    simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x β, sq]
  have hcs : (β ⬝ᵥ x) ^ 2 ≤ (β ⬝ᵥ β) * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ β x
  rw [hbb]
  have h1 : 0 < (2 * σ2 - lam * (β ⬝ᵥ β)) * (x ⬝ᵥ x) := mul_pos (by linarith) hxx
  nlinarith [mul_nonneg (mul_nonneg hlam.le hσ.le) hq]

/-- **Theorem 29.2** under homoskedasticity (Hansen, p. 928; the version proved by Theobald,
1974): if `var[e | X] = σ²Iₙ`, `X'X > 0`, and `0 < λ` with `λβ'β < 2σ²` (i.e.
`0 < λ < 2σ²/β'β` for `β ≠ 0`), then `mse[β̂_ridge | X] < mse[β̂_ols | X]`: the difference
`mse[β̂_ols | X] − mse[β̂_ridge | X]` is positive definite. -/
theorem theorem_29_2 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {lam : ℝ}
    (hlam : 0 < lam)
    (β : k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) (hb : lam * (β ⬝ᵥ β) < 2 * σ2) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hD : varMat P e = σ2 • 1) :
    (mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β -
      mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β).PosDef := by
  set Q := Xᵀ * X with hQdef
  have hQpd : Q.PosDef := (alg_gram_posDef_iff X).mpr hX
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hX
  have hApd : (Q + lam • 1).PosDef := ridge_posDef X (ridge_smul_one_posDef hlam)
  rw [rmse_ols X hX β hL h0 hD, rmse_ridge X hlam β hL h0 hD]
  have hS : Xᵀ * (σ2 • (1 : Matrix n n ℝ)) * X = σ2 • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hS, eq_29_28 Q (σ2 • Q) (vecMulVec β β) hX lam hApd.det_pos.ne']
  have hM : Q⁻¹ * (σ2 • Q) + σ2 • Q * Q⁻¹ + lam • (Q⁻¹ * (σ2 • Q) * Q⁻¹) -
      lam • vecMulVec β β =
      (2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ - lam • vecMulVec β β := by
    rw [Matrix.mul_smul, nonsing_inv_mul _ hQu, Matrix.smul_mul, mul_nonsing_inv _ hQu,
      smul_mul_assoc, Matrix.one_mul, smul_smul, two_mul, add_smul]
  rw [hM]
  have hT := rmse_theobald_posDef hQpd hσ hlam β hb
  set Ai := (Q + lam • (1 : Matrix k k ℝ))⁻¹
  have hAi : Aiᴴ = Ai := hApd.inv.isHermitian.eq
  have hinj : Function.Injective Ai.mulVec := by
    have hu : IsUnit Ai.det := isUnit_iff_ne_zero.mpr hApd.inv.det_pos.ne'
    exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det Ai).mpr hu)
  have hc := hT.conjTranspose_mul_mul_same hinj
  rw [hAi] at hc
  exact hc.smul hlam

/-- Non-vacuity of the error assumptions with a given diagonal covariance `D = diag(s)`,
`s > 0`: the coordinates of `N(0, D)` have finite second moments, mean zero and
`var[e] = D` (Hayashi Ch 1 `moments_gaussian`). -/
theorem rmse_gaussian_instance {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (hs : ∀ i, 0 < s i) :
    let P := multivariateGaussian 0 ((1 : ℝ) • diagonal s)
    let e : EuclideanSpace ℝ m → m → ℝ := fun x i => x i
    (∀ i, MemLp (fun ω => e ω i) 2 P) ∧ (∀ i, ∫ ω, e ω i ∂P = 0) ∧ varMat P e = diagonal s := by
  intro P e
  have hV : (diagonal s).PosDef := by rw [posDef_diagonal_iff]; exact hs
  have h := moments_gaussian (n := m) one_pos hV
  exact ⟨h.memLp, h.mean_zero, by rw [h.var_eq, one_smul]⟩

/-- **Theorem 29.2 as printed is false** (Hansen, p. 928): with heteroskedastic errors the
condition `0 < λ < 2σ̲²/β'β`, `σ̲² = minₓ σ²(x)`, does not imply
`mse[β̂_ridge | X] < mse[β̂_ols | X]`. Take `n = 3`, `p = 2`, rows of `X` equal to `(0, 0)`,
`(2, 3)`, `(−3, −2)`, `σ²(Xᵢ) = (1, 1, 100)` (so `σ̲² = 1`), `β = (2, −1)'` and `λ = 1/5`
(`< 2/5 = 2σ̲²/β'β`). For every error vector with these moments (one exists:
`rmse_gaussian_instance`) the direction `v = (3, 4)'` gives
`v'(mse[β̂_ols | X] − mse[β̂_ridge | X])v = −89/25 < 0`, so the difference is not positive
definite. -/
theorem theorem_29_2_printed_false {e : Ω → Fin 3 → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hD : varMat P e = diagonal (![1, 1, 100] : Fin 3 → ℝ)) :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 2, 3; -3, -2]
    let β : Fin 2 → ℝ := ![2, -1]
    let lam : ℝ := 1 / 5
    (∀ i, 1 ≤ (![1, 1, 100] : Fin 3 → ℝ) i) ∧ 0 < lam ∧ lam < 2 * 1 / (β ⬝ᵥ β) ∧
      ¬ (mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β -
        mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β).PosDef := by
  intro X β lam
  refine ⟨fun i => by fin_cases i <;> norm_num, by norm_num [lam], by
    norm_num [lam, β, dotProduct, Fin.sum_univ_two], fun hpd => ?_⟩
  have hQ : Xᵀ * X = !![13, 12; 12, 13] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQi : (Xᵀ * X)⁻¹ = !![13 / 25, -12 / 25; -12 / 25, 13 / 25] := by
    rw [hQ]; refine inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hA : (Xᵀ * X + lam • 1)⁻¹ = !![55 / 126, -25 / 63; -25 / 63, 55 / 126] := by
    rw [hQ]; refine inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hX : (Xᵀ * X).det ≠ 0 := by rw [hQ, det_fin_two_of]; norm_num
  have hS : Xᵀ * diagonal (![1, 1, 100] : Fin 3 → ℝ) * X = !![904, 606; 606, 409] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply] <;> norm_num
  have hB : lam ^ 2 • vecMulVec β β = !![4 / 25, -2 / 25; -2 / 25, 1 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, β] <;> norm_num
  rw [rmse_ols X hX β hL h0 hD, rmse_ridge X (by norm_num [lam]) β hL h0 hD, hQi, hA, hS,
    hB] at hpd
  have hv := hpd.dotProduct_mulVec_pos (x := ![3, 4]) (by
    intro h; have := congrFun h 0; norm_num at this)
  simp only [star_trivial] at hv
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, dotProduct, mulVec, vecMul] at hv

/-- Hansen, p. 929: the pseudo-true value `β* = (X'X + λIₚ)⁻¹X'Xβ` is the mean of the ridge
estimator (Hansen Ch 4 `exercise_4_23`): ridge confidence intervals are valid for `β*`. -/
theorem rmse_pseudo_true (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ)
    {e : Ω → n → ℝ} (hint : ∀ i, Integrable (fun ω => e ω i) P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) =
      (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) :=
  (Hansen.LeastSquaresRegression.exercise_4_23 X hlam β hint h0).1

/-- Hansen, (29.10), p. 929: the HC3-type covariance estimator for ridge,
`Ṽ = (X'X + λIₚ)⁻¹(Σᵢ XᵢXᵢ'ẽᵢ(λ)²)(X'X + λIₚ)⁻¹`, with the leave-one-out errors (29.6). -/
noncomputable def ridgeVarHC3 [DecidableEq n] (X : Matrix n k ℝ) (lam : ℝ) (Y : n → ℝ) :
    Matrix k k ℝ :=
  (Xᵀ * X + lam • 1)⁻¹ * (∑ i, ridgeLooResid X (lam • 1) Y i ^ 2 • vecMulVec (X i) (X i)) *
    (Xᵀ * X + lam • 1)⁻¹

/-- Hansen, p. 929: the homoskedastic estimator
`Ṽ⁰ = σ̃²(λ)(X'X + λIₚ)⁻¹X'X(X'X + λIₚ)⁻¹`, `σ̃²(λ) = n⁻¹Σᵢ ẽᵢ(λ)²`. -/
noncomputable def ridgeVarHom [DecidableEq n] (X : Matrix n k ℝ) (lam : ℝ) (Y : n → ℝ) :
    Matrix k k ℝ :=
  ((Fintype.card n : ℝ)⁻¹ * ∑ i, ridgeLooResid X (lam • 1) Y i ^ 2) •
    ((Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * X) * (Xᵀ * X + lam • 1)⁻¹)

end Hansen.MachineLearning
