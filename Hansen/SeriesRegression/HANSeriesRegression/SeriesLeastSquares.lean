/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Basics
import HANLeastSquaresAlgebra.Leverage

/-!
# Series least squares: reparametrisation, equivalent kernel, leave-one-out, CV

Hansen, *Econometrics* (2022), (20.5)–(20.6) (p. 708), §20.4 (p. 710), §20.7 (pp. 713–714),
§§20.16–20.17 (p. 725), §20.18 (pp. 726–727).

For a sample `x₁, …, xₙ` and a basis `X_K`, the design matrix has rows `X_K(xᵢ)′`
(`seriesDesign`); the least squares coefficient (20.5) is Hayashi's `olsCoef` and the series
estimator (20.6) is `m̂_K(x) = X_K(x)′β̂_K` (`seriesEst`).

* §20.4: replacing `X_K` by `X*_K = A_K X_K` with `A_K` nonsingular (orthogonal polynomials,
  rescaling) leaves `m̂_K` unchanged (`sls_seriesEst_reparam`, from Hayashi
  `alg_ols_mul_right`); the fitted residuals and leverages are unchanged too
  (`sls_resid_reparam`, `sls_leverage_reparam`, from F1 `idem_projMat_mul_right`).
* §20.7: `m̂_K(x) = n⁻¹ Σᵢ ŵ_K(x, Xᵢ)Yᵢ` with `ŵ_K(x, u) = X_K(x)′Q̂_K⁻¹X_K(u)`,
  `Q̂_K = n⁻¹X′X` (`sls_equivalent_kernel`).
* (20.29): `ẽ_{Ki} = ê_{Ki}(1 − X_{Ki}′(X′X)⁻¹X_{Ki})⁻¹` (`eq_20_29`, Hansen Ch 3
  `theorem_3_7`); (20.30): `CV(K) = Σ ẽ² = Σ ê²(1 − hᵢᵢ)⁻²` (`eq_20_30`).
* §20.18: under homoskedasticity the conditional variance of `m̂_K(x)` is
  `n⁻²Σ ŵ(x, Xᵢ)²σ² = n⁻¹ŵ(x, x)σ²` (`sls_homoskedastic_variance`).
-/

open Matrix Hayashi.FiniteSampleOLS

namespace Hansen.SeriesRegression

variable {S : Type*} {n K : ℕ}

/-- Hansen, (20.5), p. 708: the design matrix with rows `X_K(xᵢ)′`. -/
def seriesDesign (b : S → Fin K → ℝ) (xs : Fin n → S) : Matrix (Fin n) (Fin K) ℝ :=
  fun i => b (xs i)

/-- Hansen, (20.6), p. 708: the series estimator `m̂_K(x) = X_K(x)′β̂_K`,
`β̂_K = (X′X)⁻¹X′Y`. -/
noncomputable def seriesEst (b : S → Fin K → ℝ) (xs : Fin n → S) (y : Fin n → ℝ) (x : S) : ℝ :=
  b x ⬝ᵥ olsCoef (seriesDesign b xs) y

/-- The design matrix of the transformed basis `A X_K` is `X Aᵀ`. -/
theorem sls_design_reparam (A : Matrix (Fin K) (Fin K) ℝ) (b : S → Fin K → ℝ)
    (xs : Fin n → S) : seriesDesign (fun x => A *ᵥ b x) xs = seriesDesign b xs * Aᵀ := by
  ext i j
  simp [seriesDesign, mulVec, mul_apply, dotProduct, mul_comm]

/-- Hansen, §20.4, p. 710: orthogonalised regressors `X*_K = A_K X_K` (`A_K` nonsingular)
produce identical regression estimators (20.6). -/
theorem sls_seriesEst_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0)
    (y : Fin n → ℝ) (x : S) :
    seriesEst (fun x => A *ᵥ b x) xs y x = seriesEst b xs y x := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  unfold seriesEst
  rw [sls_design_reparam, (alg_ols_mul_right _ hX Aᵀ hAt y).1, dotProduct_mulVec]
  have hu : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr hAt
  have : vecMul (A *ᵥ b x) Aᵀ⁻¹ = b x := by
    rw [← vecMul_transpose, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
  simp only [this]

/-- Hansen, §20.4, p. 710: the fitted residuals are invariant to `X*_K = A_K X_K`. -/
theorem sls_resid_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0)
    (y : Fin n → ℝ) :
    olsResid (seriesDesign (fun x => A *ᵥ b x) xs) y = olsResid (seriesDesign b xs) y := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [sls_design_reparam]
  exact (alg_ols_mul_right _ hX Aᵀ hAt y).2

/-- Hansen, §20.4, p. 710: the leverages `hᵢᵢ` are invariant to `X*_K = A_K X_K`. -/
theorem sls_leverage_reparam (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (b : S → Fin K → ℝ) (xs : Fin n → S) (i : Fin n) :
    leverage (seriesDesign (fun x => A *ᵥ b x) xs) i = leverage (seriesDesign b xs) i := by
  have hAt : Aᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [eq_1_2_20, eq_1_2_20, sls_design_reparam,
    Econometrics.MatrixAlgebra.idem_projMat_mul_right _ _ hAt]

/-- Hansen, §20.7, p. 714: the sample design matrix `Q̂_K = n⁻¹X′X`. -/
noncomputable def qHatK (b : S → Fin K → ℝ) (xs : Fin n → S) : Matrix (Fin K) (Fin K) ℝ :=
  (n : ℝ)⁻¹ • ((seriesDesign b xs)ᵀ * seriesDesign b xs)

/-- Hansen, §20.7, p. 714: the weight function `ŵ_K(x, u) = X_K(x)′Q̂_K⁻¹X_K(u)`. -/
noncomputable def wHatK (b : S → Fin K → ℝ) (xs : Fin n → S) (x u : S) : ℝ :=
  b x ⬝ᵥ ((qHatK b xs)⁻¹ *ᵥ b u)

/-- Hansen, §20.7, p. 714: the series estimator is a weighted average,
`m̂_K(x) = n⁻¹ Σᵢ ŵ_K(x, Xᵢ)Yᵢ`. -/
theorem sls_equivalent_kernel (hn : 0 < n) (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ) (x : S) :
    seriesEst b xs y x = (n : ℝ)⁻¹ * ∑ i, wHatK b xs x (xs i) * y i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : (qHatK b xs)⁻¹ = (n : ℝ) • ((seriesDesign b xs)ᵀ * seriesDesign b xs)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [qHatK, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn', one_smul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
  have hXy : (seriesDesign b xs)ᵀ *ᵥ y = ∑ i, y i • b (xs i) := by
    ext j
    simp [mulVec, dotProduct, seriesDesign, Finset.sum_apply, mul_comm]
  unfold seriesEst wHatK olsCoef
  rw [hinv, hXy, Matrix.mulVec_sum, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mulVec_smul, dotProduct_smul, smul_mulVec, smul_eq_mul]
  field_simp

/-- Hansen, (20.29), p. 725: the leave-one-out prediction error
`ẽ_{Ki} = ê_{Ki}(1 − X_{Ki}′(X′X)⁻¹X_{Ki})⁻¹` (corollary of Hansen Ch 3 `theorem_3_7`). -/
theorem eq_20_29 (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ) (i : Fin n)
    (hi : leverage (seriesDesign b xs) i < 1) :
    Hansen.LeastSquaresAlgebra.looResid (seriesDesign b xs) y i =
      (1 - leverage (seriesDesign b xs) i)⁻¹ * olsResid (seriesDesign b xs) y i :=
  (Hansen.LeastSquaresAlgebra.theorem_3_7 _ hX y i hi).2

/-- Hansen, (20.30), p. 725: the cross-validation criterion `CV(K) = Σᵢ ẽ_{Ki}²`. -/
noncomputable def cvK (b : S → Fin K → ℝ) (xs : Fin n → S) (y : Fin n → ℝ) : ℝ :=
  ∑ i, Hansen.LeastSquaresAlgebra.looResid (seriesDesign b xs) y i ^ 2

/-- Hansen, (20.30), p. 725: `CV(K) = Σᵢ ê_{Ki}²(1 − hᵢᵢ)⁻²`. -/
theorem eq_20_30 (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hX : ((seriesDesign b xs)ᵀ * seriesDesign b xs).det ≠ 0) (y : Fin n → ℝ)
    (hi : ∀ i, leverage (seriesDesign b xs) i < 1) :
    cvK b xs y = ∑ i, olsResid (seriesDesign b xs) y i ^ 2 *
      ((1 - leverage (seriesDesign b xs) i)⁻¹) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_20_29 b xs hX y i (hi i)]
  ring

/-- Hansen, §20.18, p. 726: under conditional homoskedasticity `σ²(Xᵢ) = σ²` the conditional
variance `n⁻² Σᵢ ŵ_K(x, Xᵢ)²σ²` of `m̂_K(x)` equals `n⁻¹ ŵ_K(x, x)σ²`. -/
theorem sls_homoskedastic_variance (hn : 0 < n) (b : S → Fin K → ℝ) (xs : Fin n → S)
    (hQ : (qHatK b xs).det ≠ 0) (x : S) (σ2 : ℝ) :
    ((n : ℝ) ^ 2)⁻¹ * ∑ i, wHatK b xs x (xs i) ^ 2 * σ2 =
      (n : ℝ)⁻¹ * wHatK b xs x x * σ2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set Q := qHatK b xs
  set v := Q⁻¹ *ᵥ b x
  have hsym : Q⁻¹ᵀ = Q⁻¹ := by
    have : Qᵀ = Q := by
      simp [Q, qHatK, transpose_smul, transpose_mul, transpose_transpose]
    rw [transpose_nonsing_inv, this]
  have hw : ∀ u, wHatK b xs x u = b u ⬝ᵥ v := by
    intro u
    simp only [wHatK, v]
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]
  have hsum : ∑ i, (b (xs i) ⬝ᵥ v) ^ 2 = (n : ℝ) * (v ⬝ᵥ (Q *ᵥ v)) := by
    simp only [Q, qHatK, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn', one_mul]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [dotProduct, mulVec, seriesDesign, sq]
  have hQv : Q *ᵥ v = b x := by
    simp only [v, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ), one_mulVec]
  simp only [hw]
  rw [← Finset.sum_mul, hsum, hQv, dotProduct_comm]
  field_simp

end Hansen.SeriesRegression
