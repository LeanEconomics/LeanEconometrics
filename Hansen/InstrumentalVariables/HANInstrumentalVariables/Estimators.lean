/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.TwoSLS
import HANLeastSquaresAlgebra.Partitioned
import HANHypothesisTesting.TTests

/-!
# The IV and 2SLS estimators: algebra (Hansen §§12.9–12.12, 12.25)

Hansen, *Econometrics* (2022), §§12.9–12.12, pp. 341–347, and §12.25, pp. 363–364. Data
matrices: `Z` (`n × ℓ` instruments), `X` (`n × k` regressors), `y` (`n × 1`), for an arbitrary
finite observation type `m`. Projection and annihilator matrices are F1's `projMat`, `annMat`.

* The IV estimator `β̂_iv = (Z'X)⁻¹Z'Y` (12.24) (`ivData`, sample-moment form `eq_12_24`);
  indirect least squares `Γ̂⁻¹λ̂ = β̂_iv` (`est_ils_eq_iv`); `Z'ê = 0` (12.25) (`eq_12_25`).
* The demeaned representation (12.26) (`eq_12_26`): any solution `(β, α)` of the IV normal
  equations with an intercept has `α = Ȳ − X̄'β` and
  `Σ(Zᵢ − Z̄)(Xᵢ − X̄)'β = Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)`.
* The Wald estimator (12.28) equals the IV slope (`eq_12_28`), with Hansen's intermediate
  identity `Ȳ₁ − Ȳ = (1 − Z̄)(Ȳ₁ − Ȳ₀)` (`est_wald_step`).
* 2SLS (12.29)–(12.31) (`tslsData`): the reduced-form form `(Γ̂'Z'ZΓ̂)⁻¹Γ̂'Z'Y` (`eq_12_29`),
  the sample-moment (GMM) form (`est_tsls_gmm`, Hayashi `eq_3_8_3'`), the just-identified case
  `β̂_2sls = β̂_iv` (`est_tsls_just`, Hayashi `eq_3_4_4`), the IV and two-stage forms with
  `X̂ = P_ZX = ZΓ̂` (`est_fitted_eq`, Hayashi `eq_3_8_12`, `tsls_two_regressions`),
  `X̂₁ = Z₁` (Hayashi `tsls_predetermined`), the FWL form
  `β̂₂ = (Y₂'(P_Z − P₁)Y₂)⁻¹Y₂'(P_Z − P₁)Y₁` (`est_tsls_fwl`), `P_Z = P₁ + P₂` with
  `Z̃₂ = M₁Z₂` and (12.32) (`est_projMat_split`, `eq_12_32`), and `X̂'ê = 0`
  (`est_fitted_resid`).
* Clustered dependence (§12.25): `β̂_2sls − β = (X'P_ZX)⁻¹X'Z(Z'Z)⁻¹ Σ_g Z_g'e_g`
  (`est_cluster`).
-/

namespace Hansen.InstrumentalVariables

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.SingleEquationGMM
open Hansen.LeastSquaresAlgebra Econometrics.Asymptotics

variable {m k l : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype l]
  [DecidableEq l]

/-! ### The IV estimator -/

/-- Hansen, (12.24), p. 341: the IV estimator `β̂_iv = (Z'X)⁻¹Z'Y` (just identified, `ℓ = k`). -/
noncomputable def ivData (Z X : Matrix m k ℝ) (y : m → ℝ) : k → ℝ :=
  (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ y)

omit [DecidableEq m] in
/-- Hansen, (12.24), p. 341: the sample-moment form `((1/n)Σ ZᵢXᵢ')⁻¹((1/n)Σ ZᵢYᵢ)` equals
`(Z'X)⁻¹Z'Y` (any scaling `c ≠ 0`). -/
theorem eq_12_24 (Z X : Matrix m k ℝ) (y : m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • (Zᵀ * X))⁻¹ *ᵥ (c • (Zᵀ *ᵥ y)) = ivData Z X y := by
  rw [Hansen.HypothesisTesting.ttest_inv_smul hc, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hc, one_smul, ivData]

omit [DecidableEq m] in
/-- Hansen, p. 341 (indirect least squares): with `Γ̂ = (Z'Z)⁻¹Z'X` and `λ̂ = (Z'Z)⁻¹Z'Y`
((12.18)–(12.19)), `β̂_ils = Γ̂⁻¹λ̂ = (Z'X)⁻¹Z'Y = β̂_iv`, if `Z'Z` and `Z'X` are nonsingular. -/
theorem est_ils_eq_iv (Z X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0) :
    ((Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y)) = ivData Z X y := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hZu, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one, ivData]

omit [DecidableEq m] in
/-- Hansen, (12.25), p. 341: the IV residual `ê = Y − Xβ̂_iv` satisfies `Z'ê = 0`. -/
theorem eq_12_25 (Z X : Matrix m k ℝ) (y : m → ℝ) (hZX : (Zᵀ * X).det ≠ 0) :
    Zᵀ *ᵥ (y - X *ᵥ ivData Z X y) = 0 := by
  rw [Matrix.mulVec_sub, ivData, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hZX), Matrix.one_mulVec, sub_self]

omit [DecidableEq m] [DecidableEq k] in
/-- Hansen, (12.26), p. 343 (demeaned representation): if `(β, α)` solves the IV normal
equations of `Yᵢ = Xᵢ'β + α + eᵢ` with instruments `(1, Zᵢ)`,
`Σ(Yᵢ − Xᵢ'β − α) = 0` and `Σ Zᵢ(Yᵢ − Xᵢ'β − α) = 0`, then `α = Ȳ − X̄'β` and
`Σ(Zᵢ − Z̄)(Xᵢ − X̄)'β = Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)`; so when `Σ(Zᵢ − Z̄)(Xᵢ − X̄)'` is nonsingular,
`β̂_iv` is the demeaned formula (12.26). -/
theorem eq_12_26 [Nonempty m] (Z X : Matrix m k ℝ) (y : m → ℝ) (β : k → ℝ) (α : ℝ)
    (h1 : ∑ i, (y i - X i ⬝ᵥ β - α) = 0) (h2 : ∀ j, ∑ i, Z i j * (y i - X i ⬝ᵥ β - α) = 0) :
    α = (Fintype.card m : ℝ)⁻¹ * ∑ i, y i - (fun j => (Fintype.card m : ℝ)⁻¹ * ∑ i, X i j) ⬝ᵥ β ∧
      (Matrix.of fun j j' => ∑ i, (Z i j - (Fintype.card m : ℝ)⁻¹ * ∑ i', Z i' j) *
        (X i j' - (Fintype.card m : ℝ)⁻¹ * ∑ i', X i' j')) *ᵥ β =
      fun j => ∑ i, (Z i j - (Fintype.card m : ℝ)⁻¹ * ∑ i', Z i' j) *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i') := by
  set n : ℝ := (Fintype.card m : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have hsumX : ∑ i, X i ⬝ᵥ β = ∑ j, (∑ i, X i j) * β j := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  have ha : α = n⁻¹ * ∑ i, y i - (fun j => n⁻¹ * ∑ i, X i j) ⬝ᵥ β := by
    have e1 : ∑ i, (y i - X i ⬝ᵥ β - α) = ∑ i, y i - ∑ i, X i ⬝ᵥ β - n * α := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [e1] at h1
    have e2 : (fun j => n⁻¹ * ∑ i, X i j) ⬝ᵥ β = n⁻¹ * ∑ i, X i ⬝ᵥ β := by
      rw [hsumX, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    field_simp
    linarith
  refine ⟨ha, ?_⟩
  funext j
  have hres : ∀ i, y i - X i ⬝ᵥ β - α =
      (y i - n⁻¹ * ∑ i', y i') - ∑ j', (X i j' - n⁻¹ * ∑ i', X i' j') * β j' := by
    intro i
    rw [ha]
    simp only [dotProduct, Finset.sum_sub_distrib, sub_mul]
    ring
  set zb : ℝ := n⁻¹ * ∑ i', Z i' j with hzb
  set yb : ℝ := n⁻¹ * ∑ i', y i' with hyb
  have hcz : ∑ i, (Z i j - zb) * (y i - X i ⬝ᵥ β - α) = 0 := by
    have e : ∑ i, (Z i j - zb) * (y i - X i ⬝ᵥ β - α) =
        ∑ i, Z i j * (y i - X i ⬝ᵥ β - α) - zb * ∑ i, (y i - X i ⬝ᵥ β - α) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h2 j, h1, mul_zero, sub_zero]
  have key : ∑ i, (Z i j - zb) * (y i - yb) =
      ∑ i, (Z i j - zb) * ∑ j', (X i j' - n⁻¹ * ∑ i', X i' j') * β j' := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hcz]
    exact Finset.sum_congr rfl fun i _ => by rw [hres i]; ring
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [key]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hzb, Finset.mul_sum (f := fun j' => (X i j' - n⁻¹ * ∑ i', X i' j') * β j')]
  exact Finset.sum_congr rfl fun j' _ => by ring

/-! ### The Wald estimator -/

omit [DecidableEq m] in
/-- Hansen, p. 344: with group means `Ȳ₁ = Σ ZᵢYᵢ/Σ Zᵢ`, `Ȳ₀ = Σ(1 − Zᵢ)Yᵢ/Σ(1 − Zᵢ)`,
`Σ(Zᵢ − Z̄)(Yᵢ − Ȳ) = n Z̄(1 − Z̄)(Ȳ₁ − Ȳ₀)`, and `Ȳ₁ − Ȳ = (1 − Z̄)(Ȳ₁ − Ȳ₀)`. -/
theorem est_wald_step [Nonempty m] (z y : m → ℝ) (h1 : ∑ i, z i ≠ 0)
    (h0 : ∑ i, (1 - z i) ≠ 0) :
    ∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i') =
      (∑ i, z i) * (∑ i, (1 - z i)) / Fintype.card m *
        ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) ∧
      (∑ i, z i * y i) / ∑ i, z i - (Fintype.card m : ℝ)⁻¹ * ∑ i, y i =
        (1 - (Fintype.card m : ℝ)⁻¹ * ∑ i, z i) *
          ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) := by
  set n : ℝ := (Fintype.card m : ℝ) with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
  have hsum1 : ∑ i, (1 - z i) = n - ∑ i, z i := by
    rw [Finset.sum_sub_distrib]; simp [hn]
  have hy : ∑ i, y i = ∑ i, z i * y i + ∑ i, (1 - z i) * y i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hcross : ∑ i, (z i - n⁻¹ * ∑ i', z i') * (y i - n⁻¹ * ∑ i', y i') =
      ∑ i, z i * y i - n⁻¹ * (∑ i, z i) * ∑ i, y i := by
    have e : ∀ i, (z i - n⁻¹ * ∑ i', z i') * (y i - n⁻¹ * ∑ i', y i') =
        z i * y i - (n⁻¹ * ∑ i', y i') * z i - (n⁻¹ * ∑ i', z i') * y i +
          (n⁻¹ * ∑ i', z i') * (n⁻¹ * ∑ i', y i') := fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn]
    field_simp
    ring
  rw [hsum1] at h0 ⊢
  constructor
  · rw [hcross, hy]
    field_simp
    ring
  · rw [hy]
    field_simp
    ring

omit [DecidableEq m] in
/-- Hansen, (12.28), p. 344 (Wald estimator = IV): the IV slope of the intercept model with the
instrument `Z`, `Σ(Zᵢ − Z̄)(Yᵢ − Ȳ)/Σ(Zᵢ − Z̄)(Xᵢ − X̄)` (from (12.26)), equals the ratio of
group-mean differences `(Ȳ₁ − Ȳ₀)/(X̄₁ − X̄₀)`, whenever both groups are nonempty in the sense
`Σ Zᵢ ≠ 0 ≠ Σ(1 − Zᵢ)` (for a dummy `Z` these are the group sizes). -/
theorem eq_12_28 [Nonempty m] (z x y : m → ℝ) (h1 : ∑ i, z i ≠ 0) (h0 : ∑ i, (1 - z i) ≠ 0) :
    (∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (y i - (Fintype.card m : ℝ)⁻¹ * ∑ i', y i')) /
      (∑ i, (z i - (Fintype.card m : ℝ)⁻¹ * ∑ i', z i') *
        (x i - (Fintype.card m : ℝ)⁻¹ * ∑ i', x i')) =
    ((∑ i, z i * y i) / ∑ i, z i - (∑ i, (1 - z i) * y i) / ∑ i, (1 - z i)) /
      ((∑ i, z i * x i) / ∑ i, z i - (∑ i, (1 - z i) * x i) / ∑ i, (1 - z i)) := by
  rw [(est_wald_step z y h1 h0).1, (est_wald_step z x h1 h0).1]
  have hn0 : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : (∑ i, z i) * (∑ i, (1 - z i)) / Fintype.card m ≠ 0 :=
    div_ne_zero (mul_ne_zero h1 h0) hn0
  rw [mul_div_mul_left _ _ hc]

/-! ### Two-stage least squares -/

/-- Hansen, (12.31), p. 346: the 2SLS estimator `β̂_2sls = (X'P_ZX)⁻¹X'P_ZY`. -/
noncomputable def tslsData (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) : k → ℝ :=
  (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * projMat Z) *ᵥ y)

omit [DecidableEq m] in
/-- Hansen, (12.29), p. 345: with `Γ̂ = (Z'Z)⁻¹Z'X`, `(Γ̂'Z'ZΓ̂)⁻¹Γ̂'Z'Y =
(X'Z(Z'Z)⁻¹Z'X)⁻¹X'Z(Z'Z)⁻¹Z'Y`, which is `(X'P_ZX)⁻¹X'P_ZY`. -/
theorem eq_12_29 (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0) :
    (((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ * (Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)))⁻¹ *ᵥ
        (((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ *ᵥ (Zᵀ *ᵥ y)) =
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y) ∧
      (Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X))⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹ * Zᵀ) *ᵥ y) =
        tslsData Z X y := by
  have hZu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have hsym : ((Zᵀ * Z)⁻¹)ᵀ = (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : ((Zᵀ * Z)⁻¹ * (Zᵀ * X))ᵀ = Xᵀ * Z * (Zᵀ * Z)⁻¹ := by
    rw [Matrix.transpose_mul, hsym, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hG : Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * Z) * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)) =
      Xᵀ * Z * (Zᵀ * Z)⁻¹ * (Zᵀ * X) := by
    rw [Matrix.mul_assoc (Xᵀ * Z * (Zᵀ * Z)⁻¹), ← Matrix.mul_assoc (Zᵀ * Z),
      Matrix.mul_nonsing_inv _ hZu, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [ht, hG]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [tslsData, projMat]
    simp only [Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hansen, (12.29), p. 345, sample-moment form: the GMM estimator with `Q̂_ZX = Z'X`,
`Ŵ = (Z'Z)⁻¹` and `Q̂_ZY = Z'Y` (Hayashi's `gmmCoef`) is `β̂_2sls` (Hayashi's (3.8.3′),
`eq_3_8_3'`). -/
theorem est_tsls_gmm (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ) :
    (gmmCoef (Zᵀ * X) (Zᵀ * Z)⁻¹ (WithLp.toLp 2 (Zᵀ *ᵥ y))).ofLp = tslsData Z X y :=
  eq_3_8_3' Z X y

omit [DecidableEq m] in
/-- Hansen, p. 345: in the just-identified case (`ℓ = k`, `Z'X` and `Z'Z` nonsingular)
`β̂_2sls = β̂_iv` (Hayashi's `eq_3_4_4` with `eq_3_8_3'`). -/
theorem est_tsls_just (Z X : Matrix m k ℝ) (y : m → ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (hZX : (Zᵀ * X).det ≠ 0) : tslsData Z X y = ivData Z X y := by
  rw [← est_tsls_gmm, eq_3_4_4 _ _ hZX (by
    rw [Matrix.det_nonsing_inv]; exact (isUnit_iff_ne_zero.2 hZ).ringInverse.ne_zero)]
  simp [mulVecE, ivData, Matrix.mulVec_mulVec]

omit [DecidableEq m] in
/-- Hansen, p. 346: the fitted values `X̂ = P_ZX = ZΓ̂`, and `β̂_2sls = (X̂'X)⁻¹X̂'Y`
(IV with instrument `X̂`, Hayashi's (3.8.12)) `= (X̂'X̂)⁻¹X̂'Y` (least squares of `Y` on `X̂`,
Hayashi's `tsls_two_regressions`). -/
theorem est_fitted_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) :
    projMat Z * X = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * X)) ∧
      ((projMat Z * X)ᵀ * X)⁻¹ *ᵥ ((projMat Z * X)ᵀ *ᵥ y) = tslsData Z X y ∧
      olsCoef (projMat Z * X) y = tslsData Z X y := by
  refine ⟨by simp only [projMat, Matrix.mul_assoc], eq_3_8_12 Z X y, ?_⟩
  rw [olsCoef]
  exact tsls_two_regressions Z hZ X y

omit [DecidableEq m] in
/-- Hansen, p. 346: the 2SLS residual is orthogonal to the fitted values, `X̂'ê = 0`, when
`X'P_ZX` is nonsingular. -/
theorem est_fitted_resid (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (y : m → ℝ)
    (hX : (Xᵀ * projMat Z * X).det ≠ 0) :
    (projMat Z * X)ᵀ *ᵥ (y - X *ᵥ tslsData Z X y) = 0 := by
  have hPt : (projMat Z * X)ᵀ = Xᵀ * projMat Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose]
  rw [hPt, Matrix.mulVec_sub, tslsData, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mulVec, sub_self]

omit [DecidableEq m] in
/-- `P_ZP₁ = P₁ = P₁P_Z` when `Z₁ = ZS` lies in the column space of `Z`. -/
theorem est_projMat_nested {k₁ : Type*} [Fintype k₁] [DecidableEq k₁] (Z : Matrix m l ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ) :
    projMat Z * projMat (Z * S) = projMat (Z * S) ∧
      projMat (Z * S) * projMat Z = projMat (Z * S) := by
  have hPZ : projMat Z * (Z * S) = Z * S := tsls_predetermined Z hZ S
  have h1 : projMat Z * projMat (Z * S) = projMat (Z * S) := by
    have e : projMat (Z * S) = (Z * S) * (((Z * S)ᵀ * (Z * S))⁻¹ * (Z * S)ᵀ) := by
      rw [projMat, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, hPZ]
  refine ⟨h1, ?_⟩
  have h := congrArg transpose h1
  rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose] at h

omit [DecidableEq m] in
/-- Hansen, p. 346 (the fourth representation, FWL): with `X = [Z₁, Y₂]`, `Z₁ = ZS` included
among the instruments, the coefficient on the endogenous regressors is
`β̂₂ = (Y₂'(P_Z − P₁)Y₂)⁻¹Y₂'(P_Z − P₁)Y₁`, since `X̂ = [Z₁, P_ZY₂]` and
`P_Z(I − P₁)P_Z = P_Z − P₁` (Hansen Ch 3's `prt_coef_inr`). -/
theorem est_tsls_fwl {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0) (S : Matrix l k₁ ℝ)
    (Y2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols (Z * S) (projMat Z * Y2))ᵀ * fromCols (Z * S) (projMat Z * Y2)).det ≠ 0) :
    (fun j => tslsData Z (fromCols (Z * S) Y2) y (Sum.inr j)) =
      (Y2ᵀ * (projMat Z - projMat (Z * S)) * Y2)⁻¹ *ᵥ
        ((Y2ᵀ * (projMat Z - projMat (Z * S))) *ᵥ y) := by
  classical
  obtain ⟨hPP1, hP1P⟩ := est_projMat_nested Z hZ S
  have hPZ : projMat Z * (Z * S) = Z * S := tsls_predetermined Z hZ S
  have hfit : projMat Z * fromCols (Z * S) Y2 = fromCols (Z * S) (projMat Z * Y2) := by
    rw [Matrix.mul_fromCols, hPZ]
  have h1 := (est_fitted_eq Z (fromCols (Z * S) Y2) y hZ).2.2
  rw [hfit] at h1
  rw [← h1]
  have h2 := prt_coef_inr (Z * S) (projMat Z * Y2) hX y
  rw [h2]
  have hPt : (projMat Z * Y2)ᵀ = Y2ᵀ * projMat Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose]
  have hPi : projMat Z * projMat Z = projMat Z := idem_projMat_idempotent Z hZ
  have e1 : Y2ᵀ * projMat Z * annMat (Z * S) = Y2ᵀ * (projMat Z - projMat (Z * S)) := by
    rw [annMat, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hPP1]
  have e2 : Y2ᵀ * projMat Z * annMat (Z * S) * (projMat Z * Y2) =
      Y2ᵀ * (projMat Z - projMat (Z * S)) * Y2 := by
    rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc Y2ᵀ, Matrix.sub_mul, hPi, hP1P]
  rw [hPt, e2, e1]

/-! ### The fifth representation (12.32) -/

omit [DecidableEq m] in
/-- A symmetric `Q` with `QZ = Z` whose columns lie in the column space of `Z` is `P_Z`. -/
theorem est_projMat_char {l' : Type*} [Fintype l'] [DecidableEq l'] (Z : Matrix m l' ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (Q : Matrix m m ℝ) (hQt : Qᵀ = Q) (hQZ : Q * Z = Z)
    (B : Matrix l' m ℝ) (hQB : Q = Z * B) : Q = projMat Z := by
  have hu : IsUnit (Zᵀ * Z).det := isUnit_iff_ne_zero.2 hZ
  have h1 : projMat Z * Q = Q := by
    rw [hQB, projMat, show Z * (Zᵀ * Z)⁻¹ * Zᵀ * (Z * B) = Z * ((Zᵀ * Z)⁻¹ * (Zᵀ * Z)) * B by
      simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  have h2 : Q * projMat Z = projMat Z := by
    rw [projMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQZ]
  calc Q = Qᵀ := hQt.symm
    _ = (projMat Z * Q)ᵀ := by rw [h1]
    _ = Q * projMat Z := by rw [transpose_mul, hQt, idem_projMat_transpose]
    _ = projMat Z := h2

/-- Hansen, p. 346 (the fifth representation): with `Z = [Z₁, Z₂]` and `Z̃₂ = M₁Z₂`, the columns of
`Z₁` and `Z̃₂` span the column space of `Z` and are orthogonal, so `P_Z = P₁ + P₂`,
`P₂ = Z̃₂(Z̃₂'Z̃₂)⁻¹Z̃₂'`. -/
theorem est_projMat_split {k₁ l₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype l₂]
    [DecidableEq l₂] (Z1 : Matrix m k₁ ℝ) (Z2 : Matrix m l₂ ℝ) (h1 : (Z1ᵀ * Z1).det ≠ 0)
    (h2 : ((annMat Z1 * Z2)ᵀ * (annMat Z1 * Z2)).det ≠ 0)
    (hZ : ((fromCols Z1 Z2)ᵀ * fromCols Z1 Z2).det ≠ 0) :
    projMat (fromCols Z1 Z2) = projMat Z1 + projMat (annMat Z1 * Z2) := by
  set Zt := annMat Z1 * Z2 with hZt
  have hu1 : IsUnit (Z1ᵀ * Z1).det := isUnit_iff_ne_zero.2 h1
  have hu2 : IsUnit (Ztᵀ * Zt).det := isUnit_iff_ne_zero.2 h2
  have hZtt : Ztᵀ = Z2ᵀ * annMat Z1 := by rw [hZt, transpose_mul, idem_annMat_transpose]
  have hZtZ1 : Ztᵀ * Z1 = 0 := by
    rw [hZtt, Matrix.mul_assoc, idem_annMat_mul_self Z1 h1, Matrix.mul_zero]
  have hZtZ2 : Ztᵀ * Z2 = Ztᵀ * Zt := by
    rw [hZtt, hZt, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat Z1),
      idem_annMat_idempotent Z1 h1]
  have hE1 : fromCols Z1 Z2 * fromRows (1 : Matrix k₁ k₁ ℝ) 0 = Z1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hE2 : fromCols Z1 Z2 * fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ) =
      Zt := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, hZt, annMat, projMat,
      Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hPZt : projMat Zt * Z2 = Zt := by
    rw [projMat, Matrix.mul_assoc, hZtZ2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2,
      Matrix.mul_one]
  symm
  refine est_projMat_char (fromCols Z1 Z2) hZ _ ?_ ?_
    (fromRows (1 : Matrix k₁ k₁ ℝ) 0 * ((Z1ᵀ * Z1)⁻¹ * Z1ᵀ) +
      fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ) * ((Ztᵀ * Zt)⁻¹ * Ztᵀ)) ?_
  · rw [transpose_add, idem_projMat_transpose, idem_projMat_transpose]
  · rw [Matrix.mul_fromCols, Matrix.add_mul, Matrix.add_mul, idem_projMat_mul_self Z1 h1, hPZt]
    congr 1
    · rw [projMat, Matrix.mul_assoc, hZtZ1, Matrix.mul_zero, add_zero]
    · rw [hZt, annMat, Matrix.sub_mul, Matrix.one_mul]
      abel
  · rw [Matrix.mul_add, ← Matrix.mul_assoc (fromCols Z1 Z2) (fromRows (1 : Matrix k₁ k₁ ℝ) 0),
      ← Matrix.mul_assoc (fromCols Z1 Z2)
        (fromRows (-((Z1ᵀ * Z1)⁻¹ * (Z1ᵀ * Z2))) (1 : Matrix l₂ l₂ ℝ)), hE1, hE2, projMat,
      projMat, Matrix.mul_assoc Z1, Matrix.mul_assoc Zt]

/-- Hansen, **(12.32)**, p. 346: with `X = [Z₁, Y₂]`, `Z = [Z₁, Z₂]`, the 2SLS coefficient on
`Y₂` is `β̂₂ = (Y₂'P₂Y₂)⁻¹Y₂'P₂Y₁`, `P₂` the projection onto `Z̃₂ = M₁Z₂` (`P_Z − P₁ = P₂`). -/
theorem eq_12_32 {k₁ l₂ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype l₂]
    [DecidableEq l₂] [Fintype k₂] [DecidableEq k₂] (Z1 : Matrix m k₁ ℝ) (Z2 : Matrix m l₂ ℝ)
    (h1 : (Z1ᵀ * Z1).det ≠ 0) (h2 : ((annMat Z1 * Z2)ᵀ * (annMat Z1 * Z2)).det ≠ 0)
    (hZ : ((fromCols Z1 Z2)ᵀ * fromCols Z1 Z2).det ≠ 0) (Y2 : Matrix m k₂ ℝ) (y : m → ℝ)
    (hX : ((fromCols Z1 (projMat (fromCols Z1 Z2) * Y2))ᵀ *
      fromCols Z1 (projMat (fromCols Z1 Z2) * Y2)).det ≠ 0) :
    (fun j => tslsData (fromCols Z1 Z2) (fromCols Z1 Y2) y (Sum.inr j)) =
      (Y2ᵀ * projMat (annMat Z1 * Z2) * Y2)⁻¹ *ᵥ
        ((Y2ᵀ * projMat (annMat Z1 * Z2)) *ᵥ y) := by
  have hS : fromCols Z1 Z2 * fromRows (1 : Matrix k₁ k₁ ℝ) 0 = Z1 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have h := est_tsls_fwl (fromCols Z1 Z2) hZ (fromRows (1 : Matrix k₁ k₁ ℝ) 0) Y2 y
    (by rwa [hS])
  rw [hS] at h
  rw [h, est_projMat_split Z1 Z2 h1 h2 hZ, add_sub_cancel_left]

/-! ### Clustered dependence -/

omit [DecidableEq m] in
/-- Hansen, §12.25, p. 363: with `Y = Xβ + e`, `β̂_2sls − β = (X'P_ZX)⁻¹X'Z(Z'Z)⁻¹Z'e` (when
`X'P_ZX` is nonsingular), and for clusters `g = c(i)`, `Z'e = Σ_g Z_g'e_g`, the sum of the
within-cluster scores (the basis of the cluster-robust covariance estimator). -/
theorem est_cluster {G : Type*} [Fintype G] [DecidableEq G] (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (β : k → ℝ) (e : m → ℝ)
    (hX : (Xᵀ * projMat Z * X).det ≠ 0) (c : m → G) :
    tslsData Z X (X *ᵥ β + e) - β =
        (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * Z * (Zᵀ * Z)⁻¹) *ᵥ (Zᵀ *ᵥ e)) ∧
      Zᵀ *ᵥ e = ∑ g, fun j => ∑ i ∈ Finset.univ.filter (fun i => c i = g), Z i j * e i := by
  have hu : IsUnit (Xᵀ * projMat Z * X).det := isUnit_iff_ne_zero.2 hX
  refine ⟨?_, ?_⟩
  · have hA : (Xᵀ * projMat Z * X)⁻¹ *ᵥ ((Xᵀ * projMat Z) *ᵥ (X *ᵥ β)) = β := by
      rw [Matrix.mulVec_mulVec (M := Xᵀ * projMat Z) (N := X), Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    rw [tslsData, Matrix.mulVec_add, Matrix.mulVec_add, hA, add_sub_cancel_left]
    congr 1
    rw [Matrix.mulVec_mulVec]
    simp only [projMat, Matrix.mul_assoc]
  · funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply]
    exact (Finset.sum_fiberwise Finset.univ c fun i => Z i j * e i).symm

end Hansen.InstrumentalVariables
