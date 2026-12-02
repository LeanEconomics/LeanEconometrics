import HAYSingleEquationGMM.Identification
import HANInstrumentalVariables.Estimators
import HAYSingleEquationGMM.GMMAlgebra
import HAYSingleEquationGMM.Homoskedasticity
import HANInstrumentalVariables.Asymptotics
import HAYSingleEquationGMM.Efficiency
import HAYSingleEquationGMM.LRTest
import HANRestrictedEstimation.Nonlinear
import HAYSingleEquationGMM.JTest
import HAYSingleEquationGMM.CTest
import EMFExtremumEstimators.Instances
import HAYExtremumEstimators.NLSGMM
import HANResampling.Moments
import HANInstrumentalVariables.Instance
import HANRestrictedEstimation.Instances
import EMFMatrixAlgebra.MoorePenrose
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Moment equation models, method of moments and the GMM criterion (Hansen §§13.2–13.4)

Hansen, *Econometrics* (2022), §§13.2–13.4, pp. 414–417. Data are indexed by an arbitrary finite
observation type `m` (`n = |m|` observations); a data matrix `X : Matrix m k ℝ` has the
observations `Xᵢ'` as rows, so `X'(Y − Xβ) = Σᵢ Xᵢ(Yᵢ − Xᵢ'β)` (`mme_sum_eq_matrix`).

* §13.2: identification needs `ℓ ≥ k`: with `ℓ < k` linear moment equations never have a unique
  solution (`mme_underidentified`; the order condition is Hayashi's `eq_3_3_5`).
* §13.3: the method of moments estimators of the examples solve the estimating equations (13.3):
  the mean (`mme_mean`), mean and variance (`mme_mean_var`), OLS (`mme_ols`), OLS and variance
  (`mme_ols_var`), multivariate least squares in vector form (`mme_mvls_vec`, the weighted core
  `mme_weighted`) and matrix form (`mme_mvls_mat`), SUR (`mme_sur`), IV (`mme_iv`) and generated
  regressors (`mme_generated`). Each is an "if and only if": the estimating equations have exactly
  the displayed solution.
* §13.4: the IV sample moments (13.4) (`eq_13_4`); in the overidentified case they cannot in
  general be set to zero (`mme_overid_no_root`); the GMM criterion `J(β) = n ḡₙ(β)'Wḡₙ(β)`
  (`gmmCrit`), nonnegative for `W ≥ 0` (`mme_gmmCrit_nonneg`), `n‖ḡₙ‖²` for `W = I`
  (`mme_gmmCrit_one`); **Definition 13.1** (`IsGMMEst`); in the just-identified case the method
  of moments estimator is a GMM estimator with `J = 0` (`mme_gmm_of_mme`), and for `W > 0` the
  GMM estimators are exactly the method of moments estimators, whatever `W` (`mme_gmm_iff_mme`).
-/

namespace Hansen.GMM

open Matrix Econometrics.MatrixAlgebra Hansen.InstrumentalVariables

variable {m k l p : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [Fintype p]
  [DecidableEq p]

/-! ### Solving linear estimating equations -/

omit [Fintype m] in
/-- The core of every linear method of moments estimator: for nonsingular `A`,
`c − Ab = 0 ⟺ b = A⁻¹c`. -/
theorem mme_solve (A : Matrix k k ℝ) (hA : A.det ≠ 0) (c b : k → ℝ) :
    c - A *ᵥ b = 0 ↔ b = A⁻¹ *ᵥ c := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  constructor
  · intro h
    have h' : A *ᵥ b = c := (sub_eq_zero.1 h).symm
    rw [← h', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_self]

omit [Fintype m] [Fintype p] [DecidableEq p] in
/-- The matrix version: for nonsingular `A`, `C − AB = 0 ⟺ B = A⁻¹C`. -/
theorem mme_solve_mat (A : Matrix k k ℝ) (hA : A.det ≠ 0) (C B : Matrix k p ℝ) :
    C - A * B = 0 ↔ B = A⁻¹ * C := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  constructor
  · intro h
    have h' : A * B = C := (sub_eq_zero.1 h).symm
    rw [← h', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · intro h
    rw [h, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]

omit [DecidableEq k] [Fintype l] in
/-- The data-matrix form of the linear sample moments: `Σᵢ Zᵢ(Yᵢ − Xᵢ'β) = Z'Y − Z'Xβ`, where
`Xᵢ'` and `Zᵢ'` are the rows of `X` and `Z`. -/
theorem mme_sum_eq_matrix (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) (β : k → ℝ) :
    ∑ i, (Y i - X i ⬝ᵥ β) • Z i = Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  have h : (∑ i, (∑ j, Z j a * X j i) * β i) = ∑ x, (∑ i, X x i * β i) * Z x a := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-! ### §13.2 Identification -/

omit [Fintype m] [DecidableEq k] in
/-- Hansen, p. 414: identification needs `ℓ ≥ k`. If `ℓ < k`, the linear moment equations
`E[Z(Y − X'β)] = σ − Qβ = 0` (`Q = E[ZX']` an `ℓ × k` matrix) never have a unique solution: two
different `β` give the same moments. (The order condition itself is Hayashi's `eq_3_3_5`.) -/
theorem mme_underidentified (Q : Matrix l k ℝ) (hlk : Fintype.card l < Fintype.card k)
    (σ : l → ℝ) : ∃ β β' : k → ℝ, β ≠ β' ∧ σ - Q *ᵥ β = σ - Q *ᵥ β' := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective Q.mulVec := fun β β' h =>
    by_contra fun hne => hcon β β' hne (by rw [show Q *ᵥ β = Q *ᵥ β' from h])
  have hr := (loewner_rank_eq_card_iff_injective Q).2 hinj
  have := Matrix.rank_le_card_height Q
  omega

/-! ### §13.3 Method of moments estimators -/

/-- Hansen, §13.3, mean: `g(μ) = Y − μ`; the estimating equation `n⁻¹Σ(Yᵢ − μ) = 0` holds iff
`μ = Ȳ`. -/
theorem mme_mean [Nonempty m] (Y : m → ℝ) (μ : ℝ) :
    (Fintype.card m : ℝ)⁻¹ * ∑ i, (Y i - μ) = 0 ↔ μ = (Fintype.card m : ℝ)⁻¹ * ∑ i, Y i := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_eq_zero, eq_comm]

/-- Hansen, §13.3, mean and variance: `g(μ, σ²) = (Y − μ, (Y − μ)² − σ²)`; the estimating
equations hold iff `μ = Ȳ` and `σ² = n⁻¹Σ(Yᵢ − Ȳ)²`. -/
theorem mme_mean_var [Nonempty m] (Y : m → ℝ) (μ σ2 : ℝ) :
    ((Fintype.card m : ℝ)⁻¹ * ∑ i, (Y i - μ) = 0 ∧
      (Fintype.card m : ℝ)⁻¹ * ∑ i, ((Y i - μ) ^ 2 - σ2) = 0) ↔
    (μ = (Fintype.card m : ℝ)⁻¹ * ∑ i, Y i ∧
      σ2 = (Fintype.card m : ℝ)⁻¹ * ∑ i, (Y i - (Fintype.card m : ℝ)⁻¹ * ∑ j, Y j) ^ 2) := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ ν : ℝ, (Fintype.card m : ℝ)⁻¹ * ∑ i, ((Y i - ν) ^ 2 - σ2) = 0 ↔
      σ2 = (Fintype.card m : ℝ)⁻¹ * ∑ i, (Y i - ν) ^ 2 := fun ν => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc (Fintype.card m : ℝ)⁻¹, inv_mul_cancel₀ hn, one_mul, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ := (mme_mean Y μ).1 h1
    exact ⟨hμ, by rw [← hμ]; exact (key μ).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mme_mean Y μ).2 h1, (key μ).2 (by rw [h1]; exact h2)⟩

/-- The linear estimating equations `Z'(Y − Xβ) = 0` with `Z'X` nonsingular hold iff
`β = (Z'X)⁻¹Z'Y`. -/
theorem mme_linear (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) (Y : m → ℝ)
    (β : k → ℝ) : Zᵀ *ᵥ (Y - X *ᵥ β) = 0 ↔ β = (Zᵀ * X)⁻¹ *ᵥ (Zᵀ *ᵥ Y) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  exact mme_solve _ hZX _ _

/-- Hansen, §13.3, OLS: `g(β) = X(Y − X'β)`; `X'(Y − Xβ) = 0` iff `β = (X'X)⁻¹X'Y`. -/
theorem mme_ols (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (Y : m → ℝ) (β : k → ℝ) :
    Xᵀ *ᵥ (Y - X *ᵥ β) = 0 ↔ β = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) :=
  mme_linear X X hX Y β

/-- Hansen, §13.3, OLS and variance: `g(β, σ²) = (X(Y − X'β), (Y − X'β)² − σ²)`; the estimating
equations hold iff `β = (X'X)⁻¹X'Y` and `σ² = n⁻¹Σ(Yᵢ − Xᵢ'β̂)²`. -/
theorem mme_ols_var [Nonempty m] (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (Y : m → ℝ)
    (β : k → ℝ) (σ2 : ℝ) :
    (Xᵀ *ᵥ (Y - X *ᵥ β) = 0 ∧
      (Fintype.card m : ℝ)⁻¹ * ∑ i, ((Y i - (X *ᵥ β) i) ^ 2 - σ2) = 0) ↔
    (β = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧
      σ2 = (Fintype.card m : ℝ)⁻¹ *
        ∑ i, (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2) := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ b : k → ℝ, (Fintype.card m : ℝ)⁻¹ * ∑ i, ((Y i - (X *ᵥ b) i) ^ 2 - σ2) = 0 ↔
      σ2 = (Fintype.card m : ℝ)⁻¹ * ∑ i, (Y i - (X *ᵥ b) i) ^ 2 := fun b => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc (Fintype.card m : ℝ)⁻¹, inv_mul_cancel₀ hn, one_mul, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    have hb := (mme_ols X hX Y β).1 h1
    exact ⟨hb, by rw [← hb]; exact (key β).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mme_ols X hX Y β).2 h1, (key β).2 (by rw [h1]; exact h2)⟩

/-- Hansen, §13.3, IV: `g(β) = Z(Y − X'β)` with `ℓ = k`; `Z'(Y − Xβ) = 0` iff
`β = (Z'X)⁻¹Z'Y` (Hansen Ch 12's `ivData`). -/
theorem mme_iv (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) (Y : m → ℝ) (β : k → ℝ) :
    Zᵀ *ᵥ (Y - X *ᵥ β) = 0 ↔ β = ivData Z X Y :=
  mme_linear Z X hZX Y β

omit [DecidableEq p] in
/-- Weighted multivariate estimating equations: with `Xᵢ` a `k × p` matrix, `Yᵢ ∈ ℝᵖ` and a
`p × p` weight `S`, `Σᵢ XᵢS(Yᵢ − Xᵢ'β) = 0` iff `β = (Σ XᵢSXᵢ')⁻¹Σ XᵢSYᵢ`, when `Σ XᵢSXᵢ'` is
nonsingular. -/
theorem mme_weighted (X : m → Matrix k p ℝ) (S : Matrix p p ℝ) (Y : m → p → ℝ)
    (hA : (∑ i, X i * S * (X i)ᵀ).det ≠ 0) (β : k → ℝ) :
    ∑ i, X i *ᵥ (S *ᵥ (Y i - (X i)ᵀ *ᵥ β)) = 0 ↔
      β = (∑ i, X i * S * (X i)ᵀ)⁻¹ *ᵥ ∑ i, X i *ᵥ (S *ᵥ Y i) := by
  have h : ∑ i, X i *ᵥ (S *ᵥ (Y i - (X i)ᵀ *ᵥ β)) =
      ∑ i, X i *ᵥ (S *ᵥ Y i) - (∑ i, X i * S * (X i)ᵀ) *ᵥ β := by
    rw [Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h]
  exact mme_solve _ hA _ _

omit [DecidableEq p] in
/-- Hansen, §13.3, multivariate least squares, vector form (11.4): `g(β) = Xᵢ(Yᵢ − Xᵢ'β)`; the
estimating equations hold iff `β = (Σ XᵢXᵢ')⁻¹Σ XᵢYᵢ`. -/
theorem mme_mvls_vec (X : m → Matrix k p ℝ) (Y : m → p → ℝ)
    (hA : (∑ i, X i * (X i)ᵀ).det ≠ 0) (β : k → ℝ) :
    ∑ i, X i *ᵥ (Y i - (X i)ᵀ *ᵥ β) = 0 ↔
      β = (∑ i, X i * (X i)ᵀ)⁻¹ *ᵥ ∑ i, X i *ᵥ Y i := by
  classical
  have h := mme_weighted X 1 Y (by simpa only [Matrix.mul_one] using hA) β
  simpa only [Matrix.one_mulVec, Matrix.mul_one] using h

omit [Fintype p] [DecidableEq p] in
/-- Hansen, §13.3, multivariate least squares, matrix form (11.6): `g(B) = vec(Xᵢ(Yᵢ' − Xᵢ'B))`
with `Xᵢ ∈ ℝᵏ`, `Yᵢ ∈ ℝᵖ`, `B` a `k × p` matrix; the estimating equations
`Σᵢ Xᵢ(Yᵢ' − Xᵢ'B) = 0` hold iff `B = (Σ XᵢXᵢ')⁻¹Σ XᵢYᵢ'` (a matrix vanishes iff its `vec`
does). -/
theorem mme_mvls_mat (X : m → k → ℝ) (Y : m → p → ℝ)
    (hA : (∑ i, vecMulVec (X i) (X i)).det ≠ 0) (B : Matrix k p ℝ) :
    ∑ i, vecMulVec (X i) (Y i - Bᵀ *ᵥ X i) = 0 ↔
      B = (∑ i, vecMulVec (X i) (X i))⁻¹ * ∑ i, vecMulVec (X i) (Y i) := by
  have h : ∑ i, vecMulVec (X i) (Y i - Bᵀ *ᵥ X i) =
      ∑ i, vecMulVec (X i) (Y i) - (∑ i, vecMulVec (X i) (X i)) * B := by
    rw [Matrix.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecMulVec_sub]
    congr 1
    ext a b
    simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h]
  exact mme_solve_mat _ hA _ _

/-- Hansen, §13.3, seemingly unrelated regression: `g(β, Σ) = (XᵢΣ⁻¹(Yᵢ − Xᵢ'β),
vec(Σ − (Yᵢ − Xᵢ'β)(Yᵢ − Xᵢ'β)'))`. The estimating equations hold iff
`β = (Σᵢ XᵢΣ⁻¹Xᵢ')⁻¹Σᵢ XᵢΣ⁻¹Yᵢ` and `Σ = n⁻¹Σᵢ(Yᵢ − Xᵢ'β)(Yᵢ − Xᵢ'β)'`: the method of moments
estimator `(β̂, Σ̂)` is the joint solution of the two displayed formulas. -/
theorem mme_sur [Nonempty m] (X : m → Matrix k p ℝ) (Y : m → p → ℝ) (β : k → ℝ)
    (Sig : Matrix p p ℝ) (hA : (∑ i, X i * Sig⁻¹ * (X i)ᵀ).det ≠ 0) :
    (∑ i, X i *ᵥ (Sig⁻¹ *ᵥ (Y i - (X i)ᵀ *ᵥ β)) = 0 ∧
      ∑ i, (Sig - vecMulVec (Y i - (X i)ᵀ *ᵥ β) (Y i - (X i)ᵀ *ᵥ β)) = 0) ↔
    (β = (∑ i, X i * Sig⁻¹ * (X i)ᵀ)⁻¹ *ᵥ ∑ i, X i *ᵥ (Sig⁻¹ *ᵥ Y i) ∧
      Sig = (Fintype.card m : ℝ)⁻¹ •
        ∑ i, vecMulVec (Y i - (X i)ᵀ *ᵥ β) (Y i - (X i)ᵀ *ᵥ β)) := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : ∑ i, (Sig - vecMulVec (Y i - (X i)ᵀ *ᵥ β) (Y i - (X i)ᵀ *ᵥ β)) = 0 ↔
      Sig = (Fintype.card m : ℝ)⁻¹ •
        ∑ i, vecMulVec (Y i - (X i)ᵀ *ᵥ β) (Y i - (X i)ᵀ *ᵥ β) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, sub_eq_zero]
    constructor
    · intro h
      rw [← h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]
    · intro h
      rw [← Nat.cast_smul_eq_nsmul ℝ, h, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [mme_weighted X Sig⁻¹ Y hA β, h2]

/-- Hansen, §13.3, generated regressors: `g(β, A) = (A'Zᵢ(Yᵢ − Zᵢ'Aβ), vec(Zᵢ(Xᵢ' − Zᵢ'A)))`.
The second block `Z'(X − ZA) = 0` holds iff `Â = (Z'Z)⁻¹Z'X`, and the first block
`A'Z'(Y − ZAβ) = 0` holds iff `β = (A'Z'ZA)⁻¹A'Z'Y`. -/
theorem mme_generated (Z : Matrix m l ℝ) [DecidableEq l] (X : Matrix m k ℝ) (Y : m → ℝ)
    (hZ : (Zᵀ * Z).det ≠ 0) (A : Matrix l k ℝ) (hA : (Aᵀ * Zᵀ * Z * A).det ≠ 0) (β : k → ℝ) :
    (Zᵀ * (X - Z * A) = 0 ↔ A = (Zᵀ * Z)⁻¹ * (Zᵀ * X)) ∧
      ((Aᵀ * Zᵀ) *ᵥ (Y - (Z * A) *ᵥ β) = 0 ↔
        β = (Aᵀ * Zᵀ * Z * A)⁻¹ *ᵥ ((Aᵀ * Zᵀ) *ᵥ Y)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc]
    exact mme_solve_mat _ hZ _ _
  · have e : (Z * A)ᵀ = Aᵀ * Zᵀ := Matrix.transpose_mul Z A
    have h := mme_linear (Z * A) (Z * A) (by rw [e]; simpa only [Matrix.mul_assoc] using hA) Y β
    rw [e] at h
    simpa only [Matrix.mul_assoc] using h

/-! ### §13.4 Overidentified moment equations and the GMM criterion -/

omit [DecidableEq k] [Fintype l] in
/-- Hansen, (13.4), p. 416: the IV sample moments `ḡₙ(β) = n⁻¹Σ Zᵢ(Yᵢ − Xᵢ'β) =
n⁻¹(Z'Y − Z'Xβ)`. -/
theorem eq_13_4 (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) (β : k → ℝ) :
    (Fintype.card m : ℝ)⁻¹ • ∑ i, (Y i - X i ⬝ᵥ β) • Z i =
      (Fintype.card m : ℝ)⁻¹ • (Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β) := by
  rw [mme_sum_eq_matrix]

/-- Hansen, p. 416: in the overidentified case the method of moments estimator is in general not
defined, since no `β` sets `ḡₙ(β) = μ − Gβ` to zero. Example with `ℓ = 2`, `k = 1`:
`G = (1, 0)'`, `μ = (0, 1)'`. -/
theorem mme_overid_no_root :
    ∀ β : Fin 1 → ℝ, (![0, 1] : Fin 2 → ℝ) - (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ β ≠ 0 := by
  intro β h
  have h1 := congrFun h 1
  simp [dotProduct] at h1

/-- Hansen, p. 416: the GMM criterion `J(β) = n ḡₙ(β)'Wḡₙ(β)` for sample moments `ḡₙ` (a
function of the parameter, in any parameter space `B`). -/
noncomputable def gmmCrit {B : Type*} (n : ℝ) (W : Matrix l l ℝ) (gbar : B → l → ℝ) (β : B) :
    ℝ :=
  n * (gbar β ⬝ᵥ (W *ᵥ gbar β))

/-- Hansen, **Definition 13.1** (p. 416): `β̂_gmm = argmin_β J(β)`; `IsGMMEst J β̂` says that
`β̂` minimises the criterion `J`. -/
def IsGMMEst {B : Type*} (J : B → ℝ) (β : B) : Prop :=
  ∀ β', J β ≤ J β'

/-- Hansen, p. 416: for `W ≥ 0` (Hansen restricts to `W > 0`) the criterion is nonnegative. -/
theorem mme_gmmCrit_nonneg {B : Type*} {n : ℝ} (hn : 0 ≤ n) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (gbar : B → l → ℝ) (β : B) : 0 ≤ gmmCrit n W gbar β :=
  mul_nonneg hn (by simpa using hW.dotProduct_mulVec_nonneg (gbar β))

/-- Hansen, p. 416: with `W = I_ℓ`, `J(β) = n ḡₙ(β)'ḡₙ(β) = n‖ḡₙ(β)‖²`. -/
theorem mme_gmmCrit_one [DecidableEq l] {B : Type*} (n : ℝ) (gbar : B → l → ℝ) (β : B) :
    gmmCrit n (1 : Matrix l l ℝ) gbar β = n * ∑ a, gbar β a ^ 2 := by
  simp [gmmCrit, dotProduct, sq]

/-- Hansen, p. 417: in the just-identified case the method of moments estimator (`ḡₙ(β̂) = 0`)
has `J(β̂) = 0`, so it minimises `J` for any `W ≥ 0`: GMM includes MME. -/
theorem mme_gmm_of_mme {B : Type*} {n : ℝ} (hn : 0 ≤ n) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (gbar : B → l → ℝ) {β : B} (hβ : gbar β = 0) :
    gmmCrit n W gbar β = 0 ∧ IsGMMEst (gmmCrit n W gbar) β := by
  have h0 : gmmCrit n W gbar β = 0 := by simp [gmmCrit, hβ]
  exact ⟨h0, fun β' => h0 ▸ mme_gmmCrit_nonneg hn hW gbar β'⟩

/-- Hansen, p. 417: if the estimating equations have the unique solution `β̂_mm` and `W > 0`,
`n > 0`, then the GMM estimators are exactly `β̂_mm`: `β̂_gmm = β̂_mm`, which does not depend
on `W`. -/
theorem mme_gmm_iff_mme {B : Type*} {n : ℝ} (hn : 0 < n) {W : Matrix l l ℝ} (hW : W.PosDef)
    (gbar : B → l → ℝ) {βmm : B} (hβ : gbar βmm = 0) (huniq : ∀ β, gbar β = 0 → β = βmm)
    (β : B) : IsGMMEst (gmmCrit n W gbar) β ↔ β = βmm := by
  constructor
  · intro h
    have h1 := h βmm
    rw [(mme_gmm_of_mme hn.le hW.posSemidef gbar hβ).1] at h1
    have h2 : gmmCrit n W gbar β = 0 := le_antisymm h1 (mme_gmmCrit_nonneg hn.le
      hW.posSemidef gbar β)
    have h3 : gbar β ⬝ᵥ (W *ᵥ gbar β) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hn.ne'
      · exact h
    refine huniq β ?_
    by_contra hne
    have := hW.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  · rintro rfl
    exact (mme_gmm_of_mme hn.le hW.posSemidef gbar hβ).2

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear GMM estimator (Hansen §§13.5–13.6)

Hansen, *Econometrics* (2022), §§13.4–13.6, pp. 416–418, for the overidentified IV moment
equations (13.5) `gᵢ(β) = Zᵢ(Yᵢ − Xᵢ'β)` with data matrices `Z` (`n × ℓ`), `X` (`n × k`) and
`Y` (`n × 1`) over a finite observation type `m`. The algebra is Hayashi's (Chapter 3,
`Hayashi.SingleEquationGMM`), with Hansen's `Z'X`, `Z'Y` for Hayashi's `S_xz`, `s_xy`.

* The criterion `J(β) = n ḡₙ(β)'Wḡₙ(β)` with `ḡₙ = n⁻¹(Z'Y − Z'Xβ)` (`jLin`) equals
  `n⁻¹(Z'Y − Z'Xβ)'W(Z'Y − Z'Xβ)` (`glin_jLin_eq`; the display on p. 417 prints the factor `n`
  for `n⁻¹`, corrections) and is Hayashi's `jStat` (`glin_jLin_jStat`).
* **Theorem 13.1** (`theorem_13_1`): `β̂_gmm = (X'ZWZ'X)⁻¹X'ZWZ'Y` (`gmmData`) is the unique
  minimiser of `J` for `W ≥ 0` with `X'ZWZ'X` nonsingular, and satisfies the first-order
  condition `X'ZWZ'(Y − Xβ̂) = 0`; it is Hayashi's `gmmCoef` (`glin_gmmData_eq`); the weighted
  least squares reading with `μ = Z'Y`, `G = Z'X` (`glin_identity_weight`).
* p. 418: the estimator depends on `W` only up to scale (`glin_scale`), and is unchanged by the
  sample-moment scaling `n⁻¹Z'X`, `n⁻¹Z'Y`, `Ŵ = (n⁻¹Z'Z)⁻¹` (`glin_moment_form`,
  `glin_tsls_scale`); in the just-identified case it is the IV estimator (`glin_just`).
* **Theorem 13.2** (`theorem_13_2`): `W = (Z'Z)⁻¹` gives 2SLS, and for `k = ℓ` the IV estimator.
-/

namespace Hansen.GMM

open Matrix Econometrics.MatrixAlgebra Econometrics.Asymptotics Hayashi.SingleEquationGMM
open Hansen.InstrumentalVariables

variable {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]

/-- Hansen, (13.6), p. 417: the GMM estimator `β̂_gmm = (X'ZWZ'X)⁻¹(X'ZWZ'Y)`. -/
noncomputable def gmmData (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) (Y : m → ℝ) :
    k → ℝ :=
  (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W * Zᵀ) *ᵥ Y)

/-- Hansen, p. 417: the GMM criterion of the linear model, `J(β) = n ḡₙ(β)'Wḡₙ(β)` with
`ḡₙ(β) = n⁻¹(Z'Y − Z'Xβ)` (13.4). -/
noncomputable def jLin (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) (Y : m → ℝ)
    (β : k → ℝ) : ℝ :=
  gmmCrit (Fintype.card m) W (fun b => (Fintype.card m : ℝ)⁻¹ • (Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ b)) β

omit [DecidableEq k] in
/-- Hansen, p. 417: `J(β) = n⁻¹(Z'Y − Z'Xβ)'W(Z'Y − Z'Xβ)` (the book prints `n` for `n⁻¹`;
the factor does not affect the minimiser). -/
theorem glin_jLin_eq [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) (β : k → ℝ) :
    jLin Z X W Y β = (Fintype.card m : ℝ)⁻¹ *
      ((Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β) ⬝ᵥ (W *ᵥ (Zᵀ *ᵥ Y - (Zᵀ * X) *ᵥ β))) := by
  have hn : (Fintype.card m : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [jLin, gmmCrit, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

omit [DecidableEq k] in
/-- The criterion is Hayashi's `jStat` with `c = n⁻¹`, `A = Z'X`, `b = Z'Y`. -/
theorem glin_jLin_jStat [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) (d : EuclideanSpace ℝ k) :
    jLin Z X W Y d.ofLp =
      jStat (Fintype.card m : ℝ)⁻¹ (Zᵀ * X) W (WithLp.toLp 2 (Zᵀ *ᵥ Y)) d := by
  rw [glin_jLin_eq, jStat, galg_inner_eq]
  rfl

/-- Hansen, (13.6): `(X'ZWZ'X)⁻¹X'ZWZ'Y` is Hayashi's `gmmCoef` with `A = Z'X`, `b = Z'Y`. -/
theorem glin_gmmData_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) :
    gmmData Z X W Y = (gmmCoef (Zᵀ * X) W (WithLp.toLp 2 (Zᵀ *ᵥ Y))).ofLp := by
  rw [galg_gmmCoef_ofLp]
  simp only [gmmData, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [Fintype k] [DecidableEq k] in
/-- `X'ZWZ'X = (Z'X)'W(Z'X)`. -/
theorem glin_Q_eq (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ) :
    Xᵀ * Z * W * Zᵀ * X = (Zᵀ * X)ᵀ * W * (Zᵀ * X) := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Hansen, **Theorem 13.1** (p. 417): for the overidentified IV model, with `W ≥ 0` and
`X'ZWZ'X` nonsingular, `β̂_gmm = (X'ZWZ'X)⁻¹(X'ZWZ'Y)` minimises `J` (so it is a GMM estimator
in the sense of Definition 13.1), it is the unique minimiser, and it solves the first-order
condition `−2(n⁻¹X'Z)W(n⁻¹Z'(Y − Xβ̂)) = 0`. -/
theorem theorem_13_1 [Nonempty m] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (Y : m → ℝ) :
    IsGMMEst (jLin Z X W Y) (gmmData Z X W Y) ∧
      (∀ β, jLin Z X W Y β ≤ jLin Z X W Y (gmmData Z X W Y) → β = gmmData Z X W Y) ∧
      (Xᵀ * Z) *ᵥ (W *ᵥ (Zᵀ *ᵥ (Y - X *ᵥ gmmData Z X W Y))) = 0 := by
  have hn : (0 : ℝ) < (Fintype.card m : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
    positivity
  rw [glin_Q_eq] at hQ
  set b : EuclideanSpace ℝ l := WithLp.toLp 2 (Zᵀ *ᵥ Y)
  have hd : gmmData Z X W Y = (gmmCoef (Zᵀ * X) W b).ofLp := glin_gmmData_eq Z X W Y
  refine ⟨fun β => ?_, fun β hβ => ?_, ?_⟩
  · rw [hd, glin_jLin_jStat, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl,
      glin_jLin_jStat]
    exact eq_3_4_8 hn.le _ hW hQ b _
  · rw [hd, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl, glin_jLin_jStat,
      glin_jLin_jStat] at hβ
    rw [hd, show β = (WithLp.toLp 2 β : EuclideanSpace ℝ k).ofLp from rfl,
      galg_argmin_unique hn _ hW hQ b _ hβ]
  · have h := galg_foc_resid (Zᵀ * X) W hQ b
    have e : ∀ v : k → ℝ, Zᵀ *ᵥ (Y - X *ᵥ v) = b.ofLp - (Zᵀ * X) *ᵥ v := fun v => by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hd, e]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h

/-- Hansen, p. 416: with `μ = Z'Y`, `G = Z'X` the estimator is weighted least squares of `μ` on
`G`; with `W = I` it is the least squares regression `(G'G)⁻¹G'μ`. -/
theorem glin_identity_weight [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) :
    gmmData Z X 1 Y = ((Zᵀ * X)ᵀ * (Zᵀ * X))⁻¹ *ᵥ ((Zᵀ * X)ᵀ *ᵥ (Zᵀ *ᵥ Y)) := by
  rw [glin_gmmData_eq, galg_gmmCoef_ofLp]
  simp

/-- Hansen, p. 418: replacing `W` by `cW` (`c ≠ 0`; Hansen takes `c > 0`) does not change
`β̂_gmm`. -/
theorem glin_scale (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) {c : ℝ} (hc : c ≠ 0) : gmmData Z X (c • W) Y = gmmData Z X W Y := by
  rw [glin_gmmData_eq, glin_gmmData_eq, homo3_gmmCoef_smul _ _ hc]

/-- Hansen, pp. 416–418: the estimator from the sample moments `n⁻¹Z'X`, `n⁻¹Z'Y` (with any
rescaled weight `dW`, `d ≠ 0`) is the data-form estimator (13.6). -/
theorem glin_moment_form (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (Y : m → ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (gmmCoef (c • (Zᵀ * X)) (d • W) (c • WithLp.toLp 2 (Zᵀ *ᵥ Y))).ofLp = gmmData Z X W Y := by
  rw [tsls_gmmCoef_scale _ _ _ hc hd, glin_gmmData_eq]

/-- Hansen, p. 418: the weight `Ŵ = (n⁻¹Z'Z)⁻¹` gives the same estimator as `Ŵ = (Z'Z)⁻¹`, so the
rescaling of the weight matrix needed for its probability limit is ignored in implementation. -/
theorem glin_tsls_scale [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (Y : m → ℝ) {c : ℝ}
    (hc : c ≠ 0) : gmmData Z X (c • (Zᵀ * Z))⁻¹ Y = gmmData Z X (Zᵀ * Z)⁻¹ Y := by
  rw [Hansen.HypothesisTesting.ttest_inv_smul hc, glin_scale _ _ _ _ (inv_ne_zero hc)]

/-- Hansen, p. 418: in the just-identified case (`ℓ = k`, `Z'X` and `W` nonsingular)
`β̂_gmm = (Z'X)⁻¹W⁻¹(X'Z)⁻¹X'ZWZ'Y = (Z'X)⁻¹Z'Y = β̂_iv`. -/
theorem glin_just (Z X : Matrix m k ℝ) (hZX : (Zᵀ * X).det ≠ 0) {W : Matrix k k ℝ}
    (hW : W.det ≠ 0) (Y : m → ℝ) : gmmData Z X W Y = ivData Z X Y := by
  rw [glin_gmmData_eq, eq_3_4_4 _ _ hZX hW]
  rfl

/-- Hansen, **Theorem 13.2** (p. 418): if `W = (Z'Z)⁻¹` then `β̂_gmm = β̂_2sls`; furthermore, if
`k = ℓ` (with `Z'Z`, `Z'X` nonsingular), `β̂_gmm = β̂_iv`. -/
theorem theorem_13_2 [DecidableEq l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    (Y : m → ℝ) :
    gmmData Z X (Zᵀ * Z)⁻¹ Y = tslsData Z X Y ∧
      ∀ (Z' X' : Matrix m k ℝ), (Z'ᵀ * Z').det ≠ 0 → (Z'ᵀ * X').det ≠ 0 →
        gmmData Z' X' (Z'ᵀ * Z')⁻¹ Y = ivData Z' X' Y := by
  classical
  refine ⟨by rw [glin_gmmData_eq, est_tsls_gmm], fun Z' X' hZ hZX => ?_⟩
  rw [glin_gmmData_eq, est_tsls_gmm, est_tsls_just _ _ _ hZ hZX]

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Distribution of the linear GMM estimator and the Wald test (Hansen §§13.7, 13.14)

Hansen, *Econometrics* (2022), §13.7, pp. 418, and §13.14, p. 423. Setting: Hansen's
Assumption 12.2 (`Hansen.InstrumentalVariables.Assumption122`) for the i.i.d. sequence
`(Yᵢ, Xᵢ, Zᵢ)`; the GMM estimator with a (possibly random) weight `Ŵ` is Hayashi's
`gmmEst y X Z Ŵ = (S_ZX'ŴS_ZX)⁻¹S_ZX'Ŵs_ZY` (in sample-moment form, which equals (13.6) by
`glin_moment_form`), `Q = E[ZX'] = sigmaXZ P Z X`, `Ω = E[ZZ'e²] = smatG P y X Z β`.

Proposal decision 1: these are corollaries of Hayashi's ergodic stationary Propositions 3.1 and
3.3 (`Hayashi.SingleEquationGMM.prop_3_1_a`, `prop_3_1_b`, `prop_3_1_c`, `gtest_wald_nl`), through
Hansen Chapter 12's bridges `asy_gmmAssumptions` and `asy_assumption35` (i.i.d. data are ergodic
stationary, F5's `erg_randomSample`).

* **Theorem 13.3** (`theorem_13_3`): `β̂_gmm →p β` and `√n(β̂_gmm − β) →d N(0, V_β)` with the
  sandwich (13.7) `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` (`eq_13_7`), for any `Ŵ →p W > 0` (the remark
  after the theorem); the fixed-`W` case (`gdist_fixed_weight`); `V_β > 0` (`gdist_vbeta_posDef`).
* (13.10), §13.12: `V̂_β = (Q̂'ŴQ̂)⁻¹(Q̂'ŴΩ̂ŴQ̂)(Q̂'ŴQ̂)⁻¹ →p V_β` for any `Ω̂ →p Ω` (`eq_13_10`).
* **Theorem 13.8** (`theorem_13_8`): the Wald statistic `W = n(θ̂ − θ₀)'V̂_θ⁻¹(θ̂ − θ₀)`,
  `θ̂ = r(β̂_gmm)`, `V̂_θ = R̂'V̂_βR̂`, under Hansen's Assumption 7.3 and `H₀`: `W →d χ²_q` and the
  test "reject if `W > c`" with `α = 1 − G_q(c)` has asymptotic size `α` (Exercise 13.5).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.AsymptoticLeastSquares Hansen.InstrumentalVariables
open Hansen.HypothesisTesting

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, (13.7), p. 418: `V_β = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` (Hayashi's `sandwich`). -/
theorem eq_13_7 (Q : Matrix l k ℝ) (W Om : Matrix l l ℝ) :
    sandwich Q W Om = (Qᵀ * W * Q)⁻¹ * (Qᵀ * W * Om * W * Q) * (Qᵀ * W * Q)⁻¹ :=
  rfl

omit [Fintype l] in
/-- A positive definite weight matrix is symmetric. -/
theorem gdist_transpose_eq {W : Matrix l l ℝ} (hW : W.PosDef) : W.transpose = W := by
  have := hW.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

omit [DecidableEq k] in
/-- Under Assumption 12.1 and `W > 0`, `Q'WQ > 0`. -/
theorem gdist_QWQ_posDef (h : Assumption121 P y X Z β) {W : Matrix l l ℝ} (hW : W.PosDef) :
    ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X).PosDef :=
  gasy_QW_posDef hW h.rank

/-- Hansen, p. 418: under Assumption 12.2 and `W > 0`, `V_β > 0`. -/
theorem gdist_vbeta_posDef (h : Assumption122 P y X Z β) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich (sigmaXZ P Z X) W (smatG P y X Z β)).PosDef :=
  gtest_sandwich_posDef _ (gdist_transpose_eq hW) (gdist_QWQ_posDef h.base hW).det_pos.ne'
    h.omega_posDef

/-- Hansen, **Theorem 13.3** (p. 418), with the remark after it: under Assumption 12.2, for a
measurable weight matrix `Ŵ →p W > 0`, `β̂_gmm →p β` and `√n(β̂_gmm − β) →d N(0, V_β)` with
`V_β` of (13.7). (Hayashi's Propositions 3.1(a)–(b), via `asy_gmmAssumptions`,
`asy_assumption35`.) -/
theorem theorem_13_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) :
    TendstoInMeasure P (gmmEst y X Z What) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z What n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P Z X) W (smatG P y X Z β))) := by
  classical
  have hG := asy_gmmAssumptions h.base
  have h5 := asy_assumption35 h
  have hQ := (gdist_QWQ_posDef h.base hWpd).det_pos.ne'
  exact ⟨prop_3_1_a hG hW hQ, prop_3_1_b hG h5 hWm hW (gdist_transpose_eq hWpd) hQ⟩

/-- Hansen, Theorem 13.3 as printed, with a fixed (non-random) weight matrix `W > 0`. -/
theorem gdist_fixed_weight [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {W : Matrix l l ℝ} (hWpd : W.PosDef) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z (fun _ _ => W) n ω - β))
      atTop id (fun _ => P) (multivariateGaussian 0 (sandwich (sigmaXZ P Z X) W
        (smatG P y X Z β))) :=
  (theorem_13_3 h (fun _ => measurable_const) (gasy_plimMat_const W) hWpd).2

/-- Hansen, (13.10), p. 422: for any `Ŵ →p W > 0` and `Ω̂ →p Ω`, the covariance matrix
estimator `V̂_β = (Q̂'ŴQ̂)⁻¹(Q̂'ŴΩ̂ŴQ̂)(Q̂'ŴQ̂)⁻¹`, `Q̂ = n⁻¹Σ ZᵢXᵢ'`, is consistent for `V_β`
(Hayashi's Proposition 3.1(c)). -/
theorem eq_13_10 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} {W : Matrix l l ℝ} (hW : PlimMat P What W) (hWpd : W.PosDef)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β)) :
    PlimMat P (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω))
      (sandwich (sigmaXZ P Z X) W (smatG P y X Z β)) := by
  classical
  exact prop_3_1_c (asy_gmmAssumptions h.base) hW (gdist_QWQ_posDef h.base hWpd).det_pos.ne' hS

/-- Hansen, **Theorem 13.8** (p. 423) and Exercise 13.5: under Assumption 12.2, Assumption 7.3
(for `r` with derivative formula `R(·)'`) and `H₀ : r(β) = θ₀`, with `Ŵ →p W > 0` and
`Ω̂ →p Ω` (both measurable), the Wald statistic
`W = n(r(β̂) − θ₀)'(R̂'V̂_βR̂)⁻¹(r(β̂) − θ₀)` with `V̂_β` of (13.10) satisfies `W →d χ²_q`;
`P[W > c] → 1 − G_q(c)` for every `c`, and with `c` the `1 − α` quantile the test has asymptotic
size `α`. (Hayashi's `gtest_wald_nl`; Hansen Chapter 9's `ttest_chiSq_tail`, `ttest_chiSq_cv`.) -/
theorem theorem_13_8 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n)) {q : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf β) {θ0 : EuclideanSpace ℝ q} (h0 : r β = θ0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
        (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω))) atTop id (fun _ => P)
        (chiSq (Fintype.card q)) ∧
      (∀ c, Tendsto (fun n => P.real {ω | c < waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
        (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω)) n ω}) atTop
          (𝓝 (1 - cdf (chiSq (Fintype.card q)) c))) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        waldNLin (fun b => r b - θ0) Rf (gmmEst y X Z What)
          (fun n ω => sandwich (sxz Z X n ω) (What n ω) (Shat n ω)) n ω}) atTop (𝓝 α) := by
  classical
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card q := Fintype.card_pos
  obtain ⟨hcons, hclt⟩ := theorem_13_3 h hWm hW hWpd
  have hGs : HasFDerivAt (fun b => r b - θ0) G β := hG.sub_const θ0
  have hWald := gtest_wald_nl (gset_measurable_gmmEst hy hX hZ hWm) hcons
    (gdist_vbeta_posDef h hWpd) hclt (eq_13_10 h hW hWpd hS)
    (gtest_measurable_sandwich hZ hX hWm hSm) (h3.meas.sub measurable_const) hGs h3.measR
    h3.cont hGR h3.rank (by
      change r β - θ0 = 0
      rw [h0, sub_self])
  refine ⟨hWald, ttest_chiSq_tail hm hWald, ?_⟩
  have h1 := ttest_chiSq_tail hm hWald (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Efficient GMM and 2SLS (Hansen §§13.8–13.9)

Hansen, *Econometrics* (2022), §§13.8–13.9, pp. 419–420. Notation as in `HANGMM.Asymptotics`:
`V(W) = (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` is Hayashi's `sandwich Q W Ω`.

* **Theorem 13.4** (`theorem_13_4`): with `Ŵ →p W₀ = Ω⁻¹`, `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`;
  the substitution `V(Ω⁻¹) = (Q'Ω⁻¹Q)⁻¹` (`geff_sandwich_inv`, Hayashi's `gEff_sandwich_inv`).
* **Theorem 13.5** (`theorem_13_5`): `V(W) − (Q'Ω⁻¹Q)⁻¹ ≥ 0` for every `W > 0` (Hayashi's
  `eq_3_5_11`, F1's `loewner_sandwich`).
* **Printed error** (corrections 1): the claim that "≥" can be replaced with ">" when `W ≠ Ω⁻¹`
  is false. `V(cW) = V(W)` for `c ≠ 0` (`geff_sandwich_smul`), so `W = 2Ω⁻¹ ≠ Ω⁻¹` gives
  equality even when overidentified (`theorem_13_5_printed_false`), and in the just-identified
  case `V(W) = (Q'Ω⁻¹Q)⁻¹` for every `W` (`geff_just`, `theorem_13_5_printed_false_just`). The
  corrected statement (`theorem_13_5_eq_iff`): `V(W) = V(Ω⁻¹)` iff `Q'W = MQ'Ω⁻¹` for some
  nonsingular `k × k` matrix `M` (Hayashi's footnote 11, `footnote_11_suff`, `footnote_11_nec`);
  otherwise `V(W) − V(Ω⁻¹)` is a nonzero positive semidefinite matrix (`theorem_13_5_corrected`),
  which need not be positive definite.
* **Theorem 13.6** (`theorem_13_6`): under conditional homoskedasticity the 2SLS weight is
  efficient: `Ω = σ²E[ZZ']`, `V(E[ZZ']⁻¹) = (Q'Ω⁻¹Q)⁻¹`, and `√n(β̂_2sls − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`
  (Hayashi's `prop_3_9_a_efficient`, Hansen Chapter 12's `asy_homoskedastic`, `theorem_12_2`).
* Chamberlain's (1987) semiparametric efficiency bound (p. 420) is cited by Hansen without proof;
  not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM
open Hansen.InstrumentalVariables

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  [DecidableEq l] {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-! ### Algebra of the asymptotic variance -/

/-- Hansen, p. 419: substituting `W = Ω⁻¹` into (13.7),
`V_β = (Q'Ω⁻¹Q)⁻¹(Q'Ω⁻¹ΩΩ⁻¹Q)(Q'Ω⁻¹Q)⁻¹ = (Q'Ω⁻¹Q)⁻¹`. -/
theorem geff_sandwich_inv (Q : Matrix l k ℝ) {Om : Matrix l l ℝ}
    (hOm : Om.det ≠ 0) (hG : (Qᵀ * Om⁻¹ * Q).det ≠ 0) :
    sandwich Q Om⁻¹ Om = (Qᵀ * Om⁻¹ * Q)⁻¹ :=
  gEff_sandwich_inv Q hOm hG

omit [DecidableEq l] in
/-- Hansen, p. 418 (scale invariance): `V(cW) = V(W)` for `c ≠ 0`. -/
theorem geff_sandwich_smul (Q : Matrix l k ℝ) (W Om : Matrix l l ℝ) {c : ℝ} (hc : c ≠ 0) :
    sandwich Q (c • W) Om = sandwich Q W Om := by
  have h1 : Qᵀ * (c • W) * Q = c • (Qᵀ * W * Q) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have h2 : Qᵀ * (c • W) * Om * (c • W) * Q = (c * c) • (Qᵀ * W * Om * W * Q) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [sandwich, sandwich, h1, h2, Hansen.HypothesisTesting.ttest_inv_smul hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show c⁻¹ * (c * c * c⁻¹) = 1 by field_simp, one_smul]

/-- Hansen, p. 418: in the just-identified case (`Q` square and nonsingular) `V(W)` does not
depend on `W`: `V(W) = Q⁻¹ΩQ'⁻¹ = (Q'Ω⁻¹Q)⁻¹` for every nonsingular `W`. -/
theorem geff_just (Q W Om : Matrix k k ℝ) (hQ : Q.det ≠ 0) (hW : W.det ≠ 0)
    (hOm : Om.det ≠ 0) : sandwich Q W Om = (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have hQt : IsUnit Qᵀ.det := by rwa [Matrix.det_transpose]
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  have hinv : (Qᵀ * W * Q)⁻¹ = Q⁻¹ * W⁻¹ * Qᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hinv2 : (Qᵀ * Om⁻¹ * Q)⁻¹ = Q⁻¹ * Om * Qᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hOu,
      Matrix.mul_assoc]
  rw [sandwich, hinv, hinv2]
  have e1 : Q⁻¹ * W⁻¹ * Qᵀ⁻¹ * (Qᵀ * W * Om * W * Q) * (Q⁻¹ * W⁻¹ * Qᵀ⁻¹) =
      Q⁻¹ * (W⁻¹ * (Qᵀ⁻¹ * Qᵀ) * W) * Om * (W * (Q * Q⁻¹) * W⁻¹) * Qᵀ⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [e1, Matrix.nonsing_inv_mul _ hQt, Matrix.mul_nonsing_inv _ hQu]
  simp only [Matrix.mul_one, Matrix.nonsing_inv_mul _ hWu,
    Matrix.mul_nonsing_inv _ hWu]

/-! ### Theorems 13.4 and 13.5 -/

/-- Hansen, **Theorem 13.4** (p. 419): under Assumption 12.2 with `W = Ω⁻¹` (or any measurable
`Ŵ →p Ω⁻¹`, p. 419), `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_4 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n))
    (hW : PlimMat P What (smatG P y X Z β)⁻¹) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst y X Z What n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have hOi := h.omega_posDef.inv
  rw [← geff_sandwich_inv _ h.omega_posDef.det_pos.ne'
    (gdist_QWQ_posDef h.base hOi).det_pos.ne']
  exact (theorem_13_3 h hWm hW hOi).2

/-- Hansen, **Theorem 13.5** (p. 419), the inequality (Exercise 13.4): for every `W > 0`,
`(Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹ − (Q'Ω⁻¹Q)⁻¹ ≥ 0`, so `avar[β̂_gmm] ≤ avar[β̃_gmm]` for the efficient
`β̂_gmm` and any other GMM estimator `β̃_gmm`. Stated for any `Q` of full column rank and
`Ω > 0` (Assumption 12.2 supplies both: `geff_theorem_13_5_assumption`). -/
theorem theorem_13_5 (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k) {Om : Matrix l l ℝ}
    (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosSemidef :=
  eq_3_5_11 Q (gdist_transpose_eq hW) (gasy_QW_posDef hW hQ).det_pos.ne' hOm
    (gasy_QW_posDef hOm.inv hQ).det_pos.ne'

/-- Theorem 13.5 under Assumption 12.2: `V(W) − V(Ω⁻¹) ≥ 0` with `Q = E[ZX']`, `Ω = E[ZZ'e²]`. -/
theorem geff_theorem_13_5_assumption (h : Assumption122 P y X Z β) {W : Matrix l l ℝ}
    (hW : W.PosDef) :
    (sandwich (sigmaXZ P Z X) W (smatG P y X Z β) - ((sigmaXZ P Z X).transpose *
      (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹).PosSemidef :=
  theorem_13_5 _ h.base.rank h.omega_posDef hW

/-- Hansen, Theorem 13.5, corrected (corrections 1): for `W > 0`, `Ω > 0` and `Q` of full
column rank, `V(W) = (Q'Ω⁻¹Q)⁻¹` if and only if `Q'W = MQ'Ω⁻¹` for some nonsingular `k × k`
matrix `M`. (Hayashi's footnote 11; the nonsingularity of `M` follows from
`Q'WQ = M(Q'Ω⁻¹Q)`.) -/
theorem theorem_13_5_eq_iff (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k)
    {Om : Matrix l l ℝ} (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    sandwich Q W Om = (Qᵀ * Om⁻¹ * Q)⁻¹ ↔
      ∃ M : Matrix k k ℝ, M.det ≠ 0 ∧ Qᵀ * W = M * (Qᵀ * Om⁻¹) := by
  have hWt := gdist_transpose_eq hW
  have hQW := (gasy_QW_posDef hW hQ).det_pos.ne'
  have hG := (gasy_QW_posDef hOm.inv hQ).det_pos.ne'
  constructor
  · intro heff
    obtain ⟨C, hC⟩ := footnote_11_nec Q hQ hWt hQW hOm heff
    refine ⟨C, fun h0 => hQW ?_, hC⟩
    rw [hC, Matrix.mul_assoc, Matrix.det_mul, h0, zero_mul]
  · rintro ⟨M, -, hM⟩
    exact footnote_11_suff Q hWt hOm.det_pos.ne' (gdist_transpose_eq hOm) hQW hG hM

/-- Hansen, Theorem 13.5, corrected (corrections 1): `V(W) − V(Ω⁻¹)` is positive semidefinite,
and it is zero exactly when `Q'W = MQ'Ω⁻¹` for a nonsingular `M`; when that fails it is a nonzero
positive semidefinite matrix. -/
theorem theorem_13_5_corrected (Q : Matrix l k ℝ) (hQ : Q.rank = Fintype.card k)
    {Om : Matrix l l ℝ} (hOm : Om.PosDef) {W : Matrix l l ℝ} (hW : W.PosDef) :
    (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosSemidef ∧
      (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹ = 0 ↔
        ∃ M : Matrix k k ℝ, M.det ≠ 0 ∧ Qᵀ * W = M * (Qᵀ * Om⁻¹)) := by
  refine ⟨theorem_13_5 Q hQ hOm hW, ?_⟩
  rw [sub_eq_zero]
  exact theorem_13_5_eq_iff Q hQ hOm hW

/-- The overidentified design of the counterexample: `ℓ = 2`, `k = 1`, `Q = (1, 0)'`. -/
def geffQ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- `Q = (1, 0)'` has full column rank. -/
theorem geff_geffQ_rank : geffQ.rank = Fintype.card (Fin 1) := by
  rw [Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective]
  intro u v huv
  funext i
  have := congrFun huv 0
  fin_cases i
  simpa [geffQ, Matrix.mulVec, dotProduct] using this

/-- Hansen, Theorem 13.5, **printed claim refuted** (corrections 1): "the inequality `≥` can be
replaced with `>` if `W ≠ Ω⁻¹`" is false. With `ℓ = 2 > k = 1`, `Q = (1, 0)'`, `Ω = I`,
`W = 2I ≠ Ω⁻¹`, `V(W) − V(Ω⁻¹) = 0` is not positive definite. -/
theorem theorem_13_5_printed_false :
    ¬ ∀ (Q : Matrix (Fin 2) (Fin 1) ℝ) (Om W : Matrix (Fin 2) (Fin 2) ℝ),
      Q.rank = Fintype.card (Fin 1) → Om.PosDef → W.PosDef → W ≠ Om⁻¹ →
        (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosDef := by
  intro hcl
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hW : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := hI.smul (by norm_num)
  have hne : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [inv_one]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  have h := hcl geffQ 1 _ geff_geffQ_rank hI hW hne
  have hW' : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by rw [inv_one]
  rw [hW', geff_sandwich_smul _ _ _ (by norm_num), geff_sandwich_inv _ (by simp)
    (gasy_QW_posDef hI.inv geff_geffQ_rank).det_pos.ne', sub_self] at h
  have := h.dotProduct_mulVec_pos (x := fun _ => 1) (fun h0 => by simpa using congrFun h0 0)
  simp at this

/-- Hansen, Theorem 13.5, **printed claim refuted in the just-identified case** (corrections 1):
with `ℓ = k = 2`, `Q = Ω = I` and `W = diag(1, 2)` (not a multiple of `Ω⁻¹`),
`V(W) = V(Ω⁻¹)`. -/
theorem theorem_13_5_printed_false_just :
    ¬ ∀ (Q Om W : Matrix (Fin 2) (Fin 2) ℝ),
      Q.rank = Fintype.card (Fin 2) → Om.PosDef → W.PosDef → W ≠ Om⁻¹ →
        (sandwich Q W Om - (Qᵀ * Om⁻¹ * Q)⁻¹).PosDef := by
  intro hcl
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hW : (Matrix.diagonal ![(1 : ℝ), 2]).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hne : Matrix.diagonal ![(1 : ℝ), 2] ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [inv_one]
    intro h
    have := congrFun (congrFun h 1) 1
    norm_num at this
  have hr : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = Fintype.card (Fin 2) := Matrix.rank_one
  have h := hcl 1 1 _ hr hI hW hne
  rw [geff_just 1 _ 1 (by simp) hW.det_pos.ne' (by simp), sub_self] at h
  have := h.dotProduct_mulVec_pos (x := fun _ => 1) (fun h0 => by simpa using congrFun h0 0)
  simp at this

/-! ### Theorem 13.6 -/

/-- Hansen, **Theorem 13.6** (p. 420): under Assumption 12.2 and `E[e² | Z] = σ²`, 2SLS is
efficient GMM: `Ω = σ²E[ZZ']` (so the efficient weight `Ω⁻¹` is the 2SLS weight `E[ZZ']⁻¹` up
to scale), `V(E[ZZ']⁻¹) = (Q'Ω⁻¹Q)⁻¹`, and `√n(β̂_2sls − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_6 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    smatG P y X Z β = σ2 • sigmaXX P Z ∧
      sandwich (sigmaXZ P Z X) (sigmaXX P Z)⁻¹ (smatG P y X Z β) =
        ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  have heff := (prop_3_9_a_efficient (asy_gmmAssumptions h.base) (asy_assumption35 h) h37
    h.base.z_sq).1
  refine ⟨(asy_homoskedastic h h37).1, heff, ?_⟩
  rw [← heff]
  exact theorem_12_2 h

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimation of the efficient weight matrix and covariance estimation (Hansen §§13.10–13.13)

Hansen, *Econometrics* (2022), §§13.10–13.13, pp. 420–423. Notation as in `HANGMM.Asymptotics`.
For a preliminary estimator `β̃` the residuals are `ẽᵢ = Yᵢ − Xᵢ'β̃` and `g̃ᵢ = Ziẽᵢ`.

* (13.8): the uncentred estimator `Ω̂ = n⁻¹Σ g̃ᵢg̃ᵢ'` is Hayashi's `sHatG y X Z β̃`;
  (13.9): the centred estimator `Ω̂* = n⁻¹Σ(g̃ᵢ − ḡₙ)(g̃ᵢ − ḡₙ)'` (`omegaCen`) equals
  `Ω̂ − ḡₙḡₙ'` (`gwt_omegaCen_eq`); in the just-identified case `ḡₙ = 0` and the two coincide
  (`gwt_just_identified`).
* `ḡₙ(β̃) →p E[Ze] = 0` for consistent `β̃` (`gwt_gn_plim`), so both estimators are consistent for
  `Ω` (Exercise 13.3), and **Theorem 13.7** (`theorem_13_7`): the two-step GMM estimators with
  `Ŵ = Ω̂⁻¹` or `Ŵ = Ω̂*⁻¹` satisfy `√n(β̂ − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`; with the natural
  one-step estimator `β̃ = β̂_2sls` (`gwt_two_step_tsls`).
* (13.11): the efficient covariance matrix estimator `(Q̂'Ω̂⁻¹Q̂)⁻¹ →p (Q'Ω⁻¹Q)⁻¹` for any
  `Ω̂ →p Ω` (`eq_13_11`; (13.10) is `eq_13_10`).
* §13.13, clustered dependence: `Z'e = Σ_g Z_g'e_g` (`gwt_cluster_sum`), the representation
  `β̂_gmm − β = (X'ZWZ'X)⁻¹X'ZW Σ_g Z_g'e_g` (`gwt_cluster_error`), the cluster covariance
  estimator `Ŝ = Σ_g Z_g'ê_gê_g'Z_g` (13.13) (`clusterS`) is positive semidefinite
  (`gwt_clusterS_posSemidef`), and with the cluster-robust weight `W = Ŝ⁻¹` (13.15) the sandwich
  (13.12) reduces to `(X'ZŜ⁻¹Z'X)⁻¹` (`gwt_cluster_efficient`).
* Iterated GMM (§13.11) is an algorithm; its asymptotic distribution is that of Theorem 13.7 for
  each step, and the Hansen–Lee (2021) invariance is cited without proof: not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables

variable {Ω : Type*} [MeasurableSpace Ω] {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k]
  [DecidableEq l]

/-! ### The centred and uncentred estimators -/

/-- Hansen, (13.9), p. 420: the centred estimator `Ω̂* = n⁻¹Σ(g̃ᵢ − ḡₙ)(g̃ᵢ − ḡₙ)'` with
`g̃ᵢ = Zᵢ(Yᵢ − Xᵢ'β̃)` and `ḡₙ = n⁻¹Σ g̃ᵢ`. -/
noncomputable def omegaCen (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (βt : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix l l ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    ((y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω a - gnG y X Z n ω (βt n ω) a) *
      ((y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω b - gnG y X Z n ω (βt n ω) b)

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- The coordinates of the sample moments `ḡₙ(b) = n⁻¹Σ Zᵢ(Yᵢ − Xᵢ'b)`. -/
theorem gwt_gn_apply (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (b : EuclideanSpace ℝ k) (a : l) :
    gnG y X Z n ω b a =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (X t ω) b) * Z t ω a := by
  simp [gnG, gbarG, sampleMean, gmmG, olsErr, Finset.sum_apply]

/-- The scalar identity behind (13.9): `n⁻¹Σ(uₜ − ū)(vₜ − v̄) = n⁻¹Σ uₜvₜ − ūv̄`. -/
theorem gwt_centred_core (u v : ℕ → ℝ) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (u t - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, u s) *
        (v t - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v s) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, u t * v t -
        ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, u s) * ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, v s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨U, hU⟩ : ∃ U, U = ∑ s ∈ Finset.range n, u s := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ s ∈ Finset.range n, v s := ⟨_, rfl⟩
  rw [← hU, ← hV]
  have h1 : ∀ t, (u t - (n : ℝ)⁻¹ * U) * (v t - (n : ℝ)⁻¹ * V) =
      u t * v t - (n : ℝ)⁻¹ * V * u t - (n : ℝ)⁻¹ * U * v t + (n : ℝ)⁻¹ * U * ((n : ℝ)⁻¹ * V) :=
    fun t => by ring
  rw [Finset.sum_congr rfl fun t _ => h1 t]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hU, ← hV]
  field_simp
  ring

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- Hansen, (13.8)–(13.9), p. 420: `Ω̂* = Ω̂ − ḡₙḡₙ'`, with `Ω̂ = n⁻¹Σ g̃ᵢg̃ᵢ'` (Hayashi's
`sHatG`). -/
theorem gwt_omegaCen_eq (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (βt : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    omegaCen y X Z βt n ω = sHatG y X Z βt n ω -
      vecMulVec (gnG y X Z n ω (βt n ω)).ofLp (gnG y X Z n ω (βt n ω)).ofLp := by
  ext a b
  have h := gwt_centred_core (fun t => (y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω a)
    (fun t => (y t ω - inner ℝ (X t ω) (βt n ω)) * Z t ω b) n
  simp only [omegaCen, sHatG, Matrix.of_apply, Matrix.sub_apply, vecMulVec_apply,
    gwt_gn_apply]
  rw [h]
  congr 2
  exact Finset.sum_congr rfl fun t _ => by ring

omit [MeasurableSpace Ω] [DecidableEq k] [DecidableEq l] in
/-- `ḡₙ(b) = ḡₙ(β) − S_ZX(b − β)`. -/
theorem gwt_gn_sub (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (b : EuclideanSpace ℝ k) :
    gnG y X Z n ω b = gbarG y X Z β n ω - mulVecE (sxz Z X n ω) (b - β) := by
  rw [eq_3_4_2, eq_3_4_9 y X Z β n ω]
  ext a
  simp [mulVecE, Matrix.mulVec_sub]
  ring

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, p. 420: for a consistent `β̃`, `ḡₙ(β̃) →p E[Ze] = 0` under correct specification. -/
theorem gwt_gn_plim [IsProbabilityMeasure P] (h : Assumption121 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    TendstoInMeasure P (fun n ω => gnG y X Z n ω (βt n ω)) atTop (fun _ => 0) := by
  have hG := asy_gmmAssumptions h
  have h1 := gset_plim_gbar hG
  have hd : TendstoInMeasure P (fun n ω => βt n ω - β) atTop (fun _ => β - β) :=
    gasy_plim_sub hβ (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
  rw [sub_self] at hd
  have h2 := setup_plim_mulVecE (gset_plim_sxz hG) hd
  have h3 := gasy_plim_sub h1 h2
  have e1 : (fun n ω => gnG y X Z n ω (βt n ω)) =
      fun n ω => gbarG y X Z β n ω - mulVecE (sxz Z X n ω) (βt n ω - β) := by
    funext n ω
    exact gwt_gn_sub y X Z β n ω _
  have e2 : (fun _ : Ω => (0 : EuclideanSpace ℝ l)) =
      fun _ => 0 - mulVecE (sigmaXZ P Z X) 0 := by
    funext
    simp [mulVecE]
  rw [e1, e2]
  exact h3

omit [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.3 and p. 421: under Assumption 12.2, for any consistent `β̃` both the
uncentred (13.8) and the centred (13.9) estimators are consistent for `Ω`. -/
theorem gwt_omega_plim [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    PlimMat P (sHatG y X Z βt) (smatG P y X Z β) ∧
      PlimMat P (omegaCen y X Z βt) (smatG P y X Z β) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  obtain ⟨hst, herg⟩ := erg_randomSample h.base.sample
  have hS := prop_3_4 hy hX hZ hst herg (asy_assumption36 h) (asy_g_memLp_two h) hβ
  refine ⟨hS, fun a b => ?_⟩
  have hg := (modes_tendstoInMeasure_euclidean_iff.1 (gwt_gn_plim h.base hβ))
  have hab := cmt_plim_mul (hg a) (hg b)
  have h2 := gasy_plim_sub (hS a b) hab
  simp only [PiLp.zero_apply, mul_zero, sub_zero] at h2
  convert h2 using 2 with n
  funext ω
  rw [gwt_omegaCen_eq]
  rfl

omit [DecidableEq k] [DecidableEq l] in
/-- The sample moments at a measurable `β̃` are measurable. -/
theorem gwt_measurable_gn (hy : ∀ t, Measurable (y t)) (hX : ∀ t, Measurable (X t))
    (hZ : ∀ t, Measurable (Z t)) {βt : ℕ → Ω → EuclideanSpace ℝ k}
    (hβm : ∀ n, Measurable (βt n)) (n : ℕ) :
    Measurable fun ω => gnG y X Z n ω (βt n ω) := by
  have e : (fun ω => gnG y X Z n ω (βt n ω)) =
      fun ω => sxy y Z n ω - mulVecE (sxz Z X n ω) (βt n ω) := by
    funext ω
    exact eq_3_4_2 y X Z n ω _
  rw [e]
  exact (setup_measurable_sxy hy hZ n).sub
    (setup_measurable_mulVecE.comp ((gset_measurable_sxz hZ hX n).prodMk (hβm n)))

omit [DecidableEq k] [DecidableEq l] in
/-- The centred estimator is measurable. -/
theorem gwt_measurable_omegaCen (hy : ∀ t, Measurable (y t)) (hX : ∀ t, Measurable (X t))
    (hZ : ∀ t, Measurable (Z t)) {βt : ℕ → Ω → EuclideanSpace ℝ k}
    (hβm : ∀ n, Measurable (βt n)) (n : ℕ) : Measurable (omegaCen y X Z βt n) := by
  have e : omegaCen y X Z βt n = fun ω => sHatG y X Z βt n ω -
      vecMulVec (gnG y X Z n ω (βt n ω)).ofLp (gnG y X Z n ω (βt n ω)).ofLp := by
    funext ω
    exact gwt_omegaCen_eq y X Z βt n ω
  rw [e]
  have hg := gwt_measurable_gn hy hX hZ hβm n
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.sub_apply, vecMulVec_apply]
  exact (gestS_measurable hy hX hZ hβm n).eval_matrix.sub
    (((measurable_pi_apply a).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hg)).mul
      ((measurable_pi_apply b).comp ((PiLp.continuous_ofLp 2 _).measurable.comp hg)))

/-- Hansen, **Theorem 13.7** (p. 421): under Assumption 12.2 and `Ω > 0`, for any measurable
consistent preliminary estimator `β̃`, the two-step GMM estimators with `Ŵ = Ω̂⁻¹` (13.8) and
`Ŵ = Ω̂*⁻¹` (13.9) satisfy `√n(β̂_gmm − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem theorem_13_7 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβm : ∀ n, Measurable (βt n))
    (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (sHatG y X Z βt n ω)⁻¹) n ω - β)) atTop id (fun _ => P)
        (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (omegaCen y X Z βt n ω)⁻¹) n ω - β)) atTop id (fun _ => P)
        (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  obtain ⟨h1, h2⟩ := gwt_omega_plim h hβ
  have hd := h.omega_posDef.det_pos.ne'
  exact ⟨theorem_13_4 h (fun n => setup_measurable_inv.comp (gestS_measurable hy hX hZ hβm n))
      (cmt_plimMat_inv h1 hd),
    theorem_13_4 h (fun n => setup_measurable_inv.comp (gwt_measurable_omegaCen hy hX hZ hβm n))
      (cmt_plimMat_inv h2 hd)⟩

/-- Hansen, p. 420 and Theorem 13.7: the two-step estimator with the natural one-step estimator
`β̃ = β̂_2sls` (Hansen Chapter 12's `theorem_12_1`) is asymptotically efficient. -/
theorem gwt_two_step_tsls [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (gmmEst y X Z (fun n ω => (sHatG y X Z (tsls y X Z) n ω)⁻¹) n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0
          ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹) := by
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  exact (theorem_13_7 h (fun n => (homo3_measurable hy hX hZ n).1) (theorem_12_1 h.base)).1

omit [MeasurableSpace Ω] in
/-- Hansen, p. 421: when the model is just identified (`ℓ = k`) the first-step GMM estimator
solves `ḡₙ = 0`, so the centred and uncentred estimators are algebraically identical. -/
theorem gwt_just_identified {yy : ℕ → Ω → ℝ} {XX ZZ : ℕ → Ω → EuclideanSpace ℝ k}
    {What : ℕ → Ω → Matrix k k ℝ} (n : ℕ) (ω : Ω) (hA : (sxz ZZ XX n ω).det ≠ 0)
    (hW : (What n ω).det ≠ 0) :
    gnG yy XX ZZ n ω (gmmEst yy XX ZZ What n ω) = 0 ∧
      omegaCen yy XX ZZ (gmmEst yy XX ZZ What) n ω = sHatG yy XX ZZ (gmmEst yy XX ZZ What) n ω := by
  have h0 : gnG yy XX ZZ n ω (gmmEst yy XX ZZ What n ω) = 0 := by
    rw [eq_3_4_2, gmmEst, eq_3_4_4 _ _ hA hW]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]
  refine ⟨h0, ?_⟩
  rw [gwt_omegaCen_eq, h0]
  simp

/-- Hansen, (13.11), p. 422: the efficient covariance matrix estimator
`V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹ →p (Q'Ω⁻¹Q)⁻¹` for any `Ω̂ →p Ω` (computed from either (13.8) or (13.9), with
first-step or final residuals: `gwt_omega_plim`). -/
theorem eq_13_11 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β)) :
    PlimMat P (fun n ω => ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹)
      ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ :=
  (eq_3_5_14 (asy_gmmAssumptions h.base) (asy_assumption35 h) hS).2

/-! ### Clustered dependence (§13.13) -/

variable {m G : Type*} [Fintype m] [Fintype G] [DecidableEq G]

/-- The cluster-`g` part `e_g` of a vector `e` (zero outside cluster `g`), for a cluster label
`c : m → G`. -/
def clusterPart (c : m → G) (e : m → ℝ) (g : G) : m → ℝ :=
  fun i => if c i = g then e i else 0

omit [Fintype l] [DecidableEq l] in
/-- Hansen, §13.13, p. 422: `Z'e = Σ_g Z_g'e_g`. -/
theorem gwt_cluster_sum (Z : Matrix m l ℝ) (c : m → G) (e : m → ℝ) :
    Zᵀ *ᵥ e = ∑ g, Zᵀ *ᵥ clusterPart c e g := by
  rw [← Matrix.mulVec_sum]
  congr 1
  funext i
  simp [clusterPart, Finset.sum_apply]

omit [DecidableEq l] in
/-- Hansen, §13.13, p. 422: if `Y = Xβ + e` and `X'ZWZ'X` is nonsingular,
`β̂_gmm − β = (X'ZWZ'X)⁻¹X'ZW(Σ_g Z_g'e_g)`. -/
theorem gwt_cluster_error (Z : Matrix m l ℝ) (X : Matrix m k ℝ) (W : Matrix l l ℝ)
    (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (c : m → G) (β : k → ℝ) (e : m → ℝ) :
    gmmData Z X W (X *ᵥ β + e) - β =
      (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W) *ᵥ ∑ g, Zᵀ *ᵥ clusterPart c e g) := by
  have hu : IsUnit (Xᵀ * Z * W * Zᵀ * X).det := isUnit_iff_ne_zero.2 hQ
  have hQ1 : (Xᵀ * Z * W * Zᵀ * X)⁻¹ * (Xᵀ * Z * W * Zᵀ * X) = 1 :=
    Matrix.nonsing_inv_mul _ hu
  rw [← gwt_cluster_sum]
  simp only [gmmData, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hQ1, Matrix.one_mulVec, add_sub_cancel_left]

/-- Hansen, (13.13), p. 422: the cluster covariance estimator `Ŝ = Σ_g Z_g'ê_gê_g'Z_g`. -/
noncomputable def clusterS (Z : Matrix m l ℝ) (c : m → G) (ehat : m → ℝ) : Matrix l l ℝ :=
  ∑ g, vecMulVec (Zᵀ *ᵥ clusterPart c ehat g) (Zᵀ *ᵥ clusterPart c ehat g)

omit [Fintype l] [DecidableEq l] in
/-- `Ŝ` of (13.13) is positive semidefinite. -/
theorem gwt_clusterS_posSemidef [Finite l] (Z : Matrix m l ℝ) (c : m → G) (ehat : m → ℝ) :
    (clusterS Z c ehat).PosSemidef := by
  have := Fintype.ofFinite l
  exact Matrix.posSemidef_sum _ fun g _ => by
    simpa using Matrix.posSemidef_vecMulVec_self_star (Zᵀ *ᵥ clusterPart c ehat g)

/-- Hansen, (13.12) with the cluster-robust weight `W = Ŝ⁻¹` of (13.15), p. 423: the sandwich
`(X'ZWZ'X)⁻¹(X'ZWŜWZ'X)(X'ZWZ'X)⁻¹` reduces to `(X'ZŜ⁻¹Z'X)⁻¹`, the covariance estimator Hansen
gives for (13.15). -/
theorem gwt_cluster_efficient (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    {S : Matrix l l ℝ} (hS : S.det ≠ 0) (hQ : (Xᵀ * Z * S⁻¹ * Zᵀ * X).det ≠ 0) :
    sandwich (Zᵀ * X) S⁻¹ S = (Xᵀ * Z * S⁻¹ * Zᵀ * X)⁻¹ := by
  rw [glin_Q_eq] at hQ ⊢
  exact geff_sandwich_inv _ hS hQ

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Restricted GMM, constrained and multivariate regression (Hansen §§13.15–13.18)

Hansen, *Econometrics* (2022), §§13.15–13.18, pp. 424–427. Notation as in `HANGMM.Asymptotics`;
Hansen's restriction `R'β = c` has `R` a `k × q` matrix (Hayashi writes `Rδ = r`, `R` = Hansen's
`R'`). With `Q̂ = n⁻¹Σ ZᵢXᵢ'` and `Ĥ = Q̂'ŴQ̂`, the GMM criterion is
`J(β) = J(β̂) + n(β̂ − β)'Ĥ(β̂ − β)` (Hayashi's `galg_jStat_decomp`), so restricted GMM is
minimum distance (Hansen Chapter 8, `Hansen.RestrictedEstimation`) with weight `Ĥ` around
`β̂_gmm`. Hansen's data-form `X'ZWZ'X` is `n²Q̂'ŴQ̂`; minimum distance is invariant to this scale.

* (13.16), Exercise 13.6: the constrained estimator `β̂_cgmm = β̂ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹(R'β̂ − c)`
  (Chapter 8's `mdE β̂ Ĥ R c`; Hayashi's `rCoef`, `grest_rCoef_eq`) satisfies the constraint and
  minimises `J` over `R'β = c` (`exercise_13_6`).
* (13.17): `√n(β̂_cgmm − β) = (Iₖ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹R')√n(β̂_gmm − β)` (`eq_13_17`).
* **Theorem 13.9** (`theorem_13_9`, Exercise 13.8): `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with
  (13.18) `V_cgmm = V_β(Q'WQ)` (Chapter 8's `mdV`; `eq_13_18` writes it out).
* (13.19), Exercise 13.7: with `Ŵ = Ω̂⁻¹`, `β̂_cgmm = β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`,
  `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (`eq_13_19`); **Theorem 13.10** (`theorem_13_10`, Exercise 13.9): the limit
  is `N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)` (13.20); (13.21)–(13.22): the plug-in estimator with
  `Ω̃` from the constrained residuals is consistent (`eq_13_21`).
* **Theorem 13.11** (`theorem_13_11`): the nonlinearly constrained estimator (13.23), any
  measurable minimiser of `J` over `r(β) = 0`, under Assumption 8.3 and a positive semidefinite
  weight: `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with (13.18) at `R = ∂r(β)'/∂β` (Hansen Chapter 8's
  `theorem_8_10`); with `Ŵ = Ω̂⁻¹` it is (13.20) (`theorem_13_11_efficient`).
* §13.17 (`grest_constrained_regression`): with `Z = X` the GMM estimator is OLS and the efficient
  constrained GMM estimator is efficient minimum distance (weight `V̂_β⁻¹`, `V̂_β = Q̂⁻¹Ω̂Q̂'⁻¹`).
* §13.18, (13.24)–(13.26): multivariate regression is just identified, so unrestricted GMM is
  least squares for every weight (`grest_mvreg_ols`); with `W = (X̄'X̄)⁻¹` the restricted
  estimator is constrained least squares (`grest_mvreg_one_step`). The cross-reference "(13.15)"
  on p. 427 should be (13.16) (corrections).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.ExtremumEstimators
open Hayashi.LargeSampleTheory Hayashi.SingleEquationGMM Hansen.InstrumentalVariables
open Hansen.RestrictedEstimation Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l] [Fintype q]
  [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-! ### The algebra of restricted GMM -/

omit [DecidableEq l] in
/-- Hansen, (13.16): Hayashi's restricted GMM estimator `rCoef` (with Hayashi's `R` = Hansen's
`R'`) is the minimum distance estimator with weight `Ĥ = A'WA` around `β̂ = gmmCoef A W b`. -/
theorem grest_rCoef_eq (A : Matrix l k ℝ) (W : Matrix l l ℝ) (b : EuclideanSpace ℝ l)
    (R : Matrix k q ℝ) (c : q → ℝ) :
    rCoef A W b Rᵀ (toLp 2 c) = mdE (gmmCoef A W b) (Aᵀ * W * A) R c := by
  ext a
  simp [rCoef, mdE, mdCoef, mulVecE, Matrix.mulVec_sub, Matrix.mul_assoc]

omit [DecidableEq l] in
/-- Hansen, (13.16) and Exercise 13.6: for `W ≥ 0`, `Ĥ = A'WA` nonsingular and `R'Ĥ⁻¹R`
nonsingular, the constrained GMM estimator `β̂_cgmm = mdE β̂ Ĥ R c` satisfies `R'β̂_cgmm = c` and
minimises `J(β) = c'(b − Aβ)'W(b − Aβ)` (any `c' ≥ 0`, e.g. `n`) subject to `R'β = c`.
(Hayashi's Analytical Exercise 8(a), `exercise_3_8_a`.) -/
theorem exercise_13_6 {cJ : ℝ} (hcJ : 0 ≤ cJ) (A : Matrix l k ℝ) {W : Matrix l l ℝ}
    (hW : W.PosSemidef) (b : EuclideanSpace ℝ l) (R : Matrix k q ℝ) (c : q → ℝ)
    (hQ : (Aᵀ * W * A).det ≠ 0) (hH : (Rᵀ * (Aᵀ * W * A)⁻¹ * R).det ≠ 0) :
    Rᵀ *ᵥ ofLp (mdE (gmmCoef A W b) (Aᵀ * W * A) R c) = c ∧
      ∀ d : EuclideanSpace ℝ k, Rᵀ *ᵥ ofLp d = c →
        jStat cJ A W b (mdE (gmmCoef A W b) (Aᵀ * W * A) R c) ≤ jStat cJ A W b d := by
  have hH' : (Rᵀ * (Aᵀ * W * A)⁻¹ * Rᵀᵀ).det ≠ 0 := by rwa [Matrix.transpose_transpose]
  obtain ⟨h1, -, h3⟩ := exercise_3_8_a cJ hcJ A hW b Rᵀ (toLp 2 c) hQ hH'
  rw [grest_rCoef_eq] at h1 h3
  refine ⟨?_, fun d hd => h3 d ?_⟩
  · have := congrArg ofLp h1
    simpa [mulVecE] using this
  · ext i
    simpa [mulVecE] using congrFun hd i

omit [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, (13.17), p. 424: if `R'β = c`, then
`√n(β̂_cgmm − β) = (Iₖ − Ĥ⁻¹R(R'Ĥ⁻¹R)⁻¹R')√n(β̂_gmm − β)` (Chapter 8's `asy_mdE_sqrt`). -/
theorem eq_13_17 [Fintype q] [DecidableEq q] (nn : ℝ) (bh β : EuclideanSpace ℝ k)
    (H : Matrix k k ℝ) (R : Matrix k q ℝ) {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) :
    nn • (mdE bh H R c - β) = mulVecE (1 - H⁻¹ * R * (Rᵀ * H⁻¹ * R)⁻¹ * Rᵀ) (nn • (bh - β)) :=
  asy_mdE_sqrt nn bh β H R hβ

omit [DecidableEq l] in
/-- Hansen, (13.18), p. 424, written out: Chapter 8's `V_β(W)` at `W = Q'WQ` is
`V_β − (Q'WQ)⁻¹R(R'(Q'WQ)⁻¹R)⁻¹R'V_β − V_βR(R'(Q'WQ)⁻¹R)⁻¹R'(Q'WQ)⁻¹ +
(Q'WQ)⁻¹R(R'(Q'WQ)⁻¹R)⁻¹R'V_βR(R'(Q'WQ)⁻¹R)⁻¹R'(Q'WQ)⁻¹`. -/
theorem eq_13_18 (V : Matrix k k ℝ) (Q : Matrix l k ℝ) (W : Matrix l l ℝ) (R : Matrix k q ℝ) :
    mdV V (Qᵀ * W * Q) R = V - (Qᵀ * W * Q)⁻¹ * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * V -
      V * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * (Qᵀ * W * Q)⁻¹ +
      (Qᵀ * W * Q)⁻¹ * R * (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * V * R *
        (Rᵀ * (Qᵀ * W * Q)⁻¹ * R)⁻¹ * Rᵀ * (Qᵀ * W * Q)⁻¹ :=
  rfl

omit [Fintype l] [DecidableEq l] in
/-- Hansen, (13.19) and Exercise 13.7: with `Ĥ = Q̂'Ω̂⁻¹Q̂` nonsingular and `V̂_β = Ĥ⁻¹`, the
constrained estimator is `β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`, the efficient minimum distance formula
(8.25). -/
theorem eq_13_19 (bh : EuclideanSpace ℝ k) {H : Matrix k k ℝ} (hH : H.det ≠ 0)
    (R : Matrix k q ℝ) (c : q → ℝ) :
    mdE bh H R c = toLp 2 (ofLp bh - (H⁻¹ * R * (Rᵀ * H⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ ofLp bh - c)) := by
  have hHi : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.2 hH).ringInverse.ne_zero
  have e : H = H⁻¹⁻¹ := (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hH)).symm
  conv_lhs => rw [e]
  exact eq_8_25 bh hHi R c

/-! ### Theorems 13.9 and 13.10 -/

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

omit [Fintype q] [DecidableEq q] [DecidableEq k] [DecidableEq l] in
/-- Under Assumption 12.1, for `Ŵ →p W > 0` (measurable), `Ĥ = Q̂'ŴQ̂` satisfies Chapter 8's
Assumption 8.2 with limit `Q'WQ`. -/
theorem grest_assumption82 [IsProbabilityMeasure P] (h : Assumption121 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) :
    Assumption82 P (fun n ω => (sxz Z X n ω).transpose * What n ω * sxz Z X n ω)
      ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X) := by
  classical
  obtain ⟨-, hX, hZ⟩ := asy_meas h.sample
  refine ⟨gasy_plim_Q (gset_plim_sxz (asy_gmmAssumptions h)) hW, gdist_QWQ_posDef h hWpd,
    fun n => ?_⟩
  have hA := gset_measurable_sxz hZ hX n
  have hAt : Measurable fun ω => (sxz Z X n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hA.eval_matrix
  exact setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) hA

omit [DecidableEq l] in
/-- Hansen, **Theorem 13.9** (p. 424) and Exercise 13.8: under Assumption 12.2 and the linear
restriction `R'β = c` with `R` of rank `q` (Chapter 8's Assumption 8.1; Hansen cites Assumption
8.3, which a linear `r` of rank `q` satisfies), for `Ŵ →p W > 0` the constrained GMM estimator
(13.16) has `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with (13.18) `V_cgmm = V_β(Q'WQ)`. -/
theorem theorem_13_9 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z What n ω)
        ((sxz Z X n ω).transpose * What n ω * sxz Z X n ω) R c - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (sandwich (sigmaXZ P Z X) W (smatG P y X Z β))
        ((sigmaXZ P Z X).transpose * W * sigmaXZ P Z X) R)) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  exact md_asymptotic (gdist_vbeta_posDef h hWpd).posSemidef (theorem_13_3 h hWm hW hWpd).2
    (fun n => (gset_measurable_gmmEst hy hX hZ hWm n).aemeasurable)
    (grest_assumption82 h.base hWm hW hWpd) h81

omit [Fintype q] [DecidableEq q] in
/-- `Q'Ω⁻¹Q = V_β⁻¹` for `V_β = (Q'Ω⁻¹Q)⁻¹`. -/
theorem grest_inv_inv {H : Matrix k k ℝ} (hH : H.det ≠ 0) : H = (H⁻¹)⁻¹ :=
  (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hH)).symm

/-- Hansen, **Theorem 13.10** (p. 425) and Exercise 13.9: under Assumption 12.2, `R'β = c`
(rank `q`) and `Ω̂ →p Ω` (measurable), the efficient constrained GMM estimator (13.19)
(`Ŵ = Ω̂⁻¹`) has `√n(β̂_cgmm − β) →d N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)` (13.20) with
`V_β = (Q'Ω⁻¹Q)⁻¹` (Chapter 8's `emdV`; `mdV V V⁻¹ R = emdV V R` is `exercise_8_14`). -/
theorem theorem_13_10 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hSm : ∀ n, Measurable (Shat n))
    (hS : PlimMat P Shat (smatG P y X Z β)) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z
        (fun n ω => (Shat n ω)⁻¹) n ω)
        ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω) R c - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ *
        sigmaXZ P Z X)⁻¹ R)) := by
  have hOi := h.omega_posDef.inv
  have hG := gdist_QWQ_posDef h.base hOi
  have hWp : PlimMat P (fun n ω => (Shat n ω)⁻¹) (smatG P y X Z β)⁻¹ :=
    cmt_plimMat_inv hS h.omega_posDef.det_pos.ne'
  have h9 := theorem_13_9 h (fun n => setup_measurable_inv.comp (hSm n)) hWp hOi h81
  have hV := hG.inv
  have hRV : (Rᵀ * ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ *
      sigmaXZ P Z X)⁻¹ * R).det ≠ 0 := (md_RWR_posDef hV h81.rank).det_pos.ne'
  rw [geff_sandwich_inv _ h.omega_posDef.det_pos.ne' hG.det_pos.ne',
    grest_inv_inv hG.det_pos.ne', ← grest_inv_inv hG.det_pos.ne'] at h9
  have e := exercise_8_14 hV.det_pos.ne' R hRV
  rw [← grest_inv_inv hG.det_pos.ne'] at e
  rwa [e] at h9

/-- Hansen, (13.21)–(13.22), p. 425: with `Ω̃` from the residuals of any consistent (e.g. the
constrained) estimator `β̃` (uncentred (13.22) or centred), `Ṽ_β = (Q̂'Ω̃⁻¹Q̂)⁻¹ →p V_β` and
`V̂_cgmm = Ṽ_β − Ṽ_βR(R'Ṽ_βR)⁻¹R'Ṽ_β →p V_cgmm` of (13.20). -/
theorem eq_13_21 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β))
    {R : Matrix k q ℝ} (hR : R.rank = Fintype.card q) :
    PlimMat P (fun n ω => emdV ((sxz Z X n ω).transpose * (sHatG y X Z βt n ω)⁻¹ *
        sxz Z X n ω)⁻¹ R)
      (emdV ((sigmaXZ P Z X).transpose * (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ R) := by
  have hV := (gdist_QWQ_posDef h.base h.omega_posDef.inv).inv
  exact eq_8_35 (eq_13_11 h (gwt_omega_plim h hβ).1) R (md_RWR_posDef hV hR).det_pos.ne'

/-! ### Theorem 13.11: nonlinear restrictions -/

omit [Fintype l] [DecidableEq l] [DecidableEq k] [Fintype k] in
/-- Transfer of a limit law for random vectors: if `U →d ν`, `V = U` on events `Gₙ` with
`P[Gₙᶜ] → 0`, then `V →d ν`. -/
theorem grest_tendsto_of_eqOn {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] {ν : Measure E}
    [IsProbabilityMeasure ν]
    {U V : ℕ → Ω → E} (hU : TendstoInDistribution U atTop id (fun _ => P) ν) (G : ℕ → Set Ω)
    (hG : Tendsto (fun n => P (G n)ᶜ) atTop (𝓝 0)) (heq : ∀ n, ∀ ω ∈ G n, V n ω = U n ω)
    (hV : ∀ n, AEMeasurable (V n) P) : TendstoInDistribution V atTop id (fun _ => P) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub V id hU ?_ hV
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  intro hωG
  change ε ≤ dist ((V - U) n ω) ((0 : ℕ → Ω → E) n ω) at hω
  simp [heq n ω hωG] at hω
  linarith

variable {p r : ℕ} {Yp : ℕ → Ω → ℝ} {Xp : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
  {Zp : ℕ → Ω → EuclideanSpace ℝ l} {βp : EuclideanSpace ℝ (Fin p)}

omit [MeasurableSpace Ω] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- The GMM criterion is Hayashi's `jStat` at the sample moments. -/
theorem grest_gmmJ_eq (What : ℕ → Ω → Matrix l l ℝ) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ (Fin p)) :
    gmmJ Yp Xp Zp What n ω d = jStat n (sxz Zp Xp n ω) (What n ω) (sxy Yp Zp n ω) d := by
  simp only [gmmJ, jStat, eq_3_4_2]

omit [DecidableEq l] in
/-- Hansen, **Theorem 13.11** (p. 426): under Assumption 12.2 and Assumption 8.3 for `r` (with
derivatives `Dr`, `R = ∂r(β)'/∂β`), for a measurable weight `Ŵ →p W > 0` that is positive
semidefinite in every sample, every measurable minimiser `β̂_cgmm` of the GMM criterion `J`
subject to `r(β) = 0` (13.23) has `√n(β̂_cgmm − β) →d N(0, V_cgmm)` with `V_cgmm` of (13.18).
(Hansen Chapter 8's `theorem_8_10` applied to `β̂ = β̂_gmm` and `Ĥ = Q̂'ŴQ̂`, since
`J(β) = J(β̂) + n(β̂ − β)'Ĥ(β̂ − β)` when `Ĥ` is nonsingular, an event of probability tending to
one.) -/
theorem theorem_13_11 [NeZero p] [IsProbabilityMeasure P] (h : Assumption122 P Yp Xp Zp βp)
    {What : ℕ → Ω → Matrix l l ℝ} (hWm : ∀ n, Measurable (What n)) {W : Matrix l l ℝ}
    (hW : PlimMat P What W) (hWpd : W.PosDef) (hWpsd : ∀ n ω, (What n ω).PosSemidef)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp βp)) {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hβtm : ∀ n, Measurable (βt n))
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      gmmJ Yp Xp Zp What n ω (βt n ω) ≤ gmmJ Yp Xp Zp What n ω θ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - βp)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (sandwich (sigmaXZ P Zp Xp) W (smatG P Yp Xp Zp βp))
        ((sigmaXZ P Zp Xp).transpose * W * sigmaXZ P Zp Xp) (gm_jacobian (Dr (ofLp βp)))ᵀ)) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have h82 := grest_assumption82 h.base hWm hW hWpd
  set H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω => (sxz Zp Xp n ω).transpose * What n ω * sxz Zp Xp n ω with hHdef
  have hHm : ∀ n, Measurable (H n) := h82.meas
  -- the good events
  set Gd : ℕ → Set Ω := fun n => {ω | (H n ω).det ≠ 0} with hGd
  have hGm : ∀ n, MeasurableSet (Gd n) := fun n =>
    ((continuous_id.matrix_det).measurable.comp (hHm n)) (measurableSet_singleton 0).compl
  have hGc : Tendsto (fun n => P (Gd n)ᶜ) atTop (𝓝 0) := by
    have := review_3_4_5 (gset_plim_sxz (asy_gmmAssumptions h.base)) hW
      (gdist_QWQ_posDef h.base hWpd).det_pos.ne'
    refine this.congr fun n => ?_
    congr 1
    ext ω
    simp [hGd, H]
  -- the modified unrestricted estimator
  set bh : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω => if (H n ω).det ≠ 0 then gmmEst Yp Xp Zp What n ω else βt n ω with hbh
  have hbm : ∀ n, Measurable (bh n) := fun n =>
    Measurable.ite (hGm n) (gset_measurable_gmmEst hy hX hZ hWm n) (hβtm n)
  have hclt := grest_tendsto_of_eqOn (V := fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - βp))
    (theorem_13_3 h hWm hW hWpd).2 Gd hGc
    (fun n ω hω => by
      have hω' : (H n ω).det ≠ 0 := hω
      simp [hbh, hω'])
    (fun n => (((hbm n).sub measurable_const).const_smul (√(n : ℝ))).aemeasurable)
  have hHs : ∀ n ω, (H n ω)ᵀ = H n ω := fun n ω => by
    have := (hWpsd n ω).isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    simp only [hHdef, Matrix.transpose_mul, Matrix.transpose_transpose, this, Matrix.mul_assoc]
  have hHpsd : ∀ n ω, (H n ω).PosSemidef := fun n ω => by
    have := (hWpsd n ω).conjTranspose_mul_mul_same (sxz Zp Xp n ω)
    simpa [hHdef, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  refine theorem_8_10 (gdist_vbeta_posDef h hWpd).posSemidef hclt
    (fun n => (hbm n).aemeasurable) h82 hHs h83 (fun n => (hβtm n).aemeasurable)
    fun n ω => ⟨(hmin n ω).1, fun θ hθ => ?_⟩
  by_cases hg : (H n ω).det ≠ 0
  · -- on the good event the criterion is `J(β̂) + n(β̂ − θ)'Ĥ(β̂ − θ)`
    have hb : bh n ω = gmmEst Yp Xp Zp What n ω := by simp [hbh, hg]
    have hn : (n : ℝ) ≠ 0 := by
      rintro hn0
      have hn0' : n = 0 := by exact_mod_cast hn0
      subst hn0'
      apply hg
      simp [hHdef, sxz, sampleMeanMat]
    have hn' : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
    have hWs : (What n ω).transpose = What n ω := by
      have := (hWpsd n ω).isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hJ := (hmin n ω).2 θ hθ
    rw [grest_gmmJ_eq, grest_gmmJ_eq, galg_jStat_decomp _ _ _ hWs hg,
      galg_jStat_decomp _ _ _ hWs hg (d := θ)] at hJ
    have e1 := (mul_le_mul_iff_of_pos_left hn').1 ((add_le_add_iff_left _).1 hJ)
    rw [galg_inner_eq, galg_inner_eq] at e1
    rw [hb]
    exact e1
  · -- off the good event `β̂ := β̃`, so the left side is zero
    have hb : bh n ω = βt n ω := by simp [hbh, hg]
    rw [hb, sub_self]
    simpa using (hHpsd n ω).dotProduct_mulVec_nonneg (ofLp (βt n ω - θ))

/-- Hansen, Theorem 13.11 with `Ŵ = Ω̂⁻¹` (p. 426): `V_cgmm` is (13.20) with
`R = ∂r(β)'/∂β`. -/
theorem theorem_13_11_efficient [NeZero p] [IsProbabilityMeasure P]
    (h : Assumption122 P Yp Xp Zp βp) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hSm : ∀ n, Measurable (Shat n)) (hS : PlimMat P Shat (smatG P Yp Xp Zp βp))
    (hSpsd : ∀ n ω, (Shat n ω).PosSemidef)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp βp)) {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hβtm : ∀ n, Measurable (βt n))
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      gmmJ Yp Xp Zp (fun n ω => (Shat n ω)⁻¹) n ω (βt n ω) ≤
        gmmJ Yp Xp Zp (fun n ω => (Shat n ω)⁻¹) n ω θ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - βp)) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV ((sigmaXZ P Zp Xp).transpose * (smatG P Yp Xp Zp βp)⁻¹ *
        sigmaXZ P Zp Xp)⁻¹ (gm_jacobian (Dr (ofLp βp)))ᵀ)) := by
  have hOi := h.omega_posDef.inv
  have hG := gdist_QWQ_posDef h.base hOi
  have hV := hG.inv
  have hR : (gm_jacobian (Dr (ofLp βp)))ᵀ.rank = Fintype.card (Fin r) := by
    rw [Matrix.rank_transpose, Fintype.card_fin]
    exact h83.rank
  have hRV := (md_RWR_posDef hV hR).det_pos.ne'
  have h11 := theorem_13_11 h (fun n => setup_measurable_inv.comp (hSm n))
    (cmt_plimMat_inv hS h.omega_posDef.det_pos.ne') hOi (fun n ω => (hSpsd n ω).inv) h83 hβtm
    hmin
  rw [geff_sandwich_inv _ h.omega_posDef.det_pos.ne' hG.det_pos.ne',
    grest_inv_inv hG.det_pos.ne', ← grest_inv_inv hG.det_pos.ne'] at h11
  have e := exercise_8_14 hV.det_pos.ne' _ hRV
  rw [← grest_inv_inv hG.det_pos.ne'] at e
  rwa [e] at h11

/-! ### §§13.17–13.18: constrained and multivariate regression -/

omit [Fintype l] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, §13.17, p. 426: in the projection model (`Z = X`, just identified) the GMM estimator is
least squares for every nonsingular `W`, and the efficient constrained GMM estimator, whose weight
is `Ĥ = Q̂'Ω̂⁻¹Q̂ = V̂_β⁻¹` with `V̂_β = Q̂⁻¹Ω̂Q̂'⁻¹`, is efficient minimum distance. -/
theorem grest_constrained_regression {m : Type*} [Fintype m] (X : Matrix m k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {W : Matrix k k ℝ} (hW : W.det ≠ 0) (Y : m → ℝ)
    {Qh Om : Matrix k k ℝ} (hQh : Qh.det ≠ 0) (hOm : Om.det ≠ 0) :
    gmmData X X W Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧
      Qhᵀ * Om⁻¹ * Qh = (Qh⁻¹ * Om * Qhᵀ⁻¹)⁻¹ := by
  refine ⟨glin_just X X hX hW Y, ?_⟩
  have hQu : IsUnit Qh.det := isUnit_iff_ne_zero.2 hQh
  have hQt : IsUnit Qhᵀ.det := by rwa [Matrix.det_transpose]
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hQt,
    Matrix.nonsing_inv_nonsing_inv _ hQu, Matrix.mul_assoc]

omit [Fintype l] [DecidableEq l] [Fintype q] [DecidableEq q] in
/-- Hansen, (13.24)–(13.25), p. 426: the multivariate regression moment conditions
`E[X̄'(Y − X̄β)] = 0` are just identified (`k` moments, `k` parameters), so for every nonsingular
weight `W` the GMM estimator solves `X̄'(Y − X̄β̂) = 0` and equals multivariate least squares
`(X̄'X̄)⁻¹X̄'Y` (here `X̄` is the stacked `nm × k` regressor matrix). -/
theorem grest_mvreg_ols {m : Type*} [Fintype m] (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    {W : Matrix k k ℝ} (hW : W.det ≠ 0) (Y : m → ℝ) :
    gmmData X X W Y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧ Xᵀ *ᵥ (Y - X *ᵥ gmmData X X W Y) = 0 := by
  have h := glin_just X X hX hW Y
  refine ⟨h, ?_⟩
  rw [h]
  exact (mme_ols X hX Y _).2 rfl

omit [Fintype l] [DecidableEq l] in
/-- Hansen, (13.26), p. 427: in multivariate regression the restricted GMM estimator is
`β̂_ols − (X̄'X̄WX̄'X̄)⁻¹R(R'(X̄'X̄WX̄'X̄)⁻¹R)⁻¹(R'β̂_ols − c)`, which depends on `W`; with the
one-step weight `W = (X̄'X̄)⁻¹` it is constrained least squares
`β̂_ols − (X̄'X̄)⁻¹R(R'(X̄'X̄)⁻¹R)⁻¹(R'β̂_ols − c)`. -/
theorem grest_mvreg_one_step {m : Type*} [Fintype m] (X : Matrix m k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (b : k → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    mdCoef b ((Xᵀ * X)ᵀ * (Xᵀ * X)⁻¹ * (Xᵀ * X)) R c = mdCoef b (Xᵀ * X) R c := by
  have hu : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.2 hX
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Distance, overidentification, subset and endogeneity tests (Hansen §§13.19–13.24)

Hansen, *Econometrics* (2022), §§13.19–13.24 and §13.28, pp. 427–431 and 435–436. Notation as in
`HANGMM.Asymptotics`. These are corollaries of Hayashi's Propositions 3.6–3.8
(`Hayashi.SingleEquationGMM`) through Hansen Chapter 12's bridges.

* §13.19: the GMM distance statistic `D = J̃(β̃_cgmm) − Ĵ(β̂_gmm)` for `R'β = c` with the same
  `Ω̂` in both criteria is Hayashi's `lrGMM` (`distStat`). **Theorem 13.13** (`theorem_13_13`):
  `D ≥ 0`, and `D` equals the Wald statistic with `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (Hayashi's
  `prop_3_8_c`). **Theorem 13.12** (`theorem_13_12`, proof §13.28): `D →d χ²_q` and the test has
  asymptotic size `α`, for linear hypotheses with `Ω̃ = Ω̂` (Hayashi's `prop_3_8_a_linear`).
* §13.20: the continuously-updated criterion (`cuJ`).
* **Theorem 13.14** (`theorem_13_14`, Exercise 13.13): Hansen's `J = J(β̂_gmm) →d χ²_{ℓ−k}`, with
  asymptotic size `α` (Hayashi's `prop_3_6`).
* **Theorem 13.15** (`theorem_13_15`, proof §13.28): the subset statistic `C = Ĵ − J̃`, `J̃` from
  the instruments `Z_a = R'Z`, has `C →d χ²_{ℓ_b}` (Hayashi's `prop_3_7`); if `Z_a` just identifies
  `β` then `J̃ = 0` and `C = Ĵ` (`gtst_C_just`).
* **Theorems 13.16–13.17** (`theorem_13_16`, `theorem_13_17`): the endogeneity tests are subset
  tests with the suspect regressors added to the instruments. Hansen's rank condition
  "`E[Z₂Y₂']` has full rank `k₂`" does not give the rank condition `rank E[Z_aX'] = k` that the
  proof uses (`gtst_endog_rank_printed`; corrections); the theorems are stated with the latter.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.HypothesisTesting

variable {Ω : Type*} [MeasurableSpace Ω] {k l q : Type*} [Fintype k] [Fintype l] [Fintype q]
  [DecidableEq k] [DecidableEq l] [DecidableEq q]

/-! ### The distance test -/

/-- Hansen, §13.19, p. 428: the GMM distance statistic `D = J̃(β̃_cgmm) − Ĵ(β̂_gmm)` for the
hypothesis `R'β = c`, with the same efficient weight `Ω̂⁻¹` in both criteria (Hayashi's `lrGMM`
with Hayashi's `R` = Hansen's `R'`); the constrained estimator is (13.16)/(13.19)
(`grest_rCoef_eq`, `exercise_13_6`). -/
noncomputable def distStat (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix l l ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  lrGMM y X Z Shat Rᵀ (toLp 2 c) n ω

omit [MeasurableSpace Ω] in
/-- Hansen, **Theorem 13.13** (p. 428): if `Ω̃ = Ω̂` (with `Ω̂⁻¹ ≥ 0` and the relevant matrices
nonsingular) then `D ≥ 0`, and for the linear hypothesis `R'β = c`, `D` equals the Wald statistic
`n(R'β̂ − c)'(R'V̂_βR)⁻¹(R'β̂ − c)` with `V̂_β = (Q̂'Ω̂⁻¹Q̂)⁻¹` (13.11) (Hayashi's
`prop_3_8_c`). -/
theorem theorem_13_13 (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (Shat : ℕ → Ω → Matrix l l ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) (n : ℕ) (ω : Ω) (hSt : (Shat n ω).transpose = Shat n ω)
    (hSpsd : ((Shat n ω)⁻¹).PosSemidef)
    (hQ : ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω).det ≠ 0)
    (hH : (Rᵀ * ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹ * R).det ≠ 0) :
    0 ≤ distStat y X Z Shat R c n ω ∧
      distStat y X Z Shat R c n ω = waldLin Rᵀ (toLp 2 c)
        (gmmEst y X Z (fun n ω => (Shat n ω)⁻¹))
        (fun n ω => ((sxz Z X n ω).transpose * (Shat n ω)⁻¹ * sxz Z X n ω)⁻¹) n ω := by
  refine ⟨?_, ?_⟩
  · simp only [distStat, lrGMM, lrStat, sub_nonneg]
    exact eq_3_4_8 (Nat.cast_nonneg n) _ hSpsd hQ _ _
  · exact prop_3_8_c y X Z Shat Rᵀ (toLp 2 c) n ω hSt hQ (by rwa [Matrix.transpose_transpose])

/-- Hansen, p. 428: the general form of `D ≥ 0` when `Ω̃ = Ω̂`: a constrained minimum of a
criterion is never below its unconstrained minimum. -/
theorem gtst_dist_nonneg {B : Type*} (J : B → ℝ) {βh βt : B} (hmin : IsGMMEst J βh) :
    0 ≤ J βt - J βh :=
  sub_nonneg.2 (hmin βt)

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {X : ℕ → Ω → EuclideanSpace ℝ k}
  {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, **Theorem 13.12** (p. 428) and its proof in §13.28, (13.25)–(13.28): under
Assumption 12.2 and `H₀ : R'β = c` (rank `q`), with a measurable symmetric `Ω̂ →p Ω` used in
both criteria, `D →d χ²_q`, `P[D > c'] → 1 − G_q(c')`, and the test "reject if `D > c'`" with
`α = 1 − G_q(c')` has asymptotic size `α` (Hayashi's `prop_3_8_a_linear`). -/
theorem theorem_13_12 [Nonempty q] [IsProbabilityMeasure (chiSq (Fintype.card q))]
    [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n))
    (hSt : ∀ n ω, (Shat n ω).transpose = Shat n ω) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Hansen.RestrictedEstimation.Assumption81 R β c) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    TendstoInDistribution (distStat y X Z Shat R c) atTop id (fun _ => P)
        (chiSq (Fintype.card q)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card q))) (1 - α) <
        distStat y X Z Shat R c n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card q := Fintype.card_pos
  have hR : Rᵀ.rank = Fintype.card q := by rw [Matrix.rank_transpose]; exact h81.rank
  have h0 : mulVecE Rᵀ β = toLp 2 c := by
    ext i
    simpa [mulVecE] using congrFun h81.constraint i
  have hD := prop_3_8_a_linear (asy_gmmAssumptions h.base) (asy_assumption35 h) hS hSm hSt Rᵀ
    hR (toLp 2 c) h0
  refine ⟨hD, ?_⟩
  have h1 := ttest_chiSq_tail hm hD (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-! ### Continuously-updated GMM -/

/-- Hansen, §13.20, p. 429: the continuously-updated criterion
`J(β) = n ḡₙ(β)'(n⁻¹Σ gᵢ(β)gᵢ(β)')⁻¹ḡₙ(β)`; the CU-GMM estimator minimises it. -/
noncomputable def cuJ (y : ℕ → Ω → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ k)
    (Z : ℕ → Ω → EuclideanSpace ℝ l) (n : ℕ) (ω : Ω) (b : EuclideanSpace ℝ k) : ℝ :=
  gmmJ y X Z (fun n ω => (sHatG y X Z (fun _ _ => b) n ω)⁻¹) n ω b

/-! ### The overidentification test -/

/-- Hansen, **Theorem 13.14** (p. 429) and Exercise 13.13: under Assumption 12.2 with `ℓ > k`
and a measurable `Ω̂ →p Ω`, Hansen's statistic `J = n ḡₙ(β̂)'Ω̂⁻¹ḡₙ(β̂)`, `β̂` the efficient GMM
estimator with weight `Ω̂⁻¹`, satisfies `J →d χ²_{ℓ−k}`, and the test "reject if `J > c`",
`α = 1 − G_{ℓ−k}(c)`, has asymptotic size `α` (Hayashi's `prop_3_6`). -/
theorem theorem_13_14 [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card k))]
    (hlk : Fintype.card k < Fintype.card l) [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) {Shat : ℕ → Ω → Matrix l l ℝ}
    (hS : PlimMat P Shat (smatG P y X Z β)) (hSm : ∀ n, Measurable (Shat n)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (jHansen y X Z Shat Shat) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card k)) ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α) <
          jHansen y X Z Shat Shat n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card k := Nat.sub_pos_of_lt hlk
  have hJ := prop_3_6 hlk (asy_gmmAssumptions h.base) (asy_assumption35 h) hS hSm
  refine ⟨hJ, ?_⟩
  have h1 := ttest_chiSq_tail hm hJ
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card k))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-! ### Subset overidentification and endogeneity tests -/

/-- Hansen, **Theorem 13.15** (p. 430) and its proof in §13.28: partition the instruments by a
selector `R` (`ℓ × ℓ_a`, rank `ℓ_a < ℓ`) with `Z_a = R'Z` and `E[Z_aX'] = R'Q` of rank `k`. Under
Assumption 12.2, with `Ω̂ →p Ω` and `Ω̃ →p R'ΩR` (measurable; e.g. (13.8) for each instrument
set), `C = Ĵ − J̃ →d χ²_{ℓ_b}`, `ℓ_b = ℓ − ℓ_a`, and the test has asymptotic size `α` (Hayashi's
`prop_3_7`). -/
theorem theorem_13_15 {la : Type*} [Fintype la] [DecidableEq la]
    [IsProbabilityMeasure (chiSq (Fintype.card l - Fintype.card la))]
    (hK : Fintype.card la < Fintype.card l) [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) (R : Matrix l la ℝ) (hR : R.rank = Fintype.card la)
    (hRQ : (R.transpose * sigmaXZ P Z X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix l l ℝ} (hS : PlimMat P Shat (smatG P y X Z β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil (R.transpose * smatG P y X Z β * R))
    (hStm : ∀ n, Measurable (Stil n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (cStat y X Z R Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card l - Fintype.card la)) ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card l - Fintype.card la))) (1 - α) <
          cStat y X Z R Shat Stil n ω}) atTop (𝓝 α) := by
  have hm : 0 < Fintype.card l - Fintype.card la := Nat.sub_pos_of_lt hK
  have hC := prop_3_7 hK (asy_gmmAssumptions h.base) (asy_assumption35 h) R hR hRQ hS hSm hSt
    hStm
  refine ⟨hC, ?_⟩
  have h1 := ttest_chiSq_tail hm hC
    (quantile (cdf (chiSq (Fintype.card l - Fintype.card la))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

omit [MeasurableSpace Ω] in
/-- Hansen, p. 430: if the smaller instrument set `Z_a` just identifies `β` (`ℓ_a = k`) then
`J̃ = 0` and `C = Ĵ` is the overidentification statistic (Hayashi's `review_3_6_4`). -/
theorem gtst_C_just {la : Type*} [Fintype la] [DecidableEq la] (R : Matrix l la ℝ)
    (Shat : ℕ → Ω → Matrix l l ℝ) (Stil : ℕ → Ω → Matrix la la ℝ) (n : ℕ) (ω : Ω)
    (hKL : Fintype.card la = Fintype.card k)
    (hQ₁ : ((R.transpose * sxz Z X n ω).transpose * (Stil n ω)⁻¹ *
      (R.transpose * sxz Z X n ω)).det ≠ 0) :
    jHansen y X (xTrans R.transpose Z) Stil Stil n ω = 0 ∧
      cStat y X Z R Shat Stil n ω = jHansen y X Z Shat Shat n ω :=
  review_3_6_4 y X Z R Shat Stil n ω hKL hQ₁

/-- The selector of the first block of an instrument vector indexed by `la ⊕ lb`: `Z_a = R'Z`. -/
def selA (la lb : Type*) [DecidableEq la] [DecidableEq lb] : Matrix (la ⊕ lb) la ℝ :=
  fun i j => if i = Sum.inl j then 1 else 0

omit [Fintype k] [Fintype l] [Fintype q] [DecidableEq k] [DecidableEq l] [DecidableEq q] in
/-- The selector has full column rank. -/
theorem gtst_selA_rank {la lb : Type*} [Fintype la] [Finite lb] [DecidableEq la]
    [DecidableEq lb] : (selA la lb).rank = Fintype.card la := by
  have := Fintype.ofFinite lb
  rw [Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective]
  intro u v huv
  funext j
  have := congrFun huv (Sum.inl j)
  simpa [selA, Matrix.mulVec, dotProduct] using this

/-- Hansen, **Theorem 13.16** (p. 431): the endogeneity test. The regressors are `X = (Z₁, Y₂)`;
the maintained instruments `Z_a = (Z₁, Z₂)` (index `la`) and the full instrument vector
`Z = (Z_a, Y₂)` (index `la ⊕ lb`, `ℓ_b = k₂`). Under Assumption 12.2 for the full instrument set
(which includes `H₀ : E[Y₂e] = 0`) and `rank E[Z_aX'] = k` (the condition the proof uses; see
`gtst_endog_rank_printed`), `C →d χ²_{k₂}`, with asymptotic size `α`. -/
theorem theorem_13_16 {la lb : Type*} [Fintype la] [Fintype lb] [DecidableEq la]
    [DecidableEq lb] [Nonempty lb]
    [IsProbabilityMeasure (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))]
    [IsProbabilityMeasure P] {Zf : ℕ → Ω → EuclideanSpace ℝ (la ⊕ lb)}
    (h : Assumption122 P y X Zf β)
    (hRQ : ((selA la lb).transpose * sigmaXZ P Zf X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix (la ⊕ lb) (la ⊕ lb) ℝ} (hS : PlimMat P Shat (smatG P y X Zf β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil ((selA la lb).transpose * smatG P y X Zf β * selA la lb))
    (hStm : ∀ n, Measurable (Stil n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TendstoInDistribution (cStat y X Zf (selA la lb) Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la)) ∧
      Fintype.card (la ⊕ lb) - Fintype.card la = Fintype.card lb ∧
      Tendsto (fun n => P.real {ω |
        quantile (cdf (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))) (1 - α) <
          cStat y X Zf (selA la lb) Shat Stil n ω}) atTop (𝓝 α) := by
  have hK : Fintype.card la < Fintype.card (la ⊕ lb) := by
    rw [Fintype.card_sum]
    have := Fintype.card_pos (α := lb)
    omega
  obtain ⟨h1, h2⟩ := theorem_13_15 hK h (selA la lb) gtst_selA_rank hRQ hS hSm hSt hStm hα0 hα1
  exact ⟨h1, by rw [Fintype.card_sum]; omega, h2⟩

/-- Hansen, **Theorem 13.17** (p. 431): the subset endogeneity test. The regressors are
`X = (Z₁, Y₂, Y₃)`; the maintained instruments `Z_a = (Z₁, Z₂)` and the full set
`Z = (Z_a, Y₂)` (`ℓ_b = k₂`). It is again a subset test: under Assumption 12.2 for the full set
and `rank E[Z_aX'] = k`, `C →d χ²_{k₂}` with asymptotic size `α` (`theorem_13_16`, which does not
depend on how `X` is partitioned). -/
theorem theorem_13_17 {la lb : Type*} [Fintype la] [Fintype lb] [DecidableEq la]
    [DecidableEq lb] [Nonempty lb]
    [IsProbabilityMeasure (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la))]
    [IsProbabilityMeasure P] {Zf : ℕ → Ω → EuclideanSpace ℝ (la ⊕ lb)}
    (h : Assumption122 P y X Zf β)
    (hRQ : ((selA la lb).transpose * sigmaXZ P Zf X).rank = Fintype.card k)
    {Shat : ℕ → Ω → Matrix (la ⊕ lb) (la ⊕ lb) ℝ} (hS : PlimMat P Shat (smatG P y X Zf β))
    (hSm : ∀ n, Measurable (Shat n)) {Stil : ℕ → Ω → Matrix la la ℝ}
    (hSt : PlimMat P Stil ((selA la lb).transpose * smatG P y X Zf β * selA la lb))
    (hStm : ∀ n, Measurable (Stil n)) :
    TendstoInDistribution (cStat y X Zf (selA la lb) Shat Stil) atTop id (fun _ => P)
        (chiSq (Fintype.card (la ⊕ lb) - Fintype.card la)) ∧
      Fintype.card (la ⊕ lb) - Fintype.card la = Fintype.card lb :=
  let h3 := theorem_13_16 h hRQ hS hSm hSt hStm (α := 1 / 2) (by norm_num) (by norm_num)
  ⟨h3.1, h3.2.1⟩

/-- Hansen, Theorems 13.16–13.17, the printed rank condition (corrections): "`E[Z₂Y₂']` has full
rank `k₂`" does not imply `rank E[Z_aX'] = k`. With `k₁ = k₂ = ℓ₂ = 1`, `Z₂ = Z₁ + U`, `Y₂ = Z₁`
(`Z₁, U` independent standard normal) the moments are `E[Z₂Y₂] = 1 ≠ 0` but
`E[Z_aX'] = E[(Z₁, Z₂)'(Z₁, Y₂)] = [[1, 1], [1, 1]]` is singular. -/
theorem gtst_endog_rank_printed :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 ∧
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≠ Fintype.card (Fin 2) := by
  refine ⟨by simp, fun h => ?_⟩
  have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).1 h
  have h0 : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, -1] =
      (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  have := congrFun (hinj h0) 0
  simp at this

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear GMM, the bootstrap for GMM and conditional moments (Hansen §§13.25–13.27)

Hansen, *Econometrics* (2022), §§13.25–13.27, pp. 432–435.

* **Proposition 13.1** (`prop_13_1`): Hansen states it "under general regularity conditions" and
  omits the proof. We supply the conditions (corrections, departure): an i.i.d. sample, a compact
  parameter set `B` containing `β` in its interior (a ball), `g(w; ·)` continuous on `B` and
  differentiable near `β` with a continuous, dominated Jacobian, identification
  (`E g(β') = 0` only at `β`), an integrable envelope, `E‖g(β)‖² < ∞`, `Q = E[∂g/∂β']` of full
  column rank and `Ŵ →p W > 0` (symmetric). Consistency is Hayashi's Proposition 7.7
  (F6 `prop_7_7`) and
  the distribution F6's `prop_13_1`; `V_β = (Q'WQ)⁻¹Q'WΩWQ(Q'WQ)⁻¹`, `Ω = E[gg']`, and with
  `W = Ω⁻¹`, `V_β = (Q'Ω⁻¹Q)⁻¹` (`prop_13_1_efficient`). Non-vacuity: `prop_13_1_instance` (GMM for
  the mean of fair coin tosses).
* §13.26, Hall–Horowitz recentring: in the bootstrap universe `E*[g(Wᵢ*, β̂)] = ḡₙ(β̂)`, so the
  recentred moments `gᵢ*(β̂) − ḡₙ(β̂)` have bootstrap mean zero at the bootstrap "true value" `β̂`
  (`gnl_boot_recentred`, Hansen Chapter 10's `eq_10_10`), as do their bootstrap averages
  (`gnl_boot_recentred_mean`); the recentred linear GMM bootstrap estimator
  `β̂** = (X*'Z*W*Z*'X*)⁻¹X*'Z*W*(Z*'Y* − Z'ê)` minimises the recentred criterion `J**`
  (`gnl_boot_linear`). The bootstrap asymptotics of GMM are beyond Hansen Chapter 10 (which covers
  the mean and least squares): not formalised.
* §13.27, conditional moments: `E[e(β) | Z] = 0` implies `E[φ(Z)e(β)] = 0` for every instrument
  function `φ` (`gnl_cond_to_uncond`, Hayashi Chapter 7's `ngmm_orth_of_condMean`); in the linear
  model `R = E[∂e/∂β | Z] = −E[X | Z]`, so the optimal instrument is `σ⁻²E[X | Z]`
  (`gnl_optimal_instrument_linear`), and in linear regression (`X = Z`) the GMM estimator with the
  optimal instrument `σᵢ⁻²Xᵢ` is GLS (`gnl_optimal_gls`). Chamberlain's (1987) optimality of `Aᵢ` is
  cited by Hansen: not formalised.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Metric Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open Miao.StructuralEstimation Hayashi.SingleEquationGMM

/-! ### Proposition 13.1 -/

/-- Hansen, **Proposition 13.1** (p. 432), with the regularity conditions supplied (see the module
docstring; corrections): for a measurable GMM estimator `β̂` (a maximiser of `−½ ḡₙ'Ŵḡₙ` over the
compact `B`, equivalently a minimiser of `J`), `β̂ →p β` and
`√n(β̂ − β) →d N(0, (Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹)`, `Q = E[∂g(β)/∂β']`, `Ω = E[g(β)g(β)']`.
(Consistency: F6 `prop_7_7`; distribution: F6 `prop_13_1`.) -/
theorem prop_13_1 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → E} (hW : RandomSample P W) {p K : ℕ}
    {B : Set (Fin p → ℝ)} (hB : IsCompact B) {g : E → (Fin p → ℝ) → Fin K → ℝ}
    {Wh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} {Wm : Matrix (Fin K) (Fin K) ℝ}
    (hWs : ∀ n ω, (Wh n ω).IsSymm) (hWp : Wm.PosDef) (hWh : PlimMat P Wh Wm)
    {θh : ℕ → Ω → (Fin p → ℝ)}
    (hθh : Econometrics.ExtremumEstimators.IsExtremumEstimator
      (Econometrics.ExtremumEstimators.gmmObjective W g Wh) B θh)
    (hθm : ∀ n, Measurable (θh n)) {θ₀ : Fin p → ℝ} (hθ₀ : θ₀ ∈ B)
    (hc : ∀ w, ContinuousOn (g w) B) (hm : ∀ θ ∈ B, Measurable fun w => g w θ)
    (hid0 : gm_popMoment P W g θ₀ = 0) (hid : ∀ θ ∈ B, θ ≠ θ₀ → gm_popMoment P W g θ ≠ 0)
    (hdomB : Assumption_12_1_7 P W g B) {r : ℝ} (hball : ball θ₀ r ⊆ B)
    {Dg : E → (Fin p → ℝ) → Fin K → (Fin p → ℝ) →L[ℝ] ℝ}
    (hd : ∀ x, ∀ θ ∈ ball θ₀ r, ∀ i, HasFDerivAt (fun θ' => g x θ' i) (Dg x θ i) θ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (hGc : ∀ x i j, ContinuousOn (fun θ => gm_jacobian (Dg x θ) i j) (closedBall θ₀ ρ))
    (hGm : ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, Measurable fun x => gm_jacobian (Dg x θ) i j)
    (hgm : Measurable fun x => g x θ₀) (hL2 : ∀ i, MemLp (fun ω => g (W 0 ω) θ₀ i) 2 P)
    {d : E → ℝ} (hdi : Integrable (fun ω => d (W 0 ω)) P)
    (hdom : ∀ x, ∀ θ ∈ closedBall θ₀ ρ, ∀ i j, |gm_jacobian (Dg x θ) i j| ≤ d x)
    (hrank : Function.Injective (gm_popJac P W Dg θ₀).mulVec) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)))
        atTop id (fun _ => P) (multivariateGaussian 0
          (sandwich (gm_popJac P W Dg θ₀) Wm (gm_covMat P W (fun x => g x θ₀)))) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcons := Econometrics.ExtremumEstimators.prop_7_7 hW.measurable hst herg hWp hWh hθ₀
    hid0 hB hc hm hid hdomB hθh
  refine ⟨hcons, ?_⟩
  have hmean : ∀ i, ∫ ω, g (W 0 ω) θ₀ i ∂P = 0 := fun i => by
    have := congrFun hid0 i
    simpa [gm_popMoment] using this
  exact Econometrics.ExtremumEstimators.prop_13_1 hW hWs hWp hWh hθh hθm hcons hball hd hρ hρr
    hGc hGm hgm hL2 hmean hdi hdom hrank

/-- Hansen, Proposition 13.1, efficient weight (p. 432): with `W = Ω⁻¹` (`Ω > 0`) the asymptotic
variance is `(Q'Ω⁻¹Q)⁻¹` (`Q` of full column rank). -/
theorem prop_13_1_efficient {p K : ℕ} (Q : Matrix (Fin K) (Fin p) ℝ)
    (hQ : Function.Injective Q.mulVec) {Om : Matrix (Fin K) (Fin K) ℝ} (hOm : Om.PosDef) :
    sandwich Q Om⁻¹ Om = (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hr := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective Q).2 hQ
  exact gEff_sandwich_inv Q hOm.det_pos.ne' (gasy_QW_posDef hOm.inv hr).det_pos.ne'

open Econometrics.ExtremumEstimators in
/-- Non-vacuity of **Proposition 13.1** (`prop_13_1`): GMM for the mean of i.i.d. fair coin
tosses (`g(w; θ) = y − θ`, `Ŵ = W = 1`, `B = [0, 1]`, `Q = −1`) satisfies all its hypotheses, and
a measurable GMM estimator exists. -/
theorem prop_13_1_instance : ∃ (_ : IsProbabilityMeasure instP)
    (θh : ℕ → (ℕ → Bool × Unit) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (gmmObjective instW gmmCoin fun _ _ => 1)
      instΘ θh ∧
    TendstoInMeasure instP θh atTop (fun _ => mlbθ₀) ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - mlbθ₀)))
      atTop id (fun _ => instP) (multivariateGaussian 0
        (sandwich (gm_popJac instP instW instDg mlbθ₀) 1
          (gm_covMat instP instW (fun x => gmmCoin x mlbθ₀)))) := by
  have := inst_isProbabilityMeasure
  obtain ⟨θh, hm, hθh⟩ := prop_7_7_exists (g := gmmCoin)
    (Wh := fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
    inst_randomSample.measurable (fun _ _ _ => measurable_const) ⟨mlbθ₀, inst_θ₀_mem⟩
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
  have hd : ∀ x, ∀ θ ∈ ball mlbθ₀ (1 / 2), ∀ i,
      HasFDerivAt (fun θ' => gmmCoin x θ' i) (instDg x θ i) θ := by
    intro x θ _ i
    have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      (x := θ)
    have h := h0.const_sub (if x.1 then (1 : ℝ) else 0)
    convert h using 1
    · funext θ'
      simp [gmmCoin]
    · simp [instDg]
  have hrank : Function.Injective (gm_popJac instP instW instDg mlbθ₀).mulVec := by
    rw [inst_gmm_popJac]
    intro a b h
    simpa [Matrix.neg_mulVec] using h
  have h := prop_13_1 inst_randomSample (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun _ _ => Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1) hθh hm inst_θ₀_mem
    (fun w => continuousOn_pi.2 fun i => (continuous_const.sub (continuous_apply 0)).continuousOn)
    (fun θ _ => measurable_of_countable _)
    (by rw [inst_gmm_pop]; funext i; simp [mlbθ₀])
    (fun θ hθ hne h0 => by
      rw [inst_gmm_pop] at h0
      have h1 : 1 / 2 - θ 0 = 0 := congrFun h0 0
      exact hne (inst_θ_eq (by linarith)))
    ⟨fun _ => 2, measurable_const, integrable_const _, fun w θ hθ => by
      obtain ⟨h0, h1⟩ := inst_mem hθ
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      rw [Real.norm_eq_abs, abs_le]
      unfold gmmCoin
      split_ifs <;> constructor <;> linarith⟩
    inst_ball_sub hd (ρ := 1 / 4) (by norm_num) (by norm_num)
    (fun x i j => by simp only [inst_jac_g]; exact continuousOn_const)
    (fun θ _ i j => by simp only [inst_jac_g]; exact measurable_const)
    (measurable_of_countable _) inst_gmm_L2 (d := fun _ => 1) (integrable_const _)
    (fun x θ _ i j => by rw [inst_jac_g]; norm_num) hrank
  exact ⟨this, θh, hm, hθh, h.1, h.2⟩

/-! ### §13.26 Bootstrap GMM: recentring -/

open Hansen.Resampling in
/-- Hansen, §13.26, p. 433 (Hall–Horowitz recentring): in the bootstrap universe each draw has
`E*[g(Wₖ*, β̂)] = ḡₙ(β̂)`, so the recentred moment `g(Wₖ*, β̂) − ḡₙ(β̂)` has bootstrap mean zero:
`β̂` satisfies the bootstrap moment condition (Hansen Chapter 10's `eq_10_10`). -/
theorem gnl_boot_recentred {E B V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (k : Fin (n + 1)) (w : Fin (n + 1) → E) (g : E → B → V)
    (βh : B) :
    ∫ b, (g (w (bootIdx n k b)) βh - smean n (fun i => g (w i) βh)) ∂bootMeasure = 0 := by
  have h := eq_10_10 n k (fun i => g (w i) βh - smean n (fun i => g (w i) βh))
  rw [h]
  simp only [smean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show ((n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ by
    push_cast; field_simp, sub_self]

open Hansen.Resampling in
/-- Hansen, §13.26, p. 433: the recentred bootstrap sample moments `ḡₙ*(β̂) − ḡₙ(β̂)` have
bootstrap mean zero (Hansen Chapter 10's `eq_10_12`). -/
theorem gnl_boot_recentred_mean {E B V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (n : ℕ) (w : Fin (n + 1) → E) (g : E → B → V) (βh : B) :
    ∫ b, (bmean n (fun i => g (w i) βh) b - smean n (fun i => g (w i) βh)) ∂bootMeasure = 0 := by
  have h := eq_10_12 n (fun i => g (w i) βh - smean n (fun i => g (w i) βh))
  have e1 : ∀ b, bmean n (fun i => g (w i) βh - smean n (fun i => g (w i) βh)) b =
      bmean n (fun i => g (w i) βh) b - smean n (fun i => g (w i) βh) := fun b => by
    simp only [bmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [show ((n : ℝ) + 1)⁻¹ * ((n + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp, one_smul]
  simp only [e1] at h
  rw [h]
  simp only [smean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show ((n : ℝ) + 1)⁻¹ * (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ by
    push_cast; field_simp, sub_self]

/-- Hansen, §13.26, p. 433: for linear GMM the recentred bootstrap criterion is
`J**(β) = c(ḡ*(β) − ḡₙ(β̂))'W*(ḡ*(β) − ḡₙ(β̂))` with `ḡ*(β) = s* − A*β` (`A* = n⁻¹Z*'X*`,
`s* = n⁻¹Z*'Y*`, `ḡₙ(β̂) = n⁻¹Z'ê`); for `W* ≥ 0` and `A*'W*A*` nonsingular its minimiser is
`β̂** = (A*'W*A*)⁻¹A*'W*(s* − ḡₙ(β̂))`, Hansen's `(X*'Z*W*Z*'X*)⁻¹X*'Z*W*(Z*'Y* − Z'ê)`. -/
theorem gnl_boot_linear {k l : Type*} [Fintype k] [Fintype l] [DecidableEq k] {c : ℝ}
    (hc : 0 ≤ c) (A : Matrix l k ℝ) {W : Matrix l l ℝ} (hW : W.PosSemidef)
    (hQ : (Aᵀ * W * A).det ≠ 0) (s gbar : EuclideanSpace ℝ l) (d : EuclideanSpace ℝ k) :
    c * inner ℝ ((s - mulVecE A (gmmCoef A W (s - gbar))) - gbar)
        (mulVecE W ((s - mulVecE A (gmmCoef A W (s - gbar))) - gbar)) ≤
      c * inner ℝ ((s - mulVecE A d) - gbar) (mulVecE W ((s - mulVecE A d) - gbar)) := by
  have h := eq_3_4_8 hc A hW hQ (s - gbar) d
  simp only [jStat] at h
  have e : ∀ v, (s - v) - gbar = (s - gbar) - v := fun v => sub_right_comm s v gbar
  simp only [e]
  exact h

/-! ### §13.27 Conditional moment equation models -/

/-- Hansen, p. 434: a conditional moment restriction `E[e | Z] = 0` gives the unconditional moment
equations `E[φ(Z)e] = 0` for every measurable instrument function `φ` (with `φ(Z)e` integrable)
(Hayashi Chapter 7's `ngmm_orth_of_condMean`). -/
theorem gnl_cond_to_uncond {Ω Zs : Type*} [MeasurableSpace Ω] [mZ : MeasurableSpace Zs]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → Zs} (hZ : Measurable Z) {e : Ω → ℝ}
    (he : Integrable e P) (h0 : P[e | MeasurableSpace.comap Z mZ] =ᵐ[P] fun _ => 0)
    {φ : Zs → ℝ} (hφ : Measurable φ) (hi : Integrable (fun ω => φ (Z ω) * e ω) P) :
    ∫ ω, φ (Z ω) * e ω ∂P = 0 :=
  Hayashi.ExtremumEstimators.ngmm_orth_of_condMean hZ he h0 hφ hi

/-- Hansen, p. 435: in the linear model `e(β) = Y − X'β` the derivative `∂e/∂β = −X` gives
`R = E[∂e/∂β | Z] = −E[X | Z]`, so the optimal instrument `A = −σ⁻²R` is `σ⁻²E[X | Z]`. -/
theorem gnl_optimal_instrument_linear {Ω : Type*} [MeasurableSpace Ω] {k : Type*}
    [Fintype k] {m : MeasurableSpace Ω} {P : Measure Ω} (X : Ω → EuclideanSpace ℝ k)
    (σ2 : Ω → ℝ) :
    (fun ω => -(σ2 ω)⁻¹ • (P[fun ω => -X ω | m]) ω) =ᵐ[P]
      fun ω => (σ2 ω)⁻¹ • (P[X | m]) ω := by
  have h := condExp_neg (μ := P) (m := m) X
  filter_upwards [h] with ω hω
  rw [show (fun ω => -X ω) = -X from rfl, hω, Pi.neg_apply, smul_neg, neg_smul, neg_neg]

/-- Hansen, p. 435: in linear regression (`X = Z`) the optimal instrument is `Aᵢ = σᵢ⁻²Xᵢ`, and
the just-identified GMM estimator solving `Σᵢ σᵢ⁻²Xᵢ(Yᵢ − Xᵢ'β) = 0` is the GLS (weighted least
squares) estimator `(X'D⁻¹X)⁻¹X'D⁻¹Y`, `D⁻¹ = diag(σᵢ⁻²)`: "efficient GMM is equivalent to
GLS". -/
theorem gnl_optimal_gls {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (σ2 : m → ℝ) (Y : m → ℝ)
    (hA : (Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X).det ≠ 0) (β : k → ℝ) :
    ∑ i, ((σ2 i)⁻¹ * (Y i - X i ⬝ᵥ β)) • X i = 0 ↔
      β = (Xᵀ * diagonal (fun i => (σ2 i)⁻¹) * X)⁻¹ *ᵥ
        ((Xᵀ * diagonal (fun i => (σ2 i)⁻¹)) *ᵥ Y) := by
  set Zw : Matrix m k ℝ := diagonal (fun i => (σ2 i)⁻¹) * X with hZw
  have hrow : ∀ i, Zw i = (σ2 i)⁻¹ • X i := fun i => by
    ext j
    simp [hZw, Matrix.diagonal_mul]
  have e : ∑ i, ((σ2 i)⁻¹ * (Y i - X i ⬝ᵥ β)) • X i = ∑ i, (Y i - X i ⬝ᵥ β) • Zw i :=
    Finset.sum_congr rfl fun i _ => by rw [hrow, smul_smul, mul_comm]
  have hZt : Zwᵀ = Xᵀ * diagonal (fun i => (σ2 i)⁻¹) := by
    rw [hZw, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [e, mme_sum_eq_matrix, hZt]
  exact mme_solve _ hA _ _

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity: designs satisfying the hypotheses of the chapter's theorems

The designs are Hansen Chapter 12's (`Hansen.InstrumentalVariables.Instance`, built on Hayashi's
Gaussian design `ginstP`): i.i.d. `(εᵢ, ξᵢ, ζᵢ)` standard normal, `Yᵢ = εᵢ`, one endogenous
regressor `Xᵢ = ξᵢ + εᵢ`, `β = 0`, and either two instruments `Zᵢ = (ξᵢ, ζᵢ)` (overidentified,
`ℓ = 2 > k = 1`) or one, `Zᵢ = ξᵢ` (just identified). The errors are conditionally homoskedastic.

* overidentified: Theorems 13.3, 13.4, 13.7 (`hinst_theorem_13_3`), 13.6 (`hinst_theorem_13_6`),
  13.14 (`hinst_theorem_13_14`), 13.15 (`hinst_theorem_13_15`), and with the restriction `β = 0`
  (`R = 1`, `q = 1`) Theorems 13.9, 13.10, 13.12 (`hinst_restricted`) and 13.11 with
  `r(β) = β` (`hinst_theorem_13_11`);
* just identified: Theorem 13.3 and `V(W) = (Q'Ω⁻¹Q)⁻¹` for every `W` (`hinst_just`);
* Proposition 13.1: `prop_13_1_instance` (module `Nonlinear`).
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.RestrictedEstimation

/-- The overidentified design satisfies Assumption 12.2 with `ℓ = 2 > k = 1`, and Theorems 13.3,
13.4 and 13.7 apply: with `Ŵ = I`, `√n(β̂ − β) →d N(0, V(I))`; with the two-step weight from
2SLS residuals, `√n(β̂ − β) →d N(0, (Q'Ω⁻¹Q)⁻¹)`. -/
theorem hinst_theorem_13_3 :
    have := ginst_isProb
    Assumption122 ginstP ginstY ginstZ ginstX 0 ∧ Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
          (gmmEst ginstY ginstZ ginstX (fun _ _ => 1) n ω - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (gmmEst ginstY ginstZ ginstX
          (fun n ω => (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX) n ω)⁻¹) n ω - 0))
        atTop id (fun _ => ginstP) (multivariateGaussian 0
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX 0)⁻¹ *
            sigmaXZ ginstP ginstX ginstZ)⁻¹) := by
  intro this
  exact ⟨inst_assumption122_over, by simp,
    gdist_fixed_weight inst_assumption122_over Matrix.PosDef.one,
    gwt_two_step_tsls inst_assumption122_over⟩

/-- The overidentified design is conditionally homoskedastic, so Theorem 13.6 applies. -/
theorem hinst_theorem_13_6 :
    smatG ginstP ginstY ginstZ ginstX 0 = (1 : ℝ) • sigmaXX ginstP ginstX ∧
      sandwich (sigmaXZ ginstP ginstX ginstZ) (sigmaXX ginstP ginstX)⁻¹
          (smatG ginstP ginstY ginstZ ginstX 0) =
        ((sigmaXZ ginstP ginstX ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX 0)⁻¹ *
          sigmaXZ ginstP ginstX ginstZ)⁻¹ := by
  have := ginst_isProb
  obtain ⟨h1, h2, -⟩ := theorem_13_6 inst_assumption122_over inst_homoskedastic_over
  exact ⟨h1, h2⟩

/-- In the overidentified design, Theorem 13.14 applies with the uncentred weight from 2SLS
residuals: `J →d χ²_{ℓ−k} = χ²₁`. -/
theorem hinst_theorem_13_14 :
    have := ginst_isProb
    have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 2) - Fintype.card (Fin 1))
      (by simp)
    TendstoInDistribution (jHansen ginstY ginstZ ginstX
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))) atTop id (fun _ => ginstP)
      (chiSq (Fintype.card (Fin 2) - Fintype.card (Fin 1))) := by
  intro _ hc
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  exact (theorem_13_14 (by simp) h hS
    (gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1))
    (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design with the first instrument as the maintained set (`Z_a = ξ`,
Hayashi's selector `ginstF`), Theorem 13.15 applies: `C →d χ²₁`. -/
theorem hinst_theorem_13_15 :
    have := ginst_isProb
    have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 2) - Fintype.card (Fin 1))
      (by simp)
    TendstoInDistribution (cStat ginstY ginstZ ginstX ginstF
        (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
        (fun n ω => ginstF.transpose * sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX) n ω *
          ginstF)) atTop id (fun _ => ginstP)
      (chiSq (Fintype.card (Fin 2) - Fintype.card (Fin 1))) := by
  intro _ hc
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  have hSm := gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1)
  obtain ⟨hF, hFQ⟩ := ginst_over_subset
  have hSt := cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_const ginstF.transpose) hS)
    (gasy_plimMat_const ginstF)
  exact (theorem_13_15 (by simp) h ginstF hF hFQ hS hSm hSt
    (fun n => setup_measurable_matMul (setup_measurable_matMul measurable_const (hSm n))
      measurable_const) (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design, the restriction `β = 0` (`R = 1`, `c = 0`, `q = 1`) satisfies
Assumption 8.1, and Theorems 13.9, 13.10 and 13.12 apply. -/
theorem hinst_restricted :
    have := ginst_isProb
    Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst ginstY ginstZ ginstX
          (fun _ _ => 1) n ω) ((sxz ginstX ginstZ n ω).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          sxz ginstX ginstZ n ω)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (mdV (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            sigmaXZ ginstP ginstX ginstZ) (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      have := chisq_isProbabilityMeasure (k := Fintype.card (Fin 1)) (by simp)
      TendstoInDistribution (distStat ginstY ginstZ ginstX
          (sHatG ginstY ginstZ ginstX (tsls ginstY ginstZ ginstX))
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) atTop id
        (fun _ => ginstP) (chiSq (Fintype.card (Fin 1))) := by
  intro this
  have h := inst_assumption122_over
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have h81 : Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    ⟨Matrix.rank_one, by simp⟩
  refine ⟨h81, theorem_13_9 h (fun _ => measurable_const) (gasy_plimMat_const 1)
    Matrix.PosDef.one h81, ?_⟩
  intro hc
  have hS := (gwt_omega_plim h (theorem_12_1 h.base)).1
  exact (theorem_13_12 h hS (gestS_measurable hy hX hZ (fun n => (homo3_measurable hy hX hZ n).1))
    (fun n ω => lrt_sHat_symm _ _ _ _ n ω) h81 (α := 1 / 2) (by norm_num) (by norm_num)).1

/-- In the overidentified design with `r(β) = β` (Assumption 8.3 at `β = 0`, Hansen Chapter 8's
`instDr`), `Ŵ = I` and `β̂_cgmm = 0` (the only point of `{r = 0}`), Theorem 13.11 applies. -/
theorem hinst_theorem_13_11 :
    have := ginst_isProb
    Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr (ofLp (0 : EuclideanSpace ℝ (Fin 1))) ∧
      TendstoInDistribution (fun (n : ℕ) (_ : ℕ → ℝ × ℝ × ℝ) =>
          √(n : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) - 0)) atTop id (fun _ => ginstP)
        (multivariateGaussian 0 (mdV (sandwich (sigmaXZ ginstP ginstX ginstZ) 1
          (smatG ginstP ginstY ginstZ ginstX 0))
          ((sigmaXZ ginstP ginstX ginstZ).transpose * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            sigmaXZ ginstP ginstX ginstZ)
          (Miao.StructuralEstimation.gm_jacobian
            (instDr (ofLp (0 : EuclideanSpace ℝ (Fin 1)))))ᵀ)) := by
  intro this
  have hjac : ∀ θ, Miao.StructuralEstimation.gm_jacobian (instDr θ) = 1 := fun θ => by
    ext i j; fin_cases i; fin_cases j; simp [Miao.StructuralEstimation.gm_jacobian, instDr]
  have h83 : Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr
      (ofLp (0 : EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨by simp, ⟨1, one_pos, fun θ _ j => ?_⟩, fun i j => ?_, ?_⟩
    · have : (fun θ' : Fin 1 → ℝ => θ' j) = fun θ' => instDr θ j θ' := by
        funext θ'; fin_cases j; simp [instDr]
      rw [this]
      exact (instDr θ j).hasStrictFDerivAt
    · simp only [hjac]; exact continuousAt_const
    · rw [hjac]; exact Matrix.rank_one
  refine ⟨h83, theorem_13_11 inst_assumption122_over (fun _ => measurable_const)
    (gasy_plimMat_const 1) Matrix.PosDef.one (fun _ _ => Matrix.PosSemidef.one) h83
    (βt := fun _ _ => 0) (fun _ => measurable_const) fun n ω => ⟨by simp, fun θ hθ => ?_⟩⟩
  have : θ = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).injective
    simpa using hθ
  rw [this]

/-- The just-identified design satisfies Assumption 12.2 with `ℓ = k = 1`; Theorem 13.3 applies,
and `V(W) = (Q'Ω⁻¹Q)⁻¹` for every nonsingular `W` (`geff_just`). -/
theorem hinst_just :
    Assumption122 ginstP ginstY ginstZ ginstX1 0 ∧
      ∀ W : Matrix (Fin 1) (Fin 1) ℝ, W.det ≠ 0 →
        sandwich (sigmaXZ ginstP ginstX1 ginstZ) W (smatG ginstP ginstY ginstZ ginstX1 0) =
          ((sigmaXZ ginstP ginstX1 ginstZ).transpose * (smatG ginstP ginstY ginstZ ginstX1 0)⁻¹ *
            sigmaXZ ginstP ginstX1 ginstZ)⁻¹ := by
  have := ginst_isProb
  have h := inst_assumption122_just
  refine ⟨h, fun W hW => geff_just _ _ _ ?_ hW h.omega_posDef.det_pos.ne'⟩
  have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).1 h.base.rank
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

end Hansen.GMM

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Hansen Chapter 13

Hansen, *Econometrics* (2022), §13.29, Exercises 13.1–13.26, pp. 437–441 (13.27–13.28 are
empirical). Exercises that ask to prove a theorem of the chapter are that theorem (13.5:
`theorem_13_8`; 13.6: `exercise_13_6`; 13.7: `eq_13_19`; 13.8: `theorem_13_9`; 13.9:
`theorem_13_10`; 13.20: `theorem_13_10`, `eq_13_19` with `c = 0`).

* 13.1 (`exercise_13_1`): the method of moments estimators of `(β, γ)`.
* 13.2 (`exercise_13_2`): GMM with `W = (Z'Z)⁻¹` under homoskedasticity.
* 13.3 (`exercise_13_3`): `Ŵ →p Ω⁻¹`.
* 13.4 (`exercise_13_4_b`, `exercise_13_4_c`, `exercise_13_4_d`): the efficiency proof
  `V = A'ΩA`, `V₀ = B'ΩB`, `B'Ω(A − B) = 0`, `V − V₀ = (A − B)'Ω(A − B) ≥ 0`.
* 13.10 (`exercise_13_10`): the moment function of the nonlinear model and its Jacobian.
* 13.11 (`exercise_13_11`): with `X` among the instruments, 2SLS (the efficient GMM estimator
  under homoskedasticity) is OLS; under heteroskedasticity efficient GMM differs from OLS
  (Hayashi's `review_3_5_5`). This also answers the homoskedastic part of Exercise 13.18.
* 13.12 (`exercise_13_12_a`): the just-identified GMM criterion is the minimum distance criterion
  `n(β − β̂)'V̂⁻¹(β − β̂)`; (b) is `theorem_13_13`.
* 13.13 (`exercise_13_13_a`); parts (b)–(g) are Hayashi's `exercise_3_5_a`–`exercise_3_5_d`,
  `jtest_J_approx`, `jtest_law`, assembled in `theorem_13_14`.
* 13.14 (`exercise_13_14`): the Anderson–Rubin-type statistic `J(β₀)` with the weight imposing
  `H₀` is asymptotically `χ²_ℓ`; part (e) (shape of the region) is discussion.
* 13.15 (`exercise_13_15`): constrained efficient GMM with known `Ω`.
* 13.16 (`exercise_13_16_b`, `exercise_13_16_c`): local misspecification; (d) not formalised.
* 13.17 (`exercise_13_17`): identification with `(Z, Z²)`, and validity under `E[e | Z] = 0`.
* 13.19 (`exercise_13_19`): the efficient estimator `Ȳ − (σ_YX/σ_X²)X̄`.
* 13.21 (`exercise_13_21`): block-diagonal weight gives a matrix-weighted average of the two
  2SLS estimators.
* 13.22 (`exercise_13_22`): just identified, `J ≡ 0` and `D = J̃`.
* 13.23 (`exercise_13_23`): efficient GMM of `θ` is minimum distance on `β̂_ols`.
* 13.24 (`exercise_13_24`): the efficient estimator of `θ` in `Y = θ + e`, `E[Xe] = 0`.
* 13.25 (`exercise_13_25`): `n` moments, `W = σ⁻²Iₙ`: `β̂ = OLS`, `J = SSR/σ²`.
* 13.26 (`exercise_13_26_b`, `exercise_13_26_c`): the Moore–Penrose weight and `J = SSR/σ²`.
-/

namespace Hansen.GMM

open MeasureTheory ProbabilityTheory Filter Topology Matrix WithLp
open Econometrics.Asymptotics Econometrics.SamplingDistributions Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM Hansen.InstrumentalVariables Hansen.RestrictedEstimation
open Hansen.HypothesisTesting

/-! ### Finite-sample algebra -/

variable {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l]

omit [Fintype m] in
/-- Hansen, Exercise 13.1: with `Y = X'β + e`, `E[Xe] = 0`, `e² = Z'γ + η`, `E[Zη] = 0`, the
method of moments estimators solve `X'(Y − Xβ) = 0` and `Z'(ê² − Zγ) = 0`:
`β̂ = (X'X)⁻¹X'Y` and `γ̂ = (Z'Z)⁻¹Z'ê²` with `ê = Y − Xβ̂`. -/
theorem exercise_13_1 [Fintype m] (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (hZ : (Zᵀ * Z).det ≠ 0) (Y : m → ℝ) (β : k → ℝ) (γ : l → ℝ) :
    (Xᵀ *ᵥ (Y - X *ᵥ β) = 0 ∧ Zᵀ *ᵥ ((fun i => (Y i - (X *ᵥ β) i) ^ 2) - Z *ᵥ γ) = 0) ↔
      (β = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) ∧
        γ = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ fun i => (Y i - (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) i) ^ 2)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hb := (mme_ols X hX Y β).1 h1
    refine ⟨hb, ?_⟩
    rw [← hb]
    exact (mme_ols Z hZ _ γ).1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨(mme_ols X hX Y β).2 h1, ?_⟩
    rw [h1]
    exact (mme_ols Z hZ _ γ).2 h2

omit [Fintype m] [DecidableEq l] in
/-- Hansen, Exercise 13.4(b): with `W` symmetric and `A = WQ(Q'WQ)⁻¹`, `V = A'ΩA`. -/
theorem exercise_13_4_b (Q : Matrix l k ℝ) {W : Matrix l l ℝ} (hW : Wᵀ = W) (Om : Matrix l l ℝ) :
    sandwich Q W Om = (W * Q * (Qᵀ * W * Q)⁻¹)ᵀ * Om * (W * Q * (Qᵀ * W * Q)⁻¹) := by
  have hM : W * Q * (Qᵀ * W * Q)⁻¹ = ((Qᵀ * W * Q)⁻¹ * Qᵀ * W)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hW,
      Matrix.mul_assoc]
  rw [hM, Matrix.transpose_transpose]
  exact (gasy_MSM Q hW Om).symm

omit [Fintype m] in
/-- Hansen, Exercise 13.4(c): with `G = Q'Ω⁻¹Q`, `H = Q'WQ` nonsingular,
`B' = G⁻¹Q'Ω⁻¹` (`B = Ω⁻¹QG⁻¹`) and `A = WQH⁻¹`: `B'ΩA = B'ΩB = G⁻¹`, so `B'Ω(A − B) = 0`. -/
theorem exercise_13_4_c (Q : Matrix l k ℝ) (W : Matrix l l ℝ) {Om : Matrix l l ℝ}
    (hOm : Om.det ≠ 0) (hH : (Qᵀ * W * Q).det ≠ 0) (hG : (Qᵀ * Om⁻¹ * Q).det ≠ 0) :
    (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om * (W * Q * (Qᵀ * W * Q)⁻¹) = (Qᵀ * Om⁻¹ * Q)⁻¹ ∧
      (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om * (Om⁻¹ * Q * (Qᵀ * Om⁻¹ * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ := by
  have hOu : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm
  have e0 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * Om⁻¹ * Om = (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ := by
    rw [Matrix.mul_assoc _ Om⁻¹, Matrix.nonsing_inv_mul _ hOu, Matrix.mul_one]
  rw [e0]
  constructor
  · have e1 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * (W * Q * (Qᵀ * W * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ * ((Qᵀ * W * Q) * (Qᵀ * W * Q)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hH), Matrix.mul_one]
  · have e1 : (Qᵀ * Om⁻¹ * Q)⁻¹ * Qᵀ * (Om⁻¹ * Q * (Qᵀ * Om⁻¹ * Q)⁻¹) =
        (Qᵀ * Om⁻¹ * Q)⁻¹ * ((Qᵀ * Om⁻¹ * Q) * (Qᵀ * Om⁻¹ * Q)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hG), Matrix.mul_one]

omit [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.4(d): if `Ω ≥ 0` is symmetric and `B'ΩA = B'ΩB`, then
`A'ΩA − B'ΩB = (A − B)'Ω(A − B) ≥ 0`; with (b)–(c) this is `V ≥ V₀`. -/
theorem exercise_13_4_d [Finite k] (A B : Matrix l k ℝ) {Om : Matrix l l ℝ} (hOm : Om.PosSemidef)
    (hOt : Omᵀ = Om) (hc : Bᵀ * Om * A = Bᵀ * Om * B) :
    Aᵀ * Om * A - Bᵀ * Om * B = (A - B)ᵀ * Om * (A - B) ∧
      ((A - B)ᵀ * Om * (A - B)).PosSemidef := by
  have := Fintype.ofFinite k
  have hAB : Aᵀ * Om * B = Bᵀ * Om * B := by
    have h := congrArg Matrix.transpose hc
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hOt, Matrix.mul_assoc] using h
  refine ⟨?_, ?_⟩
  · simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hAB, hc]
    abel
  · have := hOm.conjTranspose_mul_mul_same (A - B)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

omit [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.10: for `Y = m(X, β) + e`, `E[Ze] = 0`, the moment function is
`g(β) = Z(Y − m(X, β))`; if `m(X, ·)` has derivative `Dm` at `β` then `gⱼ` has derivative
`−Zⱼ·Dm`, so `Q = E[∂g/∂β'] = −E[Z ∂m/∂β']`, and the efficient GMM estimator is Proposition 13.1
with `W = Ω⁻¹` (`prop_13_1`, `prop_13_1_efficient`), computed by two-step GMM as in §13.25. -/
theorem exercise_13_10 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mf : E → ℝ} {Dm : E →L[ℝ] ℝ} {β : E} (hm : HasFDerivAt mf Dm β) (y zj : ℝ) :
    HasFDerivAt (fun b => zj * (y - mf b)) (zj • (-Dm)) β := by
  have h := (hm.const_sub y).const_mul zj
  simpa [neg_smul, smul_neg] using h

omit [Fintype m] [DecidableEq k] in
/-- Hansen, Exercise 13.11 (and 13.18 under homoskedasticity): if the regressors are linear
combinations of the instruments, `X = ZF` (e.g. `Z = (X, X²)`), then the GMM estimator with
`W = (Z'Z)⁻¹` (2SLS, efficient under homoskedasticity) is OLS (Hayashi's `tsls_ols`). -/
theorem exercise_13_11 [Fintype m] [DecidableEq k] (Z : Matrix m l ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (F : Matrix l k ℝ) (Y : m → ℝ) :
    gmmData Z (Z * F) (Zᵀ * Z)⁻¹ Y = ((Z * F)ᵀ * (Z * F))⁻¹ *ᵥ ((Z * F)ᵀ *ᵥ Y) := by
  rw [(theorem_13_2 Z (Z * F) Y).1]
  exact tsls_ols Z hZ F Y

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.12(a): in the just-identified projection model (`Z = X`) the GMM
criterion is the minimum distance criterion: with `S = X'X` and `β̂ = S⁻¹X'Y`,
`(X'(Y − Xβ))'Ω̂⁻¹(X'(Y − Xβ)) = (β̂ − β)'SΩ̂⁻¹S(β̂ − β)`; scaling by `n⁻¹`, with `Q̂ = S/n` and
`V̂_β = Q̂⁻¹Ω̂Q̂⁻¹`, this is `J(β) = n(β − β̂)'V̂_β⁻¹(β − β̂)`, so `β̃` is the minimum distance
estimator. -/
theorem exercise_13_12_a [Fintype m] (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (Om : Matrix k k ℝ) (Y : m → ℝ) (β : k → ℝ) :
    (Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (Om⁻¹ *ᵥ (Xᵀ *ᵥ (Y - X *ᵥ β))) =
      ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β) ⬝ᵥ
        (((Xᵀ * X) * Om⁻¹ * (Xᵀ * X)) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β)) := by
  set S := Xᵀ * X with hS
  set d := S⁻¹ *ᵥ (Xᵀ *ᵥ Y) - β
  have hSb : S *ᵥ (S⁻¹ *ᵥ (Xᵀ *ᵥ Y)) = Xᵀ *ᵥ Y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX),
      Matrix.one_mulVec]
  have e : Xᵀ *ᵥ (Y - X *ᵥ β) = S *ᵥ d := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_sub, hSb]
  have hSt : Sᵀ = S := by rw [hS, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [e, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt,
    dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Hansen, Exercise 13.13(a): since `Ω > 0`, `Ω⁻¹ = CC'` and `Ω = C'⁻¹C⁻¹` for a nonsingular
`C` (Hayashi's `gEff_exists_C`). -/
theorem exercise_13_13_a {Om : Matrix l l ℝ} (hOm : Om.PosDef) :
    ∃ C : Matrix l l ℝ, C.det ≠ 0 ∧ C * Cᵀ = Om⁻¹ ∧ Cᵀ⁻¹ * C⁻¹ = Om := by
  obtain ⟨C, hC, hCC⟩ := gEff_exists_C hOm
  refine ⟨Cᵀ, by rwa [Matrix.det_transpose], by rw [Matrix.transpose_transpose, hCC], ?_⟩
  rw [Matrix.transpose_transpose, ← Matrix.mul_inv_rev, hCC,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hOm.det_pos.ne')]

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.16(b): if `e = δn^{−1/2} + u` with `E[Zu] = 0`, then
`E[Zⱼe] = δn^{−1/2}E[Zⱼ]`, which is nonzero when `δ ≠ 0` and `E[Zⱼ] ≠ 0`. -/
theorem exercise_13_16_b {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {zj u : Ω → ℝ}
    (hz : Integrable zj P) (hzu : Integrable (fun ω => zj ω * u ω) P)
    (h0 : ∫ ω, zj ω * u ω ∂P = 0) (c : ℝ) :
    ∫ ω, zj ω * (c + u ω) ∂P = c * ∫ ω, zj ω ∂P := by
  simp_rw [mul_add]
  rw [integral_add (hz.mul_const c) hzu, h0, integral_mul_const]
  ring

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.16(c): if `Y = Xβ + e` with `eᵢ = δn^{−1/2} + uᵢ` and `X'ZWZ'X` is
nonsingular, `β̂ − β = (X'ZWZ'X)⁻¹X'ZW(Z'u + δn^{−1/2}Z'1)`. -/
theorem exercise_13_16_c [Fintype m] [Fintype l] (Z : Matrix m l ℝ) (X : Matrix m k ℝ)
    (W : Matrix l l ℝ) (hQ : (Xᵀ * Z * W * Zᵀ * X).det ≠ 0) (β : k → ℝ) (u : m → ℝ)
    (c : ℝ) :
    gmmData Z X W (X *ᵥ β + (fun i => c + u i)) - β =
      (Xᵀ * Z * W * Zᵀ * X)⁻¹ *ᵥ ((Xᵀ * Z * W) *ᵥ (Zᵀ *ᵥ u + c • (Zᵀ *ᵥ fun _ => 1))) := by
  have h := gwt_cluster_error Z X W hQ (fun _ : m => ()) β (fun i => c + u i)
  rw [h, ← gwt_cluster_sum]
  congr 2
  rw [show (fun i => c + u i) = c • (fun _ : m => (1 : ℝ)) + u by
    funext i; simp, Matrix.mulVec_add, Matrix.mulVec_smul, add_comm]

omit [Fintype m] [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.17: the model `Y = Zβ + Xγ + e` with instruments `(Z, Z²)` uses the
moments `E[(Z, Z²)'(Y − Zβ − Xγ)] = σ − M(β, γ)'`, `M = E[(Z, Z²)'(Z, X)]`. The parameters are
identified (the moment equations have at most one solution) iff `M` is nonsingular, i.e.
`E[Z²]E[Z²X] ≠ E[ZX]E[Z³]`. -/
theorem exercise_13_17 (M : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ) :
    (∀ θ θ' : Fin 2 → ℝ, σ - M *ᵥ θ = σ - M *ᵥ θ' → θ = θ') ↔ M.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨fun h θ θ' hθ => h θ θ' (by rw [hθ]), fun h θ θ' hθ => h (sub_right_injective hθ)⟩

/-- Hansen, Exercise 13.17 (validity): under `E[e | Z] = 0` the instruments `Z` and `Z²` are
valid, `E[Ze] = E[Z²e] = 0` (with the products integrable). -/
theorem exercise_13_17_valid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {e : Ω → ℝ}
    (he : Integrable e P) (h0 : P[e | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ => 0)
    (hi1 : Integrable (fun ω => Z ω * e ω) P) (hi2 : Integrable (fun ω => Z ω ^ 2 * e ω) P) :
    ∫ ω, Z ω * e ω ∂P = 0 ∧ ∫ ω, Z ω ^ 2 * e ω ∂P = 0 :=
  ⟨gnl_cond_to_uncond (φ := fun z => z) hZ he h0 measurable_id hi1,
    gnl_cond_to_uncond (φ := fun z => z ^ 2) hZ he h0 (measurable_id.pow_const 2) hi2⟩

/-- Hansen, Exercise 13.19: with moments `(Y − μ, X)` and weight `W = [[a, b], [b, d]]`, `a > 0`,
the criterion `a(ȳ − μ)² + 2b(ȳ − μ)x̄ + dx̄²` is minimised at `μ̂ = ȳ + (b/a)x̄`; with the
efficient weight `W = Ω⁻¹`, `Ω = [[σ_Y², σ_YX], [σ_YX, σ_X²]]` (so `b/a = −σ_YX/σ_X²`), this is
`μ̂ = Ȳ − (σ_YX/σ_X²)X̄`. -/
theorem exercise_13_19 {a b d : ℝ} (ha : 0 < a) (ybar xbar : ℝ) :
    (∀ μ, a * (ybar - (ybar + b / a * xbar)) ^ 2 +
        2 * b * (ybar - (ybar + b / a * xbar)) * xbar + d * xbar ^ 2 ≤
      a * (ybar - μ) ^ 2 + 2 * b * (ybar - μ) * xbar + d * xbar ^ 2) ∧
    ∀ s11 s12 s22 : ℝ, s22 ≠ 0 → s11 * s22 - s12 ^ 2 ≠ 0 →
      ybar + (-s12 / (s11 * s22 - s12 ^ 2)) / (s22 / (s11 * s22 - s12 ^ 2)) * xbar =
        ybar - s12 / s22 * xbar := by
  refine ⟨fun μ => ?_, fun s11 s12 s22 h22 hD => ?_⟩
  · have e : a * (ybar - μ) ^ 2 + 2 * b * (ybar - μ) * xbar + d * xbar ^ 2 -
        (a * (ybar - (ybar + b / a * xbar)) ^ 2 + 2 * b * (ybar - (ybar + b / a * xbar)) * xbar +
          d * xbar ^ 2) = a * (μ - (ybar + b / a * xbar)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (μ - (ybar + b / a * xbar))]
  · field_simp
    ring

omit [Fintype m] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.22: in the just-identified model (`Z'X` and `W` nonsingular) the
minimised criterion is `J = 0`, so the overidentification test is degenerate, and the distance
statistic is the restricted criterion `D = J̃(β̃)` (Hayashi's `galg_just_identified_J`,
`eq_3_7_3`); `D` equals the Wald statistic by `theorem_13_13`. -/
theorem exercise_13_22 {q : Type*} [Fintype q] [DecidableEq q] (c : ℝ) (A W : Matrix k k ℝ)
    (hA : A.det ≠ 0) (hW : W.det ≠ 0) (b : EuclideanSpace ℝ k) (R : Matrix q k ℝ)
    (r : EuclideanSpace ℝ q) :
    jStat c A W b (gmmCoef A W b) = 0 ∧ lrStat c A W b R r = jStat c A W b (rCoef A W b R r) :=
  ⟨galg_just_identified_J c A W hA hW b, eq_3_7_3 c A W hA hW b R r⟩

/-- Hansen, Exercise 13.23: in `Y = X'Qθ + e`, `E[Xe] = 0`, the GMM estimator of `θ` with
instruments `X`, regressors `XQ` and weight `Ω̂⁻¹` is `(Q'V̂⁻¹Q)⁻¹Q'V̂⁻¹β̂_ols`, the efficient
minimum distance estimator from `β̂_ols` (`S = X'X`, `V̂⁻¹ = SΩ̂⁻¹S`, `Sβ̂_ols = X'Y`). -/
theorem exercise_13_23 (X : Matrix m k ℝ) (Qm : Matrix k l ℝ) (Om : Matrix k k ℝ) (Y : m → ℝ)
    (bh : k → ℝ) (hb : (Xᵀ * X) *ᵥ bh = Xᵀ *ᵥ Y) :
    gmmData X (X * Qm) Om⁻¹ Y =
      (Qmᵀ * ((Xᵀ * X) * Om⁻¹ * (Xᵀ * X)) * Qm)⁻¹ *ᵥ
        ((Qmᵀ * ((Xᵀ * X) * Om⁻¹ * (Xᵀ * X))) *ᵥ bh) := by
  rw [gmmData, show ((X * Qm)ᵀ * X * Om⁻¹ * Xᵀ) *ᵥ Y = ((X * Qm)ᵀ * X * Om⁻¹) *ᵥ (Xᵀ *ᵥ Y) by
    rw [Matrix.mulVec_mulVec], ← hb]
  simp only [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [Fintype k] [DecidableEq k] [DecidableEq l] in
/-- Hansen, Exercise 13.24: in `Y = θ + e`, `E[Xe] = 0` (`X ∈ ℝᵏ`), the sample moments are
`s − x̄θ` (`s = n⁻¹ΣXᵢYᵢ`, `x̄ = n⁻¹ΣXᵢ`); the model is overidentified iff `k > 1`; for a
symmetric `W ≥ 0` with `x̄'Wx̄ ≠ 0` the GMM estimator is `θ̂ = x̄'Ws/x̄'Wx̄`, the minimiser of
`(s − x̄θ)'W(s − x̄θ)` (with `W = Ω̂⁻¹` the efficient one; the `J` statistic is the minimised
criterion times `n`). -/
theorem exercise_13_24 {W : Matrix l l ℝ} (hW : W.PosSemidef) (hWt : Wᵀ = W) (s x : l → ℝ)
    (hx : x ⬝ᵥ (W *ᵥ x) ≠ 0) (θ : ℝ) :
    (s - (x ⬝ᵥ (W *ᵥ s) / x ⬝ᵥ (W *ᵥ x)) • x) ⬝ᵥ
        (W *ᵥ (s - (x ⬝ᵥ (W *ᵥ s) / x ⬝ᵥ (W *ᵥ x)) • x)) ≤
      (s - θ • x) ⬝ᵥ (W *ᵥ (s - θ • x)) := by
  have hsym : s ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (W *ᵥ s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt, dotProduct_comm]
  have ha : 0 < x ⬝ᵥ (W *ᵥ x) := lt_of_le_of_ne (by simpa using hW.dotProduct_mulVec_nonneg x)
    (Ne.symm hx)
  have expand : ∀ t : ℝ, (s - t • x) ⬝ᵥ (W *ᵥ (s - t • x)) =
      s ⬝ᵥ (W *ᵥ s) - 2 * t * (x ⬝ᵥ (W *ᵥ s)) + t ^ 2 * (x ⬝ᵥ (W *ᵥ x)) := fun t => by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    ring
  rw [expand, expand]
  set p := x ⬝ᵥ (W *ᵥ s)
  set a := x ⬝ᵥ (W *ᵥ x)
  have e : s ⬝ᵥ (W *ᵥ s) - 2 * θ * p + θ ^ 2 * a -
      (s ⬝ᵥ (W *ᵥ s) - 2 * (p / a) * p + (p / a) ^ 2 * a) = a * (θ - p / a) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg ha.le (sq_nonneg (θ - p / a))]

omit [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.25(b)–(c): with the `n` moments `E[eᵢ] = 0` and `W = σ⁻²Iₙ`, the GMM
estimator minimising `(Y − Xβ)'W(Y − Xβ)` is OLS (for every `σ² ≠ 0`), and the minimised
criterion is `σ⁻²ê'ê = SSR/σ²`. Part (a) (`Ω = σ²Iₙ`) is the covariance of an i.i.d. mean-zero
error vector; (d)–(e) are discussion (the number of moments grows with `n`). -/
theorem exercise_13_25 [DecidableEq m] (X : Matrix m k ℝ) {σ2 : ℝ} (hσ : σ2 ≠ 0)
    (Y : EuclideanSpace ℝ m) :
    gmmCoef X (σ2⁻¹ • (1 : Matrix m m ℝ)) Y = gmmCoef X 1 Y ∧
      (gmmCoef X 1 Y).ofLp = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y.ofLp) ∧
      jStat 1 X (σ2⁻¹ • (1 : Matrix m m ℝ)) Y (gmmCoef X 1 Y) =
        σ2⁻¹ * ((Y - mulVecE X (gmmCoef X 1 Y)).ofLp ⬝ᵥ (Y - mulVecE X (gmmCoef X 1 Y)).ofLp) := by
  refine ⟨homo3_gmmCoef_smul X 1 (inv_ne_zero hσ) Y, ?_, ?_⟩
  · rw [galg_gmmCoef_ofLp]
    simp
  · rw [jStat, galg_inner_eq]
    simp [mulVecE, Matrix.smul_mulVec, dotProduct_smul]

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.26(b): the hint `(aa')⁻ = aa'/(a'a)²` (F1's `mp_vecMulVec`), so the
Moore–Penrose weight is block diagonal with blocks `σ⁻²XᵢXᵢ'/(Xᵢ'Xᵢ)²`. -/
theorem exercise_13_26_b (a : k → ℝ) (ha : a ⬝ᵥ a ≠ 0) :
    Econometrics.MatrixAlgebra.IsMoorePenrose (vecMulVec a a) (((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) :=
  Econometrics.MatrixAlgebra.mp_vecMulVec a ha

omit [Fintype m] [DecidableEq k] [Fintype l] [DecidableEq l] in
/-- Hansen, Exercise 13.26(c)–(d): each block of the criterion is
`(Xᵢ(Yᵢ − Xᵢ'β))'(XᵢXᵢ')⁻(Xᵢ(Yᵢ − Xᵢ'β)) = (Yᵢ − Xᵢ'β)²`, so with `W = σ⁻²·diag((XᵢXᵢ')⁻)`,
`J(β) = σ⁻²Σᵢ(Yᵢ − Xᵢ'β)²`: the GMM estimator is OLS and `J(β̂) = SSR/σ²`. -/
theorem exercise_13_26_c (a : k → ℝ) (ha : a ⬝ᵥ a ≠ 0) (r : ℝ) :
    (r • a) ⬝ᵥ ((((a ⬝ᵥ a) ^ 2)⁻¹ • vecMulVec a a) *ᵥ (r • a)) = r ^ 2 := by
  have h : vecMulVec a a *ᵥ a = (a ⬝ᵥ a) • a := by
    ext i
    simp [vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, h, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  field_simp

/-! ### Asymptotic exercises -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : ℕ → Ω → ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ k} {Z : ℕ → Ω → EuclideanSpace ℝ l} {β : EuclideanSpace ℝ k}

/-- Hansen, Exercise 13.2: under Assumption 12.2 and `E[e² | Z] = σ²`, the GMM estimator with
`W = (Z'Z)⁻¹` (2SLS; the moment-form scaling is immaterial, `glin_tsls_scale`) has
`√n(β̂ − β) →d N(0, σ²(Q'M⁻¹Q)⁻¹)`, `M = E[ZZ']`. -/
theorem exercise_13_2 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {σ2 : ℝ}
    (h37 : Assumption37 P y X Z β σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (tsls y X Z n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (σ2 • ((sigmaXZ P Z X).transpose * (sigmaXX P Z)⁻¹ * sigmaXZ P Z X)⁻¹)) := by
  rw [← (asy_homoskedastic h h37).2]
  exact theorem_12_2 h

omit [DecidableEq k] in
/-- Hansen, Exercise 13.3: for consistent `β̃`, `Ŵ = (n⁻¹ΣZᵢZᵢ'ẽᵢ²)⁻¹ →p Ω⁻¹`. -/
theorem exercise_13_3 [IsProbabilityMeasure P] (h : Assumption122 P y X Z β)
    {βt : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βt atTop (fun _ => β)) :
    PlimMat P (fun n ω => (sHatG y X Z βt n ω)⁻¹) (smatG P y X Z β)⁻¹ := by
  classical
  exact cmt_plimMat_inv (gwt_omega_plim h hβ).1 h.omega_posDef.det_pos.ne'

omit [DecidableEq k] in
/-- Hansen, Exercise 13.14(a)–(d): under `H₀ : β = β₀` (Assumption 12.2 at `β₀`), with the weight
`Ŵ = (n⁻¹ΣZᵢZᵢ'(Yᵢ − Xᵢ'β₀)²)⁻¹` that imposes `H₀`, `J(β₀) = n mₙ(β₀)'Ŵmₙ(β₀) →d χ²_ℓ`
(Hayashi's `eq_3_6_1`), and the test "reject if `J(β₀) > c`", `α = 1 − G_ℓ(c)`, has asymptotic
size `α`. -/
theorem exercise_13_14 [Nonempty l] [IsProbabilityMeasure (chiSq (Fintype.card l))]
    [IsProbabilityMeasure P] (h : Assumption122 P y X Z β) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    TendstoInDistribution (fun n ω => gmmJ y X Z
        (fun n ω => (sHatG y X Z (fun _ _ => β) n ω)⁻¹) n ω β) atTop id (fun _ => P)
        (chiSq (Fintype.card l)) ∧
      Tendsto (fun n => P.real {ω | quantile (cdf (chiSq (Fintype.card l))) (1 - α) <
        gmmJ y X Z (fun n ω => (sHatG y X Z (fun _ _ => β) n ω)⁻¹) n ω β}) atTop (𝓝 α) := by
  classical
  obtain ⟨hy, hX, hZ⟩ := asy_meas h.base.sample
  have hm : 0 < Fintype.card l := Fintype.card_pos
  have hS := (gwt_omega_plim h (βt := fun _ _ => β)
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)).1
  have hJ := eq_3_6_1 (asy_gmmAssumptions h.base) (asy_assumption35 h) hS
    (gestS_measurable hy hX hZ (fun _ => measurable_const))
  refine ⟨hJ, ?_⟩
  have h1 := ttest_chiSq_tail hm hJ (quantile (cdf (chiSq (Fintype.card l))) (1 - α))
  rwa [ttest_chiSq_cv hm hα0 hα1] at h1

/-- Hansen, Exercise 13.15: with the efficient weight `W = E[ZZ'e²]⁻¹` known, the GMM estimator
subject to `R'β = 0` (rank `q`) has `√n(β̃ − β) →d N(0, V_β − V_βR(R'V_βR)⁻¹R'V_β)`,
`V_β = (Q'Ω⁻¹Q)⁻¹` (`theorem_13_10` with `Ω̂ = Ω`). -/
theorem exercise_13_15 {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    (h : Assumption122 P y X Z β) {R : Matrix k q ℝ} (h81 : Assumption81 R β 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (gmmEst y X Z
        (fun _ _ => (smatG P y X Z β)⁻¹) n ω)
        ((sxz Z X n ω).transpose * (smatG P y X Z β)⁻¹ * sxz Z X n ω) R 0 - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (emdV ((sigmaXZ P Z X).transpose *
        (smatG P y X Z β)⁻¹ * sigmaXZ P Z X)⁻¹ R)) :=
  theorem_13_10 h (Shat := fun _ _ => smatG P y X Z β) (fun _ => measurable_const)
    (gasy_plimMat_const _) h81

end Hansen.GMM

set_option linter.style.longLine false
#print axioms Hansen.GMM.mme_solve
#print axioms Hansen.GMM.mme_solve_mat
#print axioms Hansen.GMM.mme_sum_eq_matrix
#print axioms Hansen.GMM.mme_underidentified
#print axioms Hansen.GMM.mme_mean
#print axioms Hansen.GMM.mme_mean_var
#print axioms Hansen.GMM.mme_linear
#print axioms Hansen.GMM.mme_ols
#print axioms Hansen.GMM.mme_ols_var
#print axioms Hansen.GMM.mme_iv
#print axioms Hansen.GMM.mme_weighted
#print axioms Hansen.GMM.mme_mvls_vec
#print axioms Hansen.GMM.mme_mvls_mat
#print axioms Hansen.GMM.mme_sur
#print axioms Hansen.GMM.mme_generated
#print axioms Hansen.GMM.eq_13_4
#print axioms Hansen.GMM.mme_overid_no_root
#print axioms Hansen.GMM.gmmCrit
#print axioms Hansen.GMM.IsGMMEst
#print axioms Hansen.GMM.mme_gmmCrit_nonneg
#print axioms Hansen.GMM.mme_gmmCrit_one
#print axioms Hansen.GMM.mme_gmm_of_mme
#print axioms Hansen.GMM.mme_gmm_iff_mme
#print axioms Hansen.GMM.gmmData
#print axioms Hansen.GMM.jLin
#print axioms Hansen.GMM.glin_jLin_eq
#print axioms Hansen.GMM.glin_jLin_jStat
#print axioms Hansen.GMM.glin_gmmData_eq
#print axioms Hansen.GMM.glin_Q_eq
#print axioms Hansen.GMM.theorem_13_1
#print axioms Hansen.GMM.glin_identity_weight
#print axioms Hansen.GMM.glin_scale
#print axioms Hansen.GMM.glin_moment_form
#print axioms Hansen.GMM.glin_tsls_scale
#print axioms Hansen.GMM.glin_just
#print axioms Hansen.GMM.theorem_13_2
#print axioms Hansen.GMM.eq_13_7
#print axioms Hansen.GMM.gdist_transpose_eq
#print axioms Hansen.GMM.gdist_QWQ_posDef
#print axioms Hansen.GMM.gdist_vbeta_posDef
#print axioms Hansen.GMM.theorem_13_3
#print axioms Hansen.GMM.gdist_fixed_weight
#print axioms Hansen.GMM.eq_13_10
#print axioms Hansen.GMM.theorem_13_8
#print axioms Hansen.GMM.geff_sandwich_inv
#print axioms Hansen.GMM.geff_sandwich_smul
#print axioms Hansen.GMM.geff_just
#print axioms Hansen.GMM.theorem_13_4
#print axioms Hansen.GMM.theorem_13_5
#print axioms Hansen.GMM.geff_theorem_13_5_assumption
#print axioms Hansen.GMM.theorem_13_5_eq_iff
#print axioms Hansen.GMM.theorem_13_5_corrected
#print axioms Hansen.GMM.geffQ
#print axioms Hansen.GMM.geff_geffQ_rank
#print axioms Hansen.GMM.theorem_13_5_printed_false
#print axioms Hansen.GMM.theorem_13_5_printed_false_just
#print axioms Hansen.GMM.theorem_13_6
#print axioms Hansen.GMM.omegaCen
#print axioms Hansen.GMM.gwt_gn_apply
#print axioms Hansen.GMM.gwt_centred_core
#print axioms Hansen.GMM.gwt_omegaCen_eq
#print axioms Hansen.GMM.gwt_gn_sub
#print axioms Hansen.GMM.gwt_gn_plim
#print axioms Hansen.GMM.gwt_omega_plim
#print axioms Hansen.GMM.gwt_measurable_gn
#print axioms Hansen.GMM.gwt_measurable_omegaCen
#print axioms Hansen.GMM.theorem_13_7
#print axioms Hansen.GMM.gwt_two_step_tsls
#print axioms Hansen.GMM.gwt_just_identified
#print axioms Hansen.GMM.eq_13_11
#print axioms Hansen.GMM.clusterPart
#print axioms Hansen.GMM.gwt_cluster_sum
#print axioms Hansen.GMM.gwt_cluster_error
#print axioms Hansen.GMM.clusterS
#print axioms Hansen.GMM.gwt_clusterS_posSemidef
#print axioms Hansen.GMM.gwt_cluster_efficient
#print axioms Hansen.GMM.grest_rCoef_eq
#print axioms Hansen.GMM.exercise_13_6
#print axioms Hansen.GMM.eq_13_17
#print axioms Hansen.GMM.eq_13_18
#print axioms Hansen.GMM.eq_13_19
#print axioms Hansen.GMM.grest_assumption82
#print axioms Hansen.GMM.theorem_13_9
#print axioms Hansen.GMM.grest_inv_inv
#print axioms Hansen.GMM.theorem_13_10
#print axioms Hansen.GMM.eq_13_21
#print axioms Hansen.GMM.grest_tendsto_of_eqOn
#print axioms Hansen.GMM.grest_gmmJ_eq
#print axioms Hansen.GMM.theorem_13_11
#print axioms Hansen.GMM.theorem_13_11_efficient
#print axioms Hansen.GMM.grest_constrained_regression
#print axioms Hansen.GMM.grest_mvreg_ols
#print axioms Hansen.GMM.grest_mvreg_one_step
#print axioms Hansen.GMM.distStat
#print axioms Hansen.GMM.theorem_13_13
#print axioms Hansen.GMM.gtst_dist_nonneg
#print axioms Hansen.GMM.theorem_13_12
#print axioms Hansen.GMM.cuJ
#print axioms Hansen.GMM.theorem_13_14
#print axioms Hansen.GMM.theorem_13_15
#print axioms Hansen.GMM.gtst_C_just
#print axioms Hansen.GMM.selA
#print axioms Hansen.GMM.gtst_selA_rank
#print axioms Hansen.GMM.theorem_13_16
#print axioms Hansen.GMM.theorem_13_17
#print axioms Hansen.GMM.gtst_endog_rank_printed
#print axioms Hansen.GMM.prop_13_1
#print axioms Hansen.GMM.prop_13_1_efficient
#print axioms Hansen.GMM.prop_13_1_instance
#print axioms Hansen.GMM.gnl_boot_recentred
#print axioms Hansen.GMM.gnl_boot_recentred_mean
#print axioms Hansen.GMM.gnl_boot_linear
#print axioms Hansen.GMM.gnl_cond_to_uncond
#print axioms Hansen.GMM.gnl_optimal_instrument_linear
#print axioms Hansen.GMM.gnl_optimal_gls
#print axioms Hansen.GMM.hinst_theorem_13_3
#print axioms Hansen.GMM.hinst_theorem_13_6
#print axioms Hansen.GMM.hinst_theorem_13_14
#print axioms Hansen.GMM.hinst_theorem_13_15
#print axioms Hansen.GMM.hinst_restricted
#print axioms Hansen.GMM.hinst_theorem_13_11
#print axioms Hansen.GMM.hinst_just
#print axioms Hansen.GMM.exercise_13_1
#print axioms Hansen.GMM.exercise_13_4_b
#print axioms Hansen.GMM.exercise_13_4_c
#print axioms Hansen.GMM.exercise_13_4_d
#print axioms Hansen.GMM.exercise_13_10
#print axioms Hansen.GMM.exercise_13_11
#print axioms Hansen.GMM.exercise_13_12_a
#print axioms Hansen.GMM.exercise_13_13_a
#print axioms Hansen.GMM.exercise_13_16_b
#print axioms Hansen.GMM.exercise_13_16_c
#print axioms Hansen.GMM.exercise_13_17
#print axioms Hansen.GMM.exercise_13_17_valid
#print axioms Hansen.GMM.exercise_13_19
#print axioms Hansen.GMM.exercise_13_22
#print axioms Hansen.GMM.exercise_13_23
#print axioms Hansen.GMM.exercise_13_24
#print axioms Hansen.GMM.exercise_13_25
#print axioms Hansen.GMM.exercise_13_26_b
#print axioms Hansen.GMM.exercise_13_26_c
#print axioms Hansen.GMM.exercise_13_2
#print axioms Hansen.GMM.exercise_13_3
#print axioms Hansen.GMM.exercise_13_14
#print axioms Hansen.GMM.exercise_13_15
