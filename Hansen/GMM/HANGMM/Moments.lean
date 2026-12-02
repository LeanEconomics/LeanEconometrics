/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Identification
import HANInstrumentalVariables.Estimators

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
