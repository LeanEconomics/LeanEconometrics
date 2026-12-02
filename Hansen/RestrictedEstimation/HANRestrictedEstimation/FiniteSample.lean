/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANRestrictedEstimation.CLS
import HAYFiniteSampleOLS.NormalTheory
import EMFSamplingDistributions.GaussianQuadratic
import EMFSamplingDistributions.StudentF

/-!
# Finite sample properties of constrained least squares

Hansen, *Econometrics* (2022), §8.4, pp. 199–202: Theorems 8.1–8.5, (8.16)–(8.18), and
Exercises 8.6–8.9, p. 218.

As in Hansen Chapters 4–5 (and Hayashi Chapter 1), conditioning on `X` is formalised for a fixed
regressor matrix `X` of full column rank and a random error `e`: the homoskedastic linear
regression model with `E[e | X] = 0`, `E[ee' | X] = Iₙσ²` is Hayashi's `ErrorMoments … σ² 1`, and
the normal regression model is `e ~ N(0, Iₙσ²)`. The true coefficient satisfies `R'β = c`.

Proved:
* **Theorem 8.1** (Exercise 8.6): `R'β̂ − c = R'(X'X)⁻¹X'e`, `β̃ − β = ((X'X)⁻¹X' − AX')e`,
  `ẽ = (Iₙ − P + XAX')e`, `Iₙ − P + XAX'` symmetric idempotent with trace `n − k + q`
  (`theorem_8_1`);
* **Theorem 8.2** (Exercise 8.7) `E[β̃] = β`, **Theorem 8.3** (Exercise 8.8)
  `var[β̃] = ((X'X)⁻¹ − A)σ²`, (8.17), **Theorem 8.4** (Exercise 8.9) `E[s²_cls] = σ²`,
  `E[V̂⁰] = V⁰` (`theorem_8_2`, `theorem_8_3`, `eq_8_17`, `theorem_8_4`);
* the Hausman equality (8.18): `cov(β̂ − β̃, β̃) = 0`, `cov(β̂, β̃) = var(β̃)`,
  `var(β̂ − β̃) = var(β̂) − var(β̃) = Aσ² ≥ 0` (`eq_8_18`);
* **Theorem 8.5**: `β̃ ~ N(β, V⁰)`, `(n − k + q)s²_cls/σ² ~ χ²_{n−k+q}`, `s²_cls` independent of
  `β̃`, and `T = (β̃ⱼ − βⱼ)/s(β̃ⱼ) ~ t_{n−k+q}` (`theorem_8_5`); the printed `T` uses `β̂ⱼ` and
  `s(β̂ⱼ)` (corrections item 4), and needs `V⁰ⱼⱼ > 0`, which fails for a coefficient fixed by the
  restrictions (`cls_vzero_excluded`, corrections item 5);
* under normality `β̂ − β̃` and `β̃` are independent (`cls_indep_diff`); the book's "uncorrelated
  and hence independent" (p. 202) needs normality (corrections item 6).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions Hayashi.FiniteSampleOLS

variable {Ω : Type*} [MeasurableSpace Ω]
variable {n k q : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] [Fintype q]
  [DecidableEq q]

/-- Hansen, Theorem 8.1, p. 200: `A = (X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'(X'X)⁻¹`. -/
noncomputable def clsA (X : Matrix n k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  (Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * Rᵀ * (Xᵀ * X)⁻¹

/-- Hansen, Theorem 8.1, p. 200: the residual-maker `Iₙ − P + XAX'` of CLS. -/
noncomputable def clsM (X : Matrix n k ℝ) (R : Matrix k q ℝ) : Matrix n n ℝ :=
  1 - projMat X + X * clsA X R * Xᵀ

/-- Hansen, Theorem 8.1.2, p. 200: the linear map `L = (X'X)⁻¹X' − AX'` with
`β̃ − β = Le`. -/
noncomputable def clsL (X : Matrix n k ℝ) (R : Matrix k q ℝ) : Matrix k n ℝ :=
  (Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ

/-- Hansen, (8.16), p. 200: `s²_cls = (n − k + q)⁻¹ Σ ẽᵢ²`. -/
noncomputable def clsS2 (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  (y - X *ᵥ clsCoef X y R c) ⬝ᵥ (y - X *ᵥ clsCoef X y R c) /
    ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q)

/-- Hansen, Theorem 8.3, p. 200: `V⁰_β̃ = ((X'X)⁻¹ − A)σ²` (here without `σ²`). -/
noncomputable def clsV0 (X : Matrix n k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  (Xᵀ * X)⁻¹ - clsA X R

/-- Hansen, p. 201: the `t`-statistic of the CLS estimator,
`T = (β̃ⱼ − βⱼ)/s(β̃ⱼ)` with `s(β̃ⱼ) = √[V̂⁰_β̃]ⱼⱼ`, `V̂⁰_β̃ = ((X'X)⁻¹ − A)s²_cls`. -/
noncomputable def clsT (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) (j : k)
    (βj : ℝ) : ℝ :=
  (clsCoef X y R c j - βj) / Real.sqrt (clsV0 X R j j * clsS2 X y R c)

omit [DecidableEq n] [Fintype q] [DecidableEq q] in
/-- `((X'X)⁻¹)' = (X'X)⁻¹`. -/
theorem cls_inv_gram_transpose (X : Matrix n k ℝ) : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]

omit [DecidableEq n] in
/-- `A' = A`. -/
theorem cls_clsA_transpose (X : Matrix n k ℝ) (R : Matrix k q ℝ) :
    (clsA X R)ᵀ = clsA X R := by
  have hW : (Rᵀ * ((Xᵀ * X)⁻¹ * R))⁻¹ᵀ = (Rᵀ * ((Xᵀ * X)⁻¹ * R))⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose,
      cls_inv_gram_transpose, Matrix.mul_assoc]
  simp only [clsA, transpose_mul, transpose_transpose, cls_inv_gram_transpose, Matrix.mul_assoc,
    hW]

omit [DecidableEq n] in
/-- `A(X'X)A = A`. -/
theorem cls_clsA_gram (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) : clsA X R * (Xᵀ * X) * clsA X R = clsA X R := by
  have hA := isUnit_iff_ne_zero.mpr hX
  have hW := isUnit_iff_ne_zero.mpr (cls_det_ne_zero X hX R hR)
  simp only [clsA]
  set G := Xᵀ * X
  set W := Rᵀ * G⁻¹ * R with hWdef
  have key : ∀ Z : Matrix q k ℝ, Rᵀ * (G⁻¹ * (R * Z)) = W * Z := fun Z => by
    rw [hWdef]; simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]
  rw [nonsing_inv_mul_cancel_left _ _ hA, key, mul_nonsing_inv_cancel_left _ _ hW]

omit [DecidableEq n] in
/-- `A(X'X)(X'X)⁻¹ = A` and `(X'X)⁻¹(X'X)A = A` (trivial forms used below). -/
theorem cls_clsA_gram_inv (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) :
    clsA X R * (Xᵀ * X) * (Xᵀ * X)⁻¹ = clsA X R ∧
      (Xᵀ * X)⁻¹ * (Xᵀ * X) * clsA X R = clsA X R := by
  have hA := isUnit_iff_ne_zero.mpr hX
  rw [Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.mul_one, nonsing_inv_mul _ hA,
    Matrix.one_mul]
  exact ⟨rfl, rfl⟩

omit [DecidableEq n] in
/-- `LL' = (X'X)⁻¹ − A`. -/
theorem cls_clsL_mul_transpose (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) : clsL X R * (clsL X R)ᵀ = clsV0 X R := by
  have hA := isUnit_iff_ne_zero.mpr hX
  have h1 := cls_clsA_gram X hX R hR
  have h2 := cls_clsA_gram_inv X hX R
  have hAt := cls_clsA_transpose X R
  simp only [clsL, clsV0, transpose_sub, transpose_mul, transpose_transpose,
    cls_inv_gram_transpose, hAt, Matrix.sub_mul, Matrix.mul_sub]
  have e1 : (Xᵀ * X)⁻¹ * Xᵀ * (X * (Xᵀ * X)⁻¹) = (Xᵀ * X)⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, nonsing_inv_mul_cancel_left _ _ hA]
  have e2 : (Xᵀ * X)⁻¹ * Xᵀ * (X * clsA X R) = clsA X R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, h2.2]
  have e3 : clsA X R * Xᵀ * (X * (Xᵀ * X)⁻¹) = clsA X R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, h2.1]
  have e4 : clsA X R * Xᵀ * (X * clsA X R) = clsA X R := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, h1]
  rw [e1, e2, e3, e4]
  abel

/-- Hansen, **Theorem 8.1** (p. 200; Exercise 8.6): in `Y = Xβ + e` with `R'β = c`, `X` of full
column rank and `R` of rank `q`,
1. `R'β̂ − c = R'(X'X)⁻¹X'e`;
2. `β̃_cls − β = ((X'X)⁻¹X' − AX')e`;
3. `ẽ = (Iₙ − P + XAX')e`;
4. `Iₙ − P + XAX'` is symmetric and idempotent;
5. `tr(Iₙ − P + XAX') = n − k + q`. -/
theorem theorem_8_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (β : k → ℝ) (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) (e : n → ℝ) :
    Rᵀ *ᵥ olsCoef X (X *ᵥ β + e) - c = (Rᵀ * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e ∧
      clsCoef X (X *ᵥ β + e) R c - β = ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e ∧
      (X *ᵥ β + e) - X *ᵥ clsCoef X (X *ᵥ β + e) R c = clsM X R *ᵥ e ∧
      ((clsM X R)ᵀ = clsM X R ∧ clsM X R * clsM X R = clsM X R) ∧
      (clsM X R).trace = Fintype.card n - Fintype.card k + Fintype.card q := by
  have hA := isUnit_iff_ne_zero.mpr hX
  have hW := isUnit_iff_ne_zero.mpr (cls_det_ne_zero X hX R hR)
  have hb := eq_1_2_14 X hX β e
  have h1 : Rᵀ *ᵥ olsCoef X (X *ᵥ β + e) - c = (Rᵀ * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e := by
    rw [← hβ, ← mulVec_sub, hb]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h2 : clsCoef X (X *ᵥ β + e) R c - β = ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e := by
    rw [eq_8_8, h1, sub_right_comm, hb, sub_mulVec]
    simp only [clsA, mulVec_mulVec, Matrix.mul_assoc]
  have h3 : (X *ᵥ β + e) - X *ᵥ clsCoef X (X *ᵥ β + e) R c = clsM X R *ᵥ e := by
    have : clsCoef X (X *ᵥ β + e) R c = β + ((Xᵀ * X)⁻¹ * Xᵀ - clsA X R * Xᵀ) *ᵥ e := by
      rw [← h2]; abel
    rw [this, clsM]
    simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, mulVec_mulVec, projMat,
      Matrix.mul_assoc]
    abel
  have hAt := cls_clsA_transpose X R
  have hPX := idem_projMat_mul_self X hX
  have hXA : projMat X * (X * clsA X R * Xᵀ) = X * clsA X R * Xᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPX]
  have hXAt : (X * clsA X R * Xᵀ) * projMat X = X * clsA X R * Xᵀ := by
    have := congrArg transpose hXA
    rwa [transpose_mul, idem_projMat_transpose, transpose_mul, transpose_mul, transpose_transpose,
      hAt, ← Matrix.mul_assoc] at this
  have hXAXA : (X * clsA X R * Xᵀ) * (X * clsA X R * Xᵀ) = X * clsA X R * Xᵀ := by
    have e : (X * clsA X R * Xᵀ) * (X * clsA X R * Xᵀ) =
        X * (clsA X R * (Xᵀ * X) * clsA X R) * Xᵀ := by simp only [Matrix.mul_assoc]
    rw [e, cls_clsA_gram X hX R hR]
  have hsym : (clsM X R)ᵀ = clsM X R := by
    rw [clsM, transpose_add, transpose_sub, transpose_one, idem_projMat_transpose,
      transpose_mul, transpose_mul, transpose_transpose, hAt, Matrix.mul_assoc]
  have hidem : clsM X R * clsM X R = clsM X R := by
    have hP := idem_projMat_idempotent X hX
    simp only [clsM, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP, hXA, hXAt, hXAXA]
    abel
  have htr : (clsM X R).trace = Fintype.card n - Fintype.card k + Fintype.card q := by
    have e : (X * clsA X R * Xᵀ).trace = Fintype.card q := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, clsA]
      set G := Xᵀ * X
      set W := Rᵀ * G⁻¹ * R with hWdef
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left _ _ hA, trace_mul_comm, Matrix.mul_assoc,
        show Rᵀ * G⁻¹ * R = W from rfl, nonsing_inv_mul _ hW, trace_one]
    rw [clsM, trace_add, ← annMat, idem_trace_annMat X hX, e]
  exact ⟨h1, h2, h3, ⟨hsym, hidem⟩, htr⟩

omit [MeasurableSpace Ω] [DecidableEq n] in
/-- `β̃ = β + Le` as functions of the error. -/
theorem cls_affine (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (β : k → ℝ) (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c)
    (ε : Ω → n → ℝ) :
    (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = fun ω => β + clsL X R *ᵥ ε ω := by
  classical
  funext ω
  rw [clsL, ← (theorem_8_1 X hX R hR β c hβ (ε ω)).2.1]
  abel

omit [DecidableEq n] in
/-- Hansen, **Theorem 8.2** (p. 200; Exercise 8.7): in the linear regression model with
`R'β = c`, `E[β̃_cls | X] = β`. -/
theorem theorem_8_2 {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (β : k → ℝ)
    (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) {ε : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => ε ω i) P) (hmean : ∀ i, ∫ ω, ε ω i ∂P = 0) :
    meanVec P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = β := by
  rw [cls_affine X hX R hR β c hβ, moments_meanVec_affine hint]
  have : meanVec P ε = 0 := funext hmean
  rw [this, mulVec_zero, add_zero]

/-- Hansen, **Theorem 8.3** (p. 200; Exercise 8.8): in the homoskedastic linear regression model
with `R'β = c`, `var[β̃_cls | X] = ((X'X)⁻¹ − (X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'(X'X)⁻¹)σ²`. -/
theorem theorem_8_3 {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (β : k → ℝ)
    (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = σ2 • clsV0 X R := by
  rw [cls_affine X hX R hR β c hβ, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, cls_clsL_mul_transpose X hX R hR]

/-- Hansen, (8.17), p. 201: `(n − k + q)s²_cls = ẽ'ẽ = e'(Iₙ − P + XAX')e`. -/
theorem eq_8_17 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (β : k → ℝ) (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) (e : n → ℝ)
    (hd : (Fintype.card n : ℝ) - Fintype.card k + Fintype.card q ≠ 0) :
    ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) * clsS2 X (X *ᵥ β + e) R c =
      e ⬝ᵥ (clsM X R *ᵥ e) := by
  obtain ⟨-, -, h3, ⟨hs, hi⟩, -⟩ := theorem_8_1 X hX R hR β c hβ e
  rw [clsS2, mul_div_cancel₀ _ hd, h3]
  have : e ⬝ᵥ (((clsM X R)ᵀ * clsM X R) *ᵥ e) = (clsM X R *ᵥ e) ⬝ᵥ (clsM X R *ᵥ e) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [← this, hs, hi]

/-- Hansen, **Theorem 8.4** (p. 201; Exercise 8.9): in the homoskedastic linear regression model
with `R'β = c` (and `n − k + q ≠ 0`), `E[s²_cls | X] = σ²` and `E[V̂⁰_β̃ | X] = V⁰_β̃`. -/
theorem theorem_8_4 {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (β : k → ℝ)
    (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1)
    (hd : (Fintype.card n : ℝ) - Fintype.card k + Fintype.card q ≠ 0) :
    ∫ ω, clsS2 X (X *ᵥ β + ε ω) R c ∂P = σ2 ∧
      ∀ i j, ∫ ω, clsV0 X R i j * clsS2 X (X *ᵥ β + ε ω) R c ∂P = σ2 * clsV0 X R i j := by
  have h : ∀ ω, clsS2 X (X *ᵥ β + ε ω) R c = ε ω ⬝ᵥ (clsM X R *ᵥ ε ω) /
      ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) := fun ω => by
    rw [← eq_8_17 X hX R hR β c hβ (ε ω) hd, mul_div_cancel_left₀ _ hd]
  have hs : ∫ ω, clsS2 X (X *ᵥ β + ε ω) R c ∂P = σ2 := by
    simp_rw [h]
    rw [integral_div, moments_quadForm hε, Matrix.mul_one,
      (theorem_8_1 X hX R hR β c hβ 0).2.2.2.2, mul_div_assoc, div_self hd, mul_one]
  refine ⟨hs, fun i j => ?_⟩
  rw [integral_const_mul, hs, mul_comm]

/-! ### The Hausman equality (8.18) -/

/-- Hansen, (8.18), p. 202, and the two displays before it: in the homoskedastic linear
regression model with `R'β = c`,
`cov(β̂ − β̃, β̃ | X) = 0`, `cov(β̂, β̃ | X) = var(β̃ | X)`,
`var(β̂ − β̃ | X) = var(β̂ | X) − var(β̃ | X) = (X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'(X'X)⁻¹σ²`, and this
difference is positive semidefinite (CLS is more efficient than OLS). -/
theorem eq_8_18 {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (β : k → ℝ)
    (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω) - clsCoef X (X *ᵥ β + ε ω) R c)
        (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = 0 ∧
      crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω)) (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) =
        varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω) - clsCoef X (X *ᵥ β + ε ω) R c) =
        varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) -
          varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) -
          varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = σ2 • clsA X R ∧
      (clsA X R).PosSemidef := by
  have hA := isUnit_iff_ne_zero.mpr hX
  have hd : (fun ω => olsCoef X (X *ᵥ β + ε ω) - clsCoef X (X *ᵥ β + ε ω) R c) =
      fun ω => (0 : k → ℝ) + (clsA X R * Xᵀ) *ᵥ ε ω := by
    funext ω
    have h1 := congrFun (moments_ols_affine X hX β ε) ω
    have h2 := congrFun (cls_affine X hX R hR β c hβ ε) ω
    rw [h1, h2, clsL, sub_mulVec, zero_add]
    abel
  have hols := moments_ols_affine X hX β ε
  have hcls := cls_affine X hX R hR β c hβ ε
  have hAt := cls_clsA_transpose X R
  have h2 := cls_clsA_gram_inv X hX R
  have hAg := cls_clsA_gram X hX R hR
  have hvar_ols : varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) = σ2 • (Xᵀ * X)⁻¹ := by
    rw [hols, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, moments_A_At X hX]
  have hvar_cls := theorem_8_3 X hX R hR β c hβ hε
  -- `AX'L' = A − A(X'X)A = 0`
  have hAXL : clsA X R * Xᵀ * (clsL X R)ᵀ = 0 := by
    simp only [clsL, transpose_sub, transpose_mul, transpose_transpose, cls_inv_gram_transpose,
      hAt, Matrix.mul_sub]
    have e1 : clsA X R * Xᵀ * (X * (Xᵀ * X)⁻¹) = clsA X R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, h2.1]
    have e2 : clsA X R * Xᵀ * (X * clsA X R) = clsA X R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, hAg]
    rw [e1, e2, sub_self]
  have hc1 : crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω) - clsCoef X (X *ᵥ β + ε ω) R c)
      (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = 0 := by
    rw [hd, hcls, moments_crossCov_affine hε.memLp, hε.var_eq, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hAXL, smul_zero]
  have hc2 : crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω))
      (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) =
        varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) := by
    rw [hols, hcls, moments_crossCov_affine hε.memLp, moments_varMat_affine hε.memLp,
      hε.var_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
    congr 1
    have : (Xᵀ * X)⁻¹ * Xᵀ = clsL X R + clsA X R * Xᵀ := by rw [clsL]; abel
    rw [this, Matrix.add_mul, hAXL, add_zero]
  have hdiff : varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) -
      varMat P (fun ω => clsCoef X (X *ᵥ β + ε ω) R c) = σ2 • clsA X R := by
    rw [hvar_ols, hvar_cls, clsV0, ← smul_sub, sub_sub_cancel]
  have hv3 : varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω) - clsCoef X (X *ᵥ β + ε ω) R c) =
      σ2 • clsA X R := by
    rw [hd, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, transpose_mul, transpose_transpose, hAt]
    congr 1
    have e : clsA X R * Xᵀ * (X * clsA X R) = clsA X R * (Xᵀ * X) * clsA X R := by
      simp only [Matrix.mul_assoc]
    rw [e, hAg]
  have hpsd : (clsA X R).PosSemidef := by
    have hWp := (cls_posDef X hX R hR).inv
    have h := hWp.posSemidef.mul_mul_conjTranspose_same ((Xᵀ * X)⁻¹ * R)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, cls_inv_gram_transpose] at h
    have e : (Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ * (Rᵀ * (Xᵀ * X)⁻¹) = clsA X R := by
      simp only [clsA, Matrix.mul_assoc]
    rwa [e] at h
  exact ⟨hc1, hc2, hv3.trans hdiff.symm, hdiff, hpsd⟩

/-! ### The normal regression model: Theorem 8.5 -/

/-- `L(Iₙ − P + XAX') = 0`: `β̃ − β` and `ẽ` are uncorrelated (Hansen, p. 201). -/
theorem cls_clsL_mul_clsM (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) : clsL X R * clsM X R = 0 := by
  have hA := isUnit_iff_ne_zero.mpr hX
  have h2 := cls_clsA_gram_inv X hX R
  have hAg := cls_clsA_gram X hX R hR
  have hXtP : Xᵀ * projMat X = Xᵀ := by
    have := congrArg transpose (idem_projMat_mul_self X hX)
    rwa [transpose_mul, idem_projMat_transpose] at this
  simp only [clsL, clsM, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one]
  have e1 : (Xᵀ * X)⁻¹ * Xᵀ * projMat X = (Xᵀ * X)⁻¹ * Xᵀ := by rw [Matrix.mul_assoc, hXtP]
  have e2 : clsA X R * Xᵀ * projMat X = clsA X R * Xᵀ := by rw [Matrix.mul_assoc, hXtP]
  have e3 : (Xᵀ * X)⁻¹ * Xᵀ * (X * clsA X R * Xᵀ) = clsA X R * Xᵀ := by
    have : (Xᵀ * X)⁻¹ * Xᵀ * (X * clsA X R * Xᵀ) = (Xᵀ * X)⁻¹ * (Xᵀ * X) * clsA X R * Xᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, h2.2]
  have e4 : clsA X R * Xᵀ * (X * clsA X R * Xᵀ) = clsA X R * Xᵀ := by
    have : clsA X R * Xᵀ * (X * clsA X R * Xᵀ) = clsA X R * (Xᵀ * X) * clsA X R * Xᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hAg]
  rw [e1, e2, e3, e4]
  abel

/-- `rank(Iₙ − P + XAX') = n − k + q`. -/
theorem cls_rank_clsM (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) :
    ((clsM X R).rank : ℝ) = Fintype.card n - Fintype.card k + Fintype.card q := by
  obtain ⟨-, -, -, ⟨hs, hi⟩, ht⟩ := theorem_8_1 X hX R hR 0 0 (by rw [mulVec_zero]) 0
  have hH : (clsM X R).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  rw [(idem_rank_eq_trace hH hi).1, ht]

omit [DecidableEq n] in
/-- `k ≤ n` when `X'X` is nonsingular. -/
theorem cls_card_le (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    Fintype.card k ≤ Fintype.card n := by
  have h1 : (Xᵀ * X).rank = Fintype.card k :=
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hX))
  have h2 := rank_mul_le_right Xᵀ X
  have h3 := rank_le_card_height X
  omega

/-- Hansen, **Theorem 8.5** (p. 202) with the derivation on p. 201: in the normal linear
regression model `Y = Xβ + e`, `e ~ N(0, Iₙσ²)` (`σ > 0`), with constraint `R'β = c` (`q ≥ 1`),
1. `β̃_cls ~ N(β, V⁰_β̃)` with `V⁰_β̃ = ((X'X)⁻¹ − A)σ²`;
2. `(n − k + q)s²_cls/σ² ~ χ²_{n−k+q}`;
3. `β̃_cls − β` and `(n − k + q)s²_cls` are independent;
4. if `V⁰_β̃` has a positive `j`-th diagonal entry, `T = (β̃ⱼ − βⱼ)/s(β̃ⱼ) ~ t_{n−k+q}`. -/
theorem theorem_8_5 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q)
    (hq : 0 < Fintype.card q) (β : k → ℝ) (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) :
    HasLaw (fun ω => toLp 2 (clsCoef X (X *ᵥ β + ofLp (ε ω)) R c))
        (multivariateGaussian (toLp 2 β) (σ ^ 2 • clsV0 X R)) P ∧
      HasLaw (fun ω => ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) *
          clsS2 X (X *ᵥ β + ofLp (ε ω)) R c / σ ^ 2)
        (chiSq (Fintype.card n - Fintype.card k + Fintype.card q)) P ∧
      IndepFun (fun ω => clsCoef X (X *ᵥ β + ofLp (ε ω)) R c - β)
        (fun ω => ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) *
          clsS2 X (X *ᵥ β + ofLp (ε ω)) R c) P ∧
      ∀ j, 0 < clsV0 X R j j →
        HasLaw (fun ω => clsT X (X *ᵥ β + ofLp (ε ω)) R c j (β j))
          (studentT (Fintype.card n - Fintype.card k + Fintype.card q)) P := by
  set m := Fintype.card n - Fintype.card k + Fintype.card q with hm
  have hkn := cls_card_le X hX
  have hmR : (m : ℝ) = (Fintype.card n : ℝ) - Fintype.card k + Fintype.card q := by
    rw [hm, Nat.cast_add, Nat.cast_sub hkn]
  have hd : (Fintype.card n : ℝ) - Fintype.card k + Fintype.card q ≠ 0 := by
    rw [← hmR]; exact Nat.cast_ne_zero.2 (by omega)
  have hrank := cls_rank_clsM X hX R hR
  have hrankN : (clsM X R).rank = m := by
    have : ((clsM X R).rank : ℝ) = (m : ℝ) := by rw [hrank, hmR]
    exact_mod_cast this
  obtain ⟨-, -, -, ⟨hs, hi⟩, -⟩ := theorem_8_1 X hX R hR β c hβ 0
  have hH : (clsM X R).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have hcls : ∀ ω, clsCoef X (X *ᵥ β + ofLp (ε ω)) R c = β + clsL X R *ᵥ ofLp (ε ω) :=
    fun ω => congrFun (cls_affine X hX R hR β c hβ fun ω => ofLp (ε ω)) ω
  have hss : ∀ ω, ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) *
      clsS2 X (X *ᵥ β + ofLp (ε ω)) R c = ofLp (ε ω) ⬝ᵥ (clsM X R *ᵥ ofLp (ε ω)) :=
    fun ω => eq_8_17 X hX R hR β c hβ _ hd
  -- (1)
  have h1 : HasLaw (fun ω => toLp 2 (clsCoef X (X *ᵥ β + ofLp (ε ω)) R c))
      (multivariateGaussian (toLp 2 β) (σ ^ 2 • clsV0 X R)) P := by
    have hmap := gq_affine (0 : EuclideanSpace ℝ n) (normal_cov_psd σ) (toLp 2 β) (clsL X R)
    have hf : Measurable (fun x : EuclideanSpace ℝ n => toLp 2 β + toLp 2 (clsL X R *ᵥ ofLp x)) :=
      (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop)) |>.const_add _
    have hlaw := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ n)
      (σ ^ 2 • (1 : Matrix n n ℝ))) hf.aemeasurable).comp hε
    rw [hmap] at hlaw
    simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, cls_clsL_mul_transpose X hX R hR] at hlaw
    refine hlaw.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, hcls, WithLp.toLp_add]
  -- (2)
  have hq2 : HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ (clsM X R *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq m) P := by
    have h := gq_quadForm_scaled hσ hε hH hi (by rw [hrankN]; omega)
    rwa [hrankN] at h
  have h2 : HasLaw (fun ω => ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) *
      clsS2 X (X *ᵥ β + ofLp (ε ω)) R c / σ ^ 2) (chiSq m) P :=
    hq2.congr (ae_of_all _ fun ω => by simp only [hss])
  -- (3)
  have hI := gq_linear_quad_indep_scaled hσ hε (clsL X R) hH hi (cls_clsL_mul_clsM X hX R hR)
  have h3 : IndepFun (fun ω => clsCoef X (X *ᵥ β + ofLp (ε ω)) R c - β)
      (fun ω => ((Fintype.card n : ℝ) - Fintype.card k + Fintype.card q) *
        clsS2 X (X *ᵥ β + ofLp (ε ω)) R c) P := by
    refine hI.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simp only [hcls, add_sub_cancel_left]
    · simp only [hss]
  refine ⟨h1, h2, h3, fun j hj => ?_⟩
  -- (4)
  set v := σ ^ 2 * clsV0 X R j j with hvdef
  have hv : 0 < v := mul_pos (pow_pos hσ 2) hj
  have hS : (σ ^ 2 • clsV0 X R).PosSemidef := by
    have := (normal_cov_psd σ (n := n)).mul_mul_conjTranspose_same (clsL X R)
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      cls_clsL_mul_transpose X hX R hR] at this
    exact this
  have hZ0 := (measurePreserving_eval_multivariateGaussian hS (i := j)).comp_hasLaw h1
  simp only [Matrix.smul_apply, smul_eq_mul] at hZ0
  have hstd : HasLaw (fun x : ℝ => (x - β j) / Real.sqrt v) (gaussianReal 0 1)
      (gaussianReal (β j) v.toNNReal) := by
    refine ⟨((measurable_id.sub_const _).div_const _).aemeasurable, ?_⟩
    have e : (fun x : ℝ => (x - β j) / Real.sqrt v) =
        (fun x => x / Real.sqrt v) ∘ (fun x => x + -β j) := by
      funext x; simp [sub_eq_add_neg]
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_add_const,
      gaussianReal_map_div_const]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hv.le, hv.le, hv.ne']
  have hZ : HasLaw (fun ω => (clsL X R *ᵥ ofLp (ε ω)) j / Real.sqrt v) (gaussianReal 0 1) P := by
    refine (hstd.comp hZ0).congr (ae_of_all _ fun ω => ?_)
    simp [Function.comp, hcls, hvdef]
  have hI' := hI.comp (φ := fun u => u j / Real.sqrt v) (ψ := fun x => x / σ ^ 2)
    (by fun_prop) (by fun_prop)
  have ht := tf_hasLaw_studentT hZ hq2 hI'
  refine ht.congr (ae_of_all _ fun ω => ?_)
  simp only
  have hs2 : clsS2 X (X *ᵥ β + ofLp (ε ω)) R c =
      σ ^ 2 * (ofLp (ε ω) ⬝ᵥ (clsM X R *ᵥ ofLp (ε ω)) / σ ^ 2) / m := by
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne'), ← hss, hmR, mul_div_cancel_left₀ _ hd]
  rw [clsT, hcls, hs2, Pi.add_apply, add_sub_cancel_left,
    show clsV0 X R j j * (σ ^ 2 * (ofLp (ε ω) ⬝ᵥ (clsM X R *ᵥ ofLp (ε ω)) / σ ^ 2) / m) =
      v * (ofLp (ε ω) ⬝ᵥ (clsM X R *ᵥ ofLp (ε ω)) / σ ^ 2 / m) by rw [hvdef]; ring,
    Real.sqrt_mul hv.le, div_div]
  exact (div_div _ _ _).symm

/-! ### Degenerate coordinates and independence under normality -/

omit [DecidableEq n] in
/-- Hansen, p. 201 (corrections item 5): for a coefficient fixed by the restrictions the variance
`V⁰_β̃` has a zero diagonal entry: under the exclusion restriction (8.2), `[V⁰_β̃]ⱼⱼ = 0` for
every excluded coefficient `j`, so the `t`-statistic of Theorem 8.5 is `0/0` there. -/
theorem cls_vzero_excluded {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (X : Matrix n (k₁ ⊕ k₂) ℝ) (hX : (Xᵀ * X).det ≠ 0) (j : k₂) :
    clsV0 X (exclR k₁ k₂) (Sum.inr j) (Sum.inr j) = 0 := by
  classical
  have hR : (exclR k₁ k₂).rank = Fintype.card k₂ := by
    exact (loewner_rank_eq_card_iff_injective _).2 cls_exclR_injective
  have hW := isUnit_iff_ne_zero.mpr (cls_det_ne_zero X hX (exclR k₁ k₂) hR)
  -- `R'V⁰ = R'(X'X)⁻¹ − R'(X'X)⁻¹R W⁻¹R'(X'X)⁻¹ = 0`
  have hRV : (exclR k₁ k₂)ᵀ * clsV0 X (exclR k₁ k₂) = 0 := by
    simp only [clsV0, clsA, Matrix.mul_sub]
    have : (exclR k₁ k₂)ᵀ * ((Xᵀ * X)⁻¹ * exclR k₁ k₂ *
        ((exclR k₁ k₂)ᵀ * (Xᵀ * X)⁻¹ * exclR k₁ k₂)⁻¹ * (exclR k₁ k₂)ᵀ * (Xᵀ * X)⁻¹) =
        ((exclR k₁ k₂)ᵀ * (Xᵀ * X)⁻¹ * exclR k₁ k₂) *
          ((exclR k₁ k₂)ᵀ * (Xᵀ * X)⁻¹ * exclR k₁ k₂)⁻¹ * ((exclR k₁ k₂)ᵀ * (Xᵀ * X)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, mul_nonsing_inv _ hW, Matrix.one_mul, sub_self]
  have h := congrFun (congrFun hRV j) (Sum.inr j)
  simpa [exclR, mul_apply, Fintype.sum_sum_type, transpose_fromRows, fromCols,
    Matrix.one_apply] using h

/-- Hansen, p. 202 (corrections item 6): in the *normal* regression model `β̂_ols − β̃_cls` and
`β̃_cls` are independent (they are jointly normal and uncorrelated by `eq_8_18`). -/
theorem cls_indep_diff {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (β : k → ℝ)
    (c : q → ℝ) (hβ : Rᵀ *ᵥ β = c) :
    IndepFun (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) - clsCoef X (X *ᵥ β + ofLp (ε ω)) R c)
      (fun ω => clsCoef X (X *ᵥ β + ofLp (ε ω)) R c) P := by
  have hZ := gq_standardise hσ hε
  have hAt := cls_clsA_transpose X R
  have hAXL : clsA X R * Xᵀ * (clsL X R)ᵀ = 0 := by
    have h2 := cls_clsA_gram_inv X hX R
    have hAg := cls_clsA_gram X hX R hR
    simp only [clsL, transpose_sub, transpose_mul, transpose_transpose, cls_inv_gram_transpose,
      hAt, Matrix.mul_sub]
    have e1 : clsA X R * Xᵀ * (X * (Xᵀ * X)⁻¹) = clsA X R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, h2.1]
    have e2 : clsA X R * Xᵀ * (X * clsA X R) = clsA X R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, hAg]
    rw [e1, e2, sub_self]
  have hI := (gq_indepFun_mulVec hZ (clsA X R * Xᵀ) (clsL X R) hAXL).comp
    (φ := fun u : k → ℝ => σ • u) (ψ := fun u : k → ℝ => β + σ • u) (by fun_prop)
    (by fun_prop)
  have hcls : ∀ ω, clsCoef X (X *ᵥ β + ofLp (ε ω)) R c = β + clsL X R *ᵥ ofLp (ε ω) :=
    fun ω => congrFun (cls_affine X hX R hR β c hβ fun ω => ofLp (ε ω)) ω
  have hols : ∀ ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ ofLp (ε ω) :=
    fun ω => congrFun (moments_ols_affine X hX β fun ω => ofLp (ε ω)) ω
  have hsc : ∀ (M : Matrix k n ℝ) ω, σ • (M *ᵥ ofLp (σ⁻¹ • ε ω)) = M *ᵥ ofLp (ε ω) := by
    intro M ω
    rw [WithLp.ofLp_smul, mulVec_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  refine hI.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · simp only [Function.comp, hsc, hcls, hols, clsL, sub_mulVec]
    abel
  · simp only [Function.comp, hsc, hcls]

end Hansen.RestrictedEstimation
