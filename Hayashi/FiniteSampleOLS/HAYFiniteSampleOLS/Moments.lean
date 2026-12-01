/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Restricted
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Finite-sample moments of OLS and GLS

Hayashi, *Econometrics* (2000), §1.3, pp. 27–31 (Propositions 1.1–1.2), §1.6, pp. 54–60
(Proposition 1.7, WLS, Review Questions 1.6.1–1.6.4) and Analytical Exercise 7, pp. 75–76.

**Conditioning.** Everything in Hayashi's Chapter 1 is conditional on `X`. We formalise it
conditionally on a *fixed realisation* of `X`: `X` is a deterministic `n × K` matrix and the
error `ε` is a random vector on a probability space `(Ω, P)`, with
`E(ε) = 0`, `Var(ε) = σ²V` (`ErrorMoments`; `V = I` is Assumption 1.4, a general positive
definite `V` is (1.6.1)). Every statement "conditional on `X`" then holds for every `X`
satisfying the rank condition, which is how Hayashi's conditional statements are to be read; the
unconditional versions via the law of total expectation are in `Conditioning`. This is a
departure in form, recorded in `docs/corrections.md`.

Proved:
* the mean and covariance matrices of affine maps of `ε` (`moments_meanVec_affine`,
  `moments_crossCov_affine`);
* **Proposition 1.1** (a) unbiasedness, (b) `Var(b) = σ²(X'X)⁻¹`, (c) Gauss–Markov,
  (d) `Cov(b, e) = 0`, with (1.3.1); **Proposition 1.2**, `E(s²) = σ²`;
* the GLS estimator (1.6.5), the transformation `V⁻¹ = C'C` (1.6.2) and the transformed model
  (1.6.3)–(1.6.4), **Proposition 1.7** (a)–(c), WLS, and Review Questions 1.6.1–1.6.4;
* Analytical Exercise 7(a) and 7(b) for *linear* unbiased estimators, the variance algebra of the
  hint to 7(b), and a counterexample to 7(b) as printed ("any unbiased estimator"); 7(c);
* non-vacuity: Gaussian errors `N(0, σ²V)` satisfy `ErrorMoments` (`moments_gaussian`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω]
variable {n k l : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype l]

/-- The mean vector `E(u)` of a random vector `u`. -/
noncomputable def meanVec (P : Measure Ω) (u : Ω → k → ℝ) : k → ℝ := fun i => ∫ ω, u ω i ∂P

/-- The covariance matrix `Cov(u, v) = E[(u − Eu)(v − Ev)']`. -/
noncomputable def crossCov (P : Measure Ω) (u : Ω → k → ℝ) (v : Ω → l → ℝ) : Matrix k l ℝ :=
  Matrix.of fun i j => cov[fun ω => u ω i, fun ω => v ω j; P]

/-- The variance matrix `Var(u) = Cov(u, u)`. -/
noncomputable def varMat (P : Measure Ω) (u : Ω → k → ℝ) : Matrix k k ℝ := crossCov P u u

variable (n) in
/-- Hayashi, Assumptions 1.2 and 1.4 (pp. 7, 10) for a fixed `X`, and their generalisation (1.6.1)
(p. 55): the error vector has finite second moments, mean zero and variance `σ²V`, `σ² > 0`, `V`
positive definite. Assumption 1.4 is `V = I`. -/
structure ErrorMoments (P : Measure Ω) (ε : Ω → n → ℝ) (σ2 : ℝ) (V : Matrix n n ℝ) : Prop where
  memLp : ∀ i, MemLp (fun ω => ε ω i) 2 P
  mean_zero : ∀ i, ∫ ω, ε ω i ∂P = 0
  var_eq : varMat P ε = σ2 • V
  σ2_pos : 0 < σ2
  posDef : V.PosDef

omit [Fintype k] [DecidableEq k] in
/-- The mean of an affine map of a random vector: `E(a + Aε) = a + A·E(ε)`. -/
theorem moments_meanVec_affine {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → n → ℝ} (hε : ∀ i, Integrable (fun ω => ε ω i) P) (a : k → ℝ) (A : Matrix k n ℝ) :
    meanVec P (fun ω => a + A *ᵥ ε ω) = a + A *ᵥ meanVec P ε := by
  ext i
  simp only [meanVec, Pi.add_apply, mulVec, dotProduct]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => (hε j).const_mul _),
    integral_const, integral_finsetSum _ fun j _ => (hε j).const_mul _]
  simp [integral_const_mul]

omit [Fintype k] [DecidableEq k] [Fintype l] in
/-- The covariance matrix of affine maps of a random vector:
`Cov(a + Aε, c + Bε) = A·Var(ε)·B'`. -/
theorem moments_crossCov_affine {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (a : k → ℝ) (A : Matrix k n ℝ) (c : l → ℝ)
    (B : Matrix l n ℝ) :
    crossCov P (fun ω => a + A *ᵥ ε ω) (fun ω => c + B *ᵥ ε ω) = A * varMat P ε * Bᵀ := by
  ext i j
  have hA : Integrable (fun ω => ∑ t, A i t * ε ω t) P :=
    integrable_finsetSum _ fun t _ => ((hε t).integrable one_le_two).const_mul _
  have hB : Integrable (fun ω => ∑ t, B j t * ε ω t) P :=
    integrable_finsetSum _ fun t _ => ((hε t).integrable one_le_two).const_mul _
  simp only [crossCov, varMat, of_apply, Pi.add_apply, mulVec, dotProduct]
  rw [covariance_const_add_left hA, covariance_const_add_right hB,
    covariance_fun_sum_fun_sum (X := fun t ω => A i t * ε ω t) (Y := fun t ω => B j t * ε ω t)
      (fun t => (hε t).const_mul _) (fun t => (hε t).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, mul_apply, transpose_apply,
    of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

omit [Fintype k] [DecidableEq k] in
/-- The variance of an affine map: `Var(a + Aε) = A·Var(ε)·A'`. -/
theorem moments_varMat_affine {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ}
    (hε : ∀ i, MemLp (fun ω => ε ω i) 2 P) (a : k → ℝ) (A : Matrix k n ℝ) :
    varMat P (fun ω => a + A *ᵥ ε ω) = A * varMat P ε * Aᵀ :=
  moments_crossCov_affine hε a A a A

omit [MeasurableSpace Ω] in
/-- The OLS estimator is `b = β + (X'X)⁻¹X'ε`. -/
theorem moments_ols_affine (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (ε : Ω → n → ℝ) :
    (fun ω => olsCoef X (X *ᵥ β + ε ω)) = fun ω => β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ ε ω := by
  funext ω
  rw [← mulVec_mulVec, ← eq_1_2_14 X hX β (ε ω)]
  abel

/-- **Proposition 1.1(a)** (Hayashi, p. 27, unbiasedness): under Assumptions 1.1–1.3 (for a fixed
`X` of full column rank and `E(ε) = 0`), `E(b) = β`. -/
theorem prop_1_1_a {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => ε ω i) P) (hmean : ∀ i, ∫ ω, ε ω i ∂P = 0) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + ε ω)) = β := by
  rw [moments_ols_affine X hX, moments_meanVec_affine hint]
  have : meanVec P ε = 0 := funext hmean
  rw [this, mulVec_zero, add_zero]

/-- `(X'X)⁻¹X'X(X'X)⁻¹ = (X'X)⁻¹`, i.e. `AA' = (X'X)⁻¹` for `A = (X'X)⁻¹X'`. -/
theorem moments_A_At (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    ((Xᵀ * X)⁻¹ * Xᵀ) * ((Xᵀ * X)⁻¹ * Xᵀ)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX),
    Matrix.mul_one]

/-- **Proposition 1.1(b)** (Hayashi, p. 27): under Assumptions 1.1–1.4,
`Var(b) = σ²(X'X)⁻¹`. -/
theorem prop_1_1_b {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) = σ2 • (Xᵀ * X)⁻¹ := by
  rw [moments_ols_affine X hX, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, moments_A_At X hX]

/-- The Gauss–Markov matrix inequality, in the generality of GLS: if `V > 0`, `X'V⁻¹X` is
nonsingular and `CX = I`, then `CVC' − (X'V⁻¹X)⁻¹ = DVD' ≥ 0` with
`D = C − (X'V⁻¹X)⁻¹X'V⁻¹`. With `V = I` this is the proof of Proposition 1.1(c) (Hayashi,
pp. 29–30); in general it is Proposition 1.7(c). -/
theorem moments_gm_matrix [DecidableEq n] {V : Matrix n n ℝ} (hV : V.PosDef) (X : Matrix n k ℝ)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (C : Matrix k n ℝ) (hCX : C * X = 1) :
    (C * V * Cᵀ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hGu : IsUnit (Xᵀ * V⁻¹ * X).det := isUnit_iff_ne_zero.mpr hXV
  have hVt : Vᵀ = V := hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  set G := (Xᵀ * V⁻¹ * X)⁻¹ with hG
  have hGt : Gᵀ = G := by
    rw [hG, transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  have hXC : Xᵀ * Cᵀ = 1 := by rw [← transpose_mul, hCX, transpose_one]
  set D := C - G * Xᵀ * V⁻¹ with hD
  have hDt : Dᴴ = Cᵀ - V⁻¹ * X * G := by
    rw [conjTranspose_eq_transpose_of_trivial, hD, transpose_sub, transpose_mul, transpose_mul,
      hVit, hGt, transpose_transpose, Matrix.mul_assoc]
  have key : D * V * Dᴴ = C * V * Cᵀ - G := by
    rw [hDt, hD]
    have e1 : V * (V⁻¹ * (X * G)) = X * G := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hVu, Matrix.one_mul]
    have e2 : V⁻¹ * (V * Cᵀ) = Cᵀ := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hVu, Matrix.one_mul]
    have e3 : G * (Xᵀ * (V⁻¹ * (X * G))) = G := by
      rw [show Xᵀ * (V⁻¹ * (X * G)) = Xᵀ * V⁻¹ * X * G by simp only [Matrix.mul_assoc],
        ← Matrix.mul_assoc, hG, nonsing_inv_mul _ hGu, Matrix.one_mul]
    have e4 : C * (X * G) = G := by rw [← Matrix.mul_assoc, hCX, Matrix.one_mul]
    have e5 : G * (Xᵀ * Cᵀ) = G := by rw [hXC, Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, e1, e2, e3, e4, e5]
    abel
  rw [← key]
  exact hV.posSemidef.mul_mul_conjTranspose_same D

/-- Unbiasedness of a linear estimator `Cy` for every `β` forces `CX = I` (Hayashi, p. 29). -/
theorem moments_unbiased_CX {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    {ε : Ω → n → ℝ} (hint : ∀ i, Integrable (fun ω => ε ω i) P)
    (hmean : ∀ i, ∫ ω, ε ω i ∂P = 0) (C : Matrix k n ℝ)
    (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = β) : C * X = 1 := by
  have hm : ∀ β, (C * X) *ᵥ β = β := fun β => by
    have h := hunb β
    rw [show (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = fun ω => (C * X) *ᵥ β + C *ᵥ ε ω by
      funext ω; rw [mulVec_add, mulVec_mulVec], moments_meanVec_affine hint,
      show meanVec P ε = 0 from funext hmean, mulVec_zero, add_zero] at h
    exact h
  ext i j
  have := congrFun (hm (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply, one_apply, eq_comm] using this

/-- **Proposition 1.1(c)** (Hayashi, p. 27, the **Gauss–Markov Theorem**): under Assumptions
1.1–1.4, for any estimator `β̂ = Cy` linear in `y` and unbiased (`E(β̂) = β` for every `β`),
`Var(β̂) − Var(b)` is positive semidefinite. -/
theorem prop_1_1_c {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1)
    (C : Matrix k n ℝ) (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = β) (β : k → ℝ) :
    (varMat P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) -
      varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω))).PosSemidef := by
  have hint := fun i => (hε.memLp i).integrable one_le_two
  have hCX := moments_unbiased_CX X hint hε.mean_zero C hunb
  have hVC : varMat P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = σ2 • (C * (1 : Matrix n n ℝ) * Cᵀ) := by
    rw [show (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = fun ω => (C * X) *ᵥ β + C *ᵥ ε ω by
      funext ω; rw [mulVec_add, mulVec_mulVec], moments_varMat_affine hε.memLp, hε.var_eq,
      Matrix.mul_smul, Matrix.smul_mul]
  have hGM := moments_gm_matrix PosDef.one X (by rwa [inv_one, Matrix.mul_one]) C hCX
  rw [inv_one, Matrix.mul_one, Matrix.mul_one] at hGM
  rw [hVC, prop_1_1_b X hX β hε, ← smul_sub, Matrix.mul_one]
  exact hGM.smul hε.σ2_pos.le

/-- Hayashi, (1.3.1), p. 27: Gauss–Markov coefficient by coefficient,
`Var(β̂_j) ≥ Var(b_j)`. -/
theorem eq_1_3_1 {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1)
    (C : Matrix k n ℝ) (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = β) (β : k → ℝ)
    (j : k) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) j j ≤
      varMat P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) j j := by
  have := (prop_1_1_c X hX hε C hunb β).diag_nonneg (i := j)
  rw [Matrix.sub_apply] at this
  linarith

/-- **Proposition 1.1(d)** (Hayashi, p. 27; Review Question 1.3.6): under Assumptions 1.1–1.4,
`Cov(b, e) = 0`. -/
theorem prop_1_1_d {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω)) (fun ω => olsResid X (X *ᵥ β + ε ω)) = 0 := by
  rw [moments_ols_affine X hX,
    show (fun ω => olsResid X (X *ᵥ β + ε ω)) = fun ω => 0 + annMat X *ᵥ ε ω by
      funext ω; rw [zero_add, alg_resid_eq_ann_err X hX],
    moments_crossCov_affine hε.memLp, hε.var_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    idem_annMat_transpose, Matrix.mul_assoc, idem_transpose_mul_annMat X hX, Matrix.mul_zero,
    smul_zero]

omit [Fintype n] in
/-- `E(εᵢεⱼ) = σ²Vᵢⱼ` under `ErrorMoments`. -/
theorem moments_second {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ} {σ2 : ℝ}
    {V : Matrix n n ℝ} (hε : ErrorMoments n P ε σ2 V) (i j : n) :
    ∫ ω, ε ω i * ε ω j ∂P = σ2 * V i j := by
  have h1 := covariance_eq_sub (hε.memLp i) (hε.memLp j)
  have h2 : cov[fun ω => ε ω i, fun ω => ε ω j; P] = σ2 * V i j := by
    have := congrFun (congrFun hε.var_eq i) j
    simpa [varMat, crossCov] using this
  rw [hε.mean_zero, hε.mean_zero, mul_zero, sub_zero, h2] at h1
  simpa [Pi.mul_apply] using h1.symm

/-- `E(ε'Aε) = σ²·tr(AV)` for any fixed matrix `A` (the trace argument of Hayashi, p. 31). -/
theorem moments_quadForm {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ} {σ2 : ℝ}
    {V : Matrix n n ℝ} (hε : ErrorMoments n P ε σ2 V) (A : Matrix n n ℝ) :
    ∫ ω, ε ω ⬝ᵥ (A *ᵥ ε ω) ∂P = σ2 * (A * V).trace := by
  have hint : ∀ i j, Integrable (fun ω => ε ω i * (A i j * ε ω j)) P := fun i j => by
    simpa [mul_left_comm] using ((hε.memLp i).integrable_mul (hε.memLp j)).const_mul (A i j)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [trace, diag, mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun ω => ε ω i * (A i j * ε ω j)) = fun ω => A i j * (ε ω i * ε ω j) by
    funext ω; ring, integral_const_mul, moments_second hε]
  have hV : V j i = V i j := by simpa using hε.posDef.isHermitian.apply i j
  rw [hV]; ring

/-- **Proposition 1.2** (Hayashi, p. 30, unbiasedness of `s²`): under Assumptions 1.1–1.4 and
`n > K`, `E(s²) = σ²`. -/
theorem prop_1_2 {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1)
    (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, olsS2 X (X *ᵥ β + ε ω) ∂P = σ2 := by
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hnk.ne')
  have h : ∀ ω, olsS2 X (X *ᵥ β + ε ω) = ε ω ⬝ᵥ (annMat X *ᵥ ε ω) /
      ((Fintype.card n : ℝ) - Fintype.card k) := fun ω => by
    rw [olsS2, ← (eq_1_2_12 X hX β (ε ω)).2]
  simp_rw [h]
  rw [integral_div, moments_quadForm hε, Matrix.mul_one, idem_trace_annMat X hX, mul_div_assoc,
    div_self hd, mul_one]

/-- Hayashi, Review Question 1.3.5, p. 32: with data on `ε`, `ε'ε/n` is unbiased for `σ²`. -/
theorem review_1_3_5 {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] [Nonempty n]
    {ε : Ω → n → ℝ} {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    ∫ ω, ε ω ⬝ᵥ ε ω / Fintype.card n ∂P = σ2 := by
  have := moments_quadForm hε 1
  simp only [one_mulVec, Matrix.mul_one, trace_one] at this
  rw [integral_div, this, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    mul_one]

/-! ### Non-vacuity: Gaussian errors -/

/-- Non-vacuity of `ErrorMoments` (Hayashi, (1.4.1) and (1.6.1)): on `Ω = ℝⁿ` with the law
`N(0, σ²V)`, `σ² > 0`, `V > 0`, the coordinate vector satisfies `ErrorMoments` with `(σ², V)`
(Assumption 1.4 for `V = I`). -/
theorem moments_gaussian [DecidableEq n] {σ2 : ℝ} (hσ : 0 < σ2) {V : Matrix n n ℝ}
    (hV : V.PosDef) :
    ErrorMoments n (multivariateGaussian 0 (σ2 • V)) (fun x : EuclideanSpace ℝ n => fun i => x i)
      σ2 V where
  memLp i := IsGaussian.memLp_dual _ (EuclideanSpace.proj i) 2 (by simp)
  mean_zero i := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ n) (σ2 • V)))
    simp only [id, integral_id_multivariateGaussian] at h
    simpa using h
  var_eq := by
    ext i j
    simp only [varMat, crossCov, of_apply]
    exact covariance_eval_multivariateGaussian (hV.posSemidef.smul hσ.le) i j
  σ2_pos := hσ
  posDef := hV

/-! ### Generalized least squares (§1.6) -/

/-- Hayashi, (1.6.5), p. 57: the GLS estimator `β̂_GLS = (X'V⁻¹X)⁻¹X'V⁻¹y`. -/
noncomputable def glsCoef [DecidableEq n] (X : Matrix n k ℝ) (V : Matrix n n ℝ) (y : n → ℝ) :
    k → ℝ :=
  (Xᵀ * V⁻¹ * X)⁻¹ *ᵥ ((Xᵀ * V⁻¹) *ᵥ y)

/-- `X'V⁻¹X` is nonsingular when `X` has full column rank and `V > 0` (so Assumption 1.3 suffices
for GLS). -/
theorem gls_det_ne_zero [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    {V : Matrix n n ℝ} (hV : V.PosDef) : (Xᵀ * V⁻¹ * X).det ≠ 0 := by
  have hinj : Function.Injective X.mulVec := by
    intro a b hab
    have : X *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    exact sub_eq_zero.mp (alg_mulVec_eq_zero X hX this)
  have := hV.inv.conjTranspose_mul_mul_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_pos.ne'

omit [MeasurableSpace Ω] in
/-- Hayashi, Review Question 1.6.4, p. 60: the GLS sampling error is
`β̂_GLS − β = (X'V⁻¹X)⁻¹X'V⁻¹ε`, i.e. `β̂_GLS = β + Aε` with `A = (X'V⁻¹X)⁻¹X'V⁻¹`. -/
theorem review_1_6_4 [DecidableEq n] (X : Matrix n k ℝ) {V : Matrix n n ℝ}
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (β : k → ℝ) (ε : Ω → n → ℝ) :
    (fun ω => glsCoef X V (X *ᵥ β + ε ω)) =
      fun ω => β + ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) *ᵥ ε ω := by
  funext ω
  rw [glsCoef, mulVec_add, mulVec_add, mulVec_mulVec β (Xᵀ * V⁻¹) X, mulVec_mulVec β,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), one_mulVec, mulVec_mulVec]

/-- **Proposition 1.7(a)** (Hayashi, p. 57): under Assumptions 1.1–1.3, `E(β̂_GLS) = β`. -/
theorem prop_1_7_a {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    {V : Matrix n n ℝ} (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => ε ω i) P) (hmean : ∀ i, ∫ ω, ε ω i ∂P = 0) :
    meanVec P (fun ω => glsCoef X V (X *ᵥ β + ε ω)) = β := by
  rw [review_1_6_4 X hXV, moments_meanVec_affine hint, show meanVec P ε = 0 from funext hmean,
    mulVec_zero, add_zero]

/-- `AVA' = (X'V⁻¹X)⁻¹` for `A = (X'V⁻¹X)⁻¹X'V⁻¹`. -/
theorem gls_AVAt [DecidableEq n] (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) :
    ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹)) * V * ((Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹))ᵀ =
      (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVt : Vᵀ = V := hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hGt : (Xᵀ * V⁻¹ * X)⁻¹ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  rw [transpose_mul, transpose_mul, transpose_transpose, hVit, hGt]
  set G := (Xᵀ * V⁻¹ * X)⁻¹ with hG
  have e1 : G * (Xᵀ * V⁻¹) * V * (V⁻¹ * X * G) = G * (Xᵀ * V⁻¹ * X) * G := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V V⁻¹, mul_nonsing_inv _ hVu, Matrix.one_mul]
  rw [e1, hG, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), Matrix.one_mul]

/-- **Proposition 1.7(b)** (Hayashi, (1.6.6), p. 57): under Assumptions 1.1–1.3 and (1.6.1),
`Var(β̂_GLS) = σ²(X'V⁻¹X)⁻¹`. -/
theorem prop_1_7_b {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    {V : Matrix n n ℝ} (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) :
    varMat P (fun ω => glsCoef X V (X *ᵥ β + ε ω)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  rw [review_1_6_4 X hXV, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul,
    Matrix.smul_mul, gls_AVAt X hε.posDef hXV]

/-- **Proposition 1.7(c)** (Hayashi, p. 57, efficiency of GLS): under Assumptions 1.1–1.3 and
(1.6.1), for any estimator `Cy` linear in `y` and unbiased, `Var(Cy) − Var(β̂_GLS) ≥ 0`. -/
theorem prop_1_7_c {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) (C : Matrix k n ℝ)
    (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = β) (β : k → ℝ) :
    (varMat P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) -
      varMat P (fun ω => glsCoef X V (X *ᵥ β + ε ω))).PosSemidef := by
  have hint := fun i => (hε.memLp i).integrable one_le_two
  have hCX := moments_unbiased_CX X hint hε.mean_zero C hunb
  have hXV := gls_det_ne_zero X hX hε.posDef
  rw [show (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = fun ω => (C * X) *ᵥ β + C *ᵥ ε ω by
      funext ω; rw [mulVec_add, mulVec_mulVec], moments_varMat_affine hε.memLp, hε.var_eq,
    Matrix.mul_smul, Matrix.smul_mul, prop_1_7_b X hXV β hε, ← smul_sub]
  exact (moments_gm_matrix hε.posDef X hXV C hCX).smul hε.σ2_pos.le

/-- Hayashi, p. 57: replacing `V` by `σ²V` (`= Var(ε)`) in (1.6.5) does not change the GLS
estimator: `β̂_GLS = [X'Var(ε)⁻¹X]⁻¹X'Var(ε)⁻¹y`. -/
theorem gls_scale [DecidableEq n] (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.det ≠ 0)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) {c : ℝ} (hc : c ≠ 0) (y : n → ℝ) :
    glsCoef X (c • V) y = glsCoef X V y := by
  have hinv : (c • V)⁻¹ = c⁻¹ • V⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV), smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hinv2 : (Xᵀ * (c⁻¹ • V⁻¹) * X)⁻¹ = c • (Xᵀ * V⁻¹ * X)⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [glsCoef, glsCoef, hinv, hinv2, Matrix.mul_smul, smul_mulVec, smul_mulVec, mulVec_smul,
    smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Hayashi, (1.6.2), p. 56: for `V > 0` there is a nonsingular `C` with `V⁻¹ = C'C` (here the
symmetric square root of `V⁻¹`). -/
theorem eq_1_6_2 [DecidableEq n] {V : Matrix n n ℝ} (hV : V.PosDef) :
    ∃ C : Matrix n n ℝ, C.det ≠ 0 ∧ Cᵀ * C = V⁻¹ := by
  refine ⟨psdSqrt hV.inv.isHermitian, loewner_sqrt_det_ne_zero hV.inv, ?_⟩
  rw [loewner_sqrt_transpose]
  exact loewner_sqrt_mul_self hV.inv.posSemidef

/-- Hayashi, (1.6.3)–(1.6.5), p. 57: if `V⁻¹ = C'C`, the GLS estimator is the OLS estimator of the
transformed regression `ỹ = X̃β + ε̃` with `ỹ = Cy`, `X̃ = CX`. -/
theorem eq_1_6_5 [DecidableEq n] (X : Matrix n k ℝ) {V C : Matrix n n ℝ} (hC : Cᵀ * C = V⁻¹)
    (y : n → ℝ) : glsCoef X V y = olsCoef (C * X) (C *ᵥ y) := by
  have h1 : (C * X)ᵀ * (C * X) = Xᵀ * V⁻¹ * X := by
    rw [transpose_mul, ← hC]; simp only [Matrix.mul_assoc]
  have h2 : (C * X)ᵀ *ᵥ (C *ᵥ y) = (Xᵀ * V⁻¹) *ᵥ y := by
    rw [mulVec_mulVec, transpose_mul, ← hC]; simp only [Matrix.mul_assoc]
  rw [glsCoef, olsCoef, h1, h2]

/-- Hayashi, p. 56: the transformed model satisfies Assumption 1.4: if `ε` has mean zero and
variance `σ²V` and `V⁻¹ = C'C` with `C` nonsingular, then `ε̃ = Cε` has mean zero and variance
`σ²Iₙ`. -/
theorem gls_transformed_errors {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n]
    {V C : Matrix n n ℝ} (hC : Cᵀ * C = V⁻¹) (hCd : C.det ≠ 0) {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) : ErrorMoments n P (fun ω => C *ᵥ ε ω) σ2 1 where
  memLp i := by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (hε.memLp j).const_mul _
  mean_zero i := by
    have := congrFun (moments_meanVec_affine (fun j => (hε.memLp j).integrable one_le_two) 0 C) i
    simp only [zero_add, meanVec] at this
    rw [this, show meanVec P ε = 0 from funext hε.mean_zero, mulVec_zero]
    rfl
  var_eq := by
    have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hCd
    have hV : V = C⁻¹ * Cᵀ⁻¹ := by
      rw [← nonsing_inv_nonsing_inv V (isUnit_iff_ne_zero.mpr hε.posDef.det_pos.ne'), ← hC,
        Matrix.mul_inv_rev]
    have := moments_varMat_affine hε.memLp 0 C
    simp only [zero_add] at this
    rw [this, hε.var_eq, Matrix.mul_smul, Matrix.smul_mul, hV]
    have hCt : IsUnit Cᵀ.det := by rwa [det_transpose]
    rw [show C * (C⁻¹ * Cᵀ⁻¹) * Cᵀ = (C * C⁻¹) * (Cᵀ⁻¹ * Cᵀ) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv _ hCu, nonsing_inv_mul _ hCt, Matrix.mul_one]
  σ2_pos := hε.σ2_pos
  posDef := PosDef.one

/-- Hayashi, Review Question 1.6.1, p. 59: if `C` is nonsingular and `X` has full column rank,
so does `CX`. -/
theorem review_1_6_1 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    {C : Matrix n n ℝ} (hCd : C.det ≠ 0) : ((C * X)ᵀ * (C * X)).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  rw [← mulVec_mulVec] at hd
  have hinj := (mulVec_injective_iff_isUnit (A := C)).mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hCd))
  exact alg_mulVec_eq_zero X hX (hinj (hd.trans (mulVec_zero C).symm))

/-- Hayashi, Review Question 1.6.2, p. 59: `β̂_GLS` minimises the generalised sum of squared
residuals `(y − Xβ̃)'V⁻¹(y − Xβ̃)`. -/
theorem review_1_6_2 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    {V : Matrix n n ℝ} (hV : V.PosDef) (y : n → ℝ) (β : k → ℝ) :
    (y - X *ᵥ glsCoef X V y) ⬝ᵥ (V⁻¹ *ᵥ (y - X *ᵥ glsCoef X V y)) ≤
      (y - X *ᵥ β) ⬝ᵥ (V⁻¹ *ᵥ (y - X *ᵥ β)) := by
  obtain ⟨C, hCd, hC⟩ := eq_1_6_2 hV
  have hgen : ∀ γ, (y - X *ᵥ γ) ⬝ᵥ (V⁻¹ *ᵥ (y - X *ᵥ γ)) = ssr (C * X) (C *ᵥ y) γ := fun γ => by
    rw [ssr, ← mulVec_mulVec, ← mulVec_sub, ← hC, ← mulVec_mulVec, alg_dot_mulVec Cᵀ]
    rw [transpose_transpose]
  rw [hgen, hgen, eq_1_6_5 X hC]
  exact (eq_1_2_1 _ (review_1_6_1 X hX hCd) _ β).2

/-- Hayashi, Review Question 1.6.3, pp. 59–60: in the generalized regression model,
`Var(b) = σ²(X'X)⁻¹X'VX(X'X)⁻¹`, and by Proposition 1.7(c)
`(X'X)⁻¹X'VX(X'X)⁻¹ ≥ (X'V⁻¹X)⁻¹` (F1's `loewner_ols_gls`). -/
theorem review_1_6_3 {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹) ∧
      ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  refine ⟨?_, loewner_ols_gls hε.posDef X hX (gls_det_ne_zero X hX hε.posDef)⟩
  rw [moments_ols_affine X hX, moments_varMat_affine hε.memLp, hε.var_eq, Matrix.mul_smul,
    Matrix.smul_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Hayashi, p. 58 (**weighted least squares**): for `V = diag(v₁, …, vₙ)` with `vᵢ > 0`, GLS is
OLS on the observations weighted by `1/√vᵢ`. -/
theorem gls_wls [DecidableEq n] (X : Matrix n k ℝ) {v : n → ℝ} (hv : ∀ i, 0 < v i) (y : n → ℝ) :
    glsCoef X (diagonal v) y =
      olsCoef (diagonal (fun i => (Real.sqrt (v i))⁻¹) * X)
        (diagonal (fun i => (Real.sqrt (v i))⁻¹) *ᵥ y) := by
  refine eq_1_6_5 X ?_ y
  have hinv : (diagonal v)⁻¹ = diagonal fun i => (v i)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [(hv i).ne']
    · simp [h]
  rw [hinv, diagonal_transpose, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← mul_inv, Real.mul_self_sqrt (hv i).le]

/-! ### Analytical Exercise 7 (Hausman principle in finite samples) -/

/-- Hayashi, Analytical Exercise 7(b), p. 76, corrected to **linear** unbiased estimators: in the
generalized regression model, for every linear unbiased `β̃ = Cy` (`CX = I`),
`Cov(β̂_GLS, β̃ − β̂_GLS) = 0`. No nonsingularity of `Var(β̃ − β̂_GLS)` is needed. -/
theorem gls_cov_linear_zero {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) (C : Matrix k n ℝ) (hCX : C * X = 1) (β : k → ℝ) :
    crossCov P (fun ω => glsCoef X V (X *ᵥ β + ε ω))
      (fun ω => C *ᵥ (X *ᵥ β + ε ω) - glsCoef X V (X *ᵥ β + ε ω)) = 0 := by
  have hXV := gls_det_ne_zero X hX hε.posDef
  set A := (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹) with hA
  have hq : (fun ω => C *ᵥ (X *ᵥ β + ε ω) - glsCoef X V (X *ᵥ β + ε ω)) =
      fun ω => 0 + (C - A) *ᵥ ε ω := by
    funext ω
    have := congrFun (review_1_6_4 X hXV β ε) ω
    rw [this, mulVec_add, mulVec_mulVec, hCX, one_mulVec, sub_mulVec, ← hA]
    abel
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hε.posDef.det_pos.ne'
  have hAVC : A * V * Cᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [hA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul _ hVu, Matrix.one_mul, ← transpose_mul, hCX,
      transpose_one, Matrix.mul_one]
  rw [review_1_6_4 X hXV, hq, moments_crossCov_affine hε.memLp, hε.var_eq, Matrix.mul_smul,
    Matrix.smul_mul, ← hA, transpose_sub, Matrix.mul_sub, hAVC, gls_AVAt X hε.posDef hXV,
    sub_self, smul_zero]

/-- Hayashi, Analytical Exercise 7(a), p. 75: `Cov(β̂_GLS, b − β̂_GLS) = 0` (the OLS estimator is
linear and unbiased). -/
theorem gls_cov_ols_zero {P : Measure Ω} [IsProbabilityMeasure P] [DecidableEq n]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) (β : k → ℝ) :
    crossCov P (fun ω => glsCoef X V (X *ᵥ β + ε ω))
      (fun ω => olsCoef X (X *ᵥ β + ε ω) - glsCoef X V (X *ᵥ β + ε ω)) = 0 := by
  have h := gls_cov_linear_zero X hX hε ((Xᵀ * X)⁻¹ * Xᵀ)
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]) β
  simpa only [olsCoef, mulVec_mulVec] using h

omit [DecidableEq k] in
/-- The variance of `u + Hw` for random vectors `u`, `w` with finite second moments:
`Var(u + Hw) = Var(u) + Cov(u, w)H' + H·Cov(w, u) + H·Var(w)·H'`. -/
theorem moments_varMat_add {P : Measure Ω} [IsProbabilityMeasure P] {u w : Ω → k → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hw : ∀ i, MemLp (fun ω => w ω i) 2 P)
    (H : Matrix k k ℝ) :
    varMat P (fun ω => u ω + H *ᵥ w ω) = varMat P u + crossCov P u w * Hᵀ +
      H * crossCov P w u + H * varMat P w * Hᵀ := by
  classical
  set z : Ω → k ⊕ k → ℝ := fun ω => Sum.elim (u ω) (w ω) with hz
  have hzm : ∀ i, MemLp (fun ω => z ω i) 2 P := by
    rintro (i | i)
    · exact hu i
    · exact hw i
  have hsum : (fun ω => u ω + H *ᵥ w ω) = fun ω => 0 + fromCols 1 H *ᵥ z ω := by
    funext ω; rw [zero_add, hz, fromCols_mulVec_sumElim, one_mulVec]
  have hVz : varMat P z = fromBlocks (varMat P u) (crossCov P u w) (crossCov P w u)
      (varMat P w) := by
    ext (i | i) (j | j) <;> rfl
  rw [hsum, moments_varMat_affine hzm, hVz, transpose_fromCols, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows, transpose_one]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul]
  abel

/-- The variance-reduction step of the hint to Hayashi's Analytical Exercise 7(b), p. 76: if
`q` has a nonsingular variance `V_q` and `C = Cov(β̂, q) ≠ 0`, then with `H = −CV_q⁻¹` the
estimator `β̂ + Hq` has `Var(β̂ + Hq) − Var(β̂) = −CV_q⁻¹C'`, which is negative in some
direction. -/
theorem gls_hint_variance_reduction {P : Measure Ω} [IsProbabilityMeasure P] {u w : Ω → k → ℝ}
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) (hw : ∀ i, MemLp (fun ω => w ω i) 2 P)
    (hVq : (varMat P w).PosDef) (hC : crossCov P u w ≠ 0) :
    varMat P (fun ω => u ω + (-(crossCov P u w * (varMat P w)⁻¹)) *ᵥ w ω) - varMat P u =
        -(crossCov P u w * (varMat P w)⁻¹ * (crossCov P u w)ᵀ) ∧
      ∃ z : k → ℝ, z ⬝ᵥ ((varMat P (fun ω => u ω + (-(crossCov P u w * (varMat P w)⁻¹)) *ᵥ w ω) -
        varMat P u) *ᵥ z) < 0 := by
  set C := crossCov P u w with hCdef
  set Vq := varMat P w with hVqdef
  have hVqu : IsUnit Vq.det := isUnit_iff_ne_zero.mpr hVq.det_pos.ne'
  have hwu : crossCov P w u = Cᵀ := by
    ext i j; simp only [crossCov, of_apply, transpose_apply, hCdef]; exact covariance_comm _ _
  have hVqt : Vqᵀ = Vq := hVq.isHermitian.eq
  have hVqit : Vq⁻¹ᵀ = Vq⁻¹ := by rw [transpose_nonsing_inv, hVqt]
  have hdiff : varMat P (fun ω => u ω + (-(C * Vq⁻¹)) *ᵥ w ω) - varMat P u =
      -(C * Vq⁻¹ * Cᵀ) := by
    rw [moments_varMat_add hu hw, hwu, ← hCdef, ← hVqdef]
    rw [transpose_neg, transpose_mul, hVqit]
    have e : C * Vq⁻¹ * Vq * (Vq⁻¹ * Cᵀ) = C * Vq⁻¹ * Cᵀ := by
      rw [Matrix.mul_assoc C, nonsing_inv_mul _ hVqu, Matrix.mul_one, Matrix.mul_assoc]
    simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, e]
    rw [show C * (Vq⁻¹ * Cᵀ) = C * Vq⁻¹ * Cᵀ by rw [Matrix.mul_assoc]]
    abel
  refine ⟨hdiff, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : k → ℝ, Cᵀ *ᵥ z ≠ 0 := by
    by_contra h
    push Not at h
    apply hC
    have : Cᵀ = 0 := by
      ext i j
      have := congrFun (h (Pi.single j 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    rw [← transpose_transpose C, this, transpose_zero]
  refine ⟨z, ?_⟩
  rw [hdiff, neg_mulVec, dotProduct_neg, neg_lt_zero,
    show (C * Vq⁻¹ * Cᵀ) *ᵥ z = C *ᵥ (Vq⁻¹ *ᵥ (Cᵀ *ᵥ z)) by
      simp only [mulVec_mulVec, Matrix.mul_assoc], alg_dot_mulVec]
  simpa only [star_trivial] using hVq.inv.dotProduct_mulVec_pos hz

/-- The two-point law `(δ₁ + δ₋₁)/2` used in the counterexample to Exercise 7(b). -/
noncomputable def glsTwoPoint : Measure ℝ :=
  (2⁻¹ : ENNReal) • (Measure.dirac 1 + Measure.dirac (-1))

/-- Integrals against the two-point law. -/
theorem gls_twoPoint_integral (g : ℝ → ℝ) : ∫ x, g x ∂glsTwoPoint = (g 1 + g (-1)) / 2 := by
  rw [glsTwoPoint, integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
    (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Hayashi, Analytical Exercise 7(b), p. 76, **as printed is false**: it claims
`Cov(β̂_GLS, β̃ − β̂_GLS) = 0` for *any* unbiased `β̃` with `Var(β̃ − β̂_GLS)` nonsingular, but the
hint's contradiction with Proposition 1.7(c) only applies to linear `β̃`. Counterexample with
`n = K = 1`, `X = 1`, `V = 1`, errors `ε = ±1` with probability `1/2` each (mean 0, variance 1),
so `β̂_GLS = y`: the nonlinear estimator `β̃(y) = y + sin(πy/2)` is unbiased for every `β`, yet at
`β = 0`, with `q = β̃ − β̂_GLS`, `Var(q) = 1` and `Cov(β̂_GLS, q) = 1 ≠ 0`. -/
theorem gls_ex7b_printed_false :
    IsProbabilityMeasure glsTwoPoint ∧ ∫ x, x ∂glsTwoPoint = 0 ∧ ∫ x, x ^ 2 ∂glsTwoPoint = 1 ∧
      (∀ β : ℝ, ∫ x, ((β + x) + Real.sin (Real.pi * (β + x) / 2)) ∂glsTwoPoint = β) ∧
      Var[fun x => Real.sin (Real.pi * x / 2); glsTwoPoint] = 1 ∧
      cov[fun x => x, fun x => Real.sin (Real.pi * x / 2); glsTwoPoint] = 1 := by
  have hs1 : Real.sin (Real.pi * 1 / 2) = 1 := by rw [mul_one, Real.sin_pi_div_two]
  have hs2 : Real.sin (Real.pi * (-1) / 2) = -1 := by
    rw [mul_neg_one, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hmean : ∫ x, Real.sin (Real.pi * x / 2) ∂glsTwoPoint = 0 := by
    rw [gls_twoPoint_integral, hs1, hs2]; norm_num
  have hx : ∫ x, x ∂glsTwoPoint = 0 := by rw [gls_twoPoint_integral]; norm_num
  refine ⟨⟨?_⟩, hx, ?_, fun β => ?_, ?_, ?_⟩
  · simp only [glsTwoPoint, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [gls_twoPoint_integral]; norm_num
  · rw [gls_twoPoint_integral]
    have h1 : Real.sin (Real.pi * (β + 1) / 2) = Real.cos (Real.pi * β / 2) := by
      rw [show Real.pi * (β + 1) / 2 = Real.pi * β / 2 + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    have h2 : Real.sin (Real.pi * (β + -1) / 2) = -Real.cos (Real.pi * β / 2) := by
      rw [show Real.pi * (β + -1) / 2 = Real.pi * β / 2 - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two]
    rw [h1, h2]; ring
  · rw [variance_eq_integral (by fun_prop), hmean, gls_twoPoint_integral, hs1, hs2]; norm_num
  · rw [covariance, hx, hmean, gls_twoPoint_integral, hs1, hs2]; norm_num

/-- Hayashi, Analytical Exercise 7(c), p. 76: if the columns of `X` are characteristic vectors of
`V` (`VX = X·diag(d)`), then OLS equals GLS, `b = β̂_GLS`. -/
theorem gls_ex7c [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ}
    (hV : V.PosDef) (d : k → ℝ) (hVX : V * X = X * diagonal d) (y : n → ℝ) :
    olsCoef X y = glsCoef X V y := by
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVinj := (mulVec_injective_iff_isUnit (A := V)).mpr ((isUnit_iff_isUnit_det _).mpr hVu)
  have hd : ∀ j, d j ≠ 0 := by
    intro j hj
    have h0 : V *ᵥ (X *ᵥ Pi.single j 1) = V *ᵥ 0 := by
      rw [mulVec_mulVec, hVX, ← mulVec_mulVec, diagonal_mulVec_single, hj, zero_mul,
        Pi.single_zero, mulVec_zero, mulVec_zero]
    have h1 := alg_mulVec_eq_zero X hX (hVinj h0)
    have := congrFun h1 j
    simp at this
  set E : Matrix k k ℝ := diagonal fun j => (d j)⁻¹ with hE
  have hED : E * diagonal d = 1 := by
    rw [hE, diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [hd i]
    · simp [h]
  have hDE : diagonal d * E = 1 := by
    rw [hE, diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [hd i]
    · simp [h]
  have hEu : IsUnit E.det := isUnit_det_of_left_inverse hDE
  have hVinvX : V⁻¹ * X = X * E := by
    calc V⁻¹ * X = V⁻¹ * X * (diagonal d * E) := by rw [hDE, Matrix.mul_one]
      _ = V⁻¹ * (V * X) * E := by rw [hVX]; simp only [Matrix.mul_assoc]
      _ = X * E := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hVu, Matrix.one_mul]
  have hVt : Vᵀ = V := hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hXtV : Xᵀ * V⁻¹ = E * Xᵀ := by
    rw [← hVit, ← transpose_mul, hVinvX, transpose_mul, hE, diagonal_transpose]
  rw [glsCoef, hXtV, Matrix.mul_assoc, Matrix.mul_inv_rev, olsCoef, ← mulVec_mulVec,
    ← mulVec_mulVec, mulVec_mulVec _ E⁻¹ E, nonsing_inv_mul _ hEu, one_mulVec]

end Hayashi.FiniteSampleOLS
