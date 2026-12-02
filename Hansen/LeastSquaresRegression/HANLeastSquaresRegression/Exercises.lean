/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.MeasuresOfFit
import HANLeastSquaresRegression.Sampling

/-!
# Exercises of Chapter 4

Hansen, *Econometrics* (2022), §4.25, pp. 134–137, Exercises 4.1–4.26: the analytic parts.
Exercise 4.3 (an explanation) and Exercises 4.24–4.26 (empirical) have no analytic claim. The
conditioning convention is that of `Moments` (fixed `X`).
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- The regressor `X = (1, 2)'` of the counterexample to Exercise 4.4. -/
def ex44X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]

/-- Hansen, Exercise 4.4, p. 134 — **false**: "`Σ Xᵢ²êᵢ = 0`". With one regressor, `X = (1, 2)'`
and `Y = (1, 0)'`, `β̂ = 1/5`, `ê = (4/5, −2/5)'` and `Σ Xᵢ²êᵢ = −4/5`. (Only `Σ Xᵢêᵢ = 0` holds,
by the normal equations.) -/
theorem exercise_4_4 :
    olsResid ex44X ![1, 0] = ![4 / 5, -2 / 5] ∧
      ∑ i, ex44X i 0 ^ 2 *
        olsResid ex44X ![1, 0] i = -4 / 5 := by
  have hG : (ex44Xᵀ * ex44X)⁻¹ = !![1 / 5] := by
    apply inv_eq_left_inv
    ext a b
    fin_cases a; fin_cases b
    simp [ex44X, mul_apply, Fin.sum_univ_two]
    norm_num
  have hr : olsResid ex44X ![1, 0] = ![4 / 5, -2 / 5] := by
    rw [olsResid, olsCoef, hG]
    ext i
    fin_cases i
    all_goals norm_num [ex44X, mulVec, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
  refine ⟨hr, ?_⟩
  rw [hr]
  simp [ex44X, Fin.sum_univ_two]
  norm_num

omit [DecidableEq n] in
/-- Hansen, Exercise 4.5, p. 134: (4.20) and (4.21) (`eq_4_20_4_21`). -/
theorem exercise_4_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {σ2 : ℝ}
    {V : Matrix n n ℝ} (hD : varMat P e = σ2 • V) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹) :=
  eq_4_20_4_21 X hX β hL h0 hD

/-- Hansen, Exercise 4.6, p. 134: Theorem 4.5 for linear estimators `β̃ = A'Y` (unbiased for
every `β`): `var[β̃ | X] ≥ var[β̃_gls | X] = σ²(X'Σ⁻¹X)⁻¹`. Hayashi's Proposition 1.7(c)
(`prop_1_7_c`). -/
theorem exercise_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ}
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 V) (C : Matrix k n ℝ)
    (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + e ω)) = β) (β : k → ℝ) :
    (varMat P (fun ω => C *ᵥ (X *ᵥ β + e ω)) - σ2 • (Xᵀ * V⁻¹ * X)⁻¹).PosSemidef := by
  have h := prop_1_7_c X hX he C hunb β
  rwa [(eq_4_23_4_24 X hX β he).2] at h

/-- Hansen, Exercise 4.7(a)–(b), p. 134: (4.23)–(4.24) (`eq_4_23_4_24`). -/
theorem exercise_4_7_ab (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V) :
    meanVec P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ :=
  eq_4_23_4_24 X hX β he

omit [DecidableEq k] in
/-- Hansen, Exercise 4.7(c)–(d), p. 134: the GLS residual is `ẽ = Y − Xβ̃ = M₁e` with
`M₁ = I − X(X'Σ⁻¹X)⁻¹X'Σ⁻¹`, and `M₁'Σ⁻¹M₁ = Σ⁻¹ − Σ⁻¹X(X'Σ⁻¹X)⁻¹X'Σ⁻¹`. -/
theorem exercise_4_7_cd [DecidableEq k] (X : Matrix n k ℝ) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hXV : (Xᵀ * V⁻¹ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    X *ᵥ β + e - X *ᵥ glsCoef X V (X *ᵥ β + e) =
        (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) *ᵥ e ∧
      (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹)ᵀ * V⁻¹ * (1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) =
        V⁻¹ - V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ := by
  set G := Xᵀ * V⁻¹ * X with hG
  have hVt : Vᵀ = V := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hGit : G⁻¹ᵀ = G⁻¹ := by
    rw [transpose_nonsing_inv, hG, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · have h := congrFun (review_1_6_4 X hXV β (fun _ : Unit => e)) ()
    rw [h, mulVec_add, Matrix.sub_mulVec, one_mulVec, mulVec_mulVec]
    have e2 : X * (G⁻¹ * (Xᵀ * V⁻¹)) = X * G⁻¹ * Xᵀ * V⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [e2]
    abel
  · have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hXV
    rw [transpose_sub, transpose_one]
    simp only [transpose_mul, hVit, hGit, transpose_transpose]
    have e1 : G⁻¹ * (Xᵀ * (V⁻¹ * (X * (G⁻¹ * (Xᵀ * V⁻¹))))) = G⁻¹ * (Xᵀ * V⁻¹) := by
      rw [show Xᵀ * (V⁻¹ * (X * (G⁻¹ * (Xᵀ * V⁻¹)))) = G * (G⁻¹ * (Xᵀ * V⁻¹)) by
        rw [hG]; simp only [Matrix.mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul _ hGu,
        Matrix.one_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      e1]
    abel

/-- Hansen, Exercise 4.7(e)–(f), p. 135: `σ̃² = (n − k)⁻¹ẽ'Σ⁻¹ẽ` has `E[σ̃² | X] = σ²`: it is
unbiased, hence a reasonable estimator of `σ²`. -/
theorem exercise_4_7_e (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V)
    (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω)) ⬝ᵥ
        (V⁻¹ *ᵥ (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω))) /
        ((Fintype.card n : ℝ) - Fintype.card k) ∂P = σ2 := by
  have hXV := gls_det_ne_zero X hX he.posDef
  have h1 := fun v => (exercise_4_7_cd X he.posDef hXV β v).1
  have h2 := (exercise_4_7_cd X he.posDef hXV β 0).2
  set M := 1 - X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ with hM
  have hq : ∀ ω, (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω)) ⬝ᵥ
      (V⁻¹ *ᵥ (X *ᵥ β + e ω - X *ᵥ glsCoef X V (X *ᵥ β + e ω))) =
        e ω ⬝ᵥ ((Mᵀ * V⁻¹ * M) *ᵥ e ω) := fun ω => by
    rw [h1 (e ω)]
    symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp_rw [hq]
  have hnk' : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  rw [integral_div, mom_quadForm he.memLp he.mean_zero he.var_eq, h2]
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr he.posDef.det_pos.ne'
  have htr : ((V⁻¹ - V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹) * (σ2 • V)).trace =
      σ2 * ((Fintype.card n : ℝ) - Fintype.card k) := by
    rw [Matrix.mul_smul, trace_smul, Matrix.sub_mul, trace_sub, nonsing_inv_mul _ hVu, trace_one,
      smul_eq_mul]
    congr 1
    congr 1
    rw [show V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * V⁻¹ * V = V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ hVu, Matrix.mul_one],
      Matrix.mul_assoc, trace_mul_comm, show (Xᵀ * V⁻¹ * X)⁻¹ * Xᵀ * (V⁻¹ * X) =
        (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹ * X) by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hXV), trace_one]
  rw [htr]
  field_simp

/-- Hansen, Exercise 4.9, p. 135: (4.32) in the homoskedastic model (`eq_4_32`). -/
theorem exercise_4_9 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    ∫ ω, sigmaBar2 X (X *ᵥ β + e ω) ∂P = σ2 :=
  (eq_4_32 X hX β hlt he).2

omit [DecidableEq n] in
/-- Hansen, Exercise 4.10, p. 135: (4.40), in the corrected (positive semidefinite) form
(`eq_4_40`; the strict form is false, `eq_4_40_printed_false`). -/
theorem exercise_4_10 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    (covHC2 X y - covHC0 X y).PosSemidef ∧ (covHC3 X y - covHC2 X y).PosSemidef :=
  eq_4_40 X y hlt fun i => ((eq_1_2_21 X hX).1 i).1

/-- Hansen, Exercise 4.11, p. 135: (4.41) in the homoskedastic model (`eq_4_41`). -/
theorem exercise_4_11 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    expMat P (fun ω => covHC2 X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
  eq_4_41 X hX β hlt he

/-- Hansen, Exercise 4.14, p. 135: (a) `E[β̂ⱼ² | X] = βⱼ² + V_β̂ⱼⱼ`, so `θ̂ = β̂ⱼ²` is biased for
`θ = βⱼ²` (by `V_β̂ⱼⱼ ≥ 0`); (b)–(c) `θ̂* = β̂ⱼ² − V̂ⱼⱼ` is unbiased exactly when `V̂ⱼⱼ` is; under
homoskedasticity HC2 is unbiased (4.41), so `θ̂* = β̂ⱼ² − V̂^HC2ⱼⱼ` is unbiased. -/
theorem exercise_4_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1)
    (j : k) :
    ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P = β j ^ 2 + σ2 * (Xᵀ * X)⁻¹ j j ∧
      ∫ ω, (olsCoef X (X *ᵥ β + e ω) j ^ 2 - covHC2 X (X *ᵥ β + e ω) j j) ∂P = β j ^ 2 := by
  have hb : ∀ ω, olsCoef X (X *ᵥ β + e ω) = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e ω :=
    fun ω => eq_4_6 X hX β (e ω)
  have hL : MemLp (fun ω => olsCoef X (X *ᵥ β + e ω) j) 2 P := by
    simp_rw [hb]
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun i _ => (he.memLp i).const_mul _)
  have hm := congrFun (theorem_4_1 X hX β (fun i => (he.memLp i).integrable one_le_two)
    he.mean_zero) j
  have hv := congrFun (congrFun (theorem_4_2_homo X hX β he) j) j
  simp only [meanVec] at hm
  simp only [varMat, crossCov, of_apply, Matrix.smul_apply, smul_eq_mul] at hv
  rw [covariance_eq_sub hL hL, hm] at hv
  have h1 : ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P = β j ^ 2 + σ2 * (Xᵀ * X)⁻¹ j j := by
    have e1 : ∫ ω, olsCoef X (X *ᵥ β + e ω) j ^ 2 ∂P =
        ∫ ω, (fun ω => olsCoef X (X *ᵥ β + e ω) j) ω * (fun ω => olsCoef X (X *ᵥ β + e ω) j) ω
          ∂P := by simp [sq]
    rw [e1]
    have := hv
    simp only [Pi.mul_apply] at this
    linarith
  refine ⟨h1, ?_⟩
  have hI2 : Integrable (fun ω => covHC2 X (X *ᵥ β + e ω) j j) P := by
    simp only [covHC2, cov_sandwich_apply]
    refine integrable_finsetSum _ fun i _ => Integrable.mul_const ?_ _
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    have hm2 : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
      simp only [dotProduct]
      exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
    simp_rw [e1]
    exact ((hm2.integrable_mul hm2).const_mul (1 - leverage X i)⁻¹).congr
      (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have hI1 : Integrable (fun ω => olsCoef X (X *ᵥ β + e ω) j ^ 2) P :=
    (hL.integrable_mul hL).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  rw [integral_sub hI1 hI2, h1]
  have h2 := congrFun (congrFun (eq_4_41 X hX β hlt he) j) j
  simp only [expMat, of_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [h2]
  ring

/-- Hansen, Exercise 4.15, p. 135: with orthonormal regressors `n⁻¹X'X = I_k`,
(a) `V_β̂ = n⁻²X'DX`; (c) under homoskedasticity `V_β̂ = (σ²/n)I_k`, so the `β̂ⱼ` are
uncorrelated. -/
theorem exercise_4_15_ac (X : Matrix n k ℝ) (hXX : Xᵀ * X = (Fintype.card n : ℝ) • 1)
    [Nonempty n] (β : k → ℝ) {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        ((Fintype.card n : ℝ) ^ 2)⁻¹ • (Xᵀ * D * X) ∧
      (∀ σ2 : ℝ, D = σ2 • 1 → ∀ j l, j ≠ l →
        varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) j l = 0) := by
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [hXX, det_smul, det_one, mul_one]
    exact pow_ne_zero _ hN
  have hinv : (Xᵀ * X)⁻¹ = (Fintype.card n : ℝ)⁻¹ • 1 := by
    rw [hXX]
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hN,
      one_smul]
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
      ((Fintype.card n : ℝ) ^ 2)⁻¹ • (Xᵀ * D * X) := by
    rw [theorem_4_2 X hX β hL hD, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, sq, mul_inv]
  refine ⟨hV, fun σ2 hσ j l hjl => ?_⟩
  rw [hV, hσ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hXX]
  simp [one_apply_ne hjl]

/-- Hansen, Exercise 4.15(b), p. 135: in general the `β̂ⱼ` are correlated. With
`X = [1 1; 1 −1]` (`n⁻¹X'X = I₂`) and `D = diag(1, 2)`, `V_β̂ = n⁻²X'DX` has off-diagonal
entry `−1/4 ≠ 0`. -/
theorem exercise_4_15_b :
    ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 1; 1, -1] = (2 : ℝ) • 1) ∧
      ((((2 : ℝ) ^ 2)⁻¹ • ((!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * diagonal ![1, 2] *
        !![1, 1; 1, -1])) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -1 / 4 := by
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [mul_apply, Fin.sum_univ_two, diagonal_apply]
    norm_num

/-- Hansen, Exercise 4.16, p. 135: measurement error in the dependent variable. If `Y = Y* + u`
with `Y* = X'β + e`, `e` homoskedastic (`var[e | X] = σ²I`), `u` with `E[u | X] = 0`,
`var[u | X] = diag(σ_u²(Xᵢ))`, and `e`, `u` uncorrelated, then the error of `Y` on `X` is `e + u`
with `E[e + u | X] = 0` and `var[e + u | X] = σ²I + diag(σ_u²)`, heteroskedastic: OLS stays
unbiased, while its covariance matrix is the sandwich (4.10) with this `D` (so robust standard
errors are needed). -/
theorem exercise_4_16 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e u : Ω → n → ℝ}
    (he : ∀ i, MemLp (fun ω => e ω i) 2 P) (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (he0 : ∀ i, ∫ ω, e ω i ∂P = 0) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0) {σ2 : ℝ} {s : n → ℝ}
    (hve : varMat P e = σ2 • 1) (hvu : varMat P u = diagonal s) (hc : crossCov P e u = 0) :
    varMat P (fun ω => e ω + u ω) = σ2 • 1 + diagonal s ∧
      meanVec P (fun ω => olsCoef X (X *ᵥ β + (e ω + u ω))) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + (e ω + u ω))) =
        (Xᵀ * X)⁻¹ * (Xᵀ * (σ2 • 1 + diagonal s) * X) * (Xᵀ * X)⁻¹ := by
  have hvar : varMat P (fun ω => e ω + u ω) = σ2 • 1 + diagonal s := by
    have h := moments_varMat_add he hu 1
    simp only [one_mulVec, Matrix.one_mul, Matrix.mul_one, transpose_one] at h
    rw [h, hc, gm_crossCov_comm, hc, transpose_zero, hve, hvu, add_zero, add_zero]
  have hL : ∀ i, MemLp (fun ω => (e ω + u ω) i) 2 P := fun i => (he i).add (hu i)
  have h0 : ∀ i, ∫ ω, (e ω + u ω) i ∂P = 0 := fun i => by
    simp only [Pi.add_apply]
    rw [integral_add ((he i).integrable one_le_two) ((hu i).integrable one_le_two), he0, hu0,
      add_zero]
  exact ⟨hvar, theorem_4_1 X hX β (fun i => (hL i).integrable one_le_two) h0,
    theorem_4_2 X hX β hL hvar⟩

/-- Hansen, Exercise 4.18, p. 136: in the homoskedastic model `Y = X₁β₁ + X₂β₂ + e`, the
short regression of `Y` on `X₁` alone has
`E[s² | X] = σ² + β₂'X₂'M₁X₂β₂/(n − k₁)`, `s² = (n − k₁)⁻¹Σêᵢ²`. -/
theorem exercise_4_18 {k₂ : Type*} [Fintype k₂] (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : (X₁ᵀ * X₁).det ≠ 0) (β₁ : k → ℝ) (β₂ : k₂ → ℝ) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, olsS2 X₁ (X₁ *ᵥ β₁ + (X₂ *ᵥ β₂ + e ω)) ∂P =
      σ2 + (X₂ *ᵥ β₂) ⬝ᵥ (annMat X₁ *ᵥ (X₂ *ᵥ β₂)) /
        ((Fintype.card n : ℝ) - Fintype.card k) := by
  set c := X₂ *ᵥ β₂ with hc
  set M := annMat X₁ with hM
  have hnk' : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by
    have : (Fintype.card k : ℝ) < Fintype.card n := by exact_mod_cast hnk
    linarith
  have hMt : Mᵀ = M := idem_annMat_transpose X₁
  have hq : ∀ ω, olsS2 X₁ (X₁ *ᵥ β₁ + (c + e ω)) =
      (c ⬝ᵥ (M *ᵥ c) + 2 * (c ⬝ᵥ (M *ᵥ e ω)) + e ω ⬝ᵥ (M *ᵥ e ω)) /
        ((Fintype.card n : ℝ) - Fintype.card k) := fun ω => by
    rw [olsS2, (eq_1_2_12 X₁ hX β₁ (c + e ω)).2]
    congr 1
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    have hsym : e ω ⬝ᵥ (M *ᵥ c) = c ⬝ᵥ (M *ᵥ e ω) := by
      rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, hMt]
    rw [hsym]
    ring
  simp_rw [hq]
  have hI1 : Integrable (fun ω => c ⬝ᵥ (M *ᵥ e ω)) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (((he.memLp j).integrable one_le_two).const_mul _).const_mul _
  have hI2 : Integrable (fun ω => e ω ⬝ᵥ (M *ᵥ e ω)) P := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      simpa [mul_left_comm] using ((he.memLp i).integrable_mul (he.memLp j)).const_mul (M i j)
  have h0 : ∫ ω, c ⬝ᵥ (M *ᵥ e ω) ∂P = 0 := by
    have h := moments_meanVec_affine (fun i => (he.memLp i).integrable one_le_two) 0 (M)
    simp only [zero_add, show meanVec P e = 0 from funext he.mean_zero, mulVec_zero] at h
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => ((by simpa [mulVec, dotProduct] using
      (integrable_finsetSum _ fun j _ => ((he.memLp j).integrable one_le_two).const_mul (M i j)) :
        Integrable (fun ω => (M *ᵥ e ω) i) P).const_mul (c i))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have := congrFun h i
    simp only [meanVec, Pi.zero_apply] at this
    rw [this, mul_zero]
  have hI0 : Integrable (fun ω => c ⬝ᵥ (M *ᵥ c) + 2 * (c ⬝ᵥ (M *ᵥ e ω))) P :=
    (integrable_const _).add (hI1.const_mul 2)
  rw [integral_div, integral_add hI0 hI2,
    integral_add (integrable_const _) (hI1.const_mul 2), integral_const_mul, h0,
    mom_quadForm he.memLp he.mean_zero he.var_eq, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    idem_trace_annMat X₁ hX]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero]
  field_simp
  ring

omit [DecidableEq n] in
/-- Hansen, Exercise 4.19, p. 136: for `X* = XC` with `C` nonsingular, every sandwich covariance
estimator transforms as `V̂* = C⁻¹V̂C⁻¹'`; in particular the classical (4.35) and HC0 (4.36)
estimators (the residuals, hence `s²`, are unchanged: Hansen's Exercise 3.2). -/
theorem exercise_4_19 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix k k ℝ)
    (hC : C.det ≠ 0) :
    (∀ w, covSandwich (X * C) w = C⁻¹ * covSandwich X w * C⁻¹ᵀ) ∧
      (∀ y, covHC0 (X * C) y = C⁻¹ * covHC0 X y * C⁻¹ᵀ) ∧
      (∀ y, covHom (X * C) y = C⁻¹ * covHom X y * C⁻¹ᵀ) := by
  classical
  have hCu : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
  have hCtu : IsUnit Cᵀ.det := by rw [det_transpose]; exact hCu
  have hG : (X * C)ᵀ * (X * C) = Cᵀ * (Xᵀ * X) * C := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hGi : ((X * C)ᵀ * (X * C))⁻¹ = C⁻¹ * (Xᵀ * X)⁻¹ * C⁻¹ᵀ := by
    rw [hG, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]
  have hS : ∀ w, covSandwich (X * C) w = C⁻¹ * covSandwich X w * C⁻¹ᵀ := by
    intro w
    rw [cov_sandwich_diag, cov_sandwich_diag, hGi, transpose_mul]
    have e1 : ∀ M : Matrix k k ℝ, C⁻¹ᵀ * (Cᵀ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hCu, transpose_one,
        Matrix.one_mul]
    have e2 : ∀ M : Matrix k k ℝ, C * (C⁻¹ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hCu, Matrix.one_mul]
    simp only [Matrix.mul_assoc, e1, e2]
  refine ⟨hS, fun y => ?_, fun y => ?_⟩
  · rw [covHC0, covHC0, ← hS, (exercise_3_2 X hX C hC y).2.1]
  · have hs2 : olsS2 (X * C) y = olsS2 X y := by
      rw [olsS2, olsS2, (exercise_3_2 X hX C hC y).2.1]
    rw [covHom, covHom, hs2, hGi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Hansen, Exercise 4.20, pp. 136–137: with `E[ee' | X] = Σ > 0`, the OLS and GLS
estimators have `cov(β̂, β̃ | X) = (X'Σ⁻¹X)⁻¹ = var[β̃ | X]`, and
`var[β̂ − β̃ | X] = V_OLS − V_GLS`. The printed display `E[(β̂ − β̃)(β̂ − β)' | X]`
(corrections) has the same value `V_OLS − V_GLS`. -/
theorem exercise_4_20 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {V : Matrix n n ℝ} (hV : V.PosDef)
    (hD : varMat P e = V) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + e ω)) (fun ω => glsCoef X V (X *ᵥ β + e ω)) =
        (Xᵀ * V⁻¹ * X)⁻¹ ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω)) =
        (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹ ∧
      crossCov P (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω))
        (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ - (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX hV
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set B := (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹) with hB
  have hols : (fun ω => olsCoef X (X *ᵥ β + e ω)) = fun ω => β + A *ᵥ e ω :=
    moments_ols_affine X hX β e
  have hgls : (fun ω => glsCoef X V (X *ᵥ β + e ω)) = fun ω => β + B *ᵥ e ω :=
    review_1_6_4 X hXV β e
  have hdiff : (fun ω => olsCoef X (X *ᵥ β + e ω) - glsCoef X V (X *ᵥ β + e ω)) =
      fun ω => 0 + (A - B) *ᵥ e ω := by
    funext ω
    rw [congrFun hols ω, congrFun hgls ω, Matrix.sub_mulVec]
    abel
  have hVt : Vᵀ = V := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hV.isHermitian.eq
  have hVit : V⁻¹ᵀ = V⁻¹ := by rw [transpose_nonsing_inv, hVt]
  have hHit : (Xᵀ * V⁻¹ * X)⁻¹ᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hVit,
      Matrix.mul_assoc]
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hAVB : A * V * Bᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [hA, hB, transpose_mul, transpose_mul, hVit, hHit, transpose_transpose]
    have e1 : (Xᵀ * X)⁻¹ * Xᵀ * V * (V⁻¹ * X * (Xᵀ * V⁻¹ * X)⁻¹) =
        (Xᵀ * X)⁻¹ * (Xᵀ * X) * (Xᵀ * V⁻¹ * X)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V V⁻¹, mul_nonsing_inv _ hVu, Matrix.one_mul]
    rw [e1, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mul]
  have hBVA : B * V * Aᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := by
    rw [hA, hB, transpose_mul, transpose_transpose, cov_gram_inv_transpose]
    have e1 : (Xᵀ * V⁻¹ * X)⁻¹ * (Xᵀ * V⁻¹) * V * (X * (Xᵀ * X)⁻¹) =
        (Xᵀ * V⁻¹ * X)⁻¹ * ((Xᵀ * X) * (Xᵀ * X)⁻¹) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V⁻¹ V, nonsing_inv_mul _ hVu, Matrix.one_mul]
    rw [e1, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), Matrix.mul_one]
  have hBVB : B * V * Bᵀ = (Xᵀ * V⁻¹ * X)⁻¹ := gls_AVAt X hV hXV
  have hAVA : A * V * Aᵀ = (Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹ := by
    rw [hA, transpose_mul, transpose_transpose, cov_gram_inv_transpose]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hols, hgls, moments_crossCov_affine hL, hD, hAVB]
  · rw [hdiff, moments_varMat_affine hL, hD, transpose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hAVA, hAVB, hBVA, hBVB]
    abel
  · rw [hdiff, hols, show (fun ω => β + A *ᵥ e ω) = fun ω => β + A *ᵥ e ω from rfl,
      moments_crossCov_affine hL, hD, Matrix.sub_mul, Matrix.sub_mul, hAVA, hBVA]

omit [DecidableEq n] [DecidableEq k] in
/-- `Σ(Yᵢ − Ȳ)² ≤ Σ Yᵢ²`. -/
theorem ex_tss_le (y : n → ℝ) : tss y ≤ y ⬝ᵥ y := by
  by_cases hn : (Fintype.card n : ℝ) = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn)
    simp [tss, dotProduct]
  have hsum : ∑ i, y i = (Fintype.card n : ℝ) * sampleMean y := by
    rw [sampleMean]
    field_simp
  have e : tss y = y ⬝ᵥ y - (Fintype.card n : ℝ) * sampleMean y ^ 2 := by
    have h2 : ∀ i, (y i - sampleMean y) ^ 2 =
        y i * y i - 2 * sampleMean y * y i + sampleMean y ^ 2 := fun i => by ring
    simp only [tss, dotProduct, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]
    ring
  rw [e]
  have : 0 ≤ (Fintype.card n : ℝ) * sampleMean y ^ 2 := by positivity
  linarith

omit [DecidableEq n] in
/-- Hansen, Exercise 4.21, p. 137: OLS minimises the sum of squared residuals, so for the GLS
coefficient (indeed any `β̃`) `ê'ê ≤ ẽ'ẽ`. With the printed (inconsistent) denominators —
`Y'Y` for OLS, `Y*'Y* = Σ(Yᵢ − Ȳ)²` for GLS (corrections) — still `R̃² ≤ R̂²`, because
`Y*'Y* ≤ Y'Y`; so the GLS-residual `R²` is the smaller. -/
theorem exercise_4_21 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (b : k → ℝ)
    (hy : 0 < tss y) :
    olsResid X y ⬝ᵥ olsResid X y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) ∧
      1 - (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / tss y ≤
        1 - olsResid X y ⬝ᵥ olsResid X y / (y ⬝ᵥ y) := by
  classical
  have h1 : olsResid X y ⬝ᵥ olsResid X y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) :=
    (eq_1_2_1 X hX y b).2
  refine ⟨h1, ?_⟩
  have hyy : tss y ≤ y ⬝ᵥ y := ex_tss_le y
  have hpos : 0 < y ⬝ᵥ y := lt_of_lt_of_le hy hyy
  have h0 : 0 ≤ olsResid X y ⬝ᵥ olsResid X y := alg_dot_self_nonneg _
  have h2 : olsResid X y ⬝ᵥ olsResid X y / (y ⬝ᵥ y) ≤
      olsResid X y ⬝ᵥ olsResid X y / tss y := div_le_div_of_nonneg_left h0 hy hyy
  have h3 : olsResid X y ⬝ᵥ olsResid X y / tss y ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / tss y :=
    div_le_div_of_nonneg_right h1 hy.le
  linarith

omit [DecidableEq n] in
/-- Hansen, Exercise 4.23, p. 137: the ridge estimator `β̂ = (X'X + λI)⁻¹X'Y` (`λ > 0`) has
`E[β̂ | X] = (X'X + λI)⁻¹X'Xβ`, which equals `β` only if `β = 0`: ridge is biased. -/
theorem exercise_4_23 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ)
    {e : Ω → n → ℝ} (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + e ω))) =
        (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) ∧
      ((Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) = β ↔ β = 0) := by
  have hpd : (Xᵀ * X + lam • 1).PosDef := by
    have h1 : (Xᵀ * X).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self X
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact Matrix.PosDef.posSemidef_add h1 (PosDef.one.smul hlam)
  have hu : IsUnit (Xᵀ * X + lam • 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  refine ⟨?_, ?_⟩
  · have e1 : (fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β + e ω))) =
        fun ω => (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) +
          ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ) *ᵥ e ω := by
      funext ω
      simp only [mulVec_add, mulVec_mulVec]
    rw [e1, moments_meanVec_affine hint, show meanVec P e = 0 from funext h0, mulVec_zero,
      add_zero]
  · constructor
    · intro h
      have h2 : (Xᵀ * X) *ᵥ β = (Xᵀ * X + lam • 1) *ᵥ β := by
        conv_rhs => rw [← h]
        rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
      rw [add_mulVec, smul_mulVec, one_mulVec] at h2
      have h3 : lam • β = 0 := by
        have := congrArg (· - (Xᵀ * X) *ᵥ β) h2
        simpa using this.symm
      exact (smul_eq_zero.mp h3).resolve_left hlam.ne'
    · rintro rfl
      simp

/-! ### Third moments (Exercises 4.2, 4.12, 4.13) -/

omit [Fintype n] [DecidableEq n] in
/-- A triple product `e_a e_b e_c` with `(e_a, e_b)` independent of the mean-zero `e_c` is
integrable with expectation `0`. -/
theorem ex_triple_zero {e : n → Ω → ℝ} (hL : ∀ i, MemLp (e i) 2 P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (a b c : n)
    (hind : IndepFun (fun ω => (e a ω, e b ω)) (e c) P) :
    Integrable (fun ω => e a ω * e b ω * e c ω) P ∧ ∫ ω, e a ω * e b ω * e c ω ∂P = 0 := by
  have h2 : IndepFun (fun ω => e a ω * e b ω) (e c) P :=
    hind.comp (φ := fun p : ℝ × ℝ => p.1 * p.2) (ψ := id) (measurable_fst.mul measurable_snd)
      measurable_id
  have hab : Integrable (fun ω => e a ω * e b ω) P := (hL a).integrable_mul (hL b)
  exact ⟨h2.integrable_mul hab ((hL c).integrable one_le_two),
    by rw [h2.integral_fun_mul_eq_mul_integral hab.aestronglyMeasurable
      (hL c).aestronglyMeasurable, h0, mul_zero]⟩

omit [DecidableEq n] in
/-- `E[(Σᵢ cᵢeᵢ)³] = Σᵢ cᵢ³E[eᵢ³]` for independent, mean-zero `eᵢ` with finite third moments:
every cross term `E[eᵢeⱼeₗ]` with not all indices equal vanishes. -/
theorem ex_third_moment {e : n → Ω → ℝ} (hind : iIndepFun e P) (hL : ∀ i, MemLp (e i) 3 P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (c : n → ℝ) :
    ∫ ω, (∑ i, c i * e i ω) ^ 3 ∂P = ∑ i, c i ^ 3 * ∫ ω, e i ω ^ 3 ∂P := by
  classical
  have hL2 : ∀ i, MemLp (e i) 2 P := fun i => (hL i).mono_exponent (by norm_num)
  have hae : ∀ i, AEMeasurable (e i) P := fun i => (hL i).aestronglyMeasurable.aemeasurable
  have h3 : ∀ i, Integrable (fun ω => e i ω ^ 3) P := fun i =>
    ((hL i).integrable_norm_pow (p := 3) (by norm_num)).mono'
      ((hae i).pow_const 3).aestronglyMeasurable (ae_of_all _ fun ω => by simp [norm_pow])
  have key : ∀ i j l, Integrable (fun ω => e i ω * e j ω * e l ω) P ∧
      ∫ ω, e i ω * e j ω * e l ω ∂P = if i = j ∧ j = l then ∫ ω, e i ω ^ 3 ∂P else 0 := by
    intro i j l
    by_cases hij : i = j
    · by_cases hil : i = l
      · subst hij; subst hil
        have e1 : (fun ω => e i ω * e i ω * e i ω) = fun ω => e i ω ^ 3 := funext fun ω => by ring
        rw [e1]
        exact ⟨h3 i, by simp⟩
      · subst hij
        have h := ex_triple_zero hL2 h0 i i l (hind.indepFun_prodMk₀ hae i i l hil hil)
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hil]
    · by_cases hil : i = l
      · subst hil
        have h := ex_triple_zero hL2 h0 i i j (hind.indepFun_prodMk₀ hae i i j hij hij)
        have e1 : (fun ω => e i ω * e j ω * e i ω) = fun ω => e i ω * e i ω * e j ω :=
          funext fun ω => by ring
        rw [e1]
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hij]
      · have h := ex_triple_zero hL2 h0 j l i
          (hind.indepFun_prodMk₀ hae j l i (Ne.symm hij) (Ne.symm hil))
        have e1 : (fun ω => e i ω * e j ω * e l ω) = fun ω => e j ω * e l ω * e i ω :=
          funext fun ω => by ring
        rw [e1]
        refine ⟨h.1, ?_⟩
        rw [h.2]
        simp [hij]
  have hcube : ∀ ω, (∑ i, c i * e i ω) ^ 3 =
      ∑ i, ∑ j, ∑ l, c i * c j * c l * (e i ω * e j ω * e l ω) := fun ω => by
    simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hcube]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun l _ => (key i j l).1.const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    (key i j l).1.const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (key i _ l).1.const_mul _, integral_const_mul,
    fun j l => (key i j l).2]
  simp only [mul_ite, mul_zero, ite_and]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [↓reduceIte]
  ring

omit [DecidableEq n] in
/-- Hansen, Exercises 4.2 and 4.12, pp. 134–135: for an i.i.d. sample with mean `μ` and
`μ₃ = E[(Y − μ)³]`, `E[(Ȳ − μ)³] = μ₃/n²`; it is zero if and only if `μ₃ = 0`. -/
theorem exercise_4_2 [Nonempty n] {Y : n → Ω → ℝ} (hind : iIndepFun Y P)
    (hL : ∀ i, MemLp (Y i) 3 P) {μ μ3 : ℝ} (hμ : ∀ i, ∫ ω, Y i ω ∂P = μ)
    (hμ3 : ∀ i, ∫ ω, (Y i ω - μ) ^ 3 ∂P = μ3) :
    ∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = μ3 / (Fintype.card n : ℝ) ^ 2 ∧
      (∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = 0 ↔ μ3 = 0) := by
  classical
  have hN : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set e : n → Ω → ℝ := fun i ω => Y i ω - μ with he
  have hind' : iIndepFun e P := hind.comp (fun _ y => y - μ) fun _ => measurable_id.sub_const μ
  have heL : ∀ i, MemLp (e i) 3 P := fun i => (hL i).sub (memLp_const μ)
  have he0 : ∀ i, ∫ ω, e i ω ∂P = 0 := fun i => by
    simp only [he]
    rw [integral_sub ((hL i).integrable (by norm_num)) (integrable_const μ), hμ]
    simp
  have hrep : ∀ ω, (∑ i, Y i ω) / Fintype.card n - μ =
      ∑ i, (Fintype.card n : ℝ)⁻¹ * e i ω := fun ω => by
    simp only [he, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  have h : ∫ ω, ((∑ i, Y i ω) / Fintype.card n - μ) ^ 3 ∂P = μ3 / (Fintype.card n : ℝ) ^ 2 := by
    simp_rw [hrep]
    rw [ex_third_moment hind' heL he0]
    simp only [he, hμ3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  refine ⟨h, ?_⟩
  rw [h, div_eq_zero_iff]
  simp [hN]

omit [DecidableEq n] in
/-- Hansen, Exercise 4.13, p. 135: in the simple regression `Y = Xβ + e` with independent errors,
`E[eᵢ | X] = 0` and `μ₃ᵢ = E[eᵢ³ | X]` (conditioning on a fixed `X` with `Σ Xᵢ² > 0`),
`E[(β̂ − β)³ | X] = Σ Xᵢ³μ₃ᵢ/(Σ Xᵢ²)³`. -/
theorem exercise_4_13 (x : n → ℝ) (hx : 0 < ∑ i, x i ^ 2) (β : ℝ) {e : n → Ω → ℝ}
    (hind : iIndepFun e P) (hL : ∀ i, MemLp (e i) 3 P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, (olsCoef (Matrix.of fun i (_ : Fin 1) => x i)
        ((Matrix.of fun i (_ : Fin 1) => x i) *ᵥ (fun _ => β) + fun i => e i ω) 0 - β) ^ 3 ∂P =
      (∑ i, x i ^ 3 * ∫ ω, e i ω ^ 3 ∂P) / (∑ i, x i ^ 2) ^ 3 := by
  classical
  set X : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => x i with hXd
  have hG : (Xᵀ * X)⁻¹ = Matrix.of fun _ _ => (∑ i, x i ^ 2)⁻¹ := by
    apply inv_eq_left_inv
    ext a b
    fin_cases a; fin_cases b
    simp [hXd, mul_apply, sq]
    field_simp
  have hX : (Xᵀ * X).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa [hXd, mul_apply, sq] using hx.ne'
  have hrep : ∀ ω, olsCoef X (X *ᵥ (fun _ => β) + fun i => e i ω) 0 - β =
      ∑ i, (x i / ∑ j, x j ^ 2) * e i ω := fun ω => by
    rw [eq_4_6 X hX, Pi.add_apply, add_sub_cancel_left, hG]
    simp only [mulVec, dotProduct, mul_apply, transpose_apply, of_apply, hXd,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hrep]
  rw [ex_third_moment hind hL h0, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  ring

omit [DecidableEq n] in
/-- Hansen, Exercise 4.1, p. 134: for an i.i.d. sample and an integer `m`, the moment estimator
`μ̂ₘ = n⁻¹Σ Yᵢᵐ` is unbiased for `μₘ = E[Yᵐ]`, and, when `E[Y²ᵐ] < ∞` (the assumption needed),
`var[μ̂ₘ] = (μ₂ₘ − μₘ²)/n`. -/
theorem exercise_4_1 [Nonempty n] {Y : n → Ω → ℝ} (hind : iIndepFun Y P) (m : ℕ)
    (hL : ∀ i, MemLp (fun ω => Y i ω ^ m) 2 P) {μm μ2m : ℝ}
    (h1 : ∀ i, ∫ ω, Y i ω ^ m ∂P = μm) (h2 : ∀ i, ∫ ω, Y i ω ^ (2 * m) ∂P = μ2m) :
    IsUnbiasedEst P (fun ω => (∑ i, Y i ω ^ m) / Fintype.card n) μm ∧
      variance (fun ω => (∑ i, Y i ω ^ m) / Fintype.card n) P =
        (μ2m - μm ^ 2) / Fintype.card n := by
  classical
  have hind' : iIndepFun (fun i ω => Y i ω ^ m) P :=
    hind.comp (fun _ y => y ^ m) fun _ => measurable_id.pow_const m
  have hvar : ∀ i, variance (fun ω => Y i ω ^ m) P = μ2m - μm ^ 2 := fun i => by
    rw [variance_eq_sub (hL i)]
    simp only [Pi.pow_apply, ← pow_mul, mul_comm m 2, h2 i, h1 i]
  exact smp_sample_mean hL (fun i j hij => hind'.indepFun hij) h1 hvar

/-- Hansen, Exercise 4.17, p. 136, at a given value `X = x` (with `γ + θx ≥ 0`): (a) with
`u = Y − (γ + θx)^{1/2}`, `E[u | X] = 0` follows from (4.64); (b)
`E[Y² | X] = γ + θx + E[u² | X]`, so the regression (4.65) of `Y²` on `X` is linear only if
`E[u² | X]` is linear in `x`; (c) under homoskedasticity `E[u² | X] = σ²` the intercept is
`γ + σ²`: `θ` is recovered, `γ` only together with `σ²`. -/
theorem exercise_4_17 {Y : Ω → ℝ} (hY : MemLp Y 2 P) {γ θ x : ℝ} (hpos : 0 ≤ γ + θ * x)
    (hmean : ∫ ω, Y ω ∂P = Real.sqrt (γ + θ * x)) :
    ∫ ω, (Y ω - Real.sqrt (γ + θ * x)) ∂P = 0 ∧
      ∫ ω, Y ω ^ 2 ∂P = γ + θ * x + ∫ ω, (Y ω - Real.sqrt (γ + θ * x)) ^ 2 ∂P := by
  set r := Real.sqrt (γ + θ * x) with hr
  have hYI : Integrable Y P := hY.integrable one_le_two
  have hY2 : Integrable (fun ω => Y ω ^ 2) P :=
    (hY.integrable_mul hY).congr (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  have h0 : ∫ ω, (Y ω - r) ∂P = 0 := by
    rw [integral_sub hYI (integrable_const r), hmean]
    simp
  refine ⟨h0, ?_⟩
  have hexp : ∀ ω, (Y ω - r) ^ 2 = Y ω ^ 2 - 2 * r * Y ω + r ^ 2 := fun ω => by ring
  simp_rw [hexp]
  have hI : Integrable (fun ω => Y ω ^ 2 - 2 * r * Y ω) P := hY2.sub (hYI.const_mul _)
  rw [integral_add hI (integrable_const _), integral_sub hY2 (hYI.const_mul _),
    integral_const_mul, hmean]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hr2 : r ^ 2 = γ + θ * x := Real.sq_sqrt hpos
  linear_combination hr2

/-- The uniform law on `{0, 1} × {0, 1}` used in Exercise 4.22. -/
noncomputable def ex422Law : Measure (Fin 2 × Fin 2) :=
  ∑ r, ENNReal.ofReal (1 / 4) • Measure.dirac r

/-- Expectations under `ex422Law` are averages over the four points. -/
theorem ex422_integral (g : Fin 2 × Fin 2 → ℝ) :
    ∫ r, g r ∂ex422Law = ∑ r, (1 / 4) * g r := by
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      Integrable g (ENNReal.ofReal (1 / 4) • Measure.dirac r) := fun r _ =>
    ((integrable_const (g r)).congr (ae_eq_dirac g).symm).smul_measure ENNReal.ofReal_ne_top
  rw [ex422Law, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]

omit [DecidableEq n] in
/-- Hansen, Exercise 4.22, p. 137: i.i.d. sampling does not imply homoskedasticity. Let
`X ∈ {1, 2}` and `e = X·S` with an independent sign `S = ±1`, each of the four points with
probability `1/4`. Then `E[e | X] = 0` but `E[e² | X = 1] = 1 ≠ 4 = E[e² | X = 2]`; and `n`
independent draws of `(X, e)` satisfy Assumption 4.1. -/
theorem exercise_4_22 :
    IsProbabilityMeasure ex422Law ∧
      (∀ a : Fin 2, ∫ r, (if r.1 = a then ((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1) else 0)
        ∂ex422Law = 0) ∧
      (∀ a : Fin 2, ∫ r, (if r.1 = a then (1 : ℝ) else 0) ∂ex422Law = 1 / 2) ∧
      ∫ r, (if r.1 = 0 then (((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1)) ^ 2 else 0)
        ∂ex422Law = 1 / 2 * 1 ∧
      ∫ r, (if r.1 = 1 then (((r.1 : ℝ) + 1) * (if r.2 = 0 then 1 else -1)) ^ 2 else 0)
        ∂ex422Law = 1 / 2 * 4 ∧
      Assumption41 (Measure.pi fun _ : n => ex422Law) (fun i ω => ω i) ex422Law := by
  have hP : IsProbabilityMeasure ex422Law := by
    constructor
    simp only [ex422Law, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_prod, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (by norm_num)]
    norm_num
  refine ⟨hP, fun a => ?_, fun a => ?_, ?_, ?_, smp_assumption41_instance ex422Law⟩
  · rw [ex422_integral]
    fin_cases a
    all_goals simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals norm_num
  · rw [ex422_integral]
    fin_cases a
    all_goals simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    all_goals norm_num
  · rw [ex422_integral]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · rw [ex422_integral]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

end Hansen.LeastSquaresRegression
