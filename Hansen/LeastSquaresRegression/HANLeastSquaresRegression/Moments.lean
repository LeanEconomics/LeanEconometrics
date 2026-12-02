/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.GaussMarkov
import HANLeastSquaresAlgebra.Leverage

/-!
# Finite-sample moments of least squares

Hansen, *Econometrics* (2022), §§4.4–4.6, pp. 100–103 (Theorems 4.1–4.2), §4.9, pp. 107–108
((4.20)–(4.24)), §4.10, pp. 108–109 ((4.25)–(4.29)), §4.11, pp. 110–111 ((4.30)–(4.32)) and
§4.12, pp. 111–112 (Theorem 4.6).

**Conditioning.** As in Hayashi's Chapter 1 (`Hayashi.FiniteSampleOLS`, corrections item 10),
statements conditional on `X` are proved for a fixed regressor matrix `X` of full column rank and
a random error vector `e` on a probability space `(Ω, P)` with finite second moments,
`E[e] = 0` and `var[e] = D` (Hansen's `E[e | X] = 0`, `var[e | X] = D`). Hansen's `D` is the
diagonal matrix (4.8) under independent sampling; every result that does not need diagonality is
stated for a general covariance matrix `D`. The step from i.i.d. sampling to
`E[eᵢ | X₁, …, Xₙ] = E[eᵢ | Xᵢ]`, (4.4), and to the diagonal form (4.8) is `Sampling`.

Proved:
* the moment algebra: `E[eᵢeⱼ] = Dᵢⱼ`, `E[e'Ae] = tr(AD)`, `E[(c'e)²] = c'Dc`
  (`mom_second`, `mom_quadForm`, `mom_sq_linear`);
* (4.6), **Theorem 4.1**, (4.9), **Theorem 4.2** with `X'DX = Σ XᵢXᵢ'σᵢ²`, and its
  homoskedastic form; (4.20)–(4.21); GLS (4.22)–(4.24) and its WLS form (corollaries of Hayashi's
  Proposition 1.7);
* residuals and prediction errors (4.25)–(4.27), their homoskedastic forms, and the standardized
  residuals (4.28)–(4.29);
* `E[σ̂²] = n⁻¹tr(MD) = n⁻¹Σ(1 − hᵢᵢ)σᵢ²` (4.30), `= σ²(n − k)/n`, `s²` (4.31) and `σ̄²`
  (4.32) unbiased;
* **Theorem 4.6** (MSFE) for a new observation independent of the sample, and the identity
  `E[σ̃²] = n⁻¹Σ(σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ)`, the average leave-one-out MSFE.
-/

namespace Hansen.LeastSquaresRegression

open Matrix MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-! ### The moment algebra -/

omit [Fintype n] [DecidableEq n] in
/-- `E[eᵢeⱼ] = Dᵢⱼ` when `E[e] = 0` and `var[e] = D`. -/
theorem mom_second {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (i j : n) :
    ∫ ω, e ω i * e ω j ∂P = D i j := by
  have h := covariance_eq_sub (hL i) (hL j) (μ := P)
  rw [h0, h0, mul_zero, sub_zero] at h
  rw [← hD]
  simp only [varMat, crossCov, of_apply, h]
  rfl

omit [DecidableEq n] [Fintype n] [IsProbabilityMeasure P] in
/-- A covariance matrix is symmetric: `Dⱼᵢ = Dᵢⱼ`. -/
theorem mom_D_symm {e : Ω → n → ℝ} {D : Matrix n n ℝ} (hD : varMat P e = D) (i j : n) :
    D j i = D i j := by
  have h := congrFun (congrFun (gm_varMat_transpose (P := P) e) i) j
  rw [transpose_apply] at h
  rw [← hD]
  exact h

omit [DecidableEq n] in
/-- `E[e'Ae] = tr(AD)` (the trace argument of Hansen, (4.30), p. 110). -/
theorem mom_quadForm {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (A : Matrix n n ℝ) :
    ∫ ω, e ω ⬝ᵥ (A *ᵥ e ω) ∂P = (A * D).trace := by
  have hint : ∀ i j, Integrable (fun ω => e ω i * (A i j * e ω j)) P := fun i j => by
    simpa [mul_left_comm] using ((hL i).integrable_mul (hL j)).const_mul (A i j)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [trace, diag, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (fun ω => e ω i * (A i j * e ω j)) = fun ω => A i j * (e ω i * e ω j) by
    funext ω; ring, integral_const_mul, mom_second hL h0 hD, mom_D_symm hD]

omit [DecidableEq n] in
/-- `E[(c'e)²] = c'Dc` for a fixed vector `c`. -/
theorem mom_sq_linear {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) (c : n → ℝ) :
    ∫ ω, (c ⬝ᵥ e ω) ^ 2 ∂P = c ⬝ᵥ (D *ᵥ c) := by
  have hint : ∀ i j, Integrable (fun ω => c i * c j * (e ω i * e ω j)) P := fun i j =>
    ((hL i).integrable_mul (hL j)).const_mul _
  have e1 : ∀ ω, (c ⬝ᵥ e ω) ^ 2 = ∑ i, ∑ j, c i * c j * (e ω i * e ω j) := fun ω => by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mom_second hL h0 hD]
  ring

omit [DecidableEq k] [Fintype k] in
/-- `X'diag(σ²)X = Σᵢ XᵢXᵢ'σᵢ²` (Hansen, p. 103). -/
theorem mom_XDX_sum (X : Matrix n k ℝ) (s : n → ℝ) :
    Xᵀ * diagonal s * X = ∑ i, s i • vecMulVec (X i) (X i) := by
  classical
  ext a b
  simp only [mul_apply, transpose_apply, diagonal_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Expectation and variance of the least squares estimator -/

omit [MeasurableSpace Ω] [DecidableEq n] in
/-- Hansen, (4.6), p. 101: `β̂ = β + (X'X)⁻¹X'e`. -/
theorem eq_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    olsCoef X (X *ᵥ β + e) = β + ((Xᵀ * X)⁻¹ * Xᵀ) *ᵥ e :=
  congrFun (moments_ols_affine X hX β (fun _ : Unit => e)) ()

omit [DecidableEq n] in
/-- **Theorem 4.1** (Hansen, p. 102): in the linear regression model, conditionally on `X` (fixed,
full column rank) `E[β̂ | X] = β`. Corollary of Hayashi's Proposition 1.1(a) (`prop_1_1_a`). -/
theorem theorem_4_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β :=
  prop_1_1_a X hX β hint h0

omit [DecidableEq n] [DecidableEq k] in
/-- Hansen, (4.9), p. 103: for a fixed `n × r` matrix `A`, `var[A'Y | X] = var[A'e | X] = A'DA`. -/
theorem eq_4_9 {r : Type*} (X : Matrix n k ℝ) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D)
    (A : Matrix n r ℝ) :
    varMat P (fun ω => Aᵀ *ᵥ (X *ᵥ β + e ω)) = Aᵀ * D * A ∧
      varMat P (fun ω => Aᵀ *ᵥ e ω) = Aᵀ * D * A := by
  classical
  have h1 := moments_varMat_affine hL (Aᵀ *ᵥ (X *ᵥ β)) Aᵀ
  have h2 := moments_varMat_affine hL 0 Aᵀ
  simp only [zero_add, transpose_transpose, hD] at h1 h2
  refine ⟨?_, h2⟩
  rw [← h1]
  congr 1
  funext ω
  rw [mulVec_add]

omit [DecidableEq n] in
/-- **Theorem 4.2** (Hansen, (4.10), p. 103): conditionally on `X`,
`V_β̂ = var[β̂ | X] = (X'X)⁻¹(X'DX)(X'X)⁻¹`. -/
theorem theorem_4_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ := by
  classical
  rw [moments_ols_affine X hX, moments_varMat_affine hL, hD, transpose_mul, transpose_nonsing_inv,
    transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- **Theorem 4.2**, heteroskedastic sum form (Hansen, p. 103): with `D = diag(σ₁², …, σₙ²)`,
`V_β̂ = (X'X)⁻¹(Σ XᵢXᵢ'σᵢ²)(X'X)⁻¹`. -/
theorem theorem_4_2_sum (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {s : n → ℝ} (hD : varMat P e = diagonal s) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
      (Xᵀ * X)⁻¹ * (∑ i, s i • vecMulVec (X i) (X i)) * (Xᵀ * X)⁻¹ := by
  rw [theorem_4_2 X hX β hL hD, mom_XDX_sum]

/-- **Theorem 4.2**, homoskedastic case (Hansen, p. 103): with `D = Iₙσ²`, `V_β̂ = σ²(X'X)⁻¹`.
Corollary of Hayashi's Proposition 1.1(b) (`prop_1_1_b`). -/
theorem theorem_4_2_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = σ2 • (Xᵀ * X)⁻¹ :=
  prop_1_1_b X hX β he

omit [DecidableEq n] in
/-- Hansen, (4.20)–(4.21), p. 107 (Exercise 4.5): under `E[e | X] = 0`, `var[e | X] = Σσ²`,
`E[β̂ | X] = β` and `var[β̂ | X] = σ²(X'X)⁻¹(X'ΣX)(X'X)⁻¹`. -/
theorem eq_4_20_4_21 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {σ2 : ℝ}
    {V : Matrix n n ℝ} (hD : varMat P e = σ2 • V) :
    meanVec P (fun ω => olsCoef X (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) =
        σ2 • ((Xᵀ * X)⁻¹ * (Xᵀ * V * X) * (Xᵀ * X)⁻¹) := by
  classical
  refine ⟨theorem_4_1 X hX β (fun i => (hL i).integrable one_le_two) h0, ?_⟩
  rw [theorem_4_2 X hX β hL hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-! ### Generalized least squares (§4.9) -/

/-- Hansen, (4.22), p. 108: GLS is least squares in the transformed equation `ỹ = X̃β + ẽ` with
`ỹ = CY`, `X̃ = CX`, where `C'C = Σ⁻¹` (Hansen takes `C = Σ^{−1/2}`):
`β̃_gls = (X̃'X̃)⁻¹X̃'ỹ = (X'Σ⁻¹X)⁻¹X'Σ⁻¹Y`. Corollary of Hayashi's (1.6.5) (`eq_1_6_5`). -/
theorem eq_4_22 (X : Matrix n k ℝ) {V C : Matrix n n ℝ} (hC : Cᵀ * C = V⁻¹) (y : n → ℝ) :
    olsCoef (C * X) (C *ᵥ y) = glsCoef X V y :=
  (eq_1_6_5 X hC y).symm

/-- Hansen, (4.23)–(4.24), p. 108: `E[β̃_gls | X] = β` and `var[β̃_gls | X] = σ²(X'Σ⁻¹X)⁻¹`.
Corollary of Hayashi's Proposition 1.7(a)–(b). -/
theorem eq_4_23_4_24 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} {V : Matrix n n ℝ} (he : ErrorMoments n P e σ2 V) :
    meanVec P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = β ∧
      varMat P (fun ω => glsCoef X V (X *ᵥ β + e ω)) = σ2 • (Xᵀ * V⁻¹ * X)⁻¹ := by
  have hXV := gls_det_ne_zero X hX he.posDef
  exact ⟨prop_1_7_a X hXV β (fun i => (he.memLp i).integrable one_le_two) he.mean_zero,
    prop_1_7_b X hXV β he⟩

/-- Hansen, p. 108: with independent observations and known variances, `Σ = D = diag(σᵢ²)`,
`β̃_gls = (Σ σᵢ⁻²XᵢXᵢ')⁻¹(Σ σᵢ⁻²XᵢYᵢ)`. -/
theorem mom_gls_diag (X : Matrix n k ℝ) {s : n → ℝ} (hs : ∀ i, s i ≠ 0) (y : n → ℝ) :
    glsCoef X (diagonal s) y =
      (∑ i, (s i)⁻¹ • vecMulVec (X i) (X i))⁻¹ *ᵥ ∑ i, ((s i)⁻¹ * y i) • X i := by
  have hinv : (diagonal s)⁻¹ = diagonal fun i => (s i)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hs i)
  rw [glsCoef, hinv, mom_XDX_sum]
  congr 1
  ext a
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Residuals and prediction errors (§4.10) -/

/-- `Mᵢᵢ = 1 − hᵢᵢ` (Hansen, p. 109; (3.40)). -/
theorem mom_annMat_diag (X : Matrix n k ℝ) (i : n) : annMat X i i = 1 - leverage X i := by
  rw [annMat, Matrix.sub_apply, one_apply_eq, eq_1_2_20]

/-- Hansen, (4.25), p. 108: `ê = Me`, so `E[ê | X] = 0` and `var[ê | X] = MDM`. -/
theorem eq_4_25 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    meanVec P (fun ω => olsResid X (X *ᵥ β + e ω)) = 0 ∧
      varMat P (fun ω => olsResid X (X *ᵥ β + e ω)) = annMat X * D * annMat X := by
  have hr : (fun ω => olsResid X (X *ᵥ β + e ω)) = fun ω => 0 + annMat X *ᵥ e ω := by
    funext ω
    rw [zero_add, alg_resid_eq_ann_err X hX]
  rw [hr, moments_meanVec_affine (fun i => (hL i).integrable one_le_two), moments_varMat_affine hL,
    hD, idem_annMat_transpose, show meanVec P e = 0 from funext h0, mulVec_zero, zero_add]
  exact ⟨rfl, rfl⟩

/-- Hansen, (4.26)–(4.27), p. 109: under homoskedasticity `var[ê | X] = Mσ²` and
`var[êᵢ | X] = E[êᵢ² | X] = (1 − hᵢᵢ)σ²`: the residuals are heteroskedastic, and `êᵢ²` is
biased for `σ²`. -/
theorem eq_4_26_4_27 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    varMat P (fun ω => olsResid X (X *ᵥ β + e ω)) = σ2 • annMat X ∧
      ∀ i, ∫ ω, olsResid X (X *ᵥ β + e ω) i ^ 2 ∂P = (1 - leverage X i) * σ2 := by
  have hD : varMat P e = σ2 • 1 := by rw [he.var_eq]
  refine ⟨?_, fun i => ?_⟩
  · rw [(eq_4_25 X hX β he.memLp he.mean_zero hD).2, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, idem_annMat_idempotent X hX]
  · have h := mom_sq_linear he.memLp he.mean_zero hD (annMat X i)
    have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
      rw [alg_resid_eq_ann_err X hX]
      rfl
    simp_rw [e1, h]
    have hdot : annMat X i ⬝ᵥ annMat X i = annMat X i i := by
      conv_rhs => rw [← idem_annMat_idempotent X hX]
      rw [mul_apply, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← transpose_apply (annMat X) i j, idem_annMat_transpose]
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, hdot, mom_annMat_diag, mul_comm]

/-- Hansen, p. 109: the prediction errors are `ẽ = M*ê = M*Me` with `M* = diag((1 − hᵢᵢ)⁻¹)`
(when every `hᵢᵢ < 1`); hence `E[ẽ | X] = 0`, `var[ẽ | X] = M*MDMM*`, and under
homoskedasticity `var[ẽ | X] = M*MM*σ²` and `var[ẽᵢ | X] = (1 − hᵢᵢ)⁻¹σ²`. -/
theorem mom_loo_moments (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    (fun ω i => looResid X (X *ᵥ β + e ω) i) =
        (fun ω => (diagonal (fun i => (1 - leverage X i)⁻¹) * annMat X) *ᵥ e ω) ∧
      meanVec P (fun ω i => looResid X (X *ᵥ β + e ω) i) = 0 ∧
      varMat P (fun ω i => looResid X (X *ᵥ β + e ω) i) =
        diagonal (fun i => (1 - leverage X i)⁻¹) * annMat X * D * annMat X *
          diagonal (fun i => (1 - leverage X i)⁻¹) := by
  set Ms := diagonal (fun i => (1 - leverage X i)⁻¹) with hMs
  have hrep : (fun ω i => looResid X (X *ᵥ β + e ω) i) = fun ω => (Ms * annMat X) *ᵥ e ω := by
    funext ω
    rw [(eq_3_45 X hX (X *ᵥ β + e ω) hlt).2, alg_resid_eq_ann_err X hX, mulVec_mulVec]
  have h0' : meanVec P e = 0 := funext h0
  refine ⟨hrep, ?_, ?_⟩
  · rw [hrep]
    have h := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) 0 (Ms * annMat X)
    simp only [zero_add, h0', mulVec_zero] at h
    exact h
  · rw [hrep]
    have h := moments_varMat_affine hL 0 (Ms * annMat X)
    simp only [zero_add] at h
    rw [h, hD, transpose_mul, idem_annMat_transpose, diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rfl

/-- Hansen, p. 109: under homoskedasticity `var[ẽᵢ | X] = E[ẽᵢ² | X] = (1 − hᵢᵢ)⁻¹σ²`. -/
theorem mom_loo_var_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1)
    (i : n) : ∫ ω, looResid X (X *ᵥ β + e ω) i ^ 2 ∂P = (1 - leverage X i)⁻¹ * σ2 := by
  have hq : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr (hlt i).ne'
  have e1 : ∀ ω, looResid X (X *ᵥ β + e ω) i =
      (1 - leverage X i)⁻¹ * olsResid X (X *ᵥ β + e ω) i := fun ω =>
    (theorem_3_7 X hX _ i (hlt i)).2
  simp_rw [e1, mul_pow]
  rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2 i]
  field_simp

/-- Hansen, (4.28), p. 109: the standardized residuals `ēᵢ = (1 − hᵢᵢ)^{−1/2}êᵢ`. -/
noncomputable def stdResid (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : ℝ :=
  (Real.sqrt (1 - leverage X i))⁻¹ * olsResid X y i

/-- Hansen, (4.29), p. 109: `ē = M*^{1/2}Me`; under homoskedasticity
`var[ēᵢ | X] = E[ēᵢ² | X] = σ²`, so the standardized residuals have the bias and variance of the
errors. -/
theorem eq_4_29 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    (∀ ω, (fun i => stdResid X (X *ᵥ β + e ω) i) =
      (diagonal (fun i => (Real.sqrt (1 - leverage X i))⁻¹) * annMat X) *ᵥ e ω) ∧
      ∀ i, ∫ ω, stdResid X (X *ᵥ β + e ω) i ^ 2 ∂P = σ2 := by
  refine ⟨fun ω => ?_, fun i => ?_⟩
  · funext i
    rw [← mulVec_mulVec, mulVec_diagonal, stdResid, alg_resid_eq_ann_err X hX]
  · have hq : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    simp_rw [stdResid, mul_pow]
    rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2 i, inv_pow, Real.sq_sqrt hq.le]
    field_simp

/-! ### Estimation of the error variance (§4.11) -/

/-- Hansen, (4.30), p. 110: `E[σ̂² | X] = n⁻¹tr(MD) = n⁻¹Σᵢ(1 − hᵢᵢ)σᵢ²` (the second form for
`D = diag(σᵢ²)`). -/
theorem eq_4_30 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ * (annMat X * D).trace := by
  simp_rw [eq_3_28 X hX β]
  rw [integral_const_mul, mom_quadForm hL h0 hD]

/-- Hansen, (4.30), p. 110, diagonal case: `E[σ̂² | X] = n⁻¹Σᵢ(1 − hᵢᵢ)σᵢ²`. -/
theorem eq_4_30_diag (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 - leverage X i) * s i := by
  rw [eq_4_30 X hX β hL h0 hD]
  congr 1
  simp only [trace, diag, mul_diagonal, mom_annMat_diag]

/-- Hansen, p. 110: under homoskedasticity `E[σ̂² | X] = σ²(n − k)/n`; `σ̂²` is biased towards
zero. -/
theorem mom_sigmaHat2_homo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    ∫ ω, sigmaHat2 X (X *ᵥ β + e ω) ∂P =
      σ2 * (((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card n) := by
  rw [eq_4_30 X hX β he.memLp he.mean_zero he.var_eq, Matrix.mul_smul, Matrix.mul_one,
    trace_smul, idem_trace_annMat X hX, smul_eq_mul]
  ring

/-- Hansen, (4.31), p. 110: `s² = (n − k)⁻¹Σêᵢ²` is unbiased, `E[s² | X] = σ²` (Hayashi's
Proposition 1.2, `prop_1_2`). -/
theorem eq_4_31 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) (hnk : Fintype.card k < Fintype.card n) :
    ∫ ω, olsS2 X (X *ᵥ β + e ω) ∂P = σ2 :=
  prop_1_2 X hX β he hnk

/-- Hansen, p. 111: `σ̄² = n⁻¹Σēᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻¹êᵢ²`. -/
noncomputable def sigmaBar2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 - leverage X i)⁻¹ * olsResid X y i ^ 2

/-- Hansen, (4.32), p. 111 (Exercise 4.9): in the homoskedastic linear regression model,
`E[σ̄² | X] = σ²` (when every `hᵢᵢ < 1`), and `σ̄² = n⁻¹Σēᵢ²`. -/
theorem eq_4_32 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (hlt : ∀ i, leverage X i < 1) {e : Ω → n → ℝ} {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) :
    (∀ y, sigmaBar2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, stdResid X y i ^ 2) ∧
      ∫ ω, sigmaBar2 X (X *ᵥ β + e ω) ∂P = σ2 := by
  refine ⟨fun y => ?_, ?_⟩
  · simp only [sigmaBar2, stdResid, mul_pow, inv_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (sub_pos.mpr (hlt i)).le]
  · have hint : ∀ i, Integrable (fun ω => (1 - leverage X i)⁻¹ *
        olsResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
      refine Integrable.const_mul ?_ _
      have e1 : ∀ ω, olsResid X (X *ᵥ β + e ω) i = annMat X i ⬝ᵥ e ω := fun ω => by
        rw [alg_resid_eq_ann_err X hX]
        rfl
      simp_rw [e1]
      have hm : MemLp (fun ω => annMat X i ⬝ᵥ e ω) 2 P := by
        simp only [dotProduct]
        exact memLp_finsetSum _ fun j _ => (he.memLp j).const_mul _
      exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp [sq])
    simp only [sigmaBar2]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    simp_rw [integral_const_mul, (eq_4_26_4_27 X hX β he).2]
    have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have : ∀ i, (1 - leverage X i)⁻¹ * ((1 - leverage X i) * σ2) = σ2 := fun i => by
      field_simp [sub_ne_zero.mpr (hlt i).ne']
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-! ### Mean-square forecast error (§4.12) -/

omit [DecidableEq k] in
/-- `E[(x'(Z − E Z))²] = x'var[Z]x` for a square-integrable random vector `Z`. -/
theorem mom_quad_var {Z : Ω → k → ℝ} (hZ : ∀ a, MemLp (fun ω => Z ω a) 2 P) (x : k → ℝ) :
    ∫ ω, (x ⬝ᵥ (Z ω - meanVec P Z)) ^ 2 ∂P = x ⬝ᵥ (varMat P Z *ᵥ x) := by
  classical
  have hW : ∀ a, MemLp (fun ω => (Z ω - meanVec P Z) a) 2 P := fun a => by
    exact (hZ a).sub (memLp_const (meanVec P Z a))
  have hW0 : ∀ a, ∫ ω, (Z ω - meanVec P Z) a ∂P = 0 := fun a => by
    simp only [Pi.sub_apply]
    rw [integral_sub ((hZ a).integrable one_le_two) (integrable_const _), integral_const]
    simp [meanVec]
  have hVW : varMat P (fun ω => Z ω - meanVec P Z) = varMat P Z := by
    have h := moments_varMat_affine hZ (-meanVec P Z) (1 : Matrix k k ℝ)
    simp only [one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at h
    rw [← h]
    congr 1
    funext ω
    abel
  exact mom_sq_linear hW hW0 hVW x

omit [DecidableEq n] in
/-- **Theorem 4.6** (Hansen, p. 112), first part, conditionally on the sample regressors `X`: let
the out-of-sample observation `(Xₙ₊₁, eₙ₊₁)`, `Yₙ₊₁ = Xₙ₊₁'β + eₙ₊₁`, be independent of the sample
errors `e`, with finite second moments. The forecast error of `Ỹₙ₊₁ = Xₙ₊₁'β̂` is
`ẽₙ₊₁ = eₙ₊₁ − Xₙ₊₁'(β̂ − β)`, and (4.33)–(4.34)
`MSFEₙ = E[ẽₙ₊₁²] = E[eₙ₊₁²] + E[Xₙ₊₁'V_β̂Xₙ₊₁]` with `V_β̂ = var[β̂ | X]`. -/
theorem theorem_4_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    {x0 : Ω → k → ℝ} {e0 : Ω → ℝ} (hx0 : ∀ a, MemLp (fun ω => x0 ω a) 2 P) (he0 : MemLp e0 2 P)
    (hind : IndepFun (fun ω => (x0 ω, e0 ω)) e P) :
    ∫ ω, (x0 ω ⬝ᵥ β + e0 ω - x0 ω ⬝ᵥ olsCoef X (X *ᵥ β + e ω)) ^ 2 ∂P =
      ∫ ω, e0 ω ^ 2 ∂P +
        ∫ ω, x0 ω ⬝ᵥ (varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) *ᵥ x0 ω) ∂P := by
  classical
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set d : Ω → k → ℝ := fun ω => A *ᵥ e ω with hd
  have hdL : ∀ a, MemLp (fun ω => d ω a) 2 P := fun a => by
    simp only [hd, mulVec, dotProduct]
    exact memLp_finsetSum _ fun i _ => (hL i).const_mul _
  have hd0 : ∀ a, ∫ ω, d ω a ∂P = 0 := fun a => by
    have h := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) 0 A
    have h' := congrFun h a
    simp only [zero_add, show meanVec P e = 0 from funext h0, mulVec_zero, Pi.zero_apply] at h'
    exact h'
  have hrep : ∀ ω, x0 ω ⬝ᵥ β + e0 ω - x0 ω ⬝ᵥ olsCoef X (X *ᵥ β + e ω) =
      e0 ω - x0 ω ⬝ᵥ d ω := fun ω => by
    rw [eq_4_6 X hX β (e ω), dotProduct_add]
    ring
  have hV : varMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) = varMat P d := by
    rw [moments_ols_affine X hX]
    have h1 := moments_varMat_affine hL β A
    have h2 := moments_varMat_affine hL 0 A
    simp only [zero_add] at h2
    rw [h1, ← h2]
  -- independence of products
  have hind2 : ∀ (φ : (k → ℝ) × ℝ → ℝ) (ψ : (n → ℝ) → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (x0 ω, e0 ω)) (fun ω => ψ (e ω)) P :=
    fun φ ψ hφ hψ => hind.comp hφ hψ
  have hmd : ∀ a, Measurable fun v : n → ℝ => (A *ᵥ v) a := fun a => by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  -- the three terms
  have hint1 : ∀ a, Integrable (fun ω => e0 ω * x0 ω a * d ω a) P := fun a => by
    have hi := hind2 (fun p => p.2 * p.1 a) (fun v => (A *ᵥ v) a)
      (measurable_snd.mul ((measurable_pi_apply a).comp measurable_fst)) (hmd a)
    exact hi.integrable_mul (he0.integrable_mul (hx0 a)) ((hdL a).integrable one_le_two)
  have hint2 : ∀ a b, Integrable (fun ω => x0 ω a * x0 ω b * (d ω a * d ω b)) P := fun a b => by
    have hi := hind2 (fun p => p.1 a * p.1 b) (fun v => (A *ᵥ v) a * (A *ᵥ v) b)
      (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp measurable_fst)) ((hmd a).mul (hmd b))
    exact hi.integrable_mul ((hx0 a).integrable_mul (hx0 b)) ((hdL a).integrable_mul (hdL b))
  have hcross : ∫ ω, e0 ω * (x0 ω ⬝ᵥ d ω) ∂P = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => by simpa [mul_assoc] using hint1 a]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hi := hind2 (fun p => p.2 * p.1 a) (fun v => (A *ᵥ v) a)
      (measurable_snd.mul ((measurable_pi_apply a).comp measurable_fst)) (hmd a)
    rw [show (fun ω => e0 ω * (x0 ω a * d ω a)) = fun ω => e0 ω * x0 ω a * d ω a from
      funext fun ω => by ring, hi.integral_fun_mul_eq_mul_integral
        (he0.integrable_mul (hx0 a)).aestronglyMeasurable (hdL a).aestronglyMeasurable]
    simp only [hd] at hd0 ⊢
    rw [hd0 a, mul_zero]
  have hsq : ∫ ω, (x0 ω ⬝ᵥ d ω) ^ 2 ∂P = ∫ ω, x0 ω ⬝ᵥ (varMat P d *ᵥ x0 ω) ∂P := by
    have e1 : ∀ ω, (x0 ω ⬝ᵥ d ω) ^ 2 = ∑ a, ∑ b, x0 ω a * x0 ω b * (d ω a * d ω b) := by
      intro ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have e2 : ∀ ω, x0 ω ⬝ᵥ (varMat P d *ᵥ x0 ω) =
        ∑ a, ∑ b, varMat P d a b * (x0 ω a * x0 ω b) := by
      intro ω
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [e1, e2]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint2 a b,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (show Integrable (fun ω => varMat P d a b * (x0 ω a * x0 ω b)) P from
          ((hx0 a).integrable_mul (hx0 b)).const_mul _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint2 a b,
      integral_finsetSum _ fun b _ =>
        (show Integrable (fun ω => varMat P d a b * (x0 ω a * x0 ω b)) P from
          ((hx0 a).integrable_mul (hx0 b)).const_mul _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hi := hind2 (fun p => p.1 a * p.1 b) (fun v => (A *ᵥ v) a * (A *ᵥ v) b)
      (((measurable_pi_apply a).comp measurable_fst).mul
        ((measurable_pi_apply b).comp measurable_fst)) ((hmd a).mul (hmd b))
    rw [hi.integral_fun_mul_eq_mul_integral ((hx0 a).integrable_mul (hx0 b)).aestronglyMeasurable
      ((hdL a).integrable_mul (hdL b)).aestronglyMeasurable, integral_const_mul]
    have hv : varMat P d a b = ∫ ω, d ω a * d ω b ∂P := by
      simp only [varMat, crossCov, of_apply]
      rw [covariance_eq_sub (hdL a) (hdL b), hd0 a, zero_mul, sub_zero]
      rfl
    rw [hv]
    ring
  simp_rw [hrep]
  have hexp : ∀ ω, (e0 ω - x0 ω ⬝ᵥ d ω) ^ 2 =
      e0 ω ^ 2 - 2 * (e0 ω * (x0 ω ⬝ᵥ d ω)) + (x0 ω ⬝ᵥ d ω) ^ 2 := fun ω => by ring
  have hI1 : Integrable (fun ω => e0 ω ^ 2) P :=
    (he0.integrable_mul he0).congr (ae_of_all _ fun ω => by simp [sq])
  have hI2 : Integrable (fun ω => e0 ω * (x0 ω ⬝ᵥ d ω)) P := by
    simp only [dotProduct, Finset.mul_sum]
    exact integrable_finsetSum _ fun a _ => by simpa [mul_assoc] using hint1 a
  have hI3 : Integrable (fun ω => (x0 ω ⬝ᵥ d ω) ^ 2) P := by
    have e1 : (fun ω => (x0 ω ⬝ᵥ d ω) ^ 2) =
        fun ω => ∑ a, ∑ b, x0 ω a * x0 ω b * (d ω a * d ω b) := by
      funext ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e1]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint2 a b
  simp_rw [hexp]
  have hI12 : Integrable (fun ω => e0 ω ^ 2 - 2 * (e0 ω * (x0 ω ⬝ᵥ d ω))) P :=
    hI1.sub (hI2.const_mul 2)
  rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2),
    integral_const_mul, hcross, hsq, hV]
  ring

/-- Hansen, p. 112, the in-sample analogue of (4.34): for observation `i` with `hᵢᵢ < 1` and
`D = diag(σ₁², …, σₙ²)`, the prediction error `ẽᵢ = eᵢ − Xᵢ'(β̂₍₋ᵢ₎ − β)` has
`E[ẽᵢ² | X] = σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ` with `V_{β̂(−i)} = var[β̂₍₋ᵢ₎ | X]`: the cross term vanishes
because `β̂₍₋ᵢ₎` does not involve `eᵢ`, which is uncorrelated with the other errors. -/
theorem mom_loo_msfe (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (i : n) (hi : leverage X i < 1) :
    ∫ ω, looResid X (X *ᵥ β + e ω) i ^ 2 ∂P =
      s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i) := by
  set Xs := X.submatrix (fun j : {j // j ≠ i} => j.1) id with hXs
  have hXsd : (Xsᵀ * Xs).det ≠ 0 := (lev_loo_rank_iff X hX i).mpr hi
  set As := (Xsᵀ * Xs)⁻¹ * Xsᵀ with hAs
  set es : Ω → {j // j ≠ i} → ℝ := fun ω j => e ω j.1 with hes
  have hesL : ∀ j, MemLp (fun ω => es ω j) 2 P := fun j => hL j.1
  have hes0 : ∀ j, ∫ ω, es ω j ∂P = 0 := fun j => h0 j.1
  have hys : ∀ ω, (fun j : {j // j ≠ i} => (X *ᵥ β + e ω) j.1) = Xs *ᵥ β + es ω := fun ω => by
    funext j
    simp [hXs, hes, mulVec, dotProduct]
  have hloo : ∀ ω, looCoef X (X *ᵥ β + e ω) i = β + As *ᵥ es ω := fun ω => by
    rw [looCoef, hys ω, eq_4_6 Xs hXsd β (es ω)]
  set c : {j // j ≠ i} → ℝ := X i ᵥ* As with hc
  have hres : ∀ ω, looResid X (X *ᵥ β + e ω) i = e ω i - ∑ j, c j * es ω j := fun ω => by
    rw [looResid, hloo ω, dotProduct_add, dotProduct_mulVec]
    simp only [Pi.add_apply, dotProduct, mulVec, hc]
    ring
  have hsumL : MemLp (fun ω => ∑ j, c j * es ω j) 2 P :=
    memLp_finsetSum _ fun j _ => (hesL j).const_mul _
  -- the variance term
  have hZ : ∀ a, MemLp (fun ω => looCoef X (X *ᵥ β + e ω) i a) 2 P := fun a => by
    simp_rw [hloo]
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact MemLp.add (memLp_const _) (memLp_finsetSum _ fun j _ => (hesL j).const_mul _)
  have hmean : meanVec P (fun ω => looCoef X (X *ᵥ β + e ω) i) = β := by
    simp_rw [hloo]
    rw [moments_meanVec_affine (fun j => (hesL j).integrable one_le_two),
      show meanVec P es = 0 from funext hes0, mulVec_zero, add_zero]
  have hvar := mom_quad_var hZ (X i)
  rw [hmean] at hvar
  have hvar' : ∫ ω, (∑ j, c j * es ω j) ^ 2 ∂P =
      X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i) := by
    rw [← hvar]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change (∑ j, c j * es ω j) ^ 2 = (X i ⬝ᵥ (looCoef X (X *ᵥ β + e ω) i - β)) ^ 2
    rw [hloo ω, add_sub_cancel_left, dotProduct_mulVec, hc]
    rfl
  -- the cross term
  have hcross : ∫ ω, e ω i * ∑ j, c j * es ω j ∂P = 0 := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => by
      simpa [mul_left_comm] using ((hL i).integrable_mul (hesL j)).const_mul (c j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show (fun ω => e ω i * (c j * es ω j)) = fun ω => c j * (e ω i * e ω j.1) from
      funext fun ω => by simp only [hes]; ring, integral_const_mul, mom_second hL h0 hD,
      diagonal_apply_ne _ (Ne.symm j.2), mul_zero]
  have hI1 : Integrable (fun ω => e ω i ^ 2) P :=
    ((hL i).integrable_mul (hL i)).congr (ae_of_all _ fun ω => by simp [sq])
  have hI2 : Integrable (fun ω => e ω i * ∑ j, c j * es ω j) P := (hL i).integrable_mul hsumL
  have hI3 : Integrable (fun ω => (∑ j, c j * es ω j) ^ 2) P :=
    (hsumL.integrable_mul hsumL).congr (ae_of_all _ fun ω => by simp [sq])
  have hexp : ∀ ω, (e ω i - ∑ j, c j * es ω j) ^ 2 =
      e ω i ^ 2 - 2 * (e ω i * ∑ j, c j * es ω j) + (∑ j, c j * es ω j) ^ 2 := fun ω => by ring
  simp_rw [hres, hexp]
  have hI12 : Integrable (fun ω => e ω i ^ 2 - 2 * (e ω i * ∑ j, c j * es ω j)) P :=
    hI1.sub (hI2.const_mul 2)
  rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2), integral_const_mul, hcross,
    hvar']
  have hii : ∫ ω, e ω i ^ 2 ∂P = s i := by
    rw [← diagonal_apply_eq s i, ← mom_second hL h0 hD i i]
    simp [sq]
  rw [hii]
  ring

/-- **Theorem 4.6** (Hansen, p. 112), second part, conditionally on `X` with
`D = diag(σ₁², …, σₙ²)` and every `hᵢᵢ < 1`: the mean squared prediction error
`σ̃² = n⁻¹Σẽᵢ²` (3.46) has `E[σ̃² | X] = n⁻¹Σᵢ(σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ)`, the average
mean-square forecast error of predicting each observation from the other `n − 1`. Hansen's
`E[σ̃²] = MSFEₙ₋₁` is this identity averaged over i.i.d. draws of the regressors, where every
term has the same expectation. -/
theorem theorem_4_6_loo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (hlt : ∀ i, leverage X i < 1) :
    ∫ ω, looSigma2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i)) := by
  have hint : ∀ i, Integrable (fun ω => looResid X (X *ᵥ β + e ω) i ^ 2) P := fun i => by
    have e1 : ∀ ω, looResid X (X *ᵥ β + e ω) i =
        (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω) := fun ω => by
      rw [(theorem_3_7 X hX _ i (hlt i)).2, alg_resid_eq_ann_err X hX]
      rfl
    have hm : MemLp (fun ω => (1 - leverage X i)⁻¹ * (annMat X i ⬝ᵥ e ω)) 2 P := by
      simp only [dotProduct]
      exact (memLp_finsetSum _ fun j _ => (hL j).const_mul _).const_mul _
    simp_rw [e1]
    exact (hm.integrable_mul hm).congr (ae_of_all _ fun ω => by simp [sq])
  simp only [looSigma2]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mom_loo_msfe X hX β hL h0 hD i (hlt i)

end Hansen.LeastSquaresRegression
