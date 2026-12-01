/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.Hausman
import HAYFiniteSampleOLS.Algebra
import HAYFiniteSampleOLS.Moments
import HAYLargeSampleTheory.EstimatingS

/-!
# The data-matrix algebra of 2SLS and efficient GMM

Hayashi, *Econometrics* (2000), §3.8, pp. 229–234, with Review Questions 3.4.1, 3.5.5–3.5.7 and
3.8.3, 3.8.6, 3.8.7. `X` (`n × K`), `Z` (`n × L`) and `y` are data matrices; `P = X(X'X)⁻¹X'` is
F1's `projMat`.

Proved:
* the GMM estimator is invariant to rescaling the moments, so it can be computed from
  `X'Z`, `X'y` and `X'X` or `X'BX` instead of `S_xz`, `s_xy`, `S_xx`, `Ŝ`
  (`tsls_gmmCoef_scale`); (3.8.3′) `δ̂_2SLS = [Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y = (Z'PZ)⁻¹Z'Py`
  (`eq_3_8_3'`) and **Review Question 3.5.6** (`review_3_5_6`);
* the GLS interpretations: **Review Question 3.5.7** (efficient GMM is FGLS on
  `X'y = X'Zδ + X'ε`, `review_3_5_7`) and **3.8.3** (2SLS is GLS with `S_xz`, `s_xy` as data and
  `S_xx` as the error variance, `review_3_8_3`), via Chapter 1's `glsCoef`;
* 2SLS as an IV estimator with the generated instruments `Ẑ = PZ` (3.8.12)–(3.8.13) and as two
  regressions (`eq_3_8_12`, `tsls_two_regressions`); the predetermined regressors are their own
  fitted values (`tsls_predetermined`), and the second-stage residual differs from the 2SLS
  residual by `(I − P)Zδ̂` (`tsls_second_stage_resid`);
* when the regressors are predetermined (`Z = XF`, so `PZ = Z`), (3.8.14)
  `(y − Zδ)'P(y − Zδ) = (y − Zδ)'(y − Zδ) − (y − ŷ)'(y − ŷ)` (`eq_3_8_14`), and 2SLS is OLS
  (`tsls_ols`); without conditional homoskedasticity the efficient two-step GMM estimator need
  not be OLS (**Review Questions 3.5.5 and 3.8.7**, `review_3_5_5`);
* Sargan's statistic in data form (3.8.10′) and as `n R²_uc` (**Review Question 3.8.6**,
  `review_3_8_6`);
* the finite-sample Hausman–Taylor facts (3.8.19)–(3.8.22): with the instrument subset
  `X₁ = XF`, `(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹` is positive semidefinite (`eq_3_8_21`), and a quadratic form
  in a vector of the range of a symmetric matrix does not depend on the generalized inverse
  (`tsls_ginv_invariant`);
* **Review Question 3.4.1**: with the instruments `(1, xᵢ)` the IV estimate of `α₁` is the ratio
  of sample covariances (3.1.12) (`review_3_4_1`).
-/

namespace Hayashi.SingleEquationGMM

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Econometrics.ExtremumEstimators
open Hayashi.FiniteSampleOLS Hayashi.LargeSampleTheory

variable {m k l : Type*} [Fintype m] [Fintype k] [Fintype l] [DecidableEq m] [DecidableEq k]
  [DecidableEq l]

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
/-- The GMM estimator is invariant to rescaling the moments and the weight: for `c, d ≠ 0`,
`δ̂` computed from `(cA, dW, cb)` equals `δ̂` from `(A, W, b)` (so `S_xz = X'Z/n`, `s_xy = X'y/n`,
`S_xx = X'X/n` may be replaced by `X'Z`, `X'y`, `X'X`). -/
theorem tsls_gmmCoef_scale (A : Matrix k l ℝ) (W : Matrix k k ℝ) (b : EuclideanSpace ℝ k)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    gmmCoef (c • A) (d • W) (c • b) = gmmCoef A W b := by
  rw [homo3_gmmCoef_smul _ _ hd]
  have hM : ((c • A).transpose * W * (c • A))⁻¹ * (c • A).transpose * W =
      c⁻¹ • ((A.transpose * W * A)⁻¹ * A.transpose * W) := by
    have h1 : (c • A).transpose * W * (c • A) = (c * c) • (A.transpose * W * A) := by
      simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [h1, homo_inv_smul (mul_ne_zero hc hc)]
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  rw [gmmCoef, gmmCoef, hM]
  ext i
  simp [mulVecE, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc]

omit [DecidableEq m] in
/-- Hayashi, (3.8.3′), p. 230: in data form `δ̂_2SLS = [Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y`, which is the
GMM estimator with `A = X'Z`, `W = (X'X)⁻¹`, `b = X'y`, equals `(Z'PZ)⁻¹Z'Py`. -/
theorem eq_3_8_3' (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ) :
    (gmmCoef (X.transpose * Z) (X.transpose * X)⁻¹ (WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  simp only [gmmCoef, mulVecE, projMat, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- The GMM estimator with weight `V⁻¹` is the GLS estimator (Chapter 1's `glsCoef`) of the
"regression" `b = Aδ + error` with error variance `V`. -/
theorem tsls_gmmCoef_gls (A : Matrix k l ℝ) (V : Matrix k k ℝ) (b : EuclideanSpace ℝ k) :
    (gmmCoef A V⁻¹ b).ofLp = glsCoef A V b.ofLp := by
  simp only [gmmCoef, mulVecE, glsCoef, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.8.3, p. 235: 2SLS is the GLS estimator of `s_xy = S_xzδ + error`
with `S_xx` as the error variance matrix. -/
theorem review_3_8_3 {Ω : Type*} (y : ℕ → Ω → ℝ) (z : ℕ → Ω → EuclideanSpace ℝ l)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (tsls y z x n ω).ofLp = glsCoef (sxz x z n ω) (sxx x n ω) (sxy y x n ω).ofLp := by
  rw [tsls, gmmEst, tsls_gmmCoef_gls]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.5.7, p. 216: the efficient GMM estimator with `Ŝ = X'BX/n` is FGLS
on `X'y = X'Zδ + X'ε` with `X'BX` as the estimated variance of `X'ε`:
`δ̂(Ŝ⁻¹) = (Z'X(X'BX)⁻¹X'Z)⁻¹Z'X(X'BX)⁻¹X'y`. (The book's "premultiply by `X`" is `X'`.) -/
theorem review_3_5_7 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (y e : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (X.transpose * Z))
        ((n : ℝ)⁻¹ • (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      glsCoef (X.transpose * Z) (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)
        (X.transpose *ᵥ y) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  rw [homo_inv_smul hn', tsls_gmmCoef_scale _ _ _ hn' (inv_ne_zero hn'), tsls_gmmCoef_gls]

omit [Fintype m] [DecidableEq m] in
/-- Hayashi, Review Question 3.5.6, p. 216: with `Ŝ = X'BX/n`, `B = diag(ε̂ᵢ²)` ((2.5.1′),
Chapter 2's `eq_2_5_1'`), the efficient GMM estimator is
`δ̂(Ŝ⁻¹) = (Z'X(X'BX)⁻¹X'Z)⁻¹Z'X(X'BX)⁻¹X'y`. -/
theorem review_3_5_6 {n : ℕ} (hn : n ≠ 0) (X : Matrix (Fin n) k ℝ) (Z : Matrix (Fin n) l ℝ)
    (y e : Fin n → ℝ) :
    (gmmCoef ((n : ℝ)⁻¹ • (X.transpose * Z))
        (Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i, e i ^ 2 * (X i a * X i b))⁻¹
        ((n : ℝ)⁻¹ • WithLp.toLp 2 (X.transpose *ᵥ y))).ofLp =
      (Z.transpose * X * (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)⁻¹ *
        X.transpose * Z)⁻¹ *ᵥ ((Z.transpose * X *
        (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X)⁻¹ * X.transpose) *ᵥ y) := by
  rw [← eq_2_5_1', review_3_5_7 hn]
  simp only [glsCoef, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Hayashi, (3.8.12)–(3.8.13), p. 231: 2SLS is the IV estimator with the instruments `Ẑ = PZ`:
`(Ẑ'Z)⁻¹Ẑ'y = (Z'PZ)⁻¹Z'Py`. -/
theorem eq_3_8_12 (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ) :
    ((projMat X * Z).transpose * Z)⁻¹ *ᵥ ((projMat X * Z).transpose *ᵥ y) =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  rw [Matrix.transpose_mul, idem_projMat_transpose]

omit [DecidableEq m] in
/-- Hayashi, p. 231: 2SLS as two regressions — the OLS coefficient of `y` on the first-stage
fitted values `Ẑ = PZ` is `(Ẑ'Ẑ)⁻¹Ẑ'y = (Z'PZ)⁻¹Z'Py`. -/
theorem tsls_two_regressions (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (Z : Matrix m l ℝ) (y : m → ℝ) :
    ((projMat X * Z).transpose * (projMat X * Z))⁻¹ *ᵥ ((projMat X * Z).transpose *ᵥ y) =
      (Z.transpose * projMat X * Z)⁻¹ *ᵥ ((Z.transpose * projMat X) *ᵥ y) := by
  have h : (projMat X * Z).transpose * (projMat X * Z) = Z.transpose * projMat X * Z := by
    rw [Matrix.transpose_mul, idem_projMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc
      (projMat X), idem_projMat_idempotent X hX, ← Matrix.mul_assoc]
  rw [h, Matrix.transpose_mul, idem_projMat_transpose]

omit [DecidableEq m] [Fintype l] [DecidableEq l] in
/-- Hayashi, p. 231: a predetermined regressor (a column of `Z` that is a combination `XF` of the
instruments) is its own first-stage fitted value: `PZ = Z` when `Z = XF`. -/
theorem tsls_predetermined (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (F : Matrix k l ℝ) : projMat X * (X * F) = X * F := by
  rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]

omit [DecidableEq l] in
/-- Hayashi, p. 231: the second-stage residual `y − Ẑδ̂` differs from the 2SLS residual `y − Zδ̂`
by `(I − P)Zδ̂`, so the second-stage regression gives the wrong `σ̂²`. -/
theorem tsls_second_stage_resid (X : Matrix m k ℝ) (Z : Matrix m l ℝ) (y : m → ℝ)
    (d : l → ℝ) :
    y - (projMat X * Z) *ᵥ d = (y - Z *ᵥ d) + (annMat X * Z) *ᵥ d := by
  rw [annMat, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec]
  abel

omit [DecidableEq m] [DecidableEq l] in
/-- Hayashi, (3.8.14), p. 232: when every regressor is predetermined (`Z = XF`, so `PZ = Z`),
`(y − Zδ)'P(y − Zδ) = (y − Zδ)'(y − Zδ) − (y − Py)'(y − Py)`. -/
theorem eq_3_8_14 (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l ℝ)
    (y : m → ℝ) (d : l → ℝ) :
    (y - (X * F) *ᵥ d) ⬝ᵥ (projMat X *ᵥ (y - (X * F) *ᵥ d)) =
      (y - (X * F) *ᵥ d) ⬝ᵥ (y - (X * F) *ᵥ d) - (y - projMat X *ᵥ y) ⬝ᵥ (y - projMat X *ᵥ y) := by
  have hPZ : projMat X *ᵥ ((X * F) *ᵥ d) = (X * F) *ᵥ d := by
    rw [Matrix.mulVec_mulVec, tsls_predetermined X hX F]
  have hPP : projMat X * projMat X = projMat X := idem_projMat_idempotent X hX
  have hPt : (projMat X).transpose = projMat X := idem_projMat_transpose X
  obtain ⟨u, hu⟩ : ∃ u, u = y - (X * F) *ᵥ d := ⟨_, rfl⟩
  have hres : y - projMat X *ᵥ y = u - projMat X *ᵥ u := by
    rw [hu, Matrix.mulVec_sub, hPZ]
    abel
  rw [← hu, hres]
  have hq : (projMat X *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) = u ⬝ᵥ (projMat X *ᵥ u) := by
    rw [show (projMat X *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) =
        ((projMat X).transpose *ᵥ u) ⬝ᵥ (projMat X *ᵥ u) by rw [hPt], Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPP]
  have hs : u ⬝ᵥ (projMat X *ᵥ u) = (projMat X *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
  simp only [sub_dotProduct, dotProduct_sub]
  linarith

omit [DecidableEq m] in
/-- Hayashi, p. 232: when every regressor is predetermined (`Z = XF`), 2SLS is OLS:
`(Z'PZ)⁻¹Z'Py = (Z'Z)⁻¹Z'y`. -/
theorem tsls_ols (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l ℝ)
    (y : m → ℝ) :
    ((X * F).transpose * projMat X * (X * F))⁻¹ *ᵥ (((X * F).transpose * projMat X) *ᵥ y) =
      ((X * F).transpose * (X * F))⁻¹ *ᵥ ((X * F).transpose *ᵥ y) := by
  have h : (X * F).transpose * projMat X = (X * F).transpose := by
    rw [← idem_projMat_transpose X, ← Matrix.transpose_mul, tsls_predetermined X hX F]
  rw [h]

/-- Hayashi, Review Questions 3.5.5 (p. 216) and 3.8.7 (p. 235): without conditional
homoskedasticity the efficient GMM estimator need not equal OLS even when all regressors are
predetermined. With `K = 2`, `L = 1`, `z = x₁` (`S_xz = (1, 0)'`), `S_xx = I`, `s_xy = (1, 1)'` and
`Ŝ = [1, 1/2; 1/2, 1]`, OLS is `s_zy/s_zz = 1` while `δ̂(Ŝ⁻¹) = 1/2`. -/
theorem review_3_5_5 :
    !![(4 : ℝ) / 3, -2 / 3; -2 / 3, 4 / 3] = (!![(1 : ℝ), 1 / 2; 1 / 2, 1])⁻¹ ∧
    (gmmCoef (!![(1 : ℝ); 0]) !![(4 : ℝ) / 3, -2 / 3; -2 / 3, 4 / 3]
      (WithLp.toLp 2 ![1, 1])) 0 = 1 / 2 ∧
    (gmmCoef (!![(1 : ℝ); 0]) (1 : Matrix (Fin 2) (Fin 2) ℝ) (WithLp.toLp 2 ![1, 1])) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (Matrix.inv_eq_left_inv ?_).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [gmmCoef, mulVecE, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct]
    norm_num
  · simp [gmmCoef, mulVecE, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct]

omit [DecidableEq m] in
/-- Hayashi, Review Question 3.8.6, p. 235: Sargan's statistic (3.8.10′) in data form,
`ε̂'Pε̂/(ε̂'ε̂/n)`, is `n` times the uncentered `R²` of the regression of the 2SLS residual `ε̂`
on `X`. -/
theorem review_3_8_6 (X : Matrix m k ℝ) (hX : (X.transpose * X).det ≠ 0)
    (e : m → ℝ) (he : e ≠ 0) (n : ℝ) (hn : n ≠ 0) :
    e ⬝ᵥ (projMat X *ᵥ e) / (e ⬝ᵥ e / n) = n * rsqUc X e := by
  rw [alg_rsqUc_proj X hX e he]
  field_simp

omit [DecidableEq m] in
/-- Hayashi, (3.8.21), p. 233: with the instrument subset `X₁ = XF` (projection `P₁`),
`Z'PZ − Z'P₁Z = Z'(P − P₁)Z` is positive semidefinite, so (when both are positive definite)
`(Z'P₁Z)⁻¹ − (Z'PZ)⁻¹` is positive semidefinite: 2SLS on all instruments is more efficient. -/
theorem eq_3_8_21 {l₁ : Type*} [Fintype l₁] [DecidableEq l₁] (X : Matrix m k ℝ)
    (hX : (X.transpose * X).det ≠ 0) (F : Matrix k l₁ ℝ)
    (hX₁ : ((X * F).transpose * (X * F)).det ≠ 0) (Z : Matrix m l ℝ)
    (h1 : (Z.transpose * projMat (X * F) * Z).PosDef) (h : (Z.transpose * projMat X * Z).PosDef) :
    (Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z).PosSemidef ∧
      ((Z.transpose * projMat (X * F) * Z)⁻¹ - (Z.transpose * projMat X * Z)⁻¹).PosSemidef := by
  have hPP1 : projMat X * projMat (X * F) = projMat (X * F) := by
    rw [show projMat (X * F) = X * F * ((X * F).transpose * (X * F))⁻¹ * (X * F).transpose
      from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tsls_predetermined X hX F]
  have hP1P : projMat (X * F) * projMat X = projMat (X * F) := by
    rw [← idem_projMat_transpose (X * F), ← idem_projMat_transpose X, ← Matrix.transpose_mul,
      hPP1]
  obtain ⟨B, hB⟩ : ∃ B, B = projMat X - projMat (X * F) := ⟨_, rfl⟩
  have hBB : B.transpose * B = B := by
    rw [hB, Matrix.transpose_sub, idem_projMat_transpose, idem_projMat_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, idem_projMat_idempotent X hX, hPP1, hP1P,
      idem_projMat_idempotent _ hX₁]
    abel
  have hD : Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z =
      (B * Z).conjTranspose * (B * Z) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      show Z.transpose * B.transpose * (B * Z) = Z.transpose * (B.transpose * B) * Z by
        simp only [Matrix.mul_assoc], hBB, hB, Matrix.mul_sub, Matrix.sub_mul]
  have hpsd : (Z.transpose * projMat X * Z - Z.transpose * projMat (X * F) * Z).PosSemidef := by
    rw [hD]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact ⟨hpsd, loewner_inv_antitone h h1 hpsd⟩

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
/-- Hayashi, p. 233 (footnote on the Hausman–Taylor statistic): a quadratic form `v'Gv` in a
vector `v = Mu` of the range of a symmetric `M` does not depend on which generalized inverse `G`
(`MGM = M`) is used: `v'Gv = u'Mu`. -/
theorem tsls_ginv_invariant (M G : Matrix k k ℝ) (hM : M.transpose = M)
    (hG : M * G * M = M) (u : k → ℝ) :
    (M *ᵥ u) ⬝ᵥ (G *ᵥ (M *ᵥ u)) = u ⬝ᵥ (M *ᵥ u) := by
  conv_lhs => arg 1; rw [← hM]
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hG]

/-- Hayashi, Review Question 3.4.1, p. 207, with (3.1.12): in `yᵢ = α₀ + α₁zᵢ + εᵢ` with the
instruments `(1, xᵢ)`, the IV estimator `S_xz⁻¹s_xy` gives
`α̂₁ = (mean(xy) − x̄ȳ)/(mean(xz) − x̄z̄)`, the ratio of sample covariances (both sides
are `0` when `S_xz` is singular). -/
theorem review_3_4_1 (xb zb yb xz xy : ℝ) :
    ((!![1, zb; xb, xz])⁻¹ *ᵥ ![yb, xy]) 1 = (xy - xb * yb) / (xz - xb * zb) := by
  rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

end Hayashi.SingleEquationGMM
