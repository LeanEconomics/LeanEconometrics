import EMFMatrixAlgebra.Idempotent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.ColumnRowPartitioned
import EMFMatrixAlgebra.Loewner
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import EMFSamplingDistributions.GaussianQuadratic
import EMFSamplingDistributions.StudentF
import EMFSamplingDistributions.CriticalValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.CondVar
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import EMFSamplingDistributions.CondExpIndep
import EMFSamplingDistributions.GaussianConditioning
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The algebra of least squares

Hayashi, *Econometrics* (2000), §1.2, pp. 15–26 (with the uses of §1.1, pp. 6–7). Everything
here is pure linear algebra over an arbitrary finite index set of observations `n` and of
regressors `k`, so that the results serve Hansen's Chapter 3 as well.

Proved:
* the sum of squared residuals `SSR(β̃) = (y − Xβ̃)'(y − Xβ̃)` (`ssr`) and its expansion (1.2.2)
  (`eq_1_2_2`), its directional derivative `(−2X'y + 2X'Xβ̃)'d` (`eq_1_2_3_grad`);
* the add-and-subtract identity `SSR(β̃) = SSR(b) + (b − β̃)'X'X(b − β̃)` for any `b` satisfying
  the normal equations (`alg_ssr_add_subtract`); hence `b` minimises `SSR` and is the unique
  minimiser when `X'X` is nonsingular (`eq_1_2_1`, `alg_ols_unique_min`);
* the normal equations (1.2.3), `X'e = 0` and its sample-average form (1.2.3′)
  (`eq_1_2_3`, `eq_1_2_3'`), uniqueness of their solution, `b = (X'X)⁻¹X'y` (1.2.5) and
  `b = S_xx⁻¹ s_xy` (1.2.5′, (1.2.6)) (`eq_1_2_5'`), `X'X = Σ xᵢxᵢ'` (`eq_1_2_6`);
* fitted values and residuals: `ŷ = Py`, `e = My = Mε`, `SSR = e'e = ε'Mε` (1.2.12), the sampling
  error `b − β = (X'X)⁻¹X'ε` (1.2.14), `y'y = ŷ'ŷ + e'e` (1.2.15);
* `X'X` is positive definite iff `X` has full column rank (Review Question 1.2.1,
  `alg_gram_posDef_iff`);
* the uncentred and centred `R²` (1.2.16), (1.2.18): `R²_uc = ŷ'ŷ/y'y ∈ [0, 1]`, the centred
  decomposition (1.2.17) when the regressors span a constant (`eq_1_2_17`), `R² ∈ [0, 1]` then,
  and an example where the formula (1.2.18) is negative without a constant (`alg_rsq_neg_example`);
* leverage `pᵢ = xᵢ'(X'X)⁻¹xᵢ` (1.2.20): `pᵢ = Pᵢᵢ`, `0 ≤ pᵢ ≤ 1`, `Σ pᵢ = K` (1.2.21), and the
  leave-one-out formula (1.2.19), which Hayashi states without proof (`eq_1_2_19`);
* invariance: `b(XG, y) = G⁻¹b(X, y)`, `b(X, y + Xc) = b(X, y) + c`, `b(X, cy) = c·b(X, y)`, and
  the corresponding residuals (`alg_ols_mul_right`, `alg_ols_add_mulVec`, `alg_ols_smul`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hayashi, p. 15: the sum of squared residuals `SSR(β̃) = (y − Xβ̃)'(y − Xβ̃)`. -/
def ssr (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : ℝ := (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β)

/-- Hayashi, (1.2.5), p. 18: the OLS estimator `b = (X'X)⁻¹X'y`. -/
noncomputable def olsCoef (X : Matrix n k ℝ) (y : n → ℝ) : k → ℝ := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Hayashi, (1.2.4), p. 17: the OLS residuals `e = y − Xb`. -/
noncomputable def olsResid (X : Matrix n k ℝ) (y : n → ℝ) : n → ℝ := y - X *ᵥ olsCoef X y

/-- Hayashi, p. 18: the fitted values `ŷ = Xb`. -/
noncomputable def fitted (X : Matrix n k ℝ) (y : n → ℝ) : n → ℝ := X *ᵥ olsCoef X y

/-- Hayashi, (1.2.13), p. 19: `s² = SSR/(n − K)`. -/
noncomputable def olsS2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  olsResid X y ⬝ᵥ olsResid X y / ((Fintype.card n : ℝ) - Fintype.card k)

/-- Hayashi, p. 20: the sample mean `ȳ = (1/n) Σ yᵢ`. -/
noncomputable def sampleMean (y : n → ℝ) : ℝ := (∑ i, y i) / Fintype.card n

/-- Hayashi, (1.2.16), p. 20: the uncentred `R²_uc = 1 − e'e/y'y`. -/
noncomputable def rsqUc (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - olsResid X y ⬝ᵥ olsResid X y / (y ⬝ᵥ y)

/-- Hayashi, p. 20: the total sum of squares about the mean `Σ (yᵢ − ȳ)²`. -/
noncomputable def tss (y : n → ℝ) : ℝ := ∑ i, (y i - sampleMean y) ^ 2

/-- Hayashi, (1.2.18), p. 20: the coefficient of determination `R² = 1 − Σ eᵢ²/Σ (yᵢ − ȳ)²`. -/
noncomputable def rsq (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  1 - olsResid X y ⬝ᵥ olsResid X y / tss y

/-- Hayashi, (1.2.20), p. 22: the leverage `pᵢ = xᵢ'(X'X)⁻¹xᵢ` of observation `i`. -/
noncomputable def leverage (X : Matrix n k ℝ) (i : n) : ℝ := X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i)

omit [DecidableEq k] in
/-- `u'(Xd) = (X'u)'d`. -/
theorem alg_dot_mulVec (X : Matrix n k ℝ) (u : n → ℝ) (d : k → ℝ) :
    u ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ u) ⬝ᵥ d := by
  rw [dotProduct_mulVec, mulVec_transpose]

omit [DecidableEq k] in
/-- `(Xd)'(Xd) = d'(X'X)d`. -/
theorem alg_quad_gram (X : Matrix n k ℝ) (d : k → ℝ) :
    (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = d ⬝ᵥ ((Xᵀ * X) *ᵥ d) := by
  rw [alg_dot_mulVec, ← mulVec_mulVec, dotProduct_comm]

omit [DecidableEq k] in
/-- Hayashi, (1.2.2), p. 16: `SSR(β̃) = y'y − 2y'Xβ̃ + β̃'X'Xβ̃`. -/
theorem eq_1_2_2 (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = y ⬝ᵥ y - 2 * ((Xᵀ *ᵥ y) ⬝ᵥ β) + β ⬝ᵥ ((Xᵀ * X) *ᵥ β) := by
  rw [ssr, ← alg_quad_gram, ← alg_dot_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (X *ᵥ β) y]
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.2.3), p. 17: the derivative of `SSR` along a direction `d` at `β̃` is
`(−2X'y + 2X'Xβ̃)'d`, i.e. the gradient is `−2a + 2Aβ̃` with `a = X'y`, `A = X'X`. -/
theorem eq_1_2_3_grad (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) :
    HasDerivAt (fun t : ℝ => ssr X y (β + t • d))
      (((-2 : ℝ) • (Xᵀ *ᵥ y) + (2 : ℝ) • ((Xᵀ * X) *ᵥ β)) ⬝ᵥ d) 0 := by
  have hform : ∀ t : ℝ, ssr X y (β + t • d) =
      ssr X y β + t * (2 * ((X *ᵥ β - y) ⬝ᵥ (X *ᵥ d))) + t ^ 2 * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)) := by
    intro t
    simp only [ssr, mulVec_add, mulVec_smul, sub_dotProduct, dotProduct_sub, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (X *ᵥ d) y, dotProduct_comm (X *ᵥ d) (X *ᵥ β)]
    ring
  simp_rw [hform]
  have h1 : HasDerivAt (fun t : ℝ => ssr X y β + t * (2 * ((X *ᵥ β - y) ⬝ᵥ (X *ᵥ d))) +
      t ^ 2 * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d))) (2 * ((X *ᵥ β - y) ⬝ᵥ (X *ᵥ d))) 0 := by
    exact ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * ((X *ᵥ β - y) ⬝ᵥ (X *ᵥ d)))).const_add
      (ssr X y β)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)))).congr_deriv
      (by simp)
  convert h1 using 1
  rw [show (-2 : ℝ) • (Xᵀ *ᵥ y) + (2 : ℝ) • ((Xᵀ * X) *ᵥ β) = (2 : ℝ) • (Xᵀ *ᵥ (X *ᵥ β - y)) by
    rw [mulVec_sub, mulVec_mulVec]; module]
  rw [smul_dotProduct, ← alg_dot_mulVec, smul_eq_mul]

omit [DecidableEq k] in
/-- The **add-and-subtract** identity (Hayashi, Analytical Exercise 1, p. 71): if `b` solves the
normal equations `X'(y − Xb) = 0`, then `SSR(β̃) = SSR(b) + (X(b − β̃))'(X(b − β̃))` for every
`β̃`. No rank condition is needed. -/
theorem alg_ssr_add_subtract (X : Matrix n k ℝ) (y : n → ℝ) {b : k → ℝ}
    (hb : Xᵀ *ᵥ (y - X *ᵥ b) = 0) (β : k → ℝ) :
    ssr X y β = ssr X y b + (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) := by
  have hsplit : y - X *ᵥ β = (y - X *ᵥ b) + X *ᵥ (b - β) := by
    rw [mulVec_sub]; abel
  have hcross : (y - X *ᵥ b) ⬝ᵥ (X *ᵥ (b - β)) = 0 := by
    rw [alg_dot_mulVec, hb, zero_dotProduct]
  rw [ssr, hsplit, ssr]
  simp only [add_dotProduct, dotProduct_add, hcross, dotProduct_comm (X *ᵥ (b - β)) (y - X *ᵥ b)]
  ring

/-- Hayashi, (1.2.3) and (1.2.3′), p. 17: when `X'X` is nonsingular the OLS estimator solves the
normal equations, `X'Xb = X'y`, equivalently `X'e = 0`. -/
theorem eq_1_2_3 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    (Xᵀ * X) *ᵥ olsCoef X y = Xᵀ *ᵥ y ∧ Xᵀ *ᵥ olsResid X y = 0 := by
  have h1 : (Xᵀ * X) *ᵥ olsCoef X y = Xᵀ *ᵥ y := by
    rw [olsCoef, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  refine ⟨h1, ?_⟩
  rw [olsResid, mulVec_sub, mulVec_mulVec, h1, sub_self]

/-- Hayashi, (1.2.3′), p. 17: the sample-average form of the normal equations,
`(1/n) Σᵢ xᵢ eᵢ = 0`. -/
theorem eq_1_2_3' (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    (Fintype.card n : ℝ)⁻¹ • ∑ i, olsResid X y i • X i = 0 := by
  have h := (eq_1_2_3 X hX y).2
  have : ∑ i, olsResid X y i • X i = Xᵀ *ᵥ olsResid X y := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this, h, smul_zero]

/-- Hayashi, p. 18: with `X'X` nonsingular the normal equations have the unique solution
`b = (X'X)⁻¹X'y` (1.2.5). -/
theorem alg_normal_eq_unique (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    {c : k → ℝ} (hc : (Xᵀ * X) *ᵥ c = Xᵀ *ᵥ y) : c = olsCoef X y := by
  rw [olsCoef, ← hc, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]

/-- The normal equations in the residual form `X'(y − Xc) = 0` determine `c = b`. -/
theorem alg_normal_eq_unique' (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    {c : k → ℝ} (hc : Xᵀ *ᵥ (y - X *ᵥ c) = 0) : c = olsCoef X y := by
  refine alg_normal_eq_unique X hX y ?_
  rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at hc
  exact hc.symm

/-- Hayashi, (1.2.1), p. 15, with Analytical Exercise 1: `b` minimises `SSR`:
`SSR(β̃) = SSR(b) + (b − β̃)'X'X(b − β̃) ≥ SSR(b)`. -/
theorem eq_1_2_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = ssr X y (olsCoef X y) +
      (olsCoef X y - β) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - β)) ∧
    ssr X y (olsCoef X y) ≤ ssr X y β := by
  have h := alg_ssr_add_subtract X y (eq_1_2_3 X hX y).2 β
  rw [alg_quad_gram] at h
  refine ⟨h, ?_⟩
  rw [h, ← alg_quad_gram]
  have : 0 ≤ (X *ᵥ (olsCoef X y - β)) ⬝ᵥ (X *ᵥ (olsCoef X y - β)) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- `X'X` nonsingular means `Xd = 0 ⇒ d = 0`. -/
theorem alg_mulVec_eq_zero (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {d : k → ℝ}
    (hd : X *ᵥ d = 0) : d = 0 := by
  have : (Xᵀ * X) *ᵥ d = 0 := by rw [← mulVec_mulVec, hd, mulVec_zero]
  have hinj := (mulVec_injective_iff_isUnit (A := Xᵀ * X)).mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hX))
  exact hinj (this.trans (mulVec_zero _).symm)

/-- `(Xd)'(Xd) = 0` forces `Xd = 0`. -/
theorem alg_dot_self_eq_zero {v : n → ℝ} (hv : v ⬝ᵥ v = 0) : v = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp hv
  ext i
  exact mul_self_eq_zero.mp (this i (Finset.mem_univ i))

/-- Hayashi, (1.2.1), p. 15: when `X` has full column rank, `b` is the **unique** minimiser of
`SSR`. -/
theorem alg_ols_unique_min (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (β : k → ℝ)
    (hβ : ssr X y β ≤ ssr X y (olsCoef X y)) : β = olsCoef X y := by
  have h := alg_ssr_add_subtract X y (eq_1_2_3 X hX y).2 β
  have hnn : 0 ≤ (X *ᵥ (olsCoef X y - β)) ⬝ᵥ (X *ᵥ (olsCoef X y - β)) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h0 : (X *ᵥ (olsCoef X y - β)) ⬝ᵥ (X *ᵥ (olsCoef X y - β)) = 0 := by linarith
  have := alg_mulVec_eq_zero X hX (alg_dot_self_eq_zero h0)
  exact (sub_eq_zero.mp this).symm

/-- `X'X` is nonsingular exactly when `Xd = 0` forces `d = 0` (full column rank). -/
theorem alg_gram_det_ne_zero_iff (X : Matrix n k ℝ) :
    (Xᵀ * X).det ≠ 0 ↔ ∀ d : k → ℝ, X *ᵥ d = 0 → d = 0 := by
  refine ⟨fun hX d hd => alg_mulVec_eq_zero X hX hd, fun h => ?_⟩
  have hinj : Function.Injective X.mulVec := by
    intro a b hab
    have : X *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    exact sub_eq_zero.mp (h _ this)
  have := PosDef.conjTranspose_mul_self X hinj
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_pos.ne'

/-- The explained sum of squares: `ŷ'ŷ = (X'y)'(X'X)⁻¹(X'y)`. -/
theorem alg_fitted_sq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    fitted X y ⬝ᵥ fitted X y = (Xᵀ *ᵥ y) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
  rw [fitted, alg_quad_gram, (eq_1_2_3 X hX y).1, dotProduct_comm, olsCoef]

/-- Hayashi, Review Question 1.2.1, p. 25 (and p. 18): `X'X` is positive definite if `X` has full
column rank; conversely positive definiteness forces full column rank. -/
theorem alg_gram_posDef_iff (X : Matrix n k ℝ) :
    (Xᵀ * X).PosDef ↔ (Xᵀ * X).det ≠ 0 := by
  constructor
  · intro h
    exact h.det_pos.ne'
  · intro hX
    have hinj : Function.Injective X.mulVec := by
      intro a b hab
      have : X *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
      exact sub_eq_zero.mp (alg_mulVec_eq_zero X hX this)
    simpa [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self X hinj

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (1.2.6a)–(1.2.6b) and Review Question 1.2.2, p. 25: `X'X = Σᵢ xᵢxᵢ'` and
`X'y = Σᵢ xᵢyᵢ`. -/
theorem eq_1_2_6 (X : Matrix n k ℝ) (y : n → ℝ) :
    Xᵀ * X = ∑ i, vecMulVec (X i) (X i) ∧ Xᵀ *ᵥ y = ∑ i, y i • X i := by
  constructor
  · ext a c
    simp [mul_apply, vecMulVec_apply, Matrix.sum_apply]
  · ext a
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- Hayashi, (1.2.5′), p. 18: `b = S_xx⁻¹ s_xy` with `S_xx = X'X/n`, `s_xy = X'y/n`. -/
theorem eq_1_2_5' [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X y = ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ
      ((Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)) := by
  have hc0 : (Fintype.card n : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hinv : ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ =
      ((Fintype.card n : ℝ)⁻¹)⁻¹ • (Xᵀ * X)⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
  rw [hinv, olsCoef, smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-! ### Projection, annihilator, residuals -/

open Econometrics.MatrixAlgebra

/-- Hayashi, Review Question 1.2.5(a), p. 26: the fitted values are `ŷ = Py` (no rank condition
needed, with `(X'X)⁻¹` the Moore–Penrose-free nonsingular inverse of Mathlib). -/
theorem alg_fitted_eq_proj (X : Matrix n k ℝ) (y : n → ℝ) : fitted X y = projMat X *ᵥ y := by
  simp only [fitted, olsCoef, projMat, mulVec_mulVec, Matrix.mul_assoc]

/-- Hayashi, Review Question 1.2.5(a), p. 26: the residuals are `e = My` and `e = y − ŷ`. -/
theorem alg_resid_eq_ann [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) :
    olsResid X y = annMat X *ᵥ y ∧ olsResid X y = y - fitted X y := by
  refine ⟨?_, rfl⟩
  rw [annMat, sub_mulVec, one_mulVec, ← alg_fitted_eq_proj]
  rfl

/-- Hayashi, Review Question 1.2.5(a), p. 26: under `y = Xβ + ε`, `e = My = Mε`. -/
theorem alg_resid_eq_ann_err [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (β : k → ℝ) (ε : n → ℝ) : olsResid X (X *ᵥ β + ε) = annMat X *ᵥ ε := by
  rw [(alg_resid_eq_ann X _).1, mulVec_add, mulVec_mulVec, idem_annMat_mul_self X hX, zero_mulVec,
    zero_add]

/-- Hayashi, (1.2.12), p. 19 (Review Question 1.2.5(b)): `SSR = e'e = ε'Mε`. -/
theorem eq_1_2_12 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (ε : n → ℝ) :
    ssr X (X *ᵥ β + ε) (olsCoef X (X *ᵥ β + ε)) =
        olsResid X (X *ᵥ β + ε) ⬝ᵥ olsResid X (X *ᵥ β + ε) ∧
      olsResid X (X *ᵥ β + ε) ⬝ᵥ olsResid X (X *ᵥ β + ε) = ε ⬝ᵥ (annMat X *ᵥ ε) := by
  refine ⟨rfl, ?_⟩
  rw [alg_resid_eq_ann_err X hX]
  exact ((idem_sum_of_squares X hX ε).2).symm

/-- Hayashi, (1.2.14), p. 19: the sampling error `b − β = (X'X)⁻¹X'ε`. -/
theorem eq_1_2_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (ε : n → ℝ) :
    olsCoef X (X *ᵥ β + ε) - β = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ε) := by
  rw [olsCoef, mulVec_add, mulVec_add, mulVec_mulVec β Xᵀ X, mulVec_mulVec β (Xᵀ * X)⁻¹ (Xᵀ * X),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  abel

/-- `ŷ'e = 0`. -/
theorem alg_fitted_dot_resid (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    fitted X y ⬝ᵥ olsResid X y = 0 := by
  rw [fitted, dotProduct_comm, alg_dot_mulVec, (eq_1_2_3 X hX y).2, zero_dotProduct]

/-- Hayashi, (1.2.15), p. 20: `y'y = ŷ'ŷ + e'e`. -/
theorem eq_1_2_15 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    y ⬝ᵥ y = fitted X y ⬝ᵥ fitted X y + olsResid X y ⬝ᵥ olsResid X y := by
  have hy : y = fitted X y + olsResid X y := by
    rw [olsResid, fitted]; abel
  have h0 := alg_fitted_dot_resid X hX y
  conv_lhs => rw [hy]
  simp only [add_dotProduct, dotProduct_add, h0, dotProduct_comm (olsResid X y) (fitted X y)]
  ring

/-- A sum of squares is nonnegative. -/
theorem alg_dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Hayashi, (1.2.16), p. 20: `R²_uc = ŷ'ŷ/y'y` and `0 ≤ R²_uc ≤ 1` (for `y ≠ 0`). -/
theorem eq_1_2_16 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hy : y ≠ 0) :
    rsqUc X y = fitted X y ⬝ᵥ fitted X y / (y ⬝ᵥ y) ∧ 0 ≤ rsqUc X y ∧ rsqUc X y ≤ 1 := by
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (alg_dot_self_nonneg y)
    (fun h => hy (alg_dot_self_eq_zero h.symm))
  have hdec := eq_1_2_15 X hX y
  have hR : rsqUc X y = fitted X y ⬝ᵥ fitted X y / (y ⬝ᵥ y) := by
    rw [rsqUc, eq_div_iff hpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    linarith
  refine ⟨hR, ?_, ?_⟩
  · rw [hR]; exact div_nonneg (alg_dot_self_nonneg _) hpos.le
  · rw [rsqUc]
    have := div_nonneg (alg_dot_self_nonneg (olsResid X y)) hpos.le
    linarith

/-- Hayashi, Review Question 1.2.8, p. 26: `R²_uc = y'Py/y'y`. -/
theorem alg_rsqUc_proj (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hy : y ≠ 0) :
    rsqUc X y = y ⬝ᵥ (projMat X *ᵥ y) / (y ⬝ᵥ y) := by
  rw [(eq_1_2_16 X hX y hy).1, ← alg_fitted_eq_proj]
  congr 1
  have hy' : y = fitted X y + olsResid X y := by rw [olsResid, fitted]; abel
  calc fitted X y ⬝ᵥ fitted X y = (fitted X y + olsResid X y) ⬝ᵥ fitted X y := by
        rw [add_dotProduct, dotProduct_comm (olsResid X y), alg_fitted_dot_resid X hX, add_zero]
    _ = y ⬝ᵥ fitted X y := by rw [← hy']

/-- With a constant among the regressors (in the column space of `X`), the residuals sum to
zero. -/
theorem alg_sum_resid_eq_zero (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) : ∑ i, olsResid X y i = 0 := by
  obtain ⟨c, hc⟩ := hc
  have : (X *ᵥ c) ⬝ᵥ olsResid X y = 0 := by
    rw [dotProduct_comm, alg_dot_mulVec, (eq_1_2_3 X hX y).2, zero_dotProduct]
  rw [hc] at this
  simpa [dotProduct] using this

/-- Hayashi, (1.2.17), p. 20 (proved in Analytical Exercise 6(a)): if the regressors include a
constant, `Σ (yᵢ − ȳ)² = Σ (ŷᵢ − ȳ)² + Σ eᵢ²`. -/
theorem eq_1_2_17 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    tss y = ∑ i, (fitted X y i - sampleMean y) ^ 2 + ∑ i, olsResid X y i ^ 2 := by
  have hs := alg_sum_resid_eq_zero X hX y hc
  have h0 := alg_fitted_dot_resid X hX y
  have hy : ∀ i, y i - sampleMean y = (fitted X y i - sampleMean y) + olsResid X y i := by
    intro i; simp only [olsResid, fitted, Pi.sub_apply]; ring
  have hcross : ∑ i, (fitted X y i - sampleMean y) * olsResid X y i = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_zero, sub_zero]
    simpa [dotProduct] using h0
  calc tss y = ∑ i, ((fitted X y i - sampleMean y) + olsResid X y i) ^ 2 := by
        simp only [tss, hy]
    _ = ∑ i, (fitted X y i - sampleMean y) ^ 2 +
          2 * ∑ i, (fitted X y i - sampleMean y) * olsResid X y i + ∑ i, olsResid X y i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hcross]; ring

/-- Hayashi, p. 21: with a constant among the regressors, `R² = Σ (ŷᵢ − ȳ)²/Σ (yᵢ − ȳ)²` and
`0 ≤ R² ≤ 1` (for `y` not constant). -/
theorem alg_rsq_bounds (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (hy : 0 < tss y) :
    rsq X y = (∑ i, (fitted X y i - sampleMean y) ^ 2) / tss y ∧ 0 ≤ rsq X y ∧ rsq X y ≤ 1 := by
  have hdec := eq_1_2_17 X hX y hc
  have hee : olsResid X y ⬝ᵥ olsResid X y = ∑ i, olsResid X y i ^ 2 := by
    simp [dotProduct, sq]
  have hR : rsq X y = (∑ i, (fitted X y i - sampleMean y) ^ 2) / tss y := by
    rw [rsq, eq_div_iff hy.ne', sub_mul, one_mul, div_mul_cancel₀ _ hy.ne', hee]
    linarith
  have h1 : 0 ≤ ∑ i, (fitted X y i - sampleMean y) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i, olsResid X y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨hR, by rw [hR]; positivity, ?_⟩
  rw [hR, div_le_one hy]
  linarith

/-- `Σ (yᵢ − ȳ)² = y'y − n ȳ²` (the identity in the hint to Review Question 1.2.7). -/
theorem alg_tss_eq [Nonempty n] (y : n → ℝ) :
    tss y = y ⬝ᵥ y - Fintype.card n * sampleMean y ^ 2 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i, y i = Fintype.card n * sampleMean y := by
    rw [sampleMean, mul_div_cancel₀ _ hn]
  simp only [tss, dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum]
  simp only [sq]
  ring

/-- Hayashi, Review Question 1.2.7, p. 26: `1 − R² = (1 + nȳ²/Σ (yᵢ − ȳ)²)(1 − R²_uc)`. -/
theorem alg_one_sub_rsq [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (hy : tss y ≠ 0) :
    1 - rsq X y = (1 + Fintype.card n * sampleMean y ^ 2 / tss y) * (1 - rsqUc X y) := by
  have hyy : y ⬝ᵥ y = tss y + Fintype.card n * sampleMean y ^ 2 := by
    rw [alg_tss_eq]; ring
  have hyy0 : y ⬝ᵥ y ≠ 0 := by
    intro h0
    have : y = 0 := alg_dot_self_eq_zero h0
    apply hy
    simp [tss, sampleMean, this]
  rw [rsq, rsqUc, sub_sub_cancel, sub_sub_cancel, ← hyy0.isUnit.mul_left_inj, hyy]
  field_simp

/-- Hayashi, p. 21 and Review Question 1.2.7: replacing a regression without a constant by one with
a constant and switching from (1.2.16) to (1.2.18) lowers the reported fit: `R² ≤ R²_uc`. -/
theorem alg_rsq_le_rsqUc [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (hy : 0 < tss y) :
    rsq X y ≤ rsqUc X y := by
  have h := alg_one_sub_rsq X y hy.ne'
  have h1 : 0 ≤ 1 - rsqUc X y := by
    rw [rsqUc, sub_sub_cancel]
    exact div_nonneg (alg_dot_self_nonneg _) (alg_dot_self_nonneg _)
  have h2 : 0 ≤ Fintype.card n * sampleMean y ^ 2 / tss y := by positivity
  nlinarith

/-- Hayashi, p. 21: without a constant the formula (1.2.18) can give a negative `R²`: for
`X = (1, −1)'` and `y = (1, 2)'`, `R² = −8`. -/
theorem alg_rsq_neg_example :
    rsq (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) ![1, 2] = -8 := by
  set X : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1] with hXdef
  have hXX : Xᵀ * X = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [hXdef, mul_apply, Fin.sum_univ_two]; norm_num
  have hdet : (Xᵀ * X).det ≠ 0 := by rw [hXX]; simp
  have hb : olsCoef X ![1, 2] = ![-1 / 2] := by
    refine (alg_normal_eq_unique X hdet _ ?_).symm
    rw [hXX]
    ext i; fin_cases i
    simp [hXdef, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have he : olsResid X ![1, 2] = ![3 / 2, 3 / 2] := by
    rw [olsResid, hb]
    ext i; fin_cases i <;> simp [hXdef] <;> norm_num
  rw [rsq, he]
  simp [tss, sampleMean, dotProduct, Fin.sum_univ_two]
  norm_num

/-! ### Invariance -/

/-- Hayashi, Review Question 1.2.6, p. 26: OLS is linear in `y`: `b(X, cy) = c·b(X, y)` and
`e(X, cy) = c·e(X, y)`. -/
theorem alg_ols_smul (X : Matrix n k ℝ) (y : n → ℝ) (c : ℝ) :
    olsCoef X (c • y) = c • olsCoef X y ∧ olsResid X (c • y) = c • olsResid X y := by
  have h : olsCoef X (c • y) = c • olsCoef X y := by
    simp only [olsCoef, mulVec_smul]
  refine ⟨h, ?_⟩
  rw [olsResid, olsResid, h, mulVec_smul, smul_sub]

/-- Hayashi, p. 67 and Review Questions 1.7.2, 1.7.5: adding `Xc` to the dependent variable shifts
the OLS coefficients by `c` and leaves the residuals unchanged. -/
theorem alg_ols_add_mulVec (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (c : k → ℝ) :
    olsCoef X (y + X *ᵥ c) = olsCoef X y + c ∧ olsResid X (y + X *ᵥ c) = olsResid X y := by
  have h : olsCoef X (y + X *ᵥ c) = olsCoef X y + c := by
    rw [olsCoef, olsCoef, mulVec_add, mulVec_add, mulVec_mulVec c Xᵀ X,
      mulVec_mulVec c (Xᵀ * X)⁻¹ (Xᵀ * X),
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), one_mulVec]
  refine ⟨h, ?_⟩
  rw [olsResid, olsResid, h, mulVec_add]
  abel

/-- Hayashi, Review Questions 1.2.6 and 1.7.2: a nonsingular reparametrisation `X ↦ XG` of the
regressors (e.g. a change of units) maps `b` to `G⁻¹b` and leaves the residuals unchanged. -/
theorem alg_ols_mul_right (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (G : Matrix k k ℝ)
    (hG : G.det ≠ 0) (y : n → ℝ) :
    olsCoef (X * G) y = G⁻¹ *ᵥ olsCoef X y ∧ olsResid (X * G) y = olsResid X y := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hdet : ((X * G)ᵀ * (X * G)).det ≠ 0 := by
    rw [transpose_mul, show Gᵀ * Xᵀ * (X * G) = Gᵀ * (Xᵀ * X) * G by
      simp only [Matrix.mul_assoc], det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hG hX) hG
  have hfit : (X * G) *ᵥ (G⁻¹ *ᵥ olsCoef X y) = X *ᵥ olsCoef X y := by
    rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv G hGu, Matrix.mul_one]
  have h : olsCoef (X * G) y = G⁻¹ *ᵥ olsCoef X y := by
    refine (alg_normal_eq_unique' (X * G) hdet y ?_).symm
    rw [hfit, transpose_mul, ← mulVec_mulVec]
    have := (eq_1_2_3 X hX y).2
    rw [olsResid] at this
    rw [this, mulVec_zero]
  refine ⟨h, ?_⟩
  rw [olsResid, olsResid, h, hfit]

/-- Hayashi, Review Question 1.2.6, p. 26: `R²` is invariant to the unit of measurement of the
dependent variable (`y ↦ cy`, `c ≠ 0`) and of the regressors (`X ↦ XG`, `G` nonsingular). -/
theorem alg_rsq_units (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) {c : ℝ}
    (hc : c ≠ 0) (G : Matrix k k ℝ) (hG : G.det ≠ 0) :
    rsq X (c • y) = rsq X y ∧ rsq (X * G) y = rsq X y := by
  refine ⟨?_, by rw [rsq, rsq, (alg_ols_mul_right X hX G hG y).2]⟩
  have hm : sampleMean (c • y) = c * sampleMean y := by
    simp only [sampleMean, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
  have htss : tss (c • y) = c ^ 2 * tss y := by
    simp only [tss, hm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [rsq, rsq, (alg_ols_smul X y c).2, htss, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  rcases eq_or_ne (tss y) 0 with h0 | h0
  · simp [h0]
  · congr 1
    field_simp

/-! ### Leverage and influential observations -/

/-- Hayashi, (1.2.20), p. 22: `pᵢ` is the `i`-th diagonal element of `P`. -/
theorem eq_1_2_20 (X : Matrix n k ℝ) (i : n) : leverage X i = projMat X i i := by
  simp only [leverage, projMat, mul_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Hayashi, (1.2.21), p. 22 (Review Question 1.3.7): `0 ≤ pᵢ ≤ 1` and `Σᵢ pᵢ = K`. -/
theorem eq_1_2_21 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ i, 0 ≤ leverage X i ∧ leverage X i ≤ 1) ∧ ∑ i, leverage X i = Fintype.card k := by
  classical
  obtain ⟨hP, hM⟩ := idem_projMat_annMat_posSemidef X hX
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · rw [eq_1_2_20]; exact hP.diag_nonneg
  · have := hM.diag_nonneg (i := i)
    rw [annMat, Matrix.sub_apply, one_apply_eq] at this
    rw [eq_1_2_20]; linarith
  · rw [← idem_trace_projMat X hX, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => eq_1_2_20 X i

/-- Hayashi, (1.2.19), p. 21, which the book states without proof, in its algebraic core: let
`A = X'X` be nonsingular, `c = X'y`, `x` a regressor row with dependent value `yᵢ`, leverage
`p = x'A⁻¹x ≠ 1` and residual `eᵢ = yᵢ − x'A⁻¹c`. Removing the observation turns `(A, c)` into
`(A − xx', c − yᵢx)`, and `(A − xx')⁻¹(c − yᵢx) − A⁻¹c = −(1 − p)⁻¹A⁻¹x·eᵢ`. -/
theorem alg_leave_one_out (A : Matrix k k ℝ) (hA : A.det ≠ 0) (hAt : Aᵀ = A) (c x : k → ℝ)
    (yi : ℝ) (hp : 1 - x ⬝ᵥ (A⁻¹ *ᵥ x) ≠ 0) :
    (A - vecMulVec x x)⁻¹ *ᵥ (c - yi • x) - A⁻¹ *ᵥ c =
      -((1 - x ⬝ᵥ (A⁻¹ *ᵥ x))⁻¹ * (yi - x ⬝ᵥ (A⁻¹ *ᵥ c))) • (A⁻¹ *ᵥ x) := by
  rw [eq_A_2 A hA x hp]
  set p := x ⬝ᵥ (A⁻¹ *ᵥ x) with hpdef
  have hAit : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  have key : ∀ v : k → ℝ, (A⁻¹ * vecMulVec x x * A⁻¹) *ᵥ v = (x ⬝ᵥ (A⁻¹ *ᵥ v)) • (A⁻¹ *ᵥ x) := by
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
      show MulOpposite.op (x ⬝ᵥ (A⁻¹ *ᵥ v)) • x = (x ⬝ᵥ (A⁻¹ *ᵥ v)) • x by
        ext i; simp [mul_comm], mulVec_smul]
  simp only [add_mulVec, smul_mulVec, key, mulVec_sub, mulVec_smul]
  rw [← hpdef]
  have hq : (1 - p) ≠ 0 := hp
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq k] in
/-- Summing over all observations but `i`. -/
theorem alg_sum_ne {M : Type*} [AddCommGroup M] [DecidableEq n] (i : n) (f : n → M) :
    ∑ j : {j // j ≠ i}, f j = ∑ j, f j - f i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  exact (Finset.sum_subtype (Finset.univ.erase i) (by simp) f).symm

/-- Hayashi, (1.2.19), p. 21 (stated without proof): let `b⁽ⁱ⁾` be the OLS estimator from the
sample with observation `i` removed. If `X'X` is nonsingular and `pᵢ ≠ 1`, then
`b⁽ⁱ⁾ − b = −(1/(1 − pᵢ))(X'X)⁻¹xᵢeᵢ`. -/
theorem eq_1_2_19 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (i : n)
    (hp : leverage X i ≠ 1) :
    olsCoef (X.submatrix (fun j : {j // j ≠ i} => j.1) id) (fun j => y j.1) - olsCoef X y =
      -((1 - leverage X i)⁻¹ * olsResid X y i) • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  set Xd := X.submatrix (fun j : {j // j ≠ i} => j.1) id with hXd
  have hA : Xdᵀ * Xd = Xᵀ * X - vecMulVec (X i) (X i) := by
    rw [(eq_1_2_6 Xd (fun j => y j.1)).1, (eq_1_2_6 X y).1]
    exact alg_sum_ne i (fun j => vecMulVec (X j) (X j))
  have hc : Xdᵀ *ᵥ (fun j => y j.1) = Xᵀ *ᵥ y - y i • X i := by
    rw [(eq_1_2_6 Xd (fun j => y j.1)).2, (eq_1_2_6 X y).2]
    exact alg_sum_ne i (fun j => y j • X j)
  have hAt : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hp' : 1 - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have key := alg_leave_one_out (Xᵀ * X) hX hAt (Xᵀ *ᵥ y) (X i) (y i) hp'
  have hei : olsResid X y i = y i - X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
    rfl
  rw [olsCoef, hA, hc, olsCoef, key, hei, leverage]

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Partitioned regression and the Frisch–Waugh–Lovell theorem

Hayashi, *Econometrics* (2000), Analytical Exercises 1.2–1.4, pp. 71–74. Stated for general
finite index sets of observations and of the two blocks of regressors, so that Hansen's
Theorem 3.5 (Frisch–Waugh–Lovell) is a corollary.

Proved:
* the centring annihilator `M₁ = Iₙ − 1(1'1)⁻¹1'` (`centering`): symmetric, idempotent,
  `M₁1 = 0`, `M₁y = y − ȳ1`, `M₁X = X − 1x̄'` (Analytical Exercise 2; `fwl_centering_props`);
* for `X = [X₁ ⋮ X₂]` with `X'X` and `X₁'X₁` nonsingular, the normal equations in partitioned
  form, `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'ỹ` with `X̃₂ = M₁X₂`, `ỹ = M₁y`, the residuals of `ỹ` on `X̃₂` equal
  `e`, `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'y`, `ỹ'ỹ − e'e = ỹ'X₂(X₂'M₁X₂)⁻¹X₂'ỹ`, and the sums of squared
  residuals of the regressions of `ỹ` on `X₁`, on `X̃₂` and on `X` (`fwl`, `fwl_normal_equations`,
  `fwl_coef_y`, `fwl_ssr_diff`, `fwl_ssr_tilde_on_X1`, `fwl_ssr_tilde_on_X`); `X̃₂'X̃₂` is then
  nonsingular (`fwl_gram_det_ne_zero`);
* the deviation-from-the-mean regression (Analytical Exercise 3) as the case `X₁ = 1`
  (`fwl_demeaned`, `fwl_demeaned_normal_equations`);
* a numerical example in which the regression of `ỹ` on `X₂` (Exercise 4(f)(iv)) and the
  regression of `y` on `X̃₂` (Exercise 4(d)) do not reproduce `e`, nor the sum of squared
  residuals `e'e` (`fwl_counterexample`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Econometrics.MatrixAlgebra

variable {n k₁ k₂ : Type*} [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁]
  [Fintype k₂] [DecidableEq k₂]

/-- Hayashi, Analytical Exercise 2, p. 71: the `n × 1` vector of ones as a data matrix. -/
def oneCol (n : Type*) : Matrix n (Fin 1) ℝ := Matrix.of fun _ _ => 1

/-- Hayashi, Analytical Exercise 2, p. 71: the annihilator `M₁ = Iₙ − 1(1'1)⁻¹1'` of the vector of
ones. -/
noncomputable def centering (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℝ :=
  annMat (oneCol n)

omit [DecidableEq n] in
/-- `1'1 = n`, nonsingular. -/
theorem fwl_oneCol_gram [Nonempty n] :
    (oneCol n)ᵀ * oneCol n = !![(Fintype.card n : ℝ)] ∧ ((oneCol n)ᵀ * oneCol n).det ≠ 0 := by
  have h : (oneCol n)ᵀ * oneCol n = !![(Fintype.card n : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [oneCol, mul_apply]
  refine ⟨h, ?_⟩
  rw [h]; simp [Fintype.card_ne_zero]

omit [DecidableEq n] in
/-- Regressing on the constant alone gives `b = ȳ`. -/
theorem fwl_ols_oneCol [Nonempty n] (y : n → ℝ) : olsCoef (oneCol n) y = ![sampleMean y] := by
  refine (alg_normal_eq_unique _ (fwl_oneCol_gram).2 y ?_).symm
  rw [(fwl_oneCol_gram).1]
  ext i; fin_cases i
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mulVec, dotProduct, oneCol, sampleMean, mul_div_cancel₀ _ hn]

/-- Hayashi, Analytical Exercise 2, p. 71: (a) `M₁` is symmetric and idempotent; (b) `M₁1 = 0`;
(c) `M₁y = y − ȳ·1`; (d) `M₁X = X − 1x̄'` with `x̄ = X'1/n`. -/
theorem fwl_centering_props [Nonempty n] {k : Type*} (y : n → ℝ) (X : Matrix n k ℝ) :
    ((centering n)ᵀ = centering n ∧ centering n * centering n = centering n) ∧
    centering n *ᵥ (fun _ => 1) = 0 ∧
    centering n *ᵥ y = y - (fun _ => sampleMean y) ∧
    centering n * X = X - Matrix.of fun _ j => sampleMean fun i => X i j := by
  have hdet := (fwl_oneCol_gram (n := n)).2
  have hc : ∀ v : n → ℝ, centering n *ᵥ v = v - fun _ => sampleMean v := by
    intro v
    rw [centering, ← (alg_resid_eq_ann _ v).1, olsResid, fwl_ols_oneCol]
    ext i; simp [oneCol]
  refine ⟨⟨idem_annMat_transpose _, idem_annMat_idempotent _ hdet⟩, ?_, hc y, ?_⟩
  · rw [hc]; ext i; simp [sampleMean, Fintype.card_ne_zero]
  · ext i j
    have := congrFun (hc fun i => X i j) i
    simp only [Pi.sub_apply] at this
    rw [Matrix.sub_apply, of_apply, ← this, mul_apply]
    simp [mulVec, dotProduct]

omit [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂] in
/-- `X'v` for `X = [X₁ ⋮ X₂]` splits into `(X₁'v, X₂'v)`. -/
theorem fwl_transpose_mulVec (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (v : n → ℝ) :
    (fromCols X₁ X₂)ᵀ *ᵥ v = Sum.elim (X₁ᵀ *ᵥ v) (X₂ᵀ *ᵥ v) := by
  rw [transpose_fromCols, fromRows_mulVec]

/-- `X̃₂'X̃₂` is nonsingular when `X = [X₁ ⋮ X₂]` has full column rank. -/
theorem fwl_gram_det_ne_zero (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    ((annMat X₁ * X₂)ᵀ * (annMat X₁ * X₂)).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro c hc
  set d := (X₁ᵀ * X₁)⁻¹ *ᵥ (X₁ᵀ *ᵥ (X₂ *ᵥ c))
  have hP : X₂ *ᵥ c = X₁ *ᵥ d := by
    have : annMat X₁ *ᵥ (X₂ *ᵥ c) = 0 := by rw [mulVec_mulVec, hc]
    rw [annMat, sub_mulVec, one_mulVec, sub_eq_zero, projMat] at this
    rw [this]; simp only [d, mulVec_mulVec, Matrix.mul_assoc]
  have h0 : fromCols X₁ X₂ *ᵥ Sum.elim (-d) c = 0 := by
    rw [fromCols_mulVec_sumElim, hP, mulVec_neg, neg_add_cancel]
  have := (alg_gram_det_ne_zero_iff _).mp hX _ h0
  have h2 := congrFun this
  ext j
  simpa using h2 (Sum.inr j)

/-- **Frisch–Waugh–Lovell** (Hayashi, Analytical Exercise 4(b)–(c), pp. 72–73; Hansen,
Theorem 3.5): for `X = [X₁ ⋮ X₂]` with `X'X` and `X₁'X₁` nonsingular, `X̃₂ = M₁X₂` and
`ỹ = M₁y`, the `X₂`-block of `b` is `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'ỹ`, and the residuals from regressing
`ỹ` on `X̃₂` are the residuals `e` of the full regression. -/
theorem fwl (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        olsCoef (annMat X₁ * X₂) (annMat X₁ *ᵥ y) ∧
      olsResid (annMat X₁ * X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y := by
  set X := fromCols X₁ X₂ with hXdef
  set b := olsCoef X y
  set e := olsResid X y with he
  have hne := (eq_1_2_3 X hX y).2
  rw [hXdef, fwl_transpose_mulVec] at hne
  have he1' : X₁ᵀ *ᵥ e = 0 := funext fun j => by simpa using congrFun hne (Sum.inl j)
  have he2 : X₂ᵀ *ᵥ e = 0 := funext fun j => by simpa using congrFun hne (Sum.inr j)
  have hMe : annMat X₁ *ᵥ e = e := (idem_annMat_mulVec_eq_self_iff X₁ h₁ e).mpr he1'
  have hy : y = X₁ *ᵥ (b ∘ Sum.inl) + X₂ *ᵥ (b ∘ Sum.inr) + e := by
    rw [he, olsResid, hXdef, fromCols_mulVec]; abel
  have hty : annMat X₁ *ᵥ y = (annMat X₁ * X₂) *ᵥ (b ∘ Sum.inr) + e := by
    conv_lhs => rw [hy]
    rw [mulVec_add, mulVec_add, mulVec_mulVec, idem_annMat_mul_self X₁ h₁, zero_mulVec, zero_add,
      hMe, mulVec_mulVec]
  have hXe : (annMat X₁ * X₂)ᵀ *ᵥ e = 0 := by
    rw [transpose_mul, ← mulVec_mulVec, idem_annMat_transpose, hMe, he2]
  have hdet := fwl_gram_det_ne_zero X₁ X₂ hX
  have hb2 : b ∘ Sum.inr = olsCoef (annMat X₁ * X₂) (annMat X₁ *ᵥ y) := by
    refine alg_normal_eq_unique' _ hdet _ ?_
    rw [hty, add_sub_cancel_left, hXe]
  refine ⟨hb2, ?_⟩
  rw [olsResid, ← hb2, hty, add_sub_cancel_left]

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 4(a), p. 73: the normal equations in partitioned form,
`X₁'X₁b₁ + X₁'X₂b₂ = X₁'y` (∗) and `X₂'X₁b₁ + X₂'X₂b₂ = X₂'y` (∗∗). -/
theorem fwl_normal_equations (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (X₁ᵀ * X₁) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
        (X₁ᵀ * X₂) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr) = X₁ᵀ *ᵥ y ∧
      (X₂ᵀ * X₁) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
        (X₂ᵀ * X₂) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr) = X₂ᵀ *ᵥ y := by
  have hne := (eq_1_2_3 _ hX y).2
  rw [olsResid, fromCols_mulVec, fwl_transpose_mulVec] at hne
  have h1 : X₁ᵀ *ᵥ (y - (X₁ *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
      X₂ *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr))) = 0 :=
    funext fun j => by simpa using congrFun hne (Sum.inl j)
  have h2 : X₂ᵀ *ᵥ (y - (X₁ *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
      X₂ *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr))) = 0 :=
    funext fun j => by simpa using congrFun hne (Sum.inr j)
  rw [mulVec_sub, mulVec_add, sub_eq_zero, mulVec_mulVec, mulVec_mulVec] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

omit [Fintype k₂] [DecidableEq k₂] in
/-- `X̃₂'v = X̃₂'(M₁v)`: regressing on `X̃₂` gives the same coefficients for `y` and `ỹ`. -/
theorem fwl_tilde_transpose (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (v : n → ℝ) : (annMat X₁ * X₂)ᵀ *ᵥ (annMat X₁ *ᵥ v) = (annMat X₁ * X₂)ᵀ *ᵥ v := by
  rw [mulVec_mulVec, transpose_mul, idem_annMat_transpose, Matrix.mul_assoc,
    idem_annMat_idempotent X₁ h₁]

/-- Hayashi, Analytical Exercise 4(d), p. 73: `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'y` (the dependent variable need
not be purged of `X₁`). -/
theorem fwl_coef_y (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = olsCoef (annMat X₁ * X₂) y := by
  rw [(fwl X₁ X₂ h₁ hX y).1, olsCoef, olsCoef, fwl_tilde_transpose X₁ X₂ h₁]

/-- Hayashi, Analytical Exercise 4(e), pp. 73–74:
`ỹ'ỹ − e'e = ỹ'X₂(X₂'M₁X₂)⁻¹X₂'ỹ`. -/
theorem fwl_ssr_diff (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (annMat X₁ *ᵥ y) ⬝ᵥ (annMat X₁ *ᵥ y) -
        olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y =
      (X₂ᵀ *ᵥ (annMat X₁ *ᵥ y)) ⬝ᵥ
        ((X₂ᵀ * annMat X₁ * X₂)⁻¹ *ᵥ (X₂ᵀ *ᵥ (annMat X₁ *ᵥ y))) := by
  have hdet := fwl_gram_det_ne_zero X₁ X₂ hX
  have hdec := eq_1_2_15 _ hdet (annMat X₁ *ᵥ y)
  rw [(fwl X₁ X₂ h₁ hX y).2, alg_fitted_sq _ hdet] at hdec
  have hG : (annMat X₁ * X₂)ᵀ * (annMat X₁ * X₂) = X₂ᵀ * annMat X₁ * X₂ := by
    rw [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat X₁),
      idem_annMat_idempotent X₁ h₁, Matrix.mul_assoc]
  have hv : (annMat X₁ * X₂)ᵀ *ᵥ (annMat X₁ *ᵥ y) = X₂ᵀ *ᵥ (annMat X₁ *ᵥ y) := by
    rw [transpose_mul, idem_annMat_transpose, ← mulVec_mulVec, mulVec_mulVec y (annMat X₁),
      idem_annMat_idempotent X₁ h₁]
  rw [hdec, hG, hv]
  ring

/-- Hayashi, Analytical Exercise 4(f)(i), p. 74: regressing `ỹ` on `X₁` leaves `ỹ` as the residual,
so `SSR₁ = ỹ'ỹ`. -/
theorem fwl_ssr_tilde_on_X1 (X₁ : Matrix n k₁ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0) (y : n → ℝ) :
    olsResid X₁ (annMat X₁ *ᵥ y) = annMat X₁ *ᵥ y := by
  have h0 : X₁ᵀ *ᵥ (annMat X₁ *ᵥ y) = 0 := by
    rw [mulVec_mulVec, idem_transpose_mul_annMat X₁ h₁, zero_mulVec]
  rw [olsResid, olsCoef, h0, mulVec_zero, mulVec_zero, sub_zero]

/-- Hayashi, Analytical Exercise 4(f)(ii)–(iii), p. 74: the regressions of `ỹ` on `X̃₂` and of `ỹ`
on `X = [X₁ ⋮ X₂]` both have residual vector `e`, so `SSR₂ = SSR₃ = e'e`. -/
theorem fwl_ssr_tilde_on_X (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    olsResid (annMat X₁ * X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y ∧
      olsResid (fromCols X₁ X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y := by
  refine ⟨(fwl X₁ X₂ h₁ hX y).2, ?_⟩
  rw [← (fwl X₁ X₂ h₁ hX (annMat X₁ *ᵥ y)).2, mulVec_mulVec, idem_annMat_idempotent X₁ h₁,
    (fwl X₁ X₂ h₁ hX y).2]

/-- Hayashi, Analytical Exercise 3, p. 72: the deviation-from-the-mean regression. For
`X = [1 ⋮ X₂]`, `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'ỹ` with `X̃₂ = M₁X₂`, `ỹ = M₁y` the deviations from the
means. -/
theorem fwl_demeaned [Nonempty n] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) =
      olsCoef (centering n * X₂) (centering n *ᵥ y) :=
  (fwl (oneCol n) X₂ (fwl_oneCol_gram).2 hX y).1

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 3(a), p. 72: with a constant, the `K` normal equations are
`ȳ − b₁ − x̄₂'b₂ = 0` and `X₂'y − n·b₁·x̄₂ − X₂'X₂b₂ = 0`, where `x̄₂ = X₂'1/n`. -/
theorem fwl_demeaned_normal_equations [Nonempty n] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    sampleMean y - olsCoef (fromCols (oneCol n) X₂) y (Sum.inl 0) -
        (fun j => sampleMean fun i => X₂ i j) ⬝ᵥ
          (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) = 0 ∧
      X₂ᵀ *ᵥ y - (Fintype.card n * olsCoef (fromCols (oneCol n) X₂) y (Sum.inl 0)) •
          (fun j => sampleMean fun i => X₂ i j) -
        (X₂ᵀ * X₂) *ᵥ (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) = 0 := by
  obtain ⟨h1, h2⟩ := fwl_normal_equations (oneCol n) X₂ hX y
  set b := olsCoef (fromCols (oneCol n) X₂) y
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : ∀ v : n → ℝ, ∑ i, v i = Fintype.card n * sampleMean v := fun v => by
    rw [sampleMean, mul_div_cancel₀ _ hn]
  constructor
  · have := congrFun h1 0
    simp only [Pi.add_apply, mulVec, dotProduct, mul_apply, oneCol, transpose_apply, of_apply,
      one_mul, Fin.sum_univ_one, Function.comp_apply] at this
    rw [hmean y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    have hx : ∀ j, ∑ i, X₂ i j = Fintype.card n * sampleMean fun i => X₂ i j := fun j => hmean _
    simp only [hx, mul_assoc, ← Finset.mul_sum] at this
    have hd : sampleMean y - b (Sum.inl 0) -
        (fun j => sampleMean fun i => X₂ i j) ⬝ᵥ (fun j => b (Sum.inr j)) =
        (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * sampleMean y - (Fintype.card n * b (Sum.inl 0) +
          Fintype.card n * ∑ j, (sampleMean fun i => X₂ i j) * b (Sum.inr j))) := by
      simp only [dotProduct]; field_simp; ring
    rw [hd, ← this]
    simp
  · rw [← h2, Function.comp_def]
    ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      mul_apply, oneCol, transpose_apply, of_apply, mul_one, Fin.sum_univ_one, Pi.zero_apply]
    rw [hmean fun i => X₂ i j]
    simp only [Function.comp_apply]
    ring

/-- Hayashi, Analytical Exercise 4(d) and 4(f)(iv), p. 73–74: the regression of `y` on `X̃₂` does
not reproduce the residuals `e` of the full regression, and the regression of `ỹ` on `X₂` does not
reproduce its sum of squared residuals. With `X₁ = 1`, `X₂ = (0, 1, 2)'` and `y = (0, 1, 2)'`:
`e = 0`, the residuals of `y` on `X̃₂` are `(1, 1, 1)'` (`SSR = 3`), and the regression of `ỹ` on
`X₂` has `SSR₄ = 6/5`. -/
theorem fwl_counterexample :
    let X₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => (i : ℝ)
    let y : Fin 3 → ℝ := fun i => (i : ℝ)
    olsResid (fromCols (oneCol (Fin 3)) X₂) y = 0 ∧
      olsResid (centering (Fin 3) * X₂) y = (fun _ => 1) ∧
      olsResid X₂ (centering (Fin 3) *ᵥ y) ⬝ᵥ olsResid X₂ (centering (Fin 3) *ᵥ y) = 6 / 5 := by
  intro X₂ y
  have hy : y = fromCols (oneCol (Fin 3)) X₂ *ᵥ Sum.elim 0 (fun _ => 1) := by
    rw [fromCols_mulVec_sumElim]; ext i; simp [X₂, y, mulVec, dotProduct]
  have hX : ((fromCols (oneCol (Fin 3)) X₂)ᵀ * fromCols (oneCol (Fin 3)) X₂).det ≠ 0 := by
    rw [alg_gram_det_ne_zero_iff]
    intro d hd
    have h0 := congrFun hd 0
    have h1 := congrFun hd 1
    simp [mulVec, dotProduct, oneCol, X₂] at h0 h1
    ext (j | j) <;> fin_cases j <;> simp <;> linarith
  have hc : centering (Fin 3) *ᵥ y = ![-1, 0, 1] := by
    rw [(fwl_centering_props y X₂).2.2.1]
    ext i; fin_cases i <;> simp [y, sampleMean, Fin.sum_univ_three] <;> norm_num
  have hcX : centering (Fin 3) * X₂ = Matrix.of fun i _ => ![-1, 0, 1] i := by
    rw [(fwl_centering_props y X₂).2.2.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₂, sampleMean, Fin.sum_univ_three] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hy, ← zero_add (fromCols (oneCol (Fin 3)) X₂ *ᵥ _), (alg_ols_add_mulVec _ hX _ _).2]
    simp [olsResid, olsCoef]
  · have hdet : ((centering (Fin 3) * X₂)ᵀ * (centering (Fin 3) * X₂)).det ≠ 0 := by
      rw [hcX, alg_gram_det_ne_zero_iff]
      intro d hd
      have := congrFun hd 0
      ext j; fin_cases j; simpa [mulVec, dotProduct] using this
    have hb : olsCoef (centering (Fin 3) * X₂) y = fun _ => 1 := by
      refine (alg_normal_eq_unique' _ hdet y ?_).symm
      rw [hcX]; ext j; fin_cases j
      simp [mulVec, dotProduct, Fin.sum_univ_three, y]
      norm_num
    rw [olsResid, hb, hcX]
    ext i; fin_cases i <;> (simp [mulVec, dotProduct, y]; try norm_num)
  · have hdet : (X₂ᵀ * X₂).det ≠ 0 := by
      rw [alg_gram_det_ne_zero_iff]
      intro d hd
      have := congrFun hd 1
      ext j; fin_cases j; simpa [mulVec, dotProduct, X₂] using this
    have hb : olsCoef X₂ ![-1, 0, 1] = fun _ => 2 / 5 := by
      refine (alg_normal_eq_unique' _ hdet _ ?_).symm
      ext j; fin_cases j
      simp [mulVec, dotProduct, Fin.sum_univ_three, X₂]
      norm_num
    rw [hc, olsResid, hb]
    simp [dotProduct, mulVec, Fin.sum_univ_three, X₂]
    norm_num

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Restricted least squares and the algebra of the `F` statistic

Hayashi, *Econometrics* (2000), §1.4, pp. 39–44 ((1.4.8)–(1.4.11), Review Question 1.4.3),
Analytical Exercises 5–6, pp. 74–75, and the computation of restricted least squares in §1.7,
pp. 65–66. Stated for general index sets (observations `n`, regressors `k`, restrictions `q`) so
that Hansen's constrained least squares (Theorem 8.1) and the `F`-statistic identities of his
Chapter 9 are corollaries.

Proved:
* for `R` of full row rank and `X'X` nonsingular, `R(X'X)⁻¹R'` is positive definite (Review
  Question 1.4.3, `review_1_4_3`);
* the restricted least squares estimator `β̂ = b − (X'X)⁻¹R'[R(X'X)⁻¹R']⁻¹(Rb − r)` and the
  multiplier `λ = [R(X'X)⁻¹R']⁻¹(Rb − r)` (`rlsCoef`, `rlsLambda`) satisfy the first-order
  conditions `X'(y − Xβ̂) = R'λ`, `Rβ̂ = r`, which they solve uniquely (Exercise 5(a),
  `rls_foc`, `rls_foc_unique`); `β̂` is the unique minimiser of `SSR` subject to `Rβ = r`
  (`rls_min`, `rls_eq_of_min`) — the book only derives the first-order conditions;
* `SSR_R − SSR_U = (b − β̂)'X'X(b − β̂) = (Rb − r)'[R(X'X)⁻¹R']⁻¹(Rb − r) = λ'R(X'X)⁻¹R'λ = ε̂'Pε̂`
  (Exercise 5(b), `rls_ssr_diff`), hence the Wald form (1.4.9) of the `F` ratio equals its `SSR`
  form (1.4.11) (Exercise 5(c), `eq_1_4_9_eq_1_4_11`);
* for a single coefficient the `F` ratio is the square of the `t` ratio (p. 44, `rls_F_eq_t_sq`);
* Example 1.5: the redundant and inconsistent restriction matrices (`rls_example_1_5`);
* restricted least squares by substitution (§1.7, p. 65): if `{β : Rβ = r} = {β₀ + Hγ}` then
  `β̂ = β₀ + H·b(XH, y − Xβ₀)` (`rls_eq_substitution`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Econometrics.MatrixAlgebra

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hayashi, Analytical Exercise 5(a), p. 74: the Lagrange multiplier
`λ = [R(X'X)⁻¹R']⁻¹(Rb − r)`. -/
noncomputable def rlsLambda (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix q k ℝ) (r : q → ℝ) :
    q → ℝ :=
  (R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)

/-- Hayashi, Analytical Exercise 5(a), p. 74: the restricted least squares estimator
`β̂ = b − (X'X)⁻¹R'λ`. -/
noncomputable def rlsCoef (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix q k ℝ) (r : q → ℝ) :
    k → ℝ :=
  olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ rlsLambda X y R r)

/-- Hayashi, (1.4.9), p. 41: the `F` ratio in Wald form,
`F = (Rb − r)'[R(s²(X'X)⁻¹)R']⁻¹(Rb − r)/#r`. -/
noncomputable def fWald (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix q k ℝ) (r : q → ℝ) : ℝ :=
  (R *ᵥ olsCoef X y - r) ⬝ᵥ ((R * (olsS2 X y • (Xᵀ * X)⁻¹) * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) /
    Fintype.card q

/-- Hayashi, (1.4.11), p. 43: the `F` ratio in `SSR` form,
`F = ((SSR_R − SSR_U)/#r)/(SSR_U/(n − K))`. -/
noncomputable def fSSR (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix q k ℝ) (r : q → ℝ) : ℝ :=
  ((ssr X y (rlsCoef X y R r) - ssr X y (olsCoef X y)) / Fintype.card q) /
    (ssr X y (olsCoef X y) / ((Fintype.card n : ℝ) - Fintype.card k))

/-- Hayashi, (1.4.4)–(1.4.5), p. 36: the `t` ratio `t_k = (b_k − β̄_k)/SE(b_k)` with
`SE(b_k) = √(s²((X'X)⁻¹)_kk)`. -/
noncomputable def tRatio (X : Matrix n k ℝ) (y : n → ℝ) (j : k) (βbar : ℝ) : ℝ :=
  (olsCoef X y j - βbar) / Real.sqrt (olsS2 X y * (Xᵀ * X)⁻¹ j j)

omit [Fintype q] [DecidableEq q] in
/-- Hayashi, Review Question 1.4.3, p. 46: if `X'X` is nonsingular and `R` (`#r × K`) has full
row rank, `R(X'X)⁻¹R'` is positive definite (in particular nonsingular, so (1.4.9) is well
defined). -/
theorem review_1_4_3 [Fintype q] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) : (R * (Xᵀ * X)⁻¹ * Rᵀ).PosDef := by
  have hA : (Xᵀ * X).PosDef := (alg_gram_posDef_iff X).mpr hX
  have h := (theorem_A_4_1 (Xᵀ * X)⁻¹ Rᵀ).2 hA.inv (by rw [rank_transpose, hR])
  rwa [transpose_transpose] at h

omit [Fintype q] [DecidableEq q] in
/-- `W = R(X'X)⁻¹R'` is symmetric. -/
theorem rls_W_transpose (X : Matrix n k ℝ) (R : Matrix q k ℝ) :
    (R * (Xᵀ * X)⁻¹ * Rᵀ)ᵀ = R * (Xᵀ * X)⁻¹ * Rᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

/-- Hayashi, Analytical Exercise 5(a), p. 74: the restricted estimator and the multiplier satisfy
the first-order conditions `X'(y − Xβ̂) = R'λ` and the constraint `Rβ̂ = r`. -/
theorem rls_foc (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ rlsCoef X y R r) = Rᵀ *ᵥ rlsLambda X y R r ∧
      R *ᵥ rlsCoef X y R r = r := by
  have hAu := isUnit_iff_ne_zero.mpr hX
  have hWu := isUnit_iff_ne_zero.mpr hW
  constructor
  · have e1 : Xᵀ *ᵥ (X *ᵥ olsCoef X y) = Xᵀ *ᵥ y := by
      rw [mulVec_mulVec]; exact (eq_1_2_3 X hX y).1
    have e2 : ∀ v, Xᵀ *ᵥ (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) = v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
    rw [rlsCoef, mulVec_sub, mulVec_sub, mulVec_sub, e1, e2]
    abel
  · have e1 : R *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ rlsLambda X y R r)) =
        (R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ rlsLambda X y R r := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [rlsCoef, mulVec_sub, e1, rlsLambda, mulVec_mulVec, mul_nonsing_inv _ hWu, one_mulVec]
    abel

/-- Hayashi, Analytical Exercise 5(a), p. 74: the first-order conditions have a unique solution
`(β̂, λ)`. -/
theorem rls_foc_unique (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) {β : k → ℝ} {μ : q → ℝ}
    (h1 : Xᵀ *ᵥ (y - X *ᵥ β) = Rᵀ *ᵥ μ) (h2 : R *ᵥ β = r) :
    β = rlsCoef X y R r ∧ μ = rlsLambda X y R r := by
  have hAu := isUnit_iff_ne_zero.mpr hX
  have hWu := isUnit_iff_ne_zero.mpr hW
  have hAβ : (Xᵀ * X) *ᵥ β = Xᵀ *ᵥ y - Rᵀ *ᵥ μ := by
    rw [mulVec_sub, mulVec_mulVec] at h1
    rw [← h1]; abel
  have hβ : β = olsCoef X y - (Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ μ) := by
    have : β = (Xᵀ * X)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec]
    rw [this, hAβ, mulVec_sub, olsCoef]
  have hμ : μ = rlsLambda X y R r := by
    have e1 : R *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Rᵀ *ᵥ μ)) = (R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ μ := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    have : R *ᵥ olsCoef X y - r = (R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ μ := by
      rw [← h2, hβ, mulVec_sub, e1]; abel
    rw [rlsLambda, this, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
  exact ⟨by rw [hβ, hμ, rlsCoef], hμ⟩

/-- The key identity behind restricted least squares: for every `β` with `Rβ = r`,
`SSR(β) = SSR(β̂) + (β̂ − β)'X'X(β̂ − β)`. -/
theorem rls_ssr_decomp (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) {β : k → ℝ}
    (hβ : R *ᵥ β = r) :
    ssr X y β = ssr X y (rlsCoef X y R r) +
      (X *ᵥ (rlsCoef X y R r - β)) ⬝ᵥ (X *ᵥ (rlsCoef X y R r - β)) := by
  obtain ⟨h1, h2⟩ := rls_foc X hX R hW y r
  have hsplit : y - X *ᵥ β = (y - X *ᵥ rlsCoef X y R r) + X *ᵥ (rlsCoef X y R r - β) := by
    rw [mulVec_sub]; abel
  have hcross : (y - X *ᵥ rlsCoef X y R r) ⬝ᵥ (X *ᵥ (rlsCoef X y R r - β)) = 0 := by
    rw [alg_dot_mulVec, h1, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub, h2, hβ, sub_self,
      dotProduct_zero]
  rw [ssr, hsplit, ssr]
  simp only [add_dotProduct, dotProduct_add, hcross,
    dotProduct_comm (X *ᵥ (rlsCoef X y R r - β)) (y - X *ᵥ rlsCoef X y R r)]
  ring

/-- Hayashi, (1.4.10), p. 42: the restricted least squares estimator minimises `SSR(β̃)` subject to
`Rβ̃ = r`. -/
theorem rls_min (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) :
    R *ᵥ rlsCoef X y R r = r ∧
      ∀ β, R *ᵥ β = r → ssr X y (rlsCoef X y R r) ≤ ssr X y β := by
  refine ⟨(rls_foc X hX R hW y r).2, fun β hβ => ?_⟩
  rw [rls_ssr_decomp X hX R hW y r hβ]
  linarith [alg_dot_self_nonneg (X *ᵥ (rlsCoef X y R r - β))]

/-- The constrained minimiser is unique: any `β*` with `Rβ* = r` minimising `SSR` on the constraint
set is the restricted least squares estimator. -/
theorem rls_eq_of_min (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) {β : k → ℝ}
    (hβ : R *ᵥ β = r) (hmin : ∀ β', R *ᵥ β' = r → ssr X y β ≤ ssr X y β') :
    β = rlsCoef X y R r := by
  have h := rls_ssr_decomp X hX R hW y r hβ
  have hle := hmin _ (rls_foc X hX R hW y r).2
  have h0 : (X *ᵥ (rlsCoef X y R r - β)) ⬝ᵥ (X *ᵥ (rlsCoef X y R r - β)) = 0 :=
    le_antisymm (by linarith) (alg_dot_self_nonneg _)
  exact (sub_eq_zero.mp (alg_mulVec_eq_zero X hX (alg_dot_self_eq_zero h0))).symm

/-- Hayashi, Analytical Exercise 5(b), p. 75: with `ε̂ = y − Xβ̂`,
`SSR_R − SSR_U = (b − β̂)'(X'X)(b − β̂) = (Rb − r)'[R(X'X)⁻¹R']⁻¹(Rb − r) = λ'R(X'X)⁻¹R'λ
= ε̂'Pε̂`. -/
theorem rls_ssr_diff (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) :
    ssr X y (rlsCoef X y R r) - ssr X y (olsCoef X y) =
        (olsCoef X y - rlsCoef X y R r) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - rlsCoef X y R r)) ∧
      (olsCoef X y - rlsCoef X y R r) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - rlsCoef X y R r)) =
        (R *ᵥ olsCoef X y - r) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) ∧
      (R *ᵥ olsCoef X y - r) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) =
        rlsLambda X y R r ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ rlsLambda X y R r) ∧
      rlsLambda X y R r ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ rlsLambda X y R r) =
        (y - X *ᵥ rlsCoef X y R r) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ rlsCoef X y R r)) := by
  have hAu := isUnit_iff_ne_zero.mpr hX
  have hWu := isUnit_iff_ne_zero.mpr hW
  set A := Xᵀ * X with hAdef
  set W := R * A⁻¹ * Rᵀ with hWdef
  set lam := rlsLambda X y R r with hlam
  have hbβ : olsCoef X y - rlsCoef X y R r = A⁻¹ *ᵥ (Rᵀ *ᵥ lam) := by
    rw [rlsCoef, sub_sub_cancel]
  have hq : ∀ v : q → ℝ, (Rᵀ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ (Rᵀ *ᵥ v)) = v ⬝ᵥ (W *ᵥ v) := fun v => by
    rw [← alg_dot_mulVec, hWdef]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have e2 : (olsCoef X y - rlsCoef X y R r) ⬝ᵥ (A *ᵥ (olsCoef X y - rlsCoef X y R r)) =
      lam ⬝ᵥ (W *ᵥ lam) := by
    rw [hbβ, show A *ᵥ (A⁻¹ *ᵥ (Rᵀ *ᵥ lam)) = Rᵀ *ᵥ lam by
      rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec], dotProduct_comm, hq]
  have hv : R *ᵥ olsCoef X y - r = W *ᵥ lam := by
    rw [hlam, rlsLambda, mulVec_mulVec, ← hAdef, ← hWdef, mul_nonsing_inv _ hWu, one_mulVec]
  have e3 : (R *ᵥ olsCoef X y - r) ⬝ᵥ (W⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) = lam ⬝ᵥ (W *ᵥ lam) := by
    rw [hv, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec, dotProduct_comm]
  have e4 : lam ⬝ᵥ (W *ᵥ lam) = (y - X *ᵥ rlsCoef X y R r) ⬝ᵥ
      (projMat X *ᵥ (y - X *ᵥ rlsCoef X y R r)) := by
    have h1 := (rls_foc X hX R hW y r).1
    have hP : ∀ v, projMat X *ᵥ v = X *ᵥ (A⁻¹ *ᵥ (Xᵀ *ᵥ v)) := fun v => by
      rw [hAdef]; simp only [projMat, mulVec_mulVec, Matrix.mul_assoc]
    symm
    rw [hP, alg_dot_mulVec, h1, hq]
  have e1 : ssr X y (rlsCoef X y R r) - ssr X y (olsCoef X y) =
      (olsCoef X y - rlsCoef X y R r) ⬝ᵥ (A *ᵥ (olsCoef X y - rlsCoef X y R r)) := by
    rw [(eq_1_2_1 X hX y (rlsCoef X y R r)).1]; ring
  exact ⟨e1, e2.trans e3.symm, e3, e4⟩

/-- Hayashi, Analytical Exercise 5(c), p. 75: (1.4.9) = (1.4.11), i.e. the Wald form of the `F`
ratio equals its `SSR` form (for `n > K` and `SSR_U > 0`). -/
theorem eq_1_4_9_eq_1_4_11 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ)
    (hnk : (Fintype.card k : ℝ) < Fintype.card n) (hssr : ssr X y (olsCoef X y) ≠ 0) :
    fWald X y R r = fSSR X y R r := by
  have hs2 : olsS2 X y ≠ 0 := by
    rw [olsS2]
    exact div_ne_zero hssr (sub_ne_zero.mpr hnk.ne')
  have hinv : (R * (olsS2 X y • (Xᵀ * X)⁻¹) * Rᵀ)⁻¹ = (olsS2 X y)⁻¹ • (R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW), smul_smul,
      inv_mul_cancel₀ hs2, one_smul]
  have h := (rls_ssr_diff X hX R hW y r)
  rw [fWald, fSSR, hinv, smul_mulVec, dotProduct_smul, smul_eq_mul, h.1, h.2.1, olsS2]
  have hnk' : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := sub_ne_zero.mpr hnk.ne'
  rw [olsResid, ← ssr]
  field_simp

/-- `R(X'X)⁻¹R'` is nonsingular when `X'X` is nonsingular and `R'z = 0 ⇒ z = 0`. -/
theorem rls_W_det_ne_zero (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hR : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0) : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0 := by
  have hA : (Xᵀ * X).PosDef := (alg_gram_posDef_iff X).mpr hX
  have hinj : Function.Injective R.vecMul := by
    intro a b hab
    have : (a - b) ᵥ* R = 0 := by rw [sub_vecMul]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (hR _ this)
  have := hA.inv.mul_mul_conjTranspose_same hinj
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this.det_pos.ne'

omit [DecidableEq q] in
/-- Hayashi, p. 43–44 (*t versus F*): for the single restriction `β_j = β̄` (`R = e_j'`,
`r = β̄`), the `F` ratio (1.4.9) is the square of the `t` ratio (1.4.5) (for `n ≥ K`). -/
theorem rls_F_eq_t_sq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (j : k) (βbar : ℝ)
    (hnk : (Fintype.card k : ℝ) ≤ Fintype.card n) :
    fWald X y (Matrix.of fun (_ : Fin 1) l => if l = j then (1 : ℝ) else 0) ![βbar] =
      tRatio X y j βbar ^ 2 := by
  set R : Matrix (Fin 1) k ℝ := Matrix.of fun _ l => if l = j then (1 : ℝ) else 0 with hR
  set a := olsS2 X y * (Xᵀ * X)⁻¹ j j with ha
  have hs2 : 0 ≤ olsS2 X y := by
    rw [olsS2]
    exact div_nonneg (alg_dot_self_nonneg _) (sub_nonneg.mpr hnk)
  have hjj : 0 < (Xᵀ * X)⁻¹ j j := ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos
  have ha0 : 0 ≤ a := mul_nonneg hs2 hjj.le
  have hRA : R * (olsS2 X y • (Xᵀ * X)⁻¹) * Rᵀ = !![a] := by
    ext i l; fin_cases i; fin_cases l
    simp [hR, mul_apply, ha]
  have hRb : R *ᵥ olsCoef X y - ![βbar] = ![olsCoef X y j - βbar] := by
    ext i; fin_cases i; simp [hR, mulVec, dotProduct]
  have hinv : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0]; ext i l; fin_cases i; fin_cases l; simp
    · apply inv_eq_left_inv
      ext i l; fin_cases i; fin_cases l; simp [h0]
  rw [fWald, hRA, hRb, hinv, tRatio, div_pow, Real.sq_sqrt ha0]
  simp [mulVec, dotProduct]
  ring

/-- Hayashi, Example 1.5, pp. 39–40: the restriction matrix for `β₂ = β₃`, `β₄ = 0` has linearly
independent rows; appending the redundant row `β₂ − β₃ = β₄` destroys full row rank (the third
row is the difference of the first two); and appending `β₄ = 0.5` makes the system inconsistent. -/
theorem rls_example_1_5 :
    (∀ z : Fin 2 → ℝ, z ᵥ* !![(0 : ℝ), 1, -1, 0; 0, 0, 0, 1] = 0 → z = 0) ∧
    (![1, -1, -1] ᵥ* !![(0 : ℝ), 1, -1, 0; 0, 0, 0, 1; 0, 1, -1, -1] = 0) ∧
    ¬ ∃ β : Fin 4 → ℝ, !![(0 : ℝ), 1, -1, 0; 0, 0, 0, 1; 0, 0, 0, 1] *ᵥ β = ![0, 0, 0.5] := by
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · have h1 := congrFun hz 1
    have h3 := congrFun hz 3
    simp [vecMul, dotProduct, Fin.sum_univ_two] at h1 h3
    ext i; fin_cases i <;> simp [h1, h3]
  · ext i; fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three]
  · rintro ⟨β, hβ⟩
    have h1 := congrFun hβ 1
    have h2 := congrFun hβ 2
    simp [mulVec, dotProduct, Fin.sum_univ_four] at h1 h2
    norm_num [h1] at h2

/-- Restricted least squares by substitution (Hayashi, §1.7, p. 65): if the constraint set is
`{β : Rβ = r} = {β₀ + Hγ}` (with `Rβ₀ = r`, `RH = 0`) and `XH` has full column rank, the
restricted estimator is `β̂ = β₀ + H·b(XH, y − Xβ₀)`, the OLS estimator of the transformed
regression. -/
theorem rls_eq_substitution {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : n → ℝ) (r : q → ℝ) (β₀ : k → ℝ) (H : Matrix k m ℝ) (h0 : R *ᵥ β₀ = r) (hRH : R * H = 0)
    (hspan : ∀ β, R *ᵥ β = r → ∃ γ, β = β₀ + H *ᵥ γ)
    (hXH : ((X * H)ᵀ * (X * H)).det ≠ 0) :
    rlsCoef X y R r = β₀ + H *ᵥ olsCoef (X * H) (y - X *ᵥ β₀) := by
  have hssr : ∀ γ, ssr X y (β₀ + H *ᵥ γ) = ssr (X * H) (y - X *ᵥ β₀) γ := fun γ => by
    simp only [ssr, mulVec_add, mulVec_mulVec, sub_add_eq_sub_sub]
  refine (rls_eq_of_min X hX R hW y r ?_ ?_).symm
  · rw [mulVec_add, h0, mulVec_mulVec, hRH, zero_mulVec, add_zero]
  · intro β hβ
    obtain ⟨γ, rfl⟩ := hspan β hβ
    rw [hssr, hssr]
    exact (eq_1_2_1 _ hXH _ γ).2

/-- `Σ (yᵢ − c)² = Σ (yᵢ − ȳ)² + n(c − ȳ)²`: the sample mean minimises the sum of squares. -/
theorem rls_sum_sq_const [Nonempty n] (y : n → ℝ) (c : ℝ) :
    ∑ i, (y i - c) ^ 2 = tss y + Fintype.card n * (c - sampleMean y) ^ 2 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i, y i = Fintype.card n * sampleMean y := by
    rw [sampleMean, mul_div_cancel₀ _ hn]
  have h : ∀ i, (y i - c) ^ 2 = (y i - sampleMean y) ^ 2 + 2 * (sampleMean y - c) * y i -
      2 * (sampleMean y - c) * sampleMean y + (c - sampleMean y) ^ 2 := fun i => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tss]
  ring

/-- The restriction "all non-constant coefficients are zero" for `X = [1 ⋮ X₂]`:
`R = [0 ⋮ I]`, `r = 0` (Hayashi, Analytical Exercise 6, p. 75). -/
def rlsSlopeR (k₂ : Type*) [DecidableEq k₂] : Matrix k₂ (Fin 1 ⊕ k₂) ℝ := fromCols 0 1

omit [Fintype n] [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `R'z = 0 ⇒ z = 0` for `R = [0 ⋮ I]`. -/
theorem rls_slopeR_inj {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] (z : k₂ → ℝ)
    (hz : z ᵥ* rlsSlopeR k₂ = 0) : z = 0 := by
  ext j
  have := congrFun hz (Sum.inr j)
  simpa [rlsSlopeR] using this

/-- Hayashi, Analytical Exercise 6(a), p. 75: when the restricted model is the regression on a
constant alone, the restricted estimator is `(ȳ, 0)`, `SSR_R = Σ (yᵢ − ȳ)²`, and
`(b − β̂)'X'X(b − β̂) = Σ (ŷᵢ − ȳ)²`; so Exercise 5(b) is the decomposition (1.2.17). -/
theorem rls_constant_only [Nonempty n] {k₂ : Type*} [Fintype k₂] [DecidableEq k₂]
    (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0 = Sum.elim ![sampleMean y] 0 ∧
      ssr (fromCols (oneCol n) X₂) y (rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0) =
        tss y ∧
      (olsCoef (fromCols (oneCol n) X₂) y - rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0) ⬝ᵥ
          (((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂) *ᵥ
            (olsCoef (fromCols (oneCol n) X₂) y -
              rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0)) =
        ∑ i, (fitted (fromCols (oneCol n) X₂) y i - sampleMean y) ^ 2 := by
  set X := fromCols (oneCol n) X₂ with hXdef
  have hW := rls_W_det_ne_zero X hX (rlsSlopeR k₂) rls_slopeR_inj
  have hconstr : ∀ β : Fin 1 ⊕ k₂ → ℝ, rlsSlopeR k₂ *ᵥ β = 0 ↔ β ∘ Sum.inr = 0 := by
    intro β
    simp [rlsSlopeR, fromCols_mulVec]
  have hssr : ∀ β : Fin 1 ⊕ k₂ → ℝ, β ∘ Sum.inr = 0 →
      ssr X y β = ∑ i, (y i - β (Sum.inl 0)) ^ 2 := by
    intro β hβ
    rw [ssr, hXdef, fromCols_mulVec, hβ, mulVec_zero, add_zero]
    simp [dotProduct, mulVec, oneCol, sq]
  have hmin : Sum.elim ![sampleMean y] 0 = rlsCoef X y (rlsSlopeR k₂) 0 := by
    refine rls_eq_of_min X hX _ hW y 0 ((hconstr _).mpr rfl) fun β hβ => ?_
    rw [hssr _ rfl, hssr _ ((hconstr β).mp hβ), rls_sum_sq_const y, rls_sum_sq_const y]
    simp only [Sum.elim_inl, Matrix.cons_val_fin_one, sub_self]
    have : 0 ≤ (Fintype.card n : ℝ) * (β (Sum.inl 0) - sampleMean y) ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith
  refine ⟨hmin.symm, ?_, ?_⟩
  · rw [← hmin, hssr _ rfl]
    simp [tss]
  · rw [← hmin, ← alg_quad_gram, mulVec_sub]
    simp only [dotProduct, Pi.sub_apply, ← sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fitted, hXdef, fromCols_mulVec]
    simp [mulVec, dotProduct, oneCol]

/-- Hayashi, Analytical Exercise 6(b), p. 75 (`R²` as an `F` ratio): with a constant among the
regressors, the `F` ratio for "all slopes are zero" (`#r = K − 1`, here `#r = |k₂|`) is
`F = (R²/(K − 1))/((1 − R²)/(n − K))`. -/
theorem rls_F_rsq [Nonempty n] {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ)
    (hy : tss y ≠ 0) :
    fSSR (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0 =
      (rsq (fromCols (oneCol n) X₂) y / Fintype.card k₂) /
        ((1 - rsq (fromCols (oneCol n) X₂) y) /
          ((Fintype.card n : ℝ) - Fintype.card (Fin 1 ⊕ k₂))) := by
  rw [fSSR, (rls_constant_only X₂ hX y).2.1, rsq, sub_sub_cancel]
  rw [show ssr (fromCols (oneCol n) X₂) y (olsCoef (fromCols (oneCol n) X₂) y) =
    olsResid (fromCols (oneCol n) X₂) y ⬝ᵥ olsResid (fromCols (oneCol n) X₂) y from rfl]
  set e := olsResid (fromCols (oneCol n) X₂) y ⬝ᵥ olsResid (fromCols (oneCol n) X₂) y
  rw [one_sub_div hy]
  rcases eq_or_ne e 0 with h0 | h0
  · simp [h0]
  · field_simp

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hypothesis testing under normality

Hayashi, *Econometrics* (2000), §1.4, pp. 33–46: Assumption 1.5, (1.4.1)–(1.4.11),
Propositions 1.3–1.4, the decision rules, confidence intervals and `p`-values, and Review
Questions 1.4.4, 1.4.5 and 1.4.7.

As in `Moments`, everything is conditional on a fixed `X` (Assumption 1.5 for a fixed `X` is
`ε ~ N(0, σ²Iₙ)`, (1.4.1)); the laws obtained do not depend on `X`, which is Hayashi's remark that
the statistics are distributed independently of `X` (Review Question 1.4.1). The exact laws are
corollaries of the shared sampling-distribution layer F3 (`gq_affine`,
`gq_quadForm_scaled`, `gq_linear_quad_indep_scaled`, `gq_mahalanobis`, `tf_hasLaw_studentT`,
`tf_hasLaw_fDist`, `cv_studentT_critical`, `cv_fDist_critical`).

Proved:
* (1.4.2) `b − β ~ N(0, σ²(X'X)⁻¹)` (`eq_1_4_2`), (1.4.3) `z_k ~ N(0, 1)` (`eq_1_4_3`);
* `q = e'e/σ² ~ χ²(n − K)` and its independence from `b` (`normal_q_chiSq`, `normal_indep`);
* **Proposition 1.3** (`prop_1_3`): `t_k ~ t(n − K)`; the `t`-test has size `α` and the level
  `1 − α` confidence interval (1.4.6) covers with probability `1 − α` (`normal_t_size`,
  `eq_1_4_6`); the `p`-value rule is equivalent to the critical-value rule and (1.4.7)
  (`normal_pvalue_iff`, `eq_1_4_7`);
* **Proposition 1.4** (`prop_1_4`): `F ~ F(#r, n − K)` and the `F`-test has size `α`
  (`normal_F_size`);
* the one-tailed `t`-test has size `α` (Review Question 1.4.4, `review_1_4_4`),
  `F_α(1, m) = t_{α/2}(m)²` (Review Question 1.4.5, `review_1_4_5`), and
  `Var(s²) = 2σ⁴/(n − K)` (Review Question 1.4.7, `review_1_4_7`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [Fintype n] in
/-- `(σ²Iₙ)` is positive semidefinite. -/
theorem normal_cov_psd (σ : ℝ) : (σ ^ 2 • (1 : Matrix n n ℝ)).PosSemidef :=
  PosSemidef.one.smul (sq_nonneg σ)

/-- The law of a linear map of the Gaussian error: if `ε ~ N(0, σ²Iₙ)`, then
`Bε ~ N(0, σ²BB')`. -/
theorem normal_linear {P : Measure Ω} {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) {m : Type*}
    [Fintype m] [DecidableEq m] (B : Matrix m n ℝ) :
    HasLaw (fun ω => toLp 2 (B *ᵥ ofLp (ε ω))) (multivariateGaussian 0 (σ ^ 2 • (B * Bᵀ))) P := by
  have hmap := gq_affine (0 : EuclideanSpace ℝ n) (normal_cov_psd σ) (0 : EuclideanSpace ℝ m) B
  have hf : Measurable (fun x : EuclideanSpace ℝ n => (0 : EuclideanSpace ℝ m) +
      toLp 2 (B *ᵥ ofLp x)) :=
    (WithLp.measurable_toLp 2 _).comp (Continuous.measurable (by fun_prop)) |>.const_add _
  have hlaw := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ n)
    (σ ^ 2 • (1 : Matrix n n ℝ))) hf.aemeasurable).comp hε
  rw [hmap] at hlaw
  simp only [WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero, add_zero, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, zero_add] at hlaw
  exact hlaw

/-- Hayashi, (1.4.2), p. 35: under Assumptions 1.1–1.5 (for a fixed `X` of full column rank and
`ε ~ N(0, σ²Iₙ)`, (1.4.1)), `b − β ~ N(0, σ²(X'X)⁻¹)`. -/
theorem eq_1_4_2 {P : Measure Ω} {σ : ℝ} {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    HasLaw (fun ω => toLp 2 (olsCoef X (X *ᵥ β + ofLp (ε ω)) - β))
      (multivariateGaussian 0 (σ ^ 2 • (Xᵀ * X)⁻¹)) P := by
  have h := normal_linear hε ((Xᵀ * X)⁻¹ * Xᵀ)
  rw [moments_A_At X hX] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [eq_1_2_14 X hX, mulVec_mulVec]

omit [DecidableEq n] in
/-- `σ²((X'X)⁻¹)_jj > 0`. -/
theorem normal_var_pos {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (j : k) :
    0 < σ ^ 2 * (Xᵀ * X)⁻¹ j j :=
  mul_pos (pow_pos hσ 2) ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos

/-- Hayashi, (1.4.3), p. 35: under Assumptions 1.1–1.5 and `H₀ : β_j = β̄_j`,
`z_j = (b_j − β̄_j)/√(σ²((X'X)⁻¹)_jj) ~ N(0, 1)`. -/
theorem eq_1_4_3 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (j : k) :
    HasLaw (fun ω => (olsCoef X (X *ᵥ β + ofLp (ε ω)) j - β j) /
      Real.sqrt (σ ^ 2 * (Xᵀ * X)⁻¹ j j)) (gaussianReal 0 1) P := by
  set v := σ ^ 2 * (Xᵀ * X)⁻¹ j j with hvdef
  have hv : 0 < v := normal_var_pos hσ X hX j
  have hS : (σ ^ 2 • (Xᵀ * X)⁻¹).PosSemidef :=
    ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul (sq_nonneg σ)
  have h1 := (measurePreserving_eval_multivariateGaussian hS (i := j)).comp_hasLaw
    (eq_1_4_2 hε X hX β)
  simp only [PiLp.zero_apply, Matrix.smul_apply, smul_eq_mul] at h1
  have h2 : HasLaw (fun x : ℝ => x / Real.sqrt v) (gaussianReal 0 1)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨(measurable_id.div_const _).aemeasurable, ?_⟩
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    ext
    simp [Real.sq_sqrt hv.le, hv.le, hv.ne']
  refine (h2.comp h1).congr (ae_of_all _ fun ω => ?_)
  simp [Function.comp]

/-- Hayashi, p. 36, proof of Proposition 1.3, part (1): `q = e'e/σ² ~ χ²(n − K)` (via
`rank(M) = tr(M) = n − K`). -/
theorem normal_q_chiSq {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    HasLaw (fun ω => olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2)
      (chiSq (Fintype.card n - Fintype.card k)) P := by
  have hrank : (annMat X).rank = Fintype.card n - Fintype.card k := by
    have h := idem_rank_annMat X hX
    rw [← Nat.cast_sub hnk.le] at h
    exact_mod_cast h
  have h := gq_quadForm_scaled hσ hε (idem_annMat_isHermitian X) (idem_annMat_idempotent X hX)
    (by rw [hrank]; omega)
  rw [hrank] at h
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [(eq_1_2_12 X hX β _).2]

/-- Hayashi, p. 37, proof of Proposition 1.3, part (2): any linear function `Lε` with `LM = 0`
(such as `b − β = (X'X)⁻¹X'ε`) is independent of `e'e = ε'Mε`. -/
theorem normal_indep {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {m : Type*} [Finite m] (L : Matrix m n ℝ) (hL : L * annMat X = 0) :
    IndepFun (fun ω => L *ᵥ ofLp (ε ω)) (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω))) P :=
  gq_linear_quad_indep_scaled hσ hε L (idem_annMat_isHermitian X)
    (idem_annMat_idempotent X hX) hL

omit [DecidableEq n] in
/-- `s² = σ²q/(n − K)` with `q = e'e/σ²`. -/
theorem normal_s2_eq {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (y : n → ℝ) :
    olsS2 X y = σ ^ 2 * (olsResid X y ⬝ᵥ olsResid X y / σ ^ 2) /
      ((Fintype.card n : ℝ) - Fintype.card k) := by
  rw [olsS2, mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne')]

/-- **Proposition 1.3** (Hayashi, p. 36, distribution of the `t`-ratio): under Assumptions
1.1–1.5 (for a fixed `X` of full column rank, `n > K`) and the null hypothesis
`H₀ : β_j = β̄_j`, the `t`-ratio (1.4.5) is distributed as `t(n − K)`. The law does not depend on
`X`. -/
theorem prop_1_3 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    (βbar : ℝ) (hH0 : β j = βbar) :
    HasLaw (fun ω => tRatio X (X *ᵥ β + ofLp (ε ω)) j βbar)
      (studentT (Fintype.card n - Fintype.card k)) P := by
  set m := Fintype.card n - Fintype.card k with hm
  set v := σ ^ 2 * (Xᵀ * X)⁻¹ j j with hvdef
  have hv : 0 < v := normal_var_pos hσ X hX j
  have hmR : ((m : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k := by
    rw [hm, Nat.cast_sub hnk.le]
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  have hAM : A * annMat X = 0 := by
    rw [hA, Matrix.mul_assoc, idem_transpose_mul_annMat X hX, Matrix.mul_zero]
  have hI := (normal_indep hσ hε X hX A hAM).comp (φ := fun u => u j / Real.sqrt v)
    (ψ := fun x => x / σ ^ 2) (by fun_prop) (by fun_prop)
  have hZ : HasLaw (fun ω => (A *ᵥ ofLp (ε ω)) j / Real.sqrt v) (gaussianReal 0 1) P := by
    refine (eq_1_4_3 hσ hε X hX β j).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [← hvdef, ← Pi.sub_apply, eq_1_2_14 X hX, mulVec_mulVec]
  have hq : HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq m) P := by
    refine (normal_q_chiSq hσ hε X hX hnk β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [(eq_1_2_12 X hX β _).2]
  have ht := tf_hasLaw_studentT hZ hq hI
  refine ht.congr (ae_of_all _ fun ω => ?_)
  simp only
  have hee : olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) =
      ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) := (eq_1_2_12 X hX β _).2
  have hbj : olsCoef X (X *ᵥ β + ofLp (ε ω)) j - βbar = (A *ᵥ ofLp (ε ω)) j := by
    rw [← hH0, ← Pi.sub_apply, eq_1_2_14 X hX, mulVec_mulVec]
  rw [tRatio, normal_s2_eq hσ, hee, hbj, ← hmR,
    show σ ^ 2 * (ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) / m * (Xᵀ * X)⁻¹ j j =
      v * (ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2 / m) by rw [hvdef]; ring,
    Real.sqrt_mul hv.le, div_div, div_div]

/-- Hayashi, p. 37, decision rule for the `t`-test (Steps 1–3): with
`t_{α/2}(n − K) = q_{1−α/2}`, the probability of rejecting a true `H₀` (`|t_j| > t_{α/2}`) is `α`
and the probability of accepting it is `1 − α`. -/
theorem normal_t_size {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) <
      |tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j)|} = α ∧
    P.real {ω | -quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) <
        tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j) ∧
      tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j) <
        quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)} = 1 - α :=
  let h := cv_studentT_critical (by omega) (prop_1_3 hσ hε X hX hnk β j (β j) rfl) hα0 hα1
  ⟨h.2.1, h.2.2⟩

/-- Hayashi, (1.4.6), p. 38: the level `1 − α` confidence interval
`(b_j − SE(b_j)·t_{α/2}(n − K), b_j + SE(b_j)·t_{α/2}(n − K))` contains the true `β_j` with
probability `1 − α`. (Hayashi writes a closed interval while accepting only for
`|t_j| < t_{α/2}`; the boundary has probability zero.) -/
theorem eq_1_4_6 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | olsCoef X (X *ᵥ β + ofLp (ε ω)) j -
          Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) *
            quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2) < β j ∧
        β j < olsCoef X (X *ᵥ β + ofLp (ε ω)) j +
          Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) *
            quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)} = 1 - α := by
  rw [← (normal_t_size hσ hε X hX hnk β j hα0 hα1).2]
  apply measureReal_congr
  have hpos := (normal_q_chiSq hσ hε X hX hnk β).ae_iff (p := fun x => 0 < x)
    (measurableSet_Ioi.mem)
  have hae : ∀ᵐ ω ∂P, 0 < olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ
      olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2 := hpos.mpr (chisq_ae_pos _)
  refine Filter.eventuallyEqSet_iff.mpr (hae.mono fun ω hω => ?_)
  set c := quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α / 2)
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k :=
    sub_pos.mpr (by exact_mod_cast hnk)
  have hSE : 0 < Real.sqrt (olsS2 X (X *ᵥ β + ofLp (ε ω)) * (Xᵀ * X)⁻¹ j j) := by
    apply Real.sqrt_pos.mpr
    rw [normal_s2_eq hσ]
    exact mul_pos (div_pos (mul_pos (pow_pos hσ 2) hω) hd)
      ((alg_gram_posDef_iff X).mpr hX).inv.diag_pos
  simp only [Set.mem_ofPred_eq, tRatio]
  rw [lt_div_iff₀ hSE, div_lt_iff₀ hSE]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `(cW)⁻¹ = c⁻¹W⁻¹` for `c ≠ 0` and `W` nonsingular. -/
theorem normal_inv_smul {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℝ}
    (hW : W.det ≠ 0) {c : ℝ} (hc : c ≠ 0) : (c • W)⁻¹ = c⁻¹ • W⁻¹ := by
  apply inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW), smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- **Proposition 1.4** (Hayashi, pp. 40–41, distribution of the `F`-ratio): under Assumptions
1.1–1.5 (for a fixed `X` of full column rank, `n > K`) and `H₀ : Rβ = r` with `R` (`#r × K`) of
full row rank, the `F`-ratio (1.4.9) is distributed as `F(#r, n − K)`. -/
theorem prop_1_4 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {P : Measure Ω} {σ : ℝ}
    (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (r : q → ℝ) (β : k → ℝ) (hH0 : R *ᵥ β = r) :
    HasLaw (fun ω => fWald X (X *ᵥ β + ofLp (ε ω)) R r)
      (fDist (Fintype.card q) (Fintype.card n - Fintype.card k)) P := by
  set m := Fintype.card n - Fintype.card k with hm
  have hmR : ((m : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k := by
    rw [hm, Nat.cast_sub hnk.le]
  set A := (Xᵀ * X)⁻¹ * Xᵀ with hA
  set W := R * (Xᵀ * X)⁻¹ * Rᵀ with hWdef
  have hWpd : W.PosDef := review_1_4_3 X hX R hR
  have hWd : W.det ≠ 0 := hWpd.det_pos.ne'
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hS : (σ ^ 2 • W).PosDef := hWpd.smul (pow_pos hσ 2)
  have hRA : (R * A) * (R * A)ᵀ = W := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A, moments_A_At X hX, hWdef,
      Matrix.mul_assoc]
  have hv := normal_linear hε (R * A)
  rw [hRA] at hv
  have hw := gq_mahalanobis hS hv
  simp only [sub_zero] at hw
  have hRAM : (R * A) * annMat X = 0 := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, idem_transpose_mul_annMat X hX, Matrix.mul_zero,
      Matrix.mul_zero]
  have hI := (normal_indep hσ hε X hX (R * A) hRAM).comp
    (φ := fun u => u ⬝ᵥ ((σ ^ 2 • W)⁻¹ *ᵥ u)) (ψ := fun x => x / σ ^ 2) (by fun_prop) (by fun_prop)
  have hq : HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) / σ ^ 2) (chiSq m) P := by
    refine (normal_q_chiSq hσ hε X hX hnk β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [(eq_1_2_12 X hX β _).2]
  have hw' : HasLaw (fun ω => ((R * A) *ᵥ ofLp (ε ω)) ⬝ᵥ ((σ ^ 2 • W)⁻¹ *ᵥ
      ((R * A) *ᵥ ofLp (ε ω)))) (chiSq (Fintype.card q)) P := by
    refine hw.congr (ae_of_all _ fun ω => ?_)
    simp
  have hF := tf_hasLaw_fDist Fintype.card_pos hw' hq hI
  refine hF.congr (ae_of_all _ fun ω => ?_)
  simp only
  have hee : olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) =
      ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) := (eq_1_2_12 X hX β _).2
  have hRb : R *ᵥ olsCoef X (X *ᵥ β + ofLp (ε ω)) - r = (R * A) *ᵥ ofLp (ε ω) := by
    rw [← hH0, ← mulVec_sub, eq_1_2_14 X hX, mulVec_mulVec, mulVec_mulVec, hA, Matrix.mul_assoc]
  set Q := ofLp (ε ω) ⬝ᵥ (annMat X *ᵥ ofLp (ε ω)) with hQ
  set u := (R * A) *ᵥ ofLp (ε ω) with hu
  rw [fWald, hRb, olsS2, hee, ← hmR, normal_inv_smul hWd hσ2, Matrix.mul_smul,
    Matrix.smul_mul]
  rw [show R * (Xᵀ * X)⁻¹ * Rᵀ = W from rfl]
  have hm0 : (m : ℝ) ≠ 0 := by
    rw [hmR]; exact sub_ne_zero.mpr (by exact_mod_cast hnk.ne')
  rcases eq_or_ne Q 0 with h0 | h0
  · simp [h0]
  · rw [normal_inv_smul hWd (div_ne_zero h0 hm0)]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp

/-- Hayashi, p. 42, the decision rule of the `F`-test: rejecting `H₀ : Rβ = r` when `F` exceeds
`F_α(#r, n − K) = q_{1−α}` has size `α`. -/
theorem normal_F_size {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (β : k → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (fDist (Fintype.card q) (Fintype.card n - Fintype.card k))) (1 - α) <
      fWald X (X *ᵥ β + ofLp (ε ω)) R (R *ᵥ β)} = α :=
  cv_fDist_critical Fintype.card_pos (by omega)
    (prop_1_4 hσ hε X hX hnk R hR (R *ᵥ β) β rfl) hα0 hα1

/-- Hayashi, Review Question 1.4.4, p. 46 (one-tailed `t`-test): rejecting `H₀ : β_j = β̄_j` in
favour of `β_j > β̄_j` when `t_j > t_α(n − K) = q_{1−α}` has size `α`. -/
theorem review_1_4_4 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {ω | quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α) <
      tRatio X (X *ᵥ β + ofLp (ε ω)) j (β j)} = α := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have := tf_studentT_isProbabilityMeasure hm
  rw [(prop_1_3 hσ hε X hX hnk β j (β j) rfl).measureReal_eq
    (p := fun x => quantile (cdf (studentT (Fintype.card n - Fintype.card k))) (1 - α) < x)
    measurableSet_Ioi]
  exact quantile_upper_tail _ (tf_studentT_singleton hm) hα0 hα1

/-- Hayashi, Review Question 1.4.7, p. 46: under Assumptions 1.1–1.5,
`Var(s²) = 2σ⁴/(n − K)`. -/
theorem review_1_4_7 {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] =
      2 * σ ^ 4 / ((Fintype.card n : ℝ) - Fintype.card k) := by
  have hm : 0 < Fintype.card n - Fintype.card k := by omega
  have hmR : ((Fintype.card n - Fintype.card k : ℕ) : ℝ) = (Fintype.card n : ℝ) - Fintype.card k :=
    by rw [Nat.cast_sub hnk.le]
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := by rw [← hmR]; exact_mod_cast hm.ne'
  have hq := normal_q_chiSq hσ hε X hX hnk β
  have hs : (fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω))) = fun ω =>
      σ ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k) * (olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ
        olsResid X (X *ᵥ β + ofLp (ε ω)) / σ ^ 2) := by
    funext ω; rw [normal_s2_eq hσ]; ring
  rw [hs, variance_const_mul, hq.variance_eq, (chisq_mean_variance hm).2, hmR]
  field_simp

/-- Hayashi, p. 38: the two-sided `p`-value `p = 2·Prob(t > |t_j|)` of a `t(m)` statistic. -/
noncomputable def pValueT (m : ℕ) (x : ℝ) : ℝ := 2 * (1 - cdf (studentT m) |x|)

/-- Hayashi, p. 39, the `p`-value rule: `p > α` exactly when `|t_j| < t_{α/2}(m)`, so the
`p`-value rule (accept iff `p > α`) and the critical-value rule (accept iff
`|t_j| < t_{α/2}`) coincide. -/
theorem normal_pvalue_iff {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    α < pValueT m x ↔ |x| < quantile (cdf (studentT m)) (1 - α / 2) := by
  have := tf_studentT_isProbabilityMeasure hm
  have hc := (cv_studentT_quantile hm (by linarith : 0 < 1 - α / 2)
    (by linarith : 1 - α / 2 < 1)).1
  rw [pValueT]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := monotone_cdf (studentT m) hle
    linarith
  · intro h
    have := cv_studentT_cdf_lt hm h
    linarith

/-- Hayashi, (1.4.7), p. 39: for `T ~ t(m)`, `Prob(−|t_j| < T < |t_j|) = 1 − p`. -/
theorem eq_1_4_7 {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (studentT m).real (Set.Ioo (-|x|) |x|) = 1 - pValueT m x := by
  have := tf_studentT_isProbabilityMeasure hm
  have hneg := quantile_cdf_neg (studentT m) (tf_studentT_singleton hm) (tf_studentT_map_neg m) |x|
  have hle : -|x| ≤ |x| := by linarith [abs_nonneg x]
  rw [measureReal_congr (Ioo_ae_eq_Ioc' (tf_studentT_singleton hm |x|)), measureReal_def,
    ← measure_cdf (μ := studentT m), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ hle)), hneg, pValueT]
  ring

/-- Hayashi, Review Question 1.4.5, p. 46: `F_α(1, m) = (t_{α/2}(m))²`, i.e. the upper-`α`
critical value of `F(1, m)` is the square of the two-sided critical value of `t(m)` (from
`t(m)² ~ F(1, m)`, F3's `tf_studentT_sq`). -/
theorem review_1_4_5 {m : ℕ} (hm : 0 < m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    quantile (cdf (fDist 1 m)) (1 - α) = quantile (cdf (studentT m)) (1 - α / 2) ^ 2 := by
  have := tf_studentT_isProbabilityMeasure hm
  have := tf_fDist_isProbabilityMeasure one_pos hm
  set c := quantile (cdf (studentT m)) (1 - α / 2) with hcdef
  have hcrit := cv_studentT_critical hm (HasLaw.id (μ := studentT m)) hα0 hα1
  have hc : 0 < c := hcrit.1
  have hIoo : (studentT m).real (Set.Ioo (-c) c) = 1 - α := hcrit.2.2
  have hcdf : cdf (fDist 1 m) (c ^ 2) = 1 - α := by
    rw [cdf_eq_real, ← tf_studentT_sq m, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Set.Iic (c ^ 2) = Set.Icc (-c) c := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
      rw [sq_le_sq, abs_of_pos hc, abs_le]
    rw [hpre, ← measureReal_congr (Ioo_ae_eq_Icc' (tf_studentT_singleton hm _)
      (tf_studentT_singleton hm _)), hIoo]
  exact ((cv_fDist_quantile one_pos hm (by linarith) (by linarith)).2 _ hcdf).symm

/-- Hayashi, p. 42, the `p`-value form of the `F`-test: with `p = Prob(F(m₁, m₂) > F)`,
`p > α` exactly when `F < F_α(m₁, m₂)`, so the two decision rules coincide. -/
theorem normal_pvalueF_iff {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (x : ℝ) :
    α < 1 - cdf (fDist m₁ m₂) x ↔ x < quantile (cdf (fDist m₁ m₂)) (1 - α) := by
  have := tf_fDist_isProbabilityMeasure h₁ h₂
  have hc := (cv_fDist_quantile h₁ h₂ (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1)).1
  set c := quantile (cdf (fDist m₁ m₂)) (1 - α) with hcdef
  have hcpos : 0 < c := by
    by_contra hle
    push Not at hle
    rw [cv_cdf_nonpos _ (cv_fDist_ae_pos h₁ h₂) hle] at hc
    linarith
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := monotone_cdf (fDist m₁ m₂) hle
    linarith
  · intro h
    have := cv_fDist_cdf_lt h₁ h₂ hcpos h
    linarith

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Maximum likelihood for the normal linear regression

Hayashi, *Econometrics* (2000), §1.5, pp. 47–54: the log likelihood (1.5.5), the concentrated log
likelihood (1.5.6), Proposition 1.5, the maximised likelihood (1.5.8), the score and Hessian
(1.5.13)–(1.5.14), the `F` test as a likelihood ratio test (1.5.17)–(1.5.19), and Review Questions
1.5.2 (separability), 1.5.3 and 1.5.5. The probabilistic parts (information matrix, Cramér–Rao,
Proposition 1.6) are in `CramerRao`.

Proved:
* `log L(β̃, γ̃) = −(n/2)log(2π) − (n/2)log γ̃ − SSR(β̃)/(2γ̃)` (`logLik`); for every `γ̃ > 0` it
  is maximised over `β̃` by `b` (the concentrated log likelihood (1.5.6), `eq_1_5_6`);
* **Proposition 1.5**: the unique maximiser is `(b, SSR/n)`, and `SSR/n = (n − K)s²/n` (1.5.7)
  (`prop_1_5`, `eq_1_5_7`); the maximised log likelihood and likelihood (1.5.8) (`eq_1_5_8`);
* concentrating `σ̃²` first (Review Question 1.5.3, `review_1_5_3`);
* the score (1.5.13) and the second derivatives (1.5.14) as directional derivatives, and the
  likelihood equations solved by the ML estimator (Review Question 1.5.5, `review_1_5_5`);
* the maximised restricted likelihood (1.5.17), the likelihood ratio (1.5.18) and
  `F = ((n − K)/#r)(λ^{2/n} − 1)` (1.5.19), a strictly increasing function of `λ`
  (`eq_1_5_17`, `eq_1_5_19`, `ml_F_strictMono`);
* separability of the joint likelihood (Review Question 1.5.2, `review_1_5_2_sep`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Real

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hayashi, (1.5.5), p. 48: the normal log likelihood
`log L(β̃, γ̃) = −(n/2)log(2π) − (n/2)log γ̃ − (y − Xβ̃)'(y − Xβ̃)/(2γ̃)`, `γ̃ = σ̃²`. -/
noncomputable def logLik (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) (γ : ℝ) : ℝ :=
  -(Fintype.card n / 2) * Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log γ -
    ssr X y β / (2 * γ)

/-- The concentrated log likelihood in `γ̃` with `SSR = S`:
`−(n/2)log(2π) − (n/2)log γ̃ − S/(2γ̃)`. -/
noncomputable def concLogLik (m : ℝ) (S γ : ℝ) : ℝ :=
  -(m / 2) * Real.log (2 * Real.pi) - (m / 2) * Real.log γ - S / (2 * γ)

/-- The concentrated function is maximised at `γ̃ = S/m`: for `S > 0`, `m > 0` and `γ̃ > 0`,
`concLogLik m S γ̃ ≤ concLogLik m S (S/m)`, with equality only at `γ̃ = S/m`. -/
theorem ml_conc_max {m S γ : ℝ} (hm : 0 < m) (hS : 0 < S) (hγ : 0 < γ) :
    concLogLik m S γ ≤ concLogLik m S (S / m) ∧
      (concLogLik m S γ = concLogLik m S (S / m) → γ = S / m) := by
  set t := S / (m * γ) with ht
  have htpos : 0 < t := div_pos hS (mul_pos hm hγ)
  have hdiff : concLogLik m S (S / m) - concLogLik m S γ = (m / 2) * (t - 1 - Real.log t) := by
    simp only [concLogLik, ht]
    rw [Real.log_div hS.ne' (mul_pos hm hγ).ne', Real.log_mul hm.ne' hγ.ne',
      Real.log_div hS.ne' hm.ne']
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos htpos
  refine ⟨by nlinarith, fun heq => ?_⟩
  have h0 : t - 1 - Real.log t = 0 := by
    have : (m / 2) * (t - 1 - Real.log t) = 0 := by rw [← hdiff, heq, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have ht1 : t = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos htpos hne
    linarith
  rw [ht, div_eq_one_iff_eq (mul_pos hm hγ).ne'] at ht1
  field_simp
  linarith

omit [DecidableEq k] in
/-- `log L(β̃, γ̃) = concLogLik n SSR(β̃) γ̃`. -/
theorem ml_logLik_eq (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) (γ : ℝ) :
    logLik X y β γ = concLogLik (Fintype.card n) (ssr X y β) γ := rfl

/-- Hayashi, (1.5.6), p. 49: for every `γ̃ > 0` the log likelihood is maximised over `β̃` by the OLS
estimator, and the concentrated log likelihood is
`−(n/2)log(2π) − (n/2)log γ̃ − e'e/(2γ̃)`. -/
theorem eq_1_5_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (β : k → ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    logLik X y β γ ≤ logLik X y (olsCoef X y) γ ∧
      logLik X y (olsCoef X y) γ = -(Fintype.card n / 2) * Real.log (2 * Real.pi) -
        (Fintype.card n / 2) * Real.log γ - olsResid X y ⬝ᵥ olsResid X y / (2 * γ) := by
  refine ⟨?_, rfl⟩
  have h := (eq_1_2_1 X hX y β).2
  simp only [logLik]
  have : ssr X y (olsCoef X y) / (2 * γ) ≤ ssr X y β / (2 * γ) :=
    div_le_div_of_nonneg_right h (by positivity)
  linarith

/-- **Proposition 1.5** (Hayashi, p. 49): if `SSR = e'e > 0`, the ML estimator of `(β, σ²)` is
`(b, SSR/n)`: it maximises `log L` over `β̃` and `γ̃ > 0`, and it is the unique maximiser. -/
theorem prop_1_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (∀ β γ, 0 < γ →
      logLik X y β γ ≤ logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) ∧
    (∀ β γ, 0 < γ →
      logLik X y β γ = logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) →
      β = olsCoef X y ∧ γ = olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hSb : ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y := rfl
  refine ⟨fun β γ hγ => ?_, fun β γ hγ heq => ?_⟩
  · have h1 := (eq_1_5_6 X hX y β hγ).1
    have h2 := (ml_conc_max hm hS hγ).1
    exact h1.trans (by rw [ml_logLik_eq, ml_logLik_eq, hSb]; exact h2)
  · set S := olsResid X y ⬝ᵥ olsResid X y with hSdef
    have hc1 := (eq_1_5_6 X hX y β hγ).1
    have hc2 : logLik X y (olsCoef X y) γ ≤ logLik X y (olsCoef X y) (S / Fintype.card n) := by
      rw [ml_logLik_eq, ml_logLik_eq, hSb]; exact (ml_conc_max hm hS hγ).1
    have he2 : logLik X y (olsCoef X y) γ = logLik X y (olsCoef X y) (S / Fintype.card n) :=
      le_antisymm hc2 (by rw [← heq]; exact hc1)
    have hγeq : γ = S / Fintype.card n := by
      refine (ml_conc_max hm hS hγ).2 ?_
      rw [ml_logLik_eq, ml_logLik_eq, hSb] at he2
      exact he2
    have he1 : logLik X y β γ = logLik X y (olsCoef X y) γ := heq.trans he2.symm
    have hssr : ssr X y β = ssr X y (olsCoef X y) := by
      simp only [logLik] at he1
      have h2γ : (2 * γ) ≠ 0 := by positivity
      field_simp at he1
      linarith
    exact ⟨alg_ols_unique_min X hX y β hssr.le, hγeq⟩

/-- Hayashi, (1.5.7), p. 49: the ML estimator of `σ²` is `e'e/n = SSR/n = ((n − K)/n)s²`. -/
theorem eq_1_5_7 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hnk : (Fintype.card k : ℝ) ≠ Fintype.card n) :
    olsResid X y ⬝ᵥ olsResid X y / Fintype.card n =
      ((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card n * olsS2 X y := by
  have hd : (Fintype.card n : ℝ) - Fintype.card k ≠ 0 := sub_ne_zero.mpr (Ne.symm hnk)
  rw [olsS2]
  field_simp

/-- Hayashi, (1.5.8), p. 49: the maximised log likelihood is
`−(n/2)log(2π/n) − n/2 − (n/2)log(SSR)`, and the maximised likelihood is
`(2π/n)^{−n/2}·exp(−n/2)·SSR^{−n/2}`. -/
theorem eq_1_5_8 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) =
        -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
          (Fintype.card n / 2) * Real.log (olsResid X y ⬝ᵥ olsResid X y) ∧
      Real.exp (logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) =
        (2 * Real.pi / Fintype.card n) ^ (-(Fintype.card n : ℝ) / 2) *
          Real.exp (-(Fintype.card n : ℝ) / 2) *
          (olsResid X y ⬝ᵥ olsResid X y) ^ (-(Fintype.card n : ℝ) / 2) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set S := olsResid X y ⬝ᵥ olsResid X y with hSdef
  have h1 : logLik X y (olsCoef X y) (S / Fintype.card n) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
        (Fintype.card n / 2) * Real.log S := by
    rw [logLik, show ssr X y (olsCoef X y) = S from rfl,
      Real.log_div hS.ne' hm.ne', Real.log_div (by positivity) hm.ne']
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hS, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

omit [DecidableEq k] in
/-- Hayashi, Review Question 1.5.3, p. 54: concentrating `γ̃ = σ̃²` first, for `SSR(β̃) > 0` the
log likelihood is maximised over `γ̃ > 0` at `γ̃ = SSR(β̃)/n`, and the concentrated log likelihood
is `−(n/2)[1 + log(2π)] − (n/2)log(SSR(β̃)/n)`. -/
theorem review_1_5_3 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ)
    (hS : 0 < ssr X y β) :
    (∀ γ, 0 < γ → logLik X y β γ ≤ logLik X y β (ssr X y β / Fintype.card n)) ∧
      logLik X y β (ssr X y β / Fintype.card n) =
        -(Fintype.card n / 2) * (1 + Real.log (2 * Real.pi)) -
          (Fintype.card n / 2) * Real.log (ssr X y β / Fintype.card n) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨fun γ hγ => (ml_conc_max hm hS hγ).1, ?_⟩
  rw [logLik]
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.13a), p. 51: the score with respect to `β̃` is `X'(y − Xβ̃)/γ̃` (as the derivative
of `log L` in any direction `d`). -/
theorem eq_1_5_13a (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (β + t • d) γ)
      (γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d)) 0 := by
  have h := (eq_1_2_3_grad X y β d).div_const (2 * γ) |>.const_sub
    (-(Fintype.card n / 2) * Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log γ)
  refine h.congr_deriv ?_
  rw [mulVec_sub, mulVec_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rcases eq_or_ne γ 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.13b), p. 51: the score with respect to `γ̃` is
`−n/(2γ̃) + (y − Xβ̃)'(y − Xβ̃)/(2γ̃²)`. -/
theorem eq_1_5_13b (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => logLik X y β g)
      (-(Fintype.card n / (2 * γ)) + ssr X y β / (2 * γ ^ 2)) γ := by
  have hfun : (fun g : ℝ => logLik X y β g) = fun g => -(Fintype.card n / 2) *
      Real.log (2 * Real.pi) - (Fintype.card n / 2) * Real.log g - ssr X y β / 2 * g⁻¹ := by
    funext g; simp only [logLik]; ring
  rw [hfun]
  have h := (((Real.hasDerivAt_log hγ.ne').const_mul (Fintype.card n / 2 : ℝ)).const_sub
    (-(Fintype.card n / 2) * Real.log (2 * Real.pi))).sub
    ((hasDerivAt_inv hγ.ne').const_mul (ssr X y β / 2))
  refine h.congr_deriv ?_
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.14a), p. 51: the `β̃β̃'` block of the Hessian is `−X'X/γ̃` (the derivative of the
`β`-score in direction `d'`). -/
theorem eq_1_5_14a (X : Matrix n k ℝ) (y : n → ℝ) (β d d' : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ (β + t • d'))) ⬝ᵥ d))
      (-(γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d')))) 0 := by
  have hform : ∀ t : ℝ, γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ (β + t • d'))) ⬝ᵥ d) =
      γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d) - t * (γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d'))) := by
    intro t
    simp only [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, sub_dotProduct,
      add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm d]
    ring
  simp_rw [hform]
  have := ((hasDerivAt_id (0 : ℝ)).mul_const (γ⁻¹ * (d ⬝ᵥ ((Xᵀ * X) *ᵥ d')))).const_sub
    (γ⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))
  simpa using this

omit [DecidableEq k] in
/-- Hayashi, (1.5.14b), p. 51: `∂²log L/∂γ̃² = n/(2γ̃²) − (y − Xβ̃)'(y − Xβ̃)/γ̃³`. -/
theorem eq_1_5_14b (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => -(Fintype.card n / (2 * g)) + ssr X y β / (2 * g ^ 2))
      (Fintype.card n / (2 * γ ^ 2) - ssr X y β / γ ^ 3) γ := by
  have hfun : (fun g : ℝ => -(Fintype.card n / (2 * g)) + ssr X y β / (2 * g ^ 2)) =
      fun g => -(Fintype.card n / 2 : ℝ) * g⁻¹ + ssr X y β / 2 * (g ^ 2)⁻¹ := by
    funext g; ring
  rw [hfun]
  have h := ((hasDerivAt_inv hγ.ne').const_mul (-(Fintype.card n / 2 : ℝ))).add
    (((hasDerivAt_pow 2 γ).inv (pow_ne_zero 2 hγ.ne')).const_mul (ssr X y β / 2))
  refine h.congr_deriv ?_
  field_simp
  ring

omit [DecidableEq k] in
/-- Hayashi, (1.5.14c), p. 51: `∂²log L/∂β̃∂γ̃ = −X'(y − Xβ̃)/γ̃²` (in direction `d`). -/
theorem eq_1_5_14c (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (fun g : ℝ => g⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))
      (-((γ ^ 2)⁻¹ * ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d))) γ := by
  have := (hasDerivAt_inv hγ.ne').mul_const ((Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d)
  convert this using 1
  ring

/-- Hayashi, Review Question 1.5.5, p. 54: the ML estimator `(b, SSR/n)` solves the likelihood
equations (1.5.13) = 0. -/
theorem review_1_5_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ olsCoef X y)) = 0 ∧
      -(Fintype.card n / (2 * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n))) +
        ssr X y (olsCoef X y) / (2 * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) ^ 2) = 0 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_⟩
  · rw [show y - X *ᵥ olsCoef X y = olsResid X y from rfl, (eq_1_2_3 X hX y).2, smul_zero]
  · rw [show ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y from rfl]
    field_simp
    ring

/-- Hayashi, (1.5.17), p. 52: the likelihood maximised subject to `Rβ̃ = r` is attained at the
restricted least squares estimator and `γ̃ = SSR_R/n`, with maximised log likelihood
`−(n/2)log(2π/n) − n/2 − (n/2)log(SSR_R)`. -/
theorem eq_1_5_17 [Nonempty n] {q : Type*} [Fintype q] [DecidableEq q] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ)
    (r : q → ℝ) (hS : 0 < ssr X y (rlsCoef X y R r)) :
    (∀ β γ, R *ᵥ β = r → 0 < γ → logLik X y β γ ≤
      logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n)) ∧
    logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi / Fintype.card n) - Fintype.card n / 2 -
        (Fintype.card n / 2) * Real.log (ssr X y (rlsCoef X y R r)) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set SR := ssr X y (rlsCoef X y R r) with hSR
  refine ⟨fun β γ hβ hγ => ?_, ?_⟩
  · have h1 : logLik X y β γ ≤ logLik X y (rlsCoef X y R r) γ := by
      simp only [logLik]
      have := (rls_min X hX R hW y r).2 β hβ
      have : SR / (2 * γ) ≤ ssr X y β / (2 * γ) := div_le_div_of_nonneg_right this (by positivity)
      linarith
    exact h1.trans (by rw [ml_logLik_eq, ml_logLik_eq]; exact (ml_conc_max hm hS hγ).1)
  · rw [logLik, ← hSR, Real.log_div hS.ne' hm.ne', Real.log_div (by positivity) hm.ne']
    field_simp
    ring

/-- Hayashi, (1.5.18)–(1.5.19), pp. 52–53: with `L_U`, `L_R` the maximised unrestricted and
restricted likelihoods, the likelihood ratio is `λ = L_U/L_R = (SSR_U/SSR_R)^{−n/2}`, and the
`F`-ratio (1.4.11) is `F = ((n − K)/#r)(λ^{2/n} − 1)`. -/
theorem eq_1_5_19 [Nonempty n] {q : Type*} [Fintype q] [DecidableEq q] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ)
    (r : q → ℝ) (hSU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hSR : 0 < ssr X y (rlsCoef X y R r)) :
    Real.exp (logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n)) /
        Real.exp (logLik X y (rlsCoef X y R r) (ssr X y (rlsCoef X y R r) / Fintype.card n)) =
      (olsResid X y ⬝ᵥ olsResid X y / ssr X y (rlsCoef X y R r)) ^ (-(Fintype.card n : ℝ) / 2) ∧
    fSSR X y R r = ((Fintype.card n : ℝ) - Fintype.card k) / Fintype.card q *
      (((olsResid X y ⬝ᵥ olsResid X y / ssr X y (rlsCoef X y R r)) ^
        (-(Fintype.card n : ℝ) / 2)) ^ (2 / (Fintype.card n : ℝ)) - 1) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set SU := olsResid X y ⬝ᵥ olsResid X y with hSUdef
  set SR := ssr X y (rlsCoef X y R r) with hSRdef
  have hU := (eq_1_5_8 X y hSU).1
  have hR := (eq_1_5_17 X hX R hW y r hSR).2
  constructor
  · rw [hU, hR, ← Real.exp_sub, Real.rpow_def_of_pos (div_pos hSU hSR),
      Real.log_div hSU.ne' hSR.ne']
    congr 1
    ring
  · rw [← Real.rpow_mul (div_pos hSU hSR).le,
      show -(Fintype.card n : ℝ) / 2 * (2 / Fintype.card n) = -1 by field_simp,
      Real.rpow_neg_one, inv_div, fSSR]
    rw [show ssr X y (olsCoef X y) = SU from rfl, ← hSRdef]
    rcases eq_or_ne ((Fintype.card n : ℝ) - Fintype.card k) 0 with h0 | h0
    · simp [h0]
    · field_simp

/-- Hayashi, p. 53: the `F`-ratio is a strictly increasing transformation of the likelihood ratio
`λ` (for `n > K`, `#r > 0`), so the `F`-test is the likelihood ratio test. -/
theorem ml_F_strictMono {m₁ m₂ N : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hN : 0 < N) :
    StrictMonoOn (fun lam : ℝ => m₂ / m₁ * (lam ^ (2 / N) - 1)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have := Real.rpow_lt_rpow (le_of_lt ha) hab (by positivity : (0 : ℝ) < 2 / N)
  have hc : 0 < m₂ / m₁ := div_pos h₂ h₁
  simp only
  nlinarith

/-- Hayashi, Review Question 1.5.2, p. 53 (maximising the joint likelihood): when the joint log
likelihood separates as `ℓ(θ, ψ) = ℓ₁(θ) + ℓ₂(ψ)` with no functional relation between `θ` and `ψ`,
maximising it jointly is maximising `ℓ₁` and `ℓ₂` separately; in particular the ML estimator of
`θ = (β', σ²)'` is the one of Proposition 1.5. -/
theorem review_1_5_2_sep {Θ Ψ : Type*} (ℓ₁ : Θ → ℝ) (ℓ₂ : Ψ → ℝ) (θ : Θ) (ψ : Ψ) :
    (∀ θ' ψ', ℓ₁ θ' + ℓ₂ ψ' ≤ ℓ₁ θ + ℓ₂ ψ) ↔ (∀ θ', ℓ₁ θ' ≤ ℓ₁ θ) ∧ (∀ ψ', ℓ₂ ψ' ≤ ℓ₂ ψ) := by
  constructor
  · intro h
    exact ⟨fun θ' => by linarith [h θ' ψ], fun ψ' => by linarith [h θ ψ']⟩
  · rintro ⟨h1, h2⟩ θ' ψ'
    linarith [h1 θ', h2 ψ']

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Cramér–Rao bound and the information matrix of the normal regression

Hayashi, *Econometrics* (2000), §1.5, pp. 49–53: the Cramér–Rao inequality (stated without proof
on p. 50, citing Amemiya 1985), the score having mean zero (Review Question 1.5.1), the
information matrix (1.5.15) and the information matrix equality for the regression model (Review
Question 1.5.4), the Cramér–Rao bound (1.5.16), **Proposition 1.6** (`b` is the best unbiased
estimator) and the remark that `s²` does not attain the bound `2σ⁴/n`.

The Cramér–Rao inequality is **proved** here, under explicit regularity conditions. Its core is
the covariance inequality `cramer_rao_cov`: if the score `s` has mean zero, `E[ss'] = I(θ)` is
positive definite and `E[θ̂s'] = I_m`, then `Var(θ̂) − I(θ)⁻¹ ≥ 0`. The regularity conditions of
Hayashi's statement are the interchanges of differentiation and integration that produce these
identities; `cramer_rao` states them in likelihood-ratio form (the law at `θ + te_l` has density
`f_l(t, ·)` with respect to the law at `θ`): `t ↦ ∫ f_l(t, ·)` and `t ↦ ∫ θ̂_j f_l(t, ·)` are
differentiable at `0` with derivatives `∫ s_l` and `∫ θ̂_j s_l`. For the normal regression the
regularity condition for `β` is stated directly as the interchange for `t ↦ E[β̂(X(β + te_l) + ε)]`
(`prop_1_6`); `b` satisfies it (`cr_ols_regular`), so the theorem is not vacuous.

Proved:
* covariance matrices are positive semidefinite (`cr_varMat_posSemidef`);
* `cramer_rao_cov`, `cramer_rao`, `review_1_5_1` (the score has mean zero) and a two-point
  instance in which every hypothesis holds and the bound is attained (`cr_instance`);
* for `ε ~ N(0, σ²Iₙ)`: odd functions of `ε` have mean zero (`cr_odd_integral`); the information
  matrix (1.5.15) and the information matrix equality (`eq_1_5_15`, `review_1_5_4`); its inverse
  (1.5.16) (`eq_1_5_16`);
* **Proposition 1.6**: every unbiased estimator of `β` satisfying the regularity condition has
  `Var(β̂) − Var(b) ≥ 0` (`prop_1_6`);
* the bound `2σ⁴/n` for unbiased estimators of `σ²` (`cr_sigma2_bound`, with the instance
  `ε'ε/n`, `cr_sigma2_instance`), and `Var(s²) = 2σ⁴/(n − K) > 2σ⁴/n` (`cr_s2_not_attained`).

The remark (p. 52, citing Rao 1973) that no unbiased estimator of `σ²` has variance below
`2σ⁴/(n − K)` needs completeness of the normal family (Lehmann–Scheffé) and is not formalised.
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A covariance matrix is positive semidefinite: `a'Var(u)a = Var(a'u) ≥ 0`. -/
theorem cr_varMat_posSemidef {k : Type*} [Finite k] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P) : (varMat P u).PosSemidef := by
  have := Fintype.ofFinite k
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, varMat, crossCov, of_apply]
    exact covariance_comm _ _
  · have hS : MemLp (fun ω => ∑ i, x i * u ω i) 2 P :=
      memLp_finsetSum _ fun i _ => (hu i).const_mul (x i)
    have hcov : cov[fun ω => ∑ i, x i * u ω i, fun ω => ∑ i, x i * u ω i; P] =
        ∑ i, ∑ j, x i * (x j * cov[fun ω => u ω i, fun ω => u ω j; P]) := by
      rw [covariance_fun_sum_fun_sum (X := fun i ω => x i * u ω i)
        (Y := fun i ω => x i * u ω i) (fun i => (hu i).const_mul _) (fun i => (hu i).const_mul _)]
      simp only [covariance_const_mul_left, covariance_const_mul_right]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ cov[fun ω => ∑ i, x i * u ω i, fun ω => ∑ i, x i * u ω i; P] := by
      rw [covariance_self hS.aestronglyMeasurable.aemeasurable]
      exact variance_nonneg _ _
    rw [hcov] at hnn
    simp only [star_trivial, dotProduct, mulVec, varMat, crossCov, of_apply, Finset.mul_sum]
    exact hnn.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

/-- The **Cramér–Rao inequality in covariance form** (the core of Hayashi's p. 50 statement): let
the score `s` and the estimator `θ̂` have finite second moments, with `E(s) = 0`,
`E(θ̂s') = I_m` and information `I(θ) = E(ss')` positive definite. Then
`Var(θ̂) − I(θ)⁻¹` is positive semidefinite. -/
theorem cramer_rao_cov {m : Type*} [Fintype m] [DecidableEq m] {P : Measure Ω}
    [IsProbabilityMeasure P] {T s : Ω → m → ℝ} (hT : ∀ j, MemLp (fun ω => T ω j) 2 P)
    (hs : ∀ j, MemLp (fun ω => s ω j) 2 P) (hs0 : ∀ l, ∫ ω, s ω l ∂P = 0)
    (hTs : ∀ j l, ∫ ω, T ω j * s ω l ∂P = (1 : Matrix m m ℝ) j l)
    (hJ : (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P).PosDef) :
    (varMat P T - (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P)⁻¹).PosSemidef := by
  set J := Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P with hJdef
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ.det_pos.ne'
  have hJt : Jᵀ = J := hJ.isHermitian.eq
  have hJit : J⁻¹ᵀ = J⁻¹ := by rw [transpose_nonsing_inv, hJt]
  have hVs : varMat P s = J := by
    ext i j
    simp only [varMat, crossCov, of_apply, hJdef]
    rw [covariance_eq_sub (hs i) (hs j), hs0 i, hs0 j, mul_zero, sub_zero]
    rfl
  have hCTs : crossCov P T s = 1 := by
    ext i j
    simp only [crossCov, of_apply]
    rw [covariance_eq_sub (hT i) (hs j), hs0 j, mul_zero, sub_zero, ← hTs i j]
    rfl
  have hCsT : crossCov P s T = 1 := by
    ext i j
    simp only [crossCov, of_apply]
    rw [covariance_comm]
    exact congrFun (congrFun hCTs j) i |>.trans (by simp [one_apply, eq_comm])
  have hpsd := cr_varMat_posSemidef (u := fun ω => T ω + (-J⁻¹) *ᵥ s ω) (P := P) fun j => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (hT j).add (memLp_finsetSum _ fun i _ => (hs i).const_mul _)
  rw [moments_varMat_add hT hs, hCTs, hCsT, hVs, transpose_neg, hJit] at hpsd
  convert hpsd using 1
  have e : -J⁻¹ * J * -J⁻¹ = J⁻¹ := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul _ hJu,
      Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, e]
  abel

/-- Hayashi, Review Question 1.5.1, p. 53 (use of regularity conditions): along a direction in
the parameter space, let `f t` be the density of the model at `θ + t·e` (with respect to a fixed
measure `ν`), positive at `t = 0`, differentiable in `t` with derivative `∂f`, integrating to one
for every `t`, and let differentiation and integration be interchangeable at `0`. Then the score
`∂ log f/∂t = ∂f/f` has expectation zero: `∫ (∂f/f)·f dν = 0`. -/
theorem review_1_5_1 {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (f : ℝ → Z → ℝ)
    (df : Z → ℝ) (hpos : ∀ z, 0 < f 0 z) (hf : ∀ z, HasDerivAt (fun t => f t z) (df z) 0)
    (hdens : ∀ t, ∫ z, f t z ∂ν = 1)
    (hint : HasDerivAt (fun t => ∫ z, f t z ∂ν) (∫ z, df z ∂ν) 0) :
    (∀ z, HasDerivAt (fun t => Real.log (f t z)) (df z / f 0 z) 0) ∧
      ∫ z, df z / f 0 z * f 0 z ∂ν = 0 := by
  refine ⟨fun z => (hf z).log (hpos z).ne', ?_⟩
  have h1 : (fun z => df z / f 0 z * f 0 z) = df := funext fun z => by
    rw [div_mul_cancel₀ _ (hpos z).ne']
  have hc : HasDerivAt (fun t => ∫ z, f t z ∂ν) 0 0 := by
    simp_rw [hdens]; exact hasDerivAt_const _ _
  rw [h1]
  exact hint.unique hc

/-- The **Cramér–Rao inequality** (Hayashi, p. 50, stated there without proof), proved under
explicit regularity conditions. Let `P` be the law of the data at the true parameter `θ ∈ ℝᵐ` and,
for each coordinate direction `l`, let `f l t` be the density (likelihood ratio) of the law at
`θ + t·e_l` with respect to `P`, so `∫ f l t dP = 1`. The score is `s_l = ∂f l t/∂t` at `t = 0`.
Regularity: `t ↦ ∫ f l t dP` and `t ↦ ∫ θ̂_j f l t dP` are differentiable at `0` with
derivatives `∫ s_l dP` and `∫ θ̂_j s_l dP` (interchange of `∂` and `∫`). If `θ̂` is unbiased,
`∫ θ̂_j f l t dP = θ_j + t·δ_jl`, and the information `I(θ) = E(ss')` is positive definite, then
`Var(θ̂) ≥ I(θ)⁻¹`. -/
theorem cramer_rao {m : Type*} [Fintype m] [DecidableEq m] {P : Measure Ω}
    [IsProbabilityMeasure P] (θ : m → ℝ) (T : Ω → m → ℝ) (f : m → ℝ → Ω → ℝ) (s : Ω → m → ℝ)
    (hT : ∀ j, MemLp (fun ω => T ω j) 2 P) (hs : ∀ j, MemLp (fun ω => s ω j) 2 P)
    (hdens : ∀ l t, ∫ ω, f l t ω ∂P = 1)
    (hunb : ∀ j l t, ∫ ω, T ω j * f l t ω ∂P = θ j + t * (1 : Matrix m m ℝ) j l)
    (hreg1 : ∀ l, HasDerivAt (fun t => ∫ ω, f l t ω ∂P) (∫ ω, s ω l ∂P) 0)
    (hreg2 : ∀ j l, HasDerivAt (fun t => ∫ ω, T ω j * f l t ω ∂P) (∫ ω, T ω j * s ω l ∂P) 0)
    (hJ : (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P).PosDef) :
    (varMat P T - (Matrix.of fun i j => ∫ ω, s ω i * s ω j ∂P)⁻¹).PosSemidef := by
  refine cramer_rao_cov hT hs (fun l => ?_) (fun j l => ?_) hJ
  · have hc : HasDerivAt (fun t => ∫ ω, f l t ω ∂P) 0 0 := by
      simp_rw [hdens]; exact hasDerivAt_const _ _
    exact (hreg1 l).unique hc
  · have hc : HasDerivAt (fun t => ∫ ω, T ω j * f l t ω ∂P) ((1 : Matrix m m ℝ) j l) 0 := by
      simp_rw [hunb]
      exact ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _ |>.congr_deriv (by simp)
    exact (hreg2 j l).unique hc

/-- The clamp `max (min z 1) (−1)`, equal to `z` at `z = ±1`. -/
noncomputable def crClamp (z : ℝ) : ℝ := max (min z 1) (-1)

/-- The clamp is measurable and bounded by `1`. -/
theorem cr_clamp_props : Measurable crClamp ∧ ∀ z, |crClamp z| ≤ 1 := by
  refine ⟨by unfold crClamp; fun_prop, fun z => ?_⟩
  rw [abs_le]
  unfold crClamp
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by norm_num)

/-- Bounded measurable functions are square integrable for the two-point law. -/
theorem cr_twoPoint_memLp {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ z, |g z| ≤ C) :
    MemLp g 2 glsTwoPoint := by
  have := (gls_ex7b_printed_false).1
  exact MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun z => by simpa using hC z)

/-- **Non-vacuity of the Cramér–Rao theorem**: the Bernoulli model `P_θ(Y = 1) = θ` at
`θ = 1/2`, written on the two-point law of `±1` (`Y = 1` at `z = 1`), with likelihood ratios
`f(t, z) = 1 + 2tz`, score `s = 2z`, information `4`, and the unbiased estimator
`θ̂ = (1 + z)/2`, satisfies every hypothesis of `cramer_rao`, and attains the bound:
`Var(θ̂) = 1/4 = I(θ)⁻¹`. The same density family satisfies the hypotheses of Review
Question 1.5.1. -/
theorem cr_instance :
    IsProbabilityMeasure glsTwoPoint ∧
    (∀ t, ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1) ∧
    (∀ t, ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1 / 2 + t * 1) ∧
    HasDerivAt (fun t => ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint)
      (∫ z, 2 * crClamp z ∂glsTwoPoint) 0 ∧
    HasDerivAt (fun t => ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint)
      (∫ z, (1 + crClamp z) / 2 * (2 * crClamp z) ∂glsTwoPoint) 0 ∧
    ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint = 4 ∧
    Var[fun z => (1 + crClamp z) / 2; glsTwoPoint] = 4⁻¹ := by
  have h1 : crClamp 1 = 1 := by norm_num [crClamp]
  have h2 : crClamp (-1) = -1 := by norm_num [crClamp]
  have hd : ∀ t, ∫ z, (1 + t * (2 * crClamp z)) ∂glsTwoPoint = 1 := fun t => by
    rw [gls_twoPoint_integral, h1, h2]; ring
  have hu : ∀ t, ∫ z, (1 + crClamp z) / 2 * (1 + t * (2 * crClamp z)) ∂glsTwoPoint =
      1 / 2 + t * 1 := fun t => by rw [gls_twoPoint_integral, h1, h2]; ring
  refine ⟨(gls_ex7b_printed_false).1, hd, hu, ?_, ?_, ?_, ?_⟩
  · simp_rw [hd]
    rw [gls_twoPoint_integral, h1, h2]
    convert hasDerivAt_const (0 : ℝ) (1 : ℝ) using 1
    norm_num
  · simp_rw [hu]
    rw [gls_twoPoint_integral, h1, h2]
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (1 / 2 : ℝ) using 1
    all_goals norm_num
  · rw [gls_twoPoint_integral, h1, h2]; norm_num
  · have := (gls_ex7b_printed_false).1
    rw [variance_eq_integral (by unfold crClamp; fun_prop), gls_twoPoint_integral,
      gls_twoPoint_integral, h1, h2]
    norm_num

/-- `cramer_rao` applied to the two-point Bernoulli instance (`m = Unit`): all its hypotheses hold
(so the theorem is not vacuous). -/
theorem cr_instance_apply :
    Matrix.PosSemidef (varMat glsTwoPoint (fun z (_ : Unit) => (1 + crClamp z) / 2) -
      (Matrix.of fun (_ _ : Unit) => ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint)⁻¹) := by
  have := (gls_ex7b_printed_false).1
  obtain ⟨hmeas, hbd⟩ := cr_clamp_props
  obtain ⟨-, hd, hu, hr1, hr2, hJ4, -⟩ := cr_instance
  refine cramer_rao (θ := fun _ => 1 / 2) (f := fun _ t z => 1 + t * (2 * crClamp z))
    (s := fun z _ => 2 * crClamp z) _ (fun _ => ?_) (fun _ => ?_) (fun _ t => hd t)
    (fun _ _ t => by simpa [one_apply] using hu t) (fun _ => hr1) (fun _ _ => hr2) ?_
  · exact cr_twoPoint_memLp ((hmeas.const_add 1).div_const 2) 1 fun z => by
      have := hbd z; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  · exact cr_twoPoint_memLp (hmeas.const_mul 2) 2 fun z => by
      have := hbd z; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  · have : (Matrix.of fun (_ _ : Unit) => ∫ z, (2 * crClamp z) * (2 * crClamp z) ∂glsTwoPoint) =
        (4 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
      ext i j; simp [hJ4]
    rw [this]
    exact PosDef.one.smul (by norm_num)

/-! ### The normal regression model -/

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Under Assumption 1.5 for a fixed `X` (`ε ~ N(0, σ²Iₙ)`, `σ > 0`), the error satisfies
Assumptions 1.2 and 1.4 (`ErrorMoments` with `V = I`), (1.4.1). -/
theorem cr_errorMoments {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    ErrorMoments n P (fun ω => ofLp (ε ω)) (σ ^ 2) 1 := by
  have hG := moments_gaussian (pow_pos hσ 2) (PosDef.one (n := n))
  refine ⟨fun i => ?_, fun i => ?_, ?_, pow_pos hσ 2, PosDef.one⟩
  · exact hε.memLp_comp (hG.memLp i)
  · have h := hε.integral_comp (f := fun x : EuclideanSpace ℝ n => x i)
      (Continuous.aestronglyMeasurable (by fun_prop))
    rw [← hG.mean_zero i]
    exact h
  · ext i j
    have h := hε.covariance_fun_comp (f := fun x : EuclideanSpace ℝ n => x i)
      (g := fun x : EuclideanSpace ℝ n => x j) (by fun_prop) (by fun_prop)
    have h2 := congrFun (congrFun hG.var_eq i) j
    simp only [varMat, crossCov, of_apply] at h2 ⊢
    rw [← h2]
    exact h

/-- `E[(a'ε)(c'ε)] = σ²·a'c` under Assumptions 1.2 and 1.4. -/
theorem cr_E_dot_dot {P : Measure Ω} [IsProbabilityMeasure P] {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 1) (a c : n → ℝ) :
    ∫ ω, (a ⬝ᵥ ε ω) * (c ⬝ᵥ ε ω) ∂P = σ2 * (a ⬝ᵥ c) := by
  have h := moments_quadForm hε (vecMulVec a c)
  have e : ∀ v : n → ℝ, v ⬝ᵥ (vecMulVec a c *ᵥ v) = (a ⬝ᵥ v) * (c ⬝ᵥ v) := fun v => by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Matrix.mul_one, trace, diag, vecMulVec_apply] at h
  rw [h]
  rfl

/-- Odd functions of a centred Gaussian vector have mean zero: if `ε ~ N(0, S)` and
`g(−x) = −g(x)`, then `E g(ε) = 0` (used for the third moments in (1.5.15)). -/
theorem cr_odd_integral {P : Measure Ω} {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {ε : Ω → EuclideanSpace ℝ n} (hε : HasLaw ε (multivariateGaussian 0 S) P)
    {g : EuclideanSpace ℝ n → ℝ} (hg : Measurable g) (hodd : ∀ x, g (-x) = -g x) :
    ∫ ω, g (ε ω) ∂P = 0 := by
  have hsym : (multivariateGaussian 0 S).map (fun x => -x) = multivariateGaussian 0 S := by
    have h := gq_affine (0 : EuclideanSpace ℝ n) hS (0 : EuclideanSpace ℝ n) (-1)
    have hf : (fun x : EuclideanSpace ℝ n => (0 : EuclideanSpace ℝ n) +
        toLp 2 ((-1 : Matrix n n ℝ) *ᵥ ofLp x)) = fun x => -x := by
      funext x; simp [Matrix.neg_mulVec]
    rw [hf] at h
    rw [h]
    simp
  have h1 := hε.integral_comp (f := g) hg.aestronglyMeasurable
  have h2 : ∫ x, g x ∂(multivariateGaussian 0 S) = -∫ x, g x ∂(multivariateGaussian 0 S) := by
    conv_lhs => rw [← hsym]
    rw [integral_map measurable_neg.aemeasurable hg.aestronglyMeasurable]
    simp_rw [hodd]
    exact integral_neg _
  have h3 : ∫ x, g x ∂(multivariateGaussian 0 S) = 0 := by linarith
  rw [← h3]
  exact h1

/-- The first two moments of `χ²(k)`: `E X = k`, `E X² = k(k + 2)`, with integrability. -/
theorem cr_chisq_moments {m : ℕ} (hm : 0 < m) :
    Integrable id (chiSq m) ∧ Integrable (fun x => x ^ 2) (chiSq m) ∧
      ∫ x, x ∂(chiSq m) = m ∧ ∫ x, x ^ 2 ∂(chiSq m) = m * (m + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := chisq_gamma_moments (a := (m : ℝ) / 2) (r := 1 / 2)
    (by positivity) (by norm_num)
  refine ⟨h1, h2, by rw [chiSq, h3]; ring, by rw [chiSq, h4]; ring⟩

/-- Hayashi, (1.5.13a), p. 51, at the true parameter (`y − Xβ = ε`, `γ = σ²`): the `β`-score
`X'ε/σ²`. -/
noncomputable def scoreBeta (X : Matrix n k ℝ) (σ : ℝ) (e : n → ℝ) : k → ℝ :=
  (σ ^ 2)⁻¹ • (Xᵀ *ᵥ e)

variable (n) in
/-- Hayashi, (1.5.13b), p. 51, at the true parameter: the `σ²`-score
`−n/(2σ²) + ε'ε/(2σ⁴)`. -/
noncomputable def scoreGamma (σ : ℝ) (e : n → ℝ) : ℝ :=
  -(Fintype.card n / (2 * σ ^ 2)) + e ⬝ᵥ e / (2 * (σ ^ 2) ^ 2)

/-- `W = ε'ε/σ² ~ χ²(n)` under Assumption 1.5. -/
theorem cr_W_chiSq [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    HasLaw (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) (chiSq (Fintype.card n)) P := by
  have h := gq_quadForm_scaled hσ hε (A := 1) isHermitian_one (Matrix.mul_one 1)
    (by rw [rank_one]; exact Fintype.card_pos)
  rw [rank_one] at h
  simpa using h

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (1.5.15), p. 51: under Assumptions 1.1–1.5 the score has mean zero and the
information matrix is block diagonal, `E(ss') = diag(X'X/σ², n/(2σ⁴))`: `E[s_β s_β'] = X'X/σ²`,
`E[s_β s_γ] = 0` (third moments of the normal vanish), `E[s_γ²] = n/(2σ⁴)`. -/
theorem eq_1_5_15 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j ∂P = 0) ∧ ∫ ω, scoreGamma n σ (ofLp (ε ω)) ∂P = 0 ∧
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * (σ ^ 2) ^ 2) := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hcol : ∀ (e : n → ℝ) j, (Xᵀ *ᵥ e) j = (fun a => X a j) ⬝ᵥ e := fun e j => rfl
  have hW := cr_W_chiSq hσ hε
  obtain ⟨hi1, hi2, he1, he2⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
  have hg : ∀ e : n → ℝ, scoreGamma n σ e =
      (e ⬝ᵥ e / σ ^ 2 - Fintype.card n) / (2 * σ ^ 2) := fun e => by
    rw [scoreGamma]; field_simp; ring
  have hEW : ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2 ∂P = Fintype.card n := by
    rw [← he1]; exact hW.integral_comp (f := id) aestronglyMeasurable_id
  have hIW : Integrable (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) P :=
    hW.integrable_comp (f := id) hi1
  refine ⟨fun j => ?_, ?_, fun j l => ?_, fun j => ?_, ?_⟩
  · simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, hcol]
    rw [integral_const_mul]
    have := congrFun (moments_meanVec_affine (fun i => (hEM.memLp i).integrable one_le_two) 0
      (Matrix.of fun (_ : Unit) a => X a j)) ()
    simp only [meanVec, zero_add] at this
    simp only [mulVec, of_apply] at this
    rw [this, show (meanVec P fun ω => ofLp (ε ω)) = 0 from funext hEM.mean_zero]
    simp
  · simp_rw [hg]
    rw [integral_div, integral_sub hIW (integrable_const _), hEW]
    simp
  · simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, hcol]
    rw [show (fun ω => (σ ^ 2)⁻¹ * ((fun a => X a j) ⬝ᵥ ofLp (ε ω)) *
        ((σ ^ 2)⁻¹ * ((fun a => X a l) ⬝ᵥ ofLp (ε ω)))) = fun ω => ((σ ^ 2)⁻¹ * (σ ^ 2)⁻¹) *
        (((fun a => X a j) ⬝ᵥ ofLp (ε ω)) * ((fun a => X a l) ⬝ᵥ ofLp (ε ω))) by
      funext ω; ring, integral_const_mul, cr_E_dot_dot hEM]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_apply, transpose_apply, dotProduct]
    field_simp
  · have hc1 : Continuous fun x : EuclideanSpace ℝ n => (Xᵀ *ᵥ ofLp x) j := by
      simp only [mulVec, dotProduct, transpose_apply]
      exact continuous_finsetSum _ fun a _ => continuous_const.mul
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
    have hc2 : Continuous fun x : EuclideanSpace ℝ n => ofLp x ⬝ᵥ ofLp x := by
      simp only [dotProduct]
      exact continuous_finsetSum _ fun a _ =>
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).mul
          ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
    have hmeas : Measurable fun x : EuclideanSpace ℝ n =>
        scoreBeta X σ (ofLp x) j * scoreGamma n σ (ofLp x) :=
      ((continuous_const.mul hc1).mul (continuous_const.add (hc2.div_const _))).measurable
    have hodd := cr_odd_integral (normal_cov_psd σ) hε
      (g := fun x => scoreBeta X σ (ofLp x) j * scoreGamma n σ (ofLp x)) hmeas (fun x => by
        simp [scoreBeta, scoreGamma, mulVec_neg])
    exact hodd
  · simp_rw [hg]
    have hφ : (fun ω => ((ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2 - Fintype.card n) /
        (2 * σ ^ 2)) ^ 2) = (fun w : ℝ => ((w - Fintype.card n) / (2 * σ ^ 2)) ^ 2) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := rfl
    rw [hφ, hW.integral_comp (by fun_prop)]
    have : (fun w : ℝ => ((w - Fintype.card n) / (2 * σ ^ 2)) ^ 2) = fun w : ℝ =>
        ((4 * (σ ^ 2) ^ 2)⁻¹ * w ^ 2 - (2 * Fintype.card n * (4 * (σ ^ 2) ^ 2)⁻¹) * id w) +
          (Fintype.card n) ^ 2 * (4 * (σ ^ 2) ^ 2)⁻¹ := by
      funext w; simp only [id]; field_simp; ring
    have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
    set c₀ : ℝ := (4 * (σ ^ 2) ^ 2)⁻¹
    have hA : Integrable (fun w : ℝ => c₀ * w ^ 2) (chiSq (Fintype.card n)) := hi2.const_mul _
    have hB : Integrable (fun w : ℝ => 2 * Fintype.card n * c₀ * id w) (chiSq (Fintype.card n)) :=
      hi1.const_mul _
    have hAB : Integrable (fun w : ℝ => c₀ * w ^ 2 - 2 * Fintype.card n * c₀ * id w)
      (chiSq (Fintype.card n)) := hA.sub hB
    rw [this, integral_add hAB (integrable_const _), integral_sub hA hB, integral_const_mul,
      integral_const_mul, he2, show ∫ a, id a ∂chiSq (Fintype.card n) = Fintype.card n from he1,
      integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, c₀]
    field_simp
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.5.4, p. 54 (the **information matrix equality** (1.5.11) for the
regression model): minus the expected Hessian (1.5.14) at the true parameter equals the
information matrix (1.5.15) block by block. -/
theorem review_1_5_4 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j l, -(-((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) =
      ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) ∧
    (∀ j, -∫ ω, -(((σ ^ 2) ^ 2)⁻¹ * (Xᵀ *ᵥ ofLp (ε ω)) j) ∂P =
      ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P) ∧
    -∫ ω, (Fintype.card n / (2 * (σ ^ 2) ^ 2) - ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / (σ ^ 2) ^ 3) ∂P =
      ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P := by
  have hP := hε.isProbabilityMeasure
  obtain ⟨hb0, -, hbb, hbg, hgg⟩ := eq_1_5_15 hσ hε X
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  refine ⟨fun j l => by rw [hbb]; simp, fun j => ?_, ?_⟩
  · rw [hbg j, integral_neg, neg_neg, integral_const_mul]
    have := hb0 j
    simp only [scoreBeta, Pi.smul_apply, smul_eq_mul] at this
    rw [integral_const_mul] at this
    have h0 : ∫ ω, (Xᵀ *ᵥ ofLp (ε ω)) j ∂P = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (inv_ne_zero hσ2)
      · exact h
    rw [h0, mul_zero]
  · have hEe : ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) ∂P = σ ^ 2 * Fintype.card n := by
      have := moments_quadForm hEM 1
      simpa using this
    have hIe : Integrable (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω)) P := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun i _ => (hEM.memLp i).integrable_mul (hEM.memLp i)
    rw [hgg, integral_sub (integrable_const _) (hIe.div_const _), integral_const, integral_div,
      hEe]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    field_simp
    ring

omit [DecidableEq n] in
/-- Hayashi, (1.5.16), p. 51: the information matrix `diag(X'X/σ², n/(2σ⁴))` (on the index set
`k ⊕ Fin 1` of `θ = (β', σ²)'`) has inverse — the Cramér–Rao bound —
`diag(σ²(X'X)⁻¹, 2σ⁴/n)`. -/
theorem eq_1_5_16 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (fromBlocks ((σ ^ 2)⁻¹ • (Xᵀ * X)) 0 0 !![(Fintype.card n : ℝ) / (2 * (σ ^ 2) ^ 2)])⁻¹ =
      fromBlocks (σ ^ 2 • (Xᵀ * X)⁻¹) 0 0 !![2 * (σ ^ 2) ^ 2 / Fintype.card n] := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), smul_smul,
    mul_inv_cancel₀ hσ2, one_smul, ← fromBlocks_one]
  congr 1
  ext i j; fin_cases i; fin_cases j
  simp [mul_apply]
  field_simp

omit [Fintype k] [DecidableEq k] in
/-- The `β`-information `E[s_β s_β'] = X'X/σ²` as a matrix. -/
theorem cr_info_beta [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (Matrix.of fun i j => ∫ ω, scoreBeta X σ (ofLp (ε ω)) i * scoreBeta X σ (ofLp (ε ω)) j ∂P) =
      (σ ^ 2)⁻¹ • (Xᵀ * X) := by
  ext i j
  exact (eq_1_5_15 hσ hε X).2.2.1 i j

/-- **Proposition 1.6** (Hayashi, p. 52, `b` is the best unbiased estimator): under Assumptions
1.1–1.5, let `β̂ = g(y)` be any (not necessarily linear) estimator with finite second moments that
is unbiased, `E[g(Xβ' + ε)] = β'` for every `β'`, and satisfies the regularity condition of the
Cramér–Rao inequality (differentiation of `β' ↦ E[g(Xβ' + ε)]` under the integral sign at `β`).
Then `Var(β̂) − Var(b)` is positive semidefinite: `b` attains the Cramér–Rao bound
`σ²(X'X)⁻¹`. -/
theorem prop_1_6 [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (g : (n → ℝ) → k → ℝ)
    (hg : ∀ j, MemLp (fun ω => g (X *ᵥ β + ofLp (ε ω)) j) 2 P)
    (hunb : ∀ β' j, ∫ ω, g (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j)
    (hreg : ∀ j l, HasDerivAt (fun t : ℝ => ∫ ω, g (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
      (∫ ω, g (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) 0) :
    (varMat P (fun ω => g (X *ᵥ β + ofLp (ε ω))) -
      varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))).PosSemidef := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  obtain ⟨hb0, -, -, -, -⟩ := eq_1_5_15 hσ hε X
  have hs : ∀ j, MemLp (fun ω => scoreBeta X σ (ofLp (ε ω)) j) 2 P := fun j => by
    simp only [scoreBeta, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, transpose_apply]
    exact (memLp_finsetSum _ fun a _ => (hEM.memLp a).const_mul _).const_mul _
  have hTs : ∀ j l, ∫ ω, g (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      (1 : Matrix k k ℝ) j l := fun j l => by
    have hc : HasDerivAt (fun t : ℝ => ∫ ω, g (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
        ((1 : Matrix k k ℝ) j l) 0 := by
      simp_rw [hunb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (β j)).congr_deriv ?_
      simp [Pi.single_apply, one_apply]
    exact (hreg j l).unique hc
  have hJ : (Matrix.of fun i j => ∫ ω, scoreBeta X σ (ofLp (ε ω)) i *
      scoreBeta X σ (ofLp (ε ω)) j ∂P).PosDef := by
    rw [cr_info_beta hσ hε X]
    exact ((alg_gram_posDef_iff X).mpr hX).smul (inv_pos.mpr (pow_pos hσ 2))
  have h := cramer_rao_cov hg hs hb0 hTs hJ
  rw [cr_info_beta hσ hε X, normal_inv_smul hX (inv_ne_zero hσ2), inv_inv] at h
  rw [prop_1_1_b X hX β hEM]
  exact h

/-- Non-vacuity of Proposition 1.6: the OLS estimator itself is unbiased and satisfies the
regularity condition (`E[b(X(β + te_l) + ε)] = β + te_l` and `E[b_j s_l] = δ_jl`). -/
theorem cr_ols_regular [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    (∀ j, MemLp (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) j) 2 P) ∧
    (∀ β' j, ∫ ω, olsCoef X (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j) ∧
    (∀ j l, HasDerivAt
      (fun t : ℝ => ∫ ω, olsCoef X (X *ᵥ (β + t • Pi.single l 1) + ofLp (ε ω)) j ∂P)
      (∫ ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P) 0) := by
  have hP := hε.isProbabilityMeasure
  have hEM := cr_errorMoments hσ hε
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hint := fun i => (hEM.memLp i).integrable one_le_two
  have hunb : ∀ β' j, ∫ ω, olsCoef X (X *ᵥ β' + ofLp (ε ω)) j ∂P = β' j := fun β' j =>
    congrFun (prop_1_1_a X hX β' hint hEM.mean_zero) j
  have hbj : ∀ j ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j =
      β j + (fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b) ⬝ᵥ ofLp (ε ω) := fun j ω => by
    have := congrFun (congrFun (moments_ols_affine X hX β (fun ω => ofLp (ε ω))) ω) j
    rw [this]
    rfl
  refine ⟨fun j => ?_, hunb, fun j l => ?_⟩
  · rw [show (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)) j) =
        fun ω => β j + (fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b) ⬝ᵥ ofLp (ε ω) from funext (hbj j)]
    generalize (Xᵀ * X)⁻¹ * Xᵀ = A
    have h := (memLp_const (β j)).add (memLp_finsetSum Finset.univ fun a _ =>
      (hEM.memLp a).const_mul (A j a))
    refine h.ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, dotProduct]
  · have hval : ∫ ω, olsCoef X (X *ᵥ β + ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
        (1 : Matrix k k ℝ) j l := by
      set a : n → ℝ := fun b => ((Xᵀ * X)⁻¹ * Xᵀ) j b with ha
      set c : n → ℝ := fun b => X b l with hc
      have hsb : ∀ ω, scoreBeta X σ (ofLp (ε ω)) l = (σ ^ 2)⁻¹ * (c ⬝ᵥ ofLp (ε ω)) :=
        fun ω => rfl
      simp_rw [hbj j, hsb]
      have hI1 : Integrable (fun ω => c ⬝ᵥ ofLp (ε ω)) P := by
        simp only [dotProduct]
        exact integrable_finsetSum _ fun b _ => (hint b).const_mul _
      have hI2 : Integrable (fun ω => (a ⬝ᵥ ofLp (ε ω)) * (c ⬝ᵥ ofLp (ε ω))) P := by
        simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun d _ => by
          have := ((hEM.memLp b).integrable_mul (hEM.memLp d)).const_mul (c b * a d)
          simpa [mul_comm, mul_left_comm, mul_assoc] using this
      have hE0 : ∫ ω, c ⬝ᵥ ofLp (ε ω) ∂P = 0 := by
        simp only [dotProduct]
        rw [integral_finsetSum _ fun b _ => (hint b).const_mul _]
        simp [integral_const_mul, hEM.mean_zero]
      have hsplit : (fun ω => (β j + a ⬝ᵥ ofLp (ε ω)) * ((σ ^ 2)⁻¹ * (c ⬝ᵥ ofLp (ε ω)))) =
          fun ω => (σ ^ 2)⁻¹ * (β j * (c ⬝ᵥ ofLp (ε ω)) +
            (a ⬝ᵥ ofLp (ε ω)) * (c ⬝ᵥ ofLp (ε ω))) := funext fun ω => by ring
      rw [hsplit, integral_const_mul, integral_add (hI1.const_mul _) hI2, integral_const_mul,
        hE0, cr_E_dot_dot hEM, mul_zero, zero_add]
      have hAX : ((Xᵀ * X)⁻¹ * Xᵀ) * X = 1 := by
        rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)]
      have : a ⬝ᵥ c = (((Xᵀ * X)⁻¹ * Xᵀ) * X) j l := rfl
      rw [this, hAX]
      field_simp
    rw [hval]
    simp_rw [hunb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (β j)).congr_deriv ?_
    simp [Pi.single_apply, one_apply]

/-- `prop_1_6` applied to the OLS estimator: its hypotheses hold (non-vacuity). -/
theorem cr_prop_1_6_instance [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) :
    (varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω))) -
      varMat P (fun ω => olsCoef X (X *ᵥ β + ofLp (ε ω)))).PosSemidef :=
  let h := cr_ols_regular hσ hε X hX β
  prop_1_6 hσ hε X hX β (olsCoef X) h.1 h.2.1 h.2.2

/-- The Cramér–Rao bound for `σ²` (Hayashi, (1.5.16) and p. 52): under Assumptions 1.1–1.5, any
`T` with finite variance satisfying the regularity identity `E[T·s_γ] = 1` (the derivative of
`E_{σ²}(T) = σ²` under the integral sign) has `Var(T) ≥ 2σ⁴/n`. -/
theorem cr_sigma2_bound [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) {T : Ω → ℝ}
    (hT : MemLp T 2 P) (hTs : ∫ ω, T ω * scoreGamma n σ (ofLp (ε ω)) ∂P = 1) :
    2 * (σ ^ 2) ^ 2 / Fintype.card n ≤ Var[T; P] := by
  have hP := hε.isProbabilityMeasure
  obtain ⟨-, hg0, -, -, hgg⟩ := eq_1_5_15 hσ hε (0 : Matrix n Unit ℝ)
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hW := cr_W_chiSq hσ hε
  have hsγ : MemLp (fun ω => scoreGamma n σ (ofLp (ε ω))) 2 P := by
    obtain ⟨-, hi2, -, -⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
    have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
    have hWm : MemLp (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) 2 P :=
      hW.memLp_comp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hi2)
    refine ((memLp_const (-(Fintype.card n / (2 * σ ^ 2) : ℝ))).add
      (hWm.const_mul (σ ^ 2 / (2 * (σ ^ 2) ^ 2)))).ae_eq (ae_of_all _ fun ω => ?_)
    simp only [scoreGamma, Pi.add_apply]
    field_simp
  have h := cramer_rao_cov (m := Unit) (T := fun ω _ => T ω)
    (s := fun ω _ => scoreGamma n σ (ofLp (ε ω))) (fun _ => hT) (fun _ => hsγ) (fun _ => hg0)
    (fun _ _ => by simpa using hTs) ?_
  · have hJ : (Matrix.of fun (_ _ : Unit) => ∫ ω, scoreGamma n σ (ofLp (ε ω)) *
        scoreGamma n σ (ofLp (ε ω)) ∂P) = (Fintype.card n / (2 * (σ ^ 2) ^ 2) : ℝ) • 1 := by
      ext i j; simp [← sq, hgg]
    rw [hJ, normal_inv_smul (by simp) (by positivity), inv_one] at h
    have := h.diag_nonneg (i := ())
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      varMat, crossCov, of_apply, inv_div] at this
    rw [covariance_self hT.aestronglyMeasurable.aemeasurable] at this
    linarith
  · have hJ : (Matrix.of fun (_ _ : Unit) => ∫ ω, scoreGamma n σ (ofLp (ε ω)) *
        scoreGamma n σ (ofLp (ε ω)) ∂P) = (Fintype.card n / (2 * (σ ^ 2) ^ 2) : ℝ) • 1 := by
      ext i j; simp [← sq, hgg]
    rw [hJ]
    exact PosDef.one.smul (by positivity)

/-- Non-vacuity of `cr_sigma2_bound`: `T = ε'ε/n` (the unbiased estimator of `σ²` when `ε` is
observed, Review Question 1.3.5) has `E[T·s_γ] = 1`, and it attains the bound `2σ⁴/n`. -/
theorem cr_sigma2_instance [Nonempty n] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) :
    MemLp (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n) 2 P ∧
    ∫ ω, ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n * scoreGamma n σ (ofLp (ε ω)) ∂P = 1 ∧
    Var[fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n; P] =
      2 * (σ ^ 2) ^ 2 / Fintype.card n := by
  have hP := hε.isProbabilityMeasure
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hm : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hW := cr_W_chiSq hσ hε
  obtain ⟨hi1, hi2, he1, he2⟩ := cr_chisq_moments (m := Fintype.card n) Fintype.card_pos
  have hcp := chisq_isProbabilityMeasure (k := Fintype.card n) Fintype.card_pos
  have hT : (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n) =
      (fun w : ℝ => σ ^ 2 / Fintype.card n * w) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := by
    funext ω; simp only [Function.comp]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hT]
    exact hW.memLp_comp (((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hi2).const_mul
      _)
  · have hφ : (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / Fintype.card n *
        scoreGamma n σ (ofLp (ε ω))) = (fun w : ℝ => (2 * (Fintype.card n : ℝ))⁻¹ * w ^ 2 -
          (2 * (Fintype.card n : ℝ))⁻¹ * Fintype.card n * id w) ∘
        (fun ω => ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2) := by
      funext ω; simp only [Function.comp, scoreGamma, id]; field_simp; ring
    rw [hφ, hW.integral_comp (by fun_prop), integral_sub (hi2.const_mul _) (hi1.const_mul _),
      integral_const_mul, integral_const_mul, he2,
      show ∫ a, id a ∂chiSq (Fintype.card n) = Fintype.card n from he1]
    field_simp
    ring
  · rw [hT]
    change Var[fun ω => σ ^ 2 / Fintype.card n * (ofLp (ε ω) ⬝ᵥ ofLp (ε ω) / σ ^ 2); P] = _
    rw [variance_const_mul, hW.variance_eq, (chisq_mean_variance (k := Fintype.card n)
      Fintype.card_pos).2]
    field_simp

/-- Hayashi, p. 52: under Assumptions 1.1–1.5 with `K ≥ 1` and `n > K`, `s²` is unbiased but does
not attain the Cramér–Rao bound: `Var(s²) = 2σ⁴/(n − K) > 2σ⁴/n`. -/
theorem cr_s2_not_attained [Nonempty k] {P : Measure Ω} {σ : ℝ} (hσ : 0 < σ)
    {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    2 * (σ ^ 2) ^ 2 / Fintype.card n < Var[fun ω => olsS2 X (X *ᵥ β + ofLp (ε ω)); P] := by
  rw [review_1_4_7 hσ hε X hX hnk β]
  have hk : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k :=
    sub_pos.mpr (by exact_mod_cast hnk)
  rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring]
  apply div_lt_div_of_pos_left (by positivity) hd
  linarith

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Conditioning on the regressors: the unconditional versions

Hayashi, *Econometrics* (2000), §1.1, pp. 7–14 ((1.1.8)–(1.1.11), Review Questions 1.1.3 and
1.1.6) and §1.3, pp. 28–32 ((1.3.2), (1.3.3), Review Question 1.3.4).

The rest of the project works conditionally on a fixed realisation of `X` (see `Moments`). Here
the regressors are random and "conditional on `X`" is conditional expectation `μ[· | m]` with
respect to a sub-σ-algebra `m` (Hayashi's case is `m = σ(X)`; the results hold for any `m`, and
the regressors are the `m`-measurable variables). These are the lifting lemmas from the
conditional statements to the unconditional ones by the law of total expectation.

Proved:
* strict exogeneity implies `E(εᵢ) = 0` (1.1.8), orthogonality `E(x_jk εᵢ) = 0` (1.1.9) and zero
  correlation (p. 9) (`eq_1_1_8`, `eq_1_1_9`, `cond_cov_zero`); the AR(1) computation (1.1.11)
  (`cond_ar1`);
* Review Question 1.1.3 (linearity plus strict exogeneity is `E(yᵢ | X) = xᵢ'β`, and conversely);
  Review Question 1.1.6 (conditional homoskedasticity and no conditional correlation imply the
  unconditional versions);
* the conditional form of Proposition 1.1(a) for an estimator whose sampling error is
  `Σ_l a_l(X)ε_l`, and its unconditional consequence (1.3.2) `E(b) = β`
  (`cond_unbiased`, `eq_1_3_2`);
* Review Question 1.3.4: the law of total variance and (1.3.3), for every linear combination
  `a'β̂` (`review_1_3_4_a`, `review_1_3_4_b`).
-/

namespace Hayashi.FiniteSampleOLS

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hayashi, (1.1.8), p. 8: strict exogeneity `E(εᵢ | X) = 0` implies `E(εᵢ) = 0` (law of total
expectations). -/
theorem eq_1_1_8 (hm : m ≤ mΩ) {ε : Ω → ℝ} (hε : μ[ε | m] =ᵐ[μ] 0) : ∫ ω, ε ω ∂μ = 0 := by
  rw [← integral_condExp hm, integral_congr_ae hε]
  simp

/-- Hayashi, (1.1.9), p. 8 (with the proof on p. 9): under strict exogeneity every regressor
`x_jk` (an `X`-measurable variable) is orthogonal to every error, `E(x_jk εᵢ) = 0`. -/
theorem eq_1_1_9 (hm : m ≤ mΩ) {x ε : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (hxε : Integrable (x * ε) μ) (hεi : Integrable ε μ) (hε : μ[ε | m] =ᵐ[μ] 0) :
    ∫ ω, x ω * ε ω ∂μ = 0 := by
  rw [show (fun ω => x ω * ε ω) = x * ε from rfl, ← integral_condExp hm,
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hx hxε hεi)]
  have : x * μ[ε | m] =ᵐ[μ] 0 := hε.mono fun ω h => by simp [Pi.mul_apply, h]
  rw [integral_congr_ae this]
  simp

/-- Hayashi, p. 9: under strict exogeneity the regressors are uncorrelated with the errors,
`Cov(εᵢ, x_jk) = 0`. -/
theorem cond_cov_zero (hm : m ≤ mΩ) {x ε : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (hx2 : MemLp x 2 μ) (hε2 : MemLp ε 2 μ) (hε : μ[ε | m] =ᵐ[μ] 0) :
    cov[ε, x; μ] = 0 := by
  have hxε : Integrable (x * ε) μ := hx2.integrable_mul hε2
  rw [covariance_eq_sub hε2 hx2, eq_1_1_8 hm hε, zero_mul, sub_zero, mul_comm]
  exact eq_1_1_9 hm hx hxε (hε2.integrable one_le_two) hε

omit [IsProbabilityMeasure μ] in
/-- Hayashi, (1.1.11), p. 10 (the AR(1) model): if `yᵢ = βyᵢ₋₁ + εᵢ` and `E(yᵢ₋₁εᵢ) = 0`, then
`E(yᵢεᵢ) = E(εᵢ²)`, so the regressor `yᵢ` of observation `i + 1` is not orthogonal to `εᵢ` unless
`εᵢ = 0` a.s. (strict exogeneity fails). -/
theorem cond_ar1 {yprev ε : Ω → ℝ} (β : ℝ) (h1 : Integrable (fun ω => yprev ω * ε ω) μ)
    (h2 : Integrable (fun ω => ε ω ^ 2) μ) (h0 : ∫ ω, yprev ω * ε ω ∂μ = 0) :
    ∫ ω, (β * yprev ω + ε ω) * ε ω ∂μ = ∫ ω, ε ω ^ 2 ∂μ := by
  have : (fun ω => (β * yprev ω + ε ω) * ε ω) = fun ω => β * (yprev ω * ε ω) + ε ω ^ 2 := by
    funext ω; ring
  rw [this, integral_add (h1.const_mul β) h2, integral_const_mul, h0, mul_zero, zero_add]

/-- Hayashi, Review Question 1.1.3, p. 14: Assumptions 1.1 (`yᵢ = xᵢ'β + εᵢ`) and 1.2
(`E(εᵢ | X) = 0`) imply `E(yᵢ | X) = xᵢ'β` (1.1.20); conversely, if `E(yᵢ | X) = xᵢ'β`, then
`εᵢ = yᵢ − xᵢ'β` satisfies both assumptions. -/
theorem review_1_1_3 {k : Type*} [Fintype k] (hm : m ≤ mΩ) {x : k → Ω → ℝ} {y : Ω → ℝ}
    (hx : ∀ j, StronglyMeasurable[m] (x j)) (hxi : ∀ j, Integrable (x j) μ) (hy : Integrable y μ)
    (β : k → ℝ) :
    (μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ] 0 →
        μ[y | m] =ᵐ[μ] fun ω => ∑ j, x j ω * β j) ∧
      (μ[y | m] =ᵐ[μ] (fun ω => ∑ j, x j ω * β j) →
        (∀ ω, y ω = ∑ j, x j ω * β j + (y ω - ∑ j, x j ω * β j)) ∧
          μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ] 0) := by
  have hlin : StronglyMeasurable[m] (fun ω => ∑ j, x j ω * β j) :=
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hx j).mul_const _
  have hlini : Integrable (fun ω => ∑ j, x j ω * β j) μ :=
    integrable_finsetSum _ fun j _ => (hxi j).mul_const _
  have hce : μ[(fun ω => ∑ j, x j ω * β j) | m] = fun ω => ∑ j, x j ω * β j :=
    condExp_of_stronglyMeasurable hm hlin hlini
  have hsub : μ[(fun ω => y ω - ∑ j, x j ω * β j) | m] =ᵐ[μ]
      μ[y | m] - fun ω => ∑ j, x j ω * β j := by
    have := condExp_sub hy hlini m
    rw [hce] at this
    exact this
  refine ⟨fun h => ?_, fun h => ⟨fun ω => by ring, ?_⟩⟩
  · filter_upwards [hsub, h] with ω h1 h2
    rw [h2] at h1
    simp only [Pi.zero_apply, Pi.sub_apply] at h1
    linarith
  · filter_upwards [hsub, h] with ω h1 h2
    rw [h1]
    simp [h2]

/-- Hayashi, Review Question 1.1.6, p. 14: Assumptions 1.2 and 1.4
(`E(εᵢ | X) = 0`, `E(εᵢ² | X) = σ²`, `E(εᵢεⱼ | X) = 0`) imply `Var(εᵢ) = σ²` and
`Cov(εᵢ, εⱼ) = 0`. -/
theorem review_1_1_6 (hm : m ≤ mΩ) {εi εj : Ω → ℝ} {σ2 : ℝ} (hi : MemLp εi 2 μ)
    (hj : MemLp εj 2 μ) (hmi : μ[εi | m] =ᵐ[μ] 0) (hmj : μ[εj | m] =ᵐ[μ] 0)
    (hsq : μ[εi ^ 2 | m] =ᵐ[μ] fun _ => σ2) (hij : μ[εi * εj | m] =ᵐ[μ] 0) :
    Var[εi; μ] = σ2 ∧ cov[εi, εj; μ] = 0 := by
  have e1 := eq_1_1_8 hm hmi
  have e2 := eq_1_1_8 hm hmj
  have esq : ∫ ω, (εi ^ 2) ω ∂μ = σ2 := by
    rw [← integral_condExp hm, integral_congr_ae hsq]; simp
  have eij : ∫ ω, (εi * εj) ω ∂μ = 0 := by
    rw [← integral_condExp hm, integral_congr_ae hij]; simp
  refine ⟨?_, ?_⟩
  · rw [variance_eq_sub hi, esq]
    simp only [show (μ[εi] : ℝ) = 0 from e1]
    ring
  · rw [covariance_eq_sub hi hj, eij, show (μ[εi] : ℝ) = 0 from e1]
    ring

omit [IsProbabilityMeasure μ] in
/-- Hayashi, Proposition 1.1(a) in its conditional form (p. 27): if the sampling error of an
estimator is linear in the errors with `X`-measurable coefficients,
`b_k − β_k = Σ_l a_l(X)ε_l` (as for OLS, (1.2.14), with `a = (X'X)⁻¹X'`), and
`E(ε_l | X) = 0`, then `E(b_k − β_k | X) = 0`. -/
theorem cond_unbiased {n : Type*} [Fintype n] {a ε : n → Ω → ℝ}
    (ha : ∀ l, StronglyMeasurable[m] (a l)) (haε : ∀ l, Integrable (a l * ε l) μ)
    (hεi : ∀ l, Integrable (ε l) μ) (hε : ∀ l, μ[ε l | m] =ᵐ[μ] 0) :
    μ[(fun ω => ∑ l, a l ω * ε l ω) | m] =ᵐ[μ] 0 := by
  have hsum := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ) (f := fun l => a l * ε l)
    fun l _ => haε l
  have hpull : ∀ l, μ[a l * ε l | m] =ᵐ[μ] 0 := fun l =>
    (condExp_mul_of_stronglyMeasurable_left (ha l) (haε l) (hεi l)).trans
      ((hε l).mono fun ω h => by simp [Pi.mul_apply, h])
  have hall : ∀ᵐ ω ∂μ, ∀ l, μ[a l * ε l | m] ω = 0 := by
    rw [ae_all_iff]; exact fun l => hpull l
  have hfun : (fun ω => ∑ l, a l ω * ε l ω) = ∑ l, a l * ε l := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun]
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  simp [h2]

/-- Hayashi, (1.3.2), p. 28: conditional unbiasedness implies unconditional unbiasedness,
`E(b) = β` (law of total expectations). -/
theorem eq_1_3_2 {n : Type*} [Fintype n] (hm : m ≤ mΩ) {a ε : n → Ω → ℝ} {b : Ω → ℝ} (β : ℝ)
    (hb : ∀ ω, b ω - β = ∑ l, a l ω * ε l ω) (ha : ∀ l, StronglyMeasurable[m] (a l))
    (haε : ∀ l, Integrable (a l * ε l) μ) (hεi : ∀ l, Integrable (ε l) μ)
    (hε : ∀ l, μ[ε l | m] =ᵐ[μ] 0) (hbi : Integrable b μ) : ∫ ω, b ω ∂μ = β := by
  have h0 := eq_1_1_8 hm (cond_unbiased ha haε hεi hε)
  have : (fun ω => ∑ l, a l ω * ε l ω) = fun ω => b ω - β := funext fun ω => (hb ω).symm
  rw [this, integral_sub hbi (integrable_const β)] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  linarith

/-- Non-vacuity of `cond_unbiased` and `eq_1_3_2`: with `X`-measurable weights and errors whose
conditional mean is zero (here constant weights `1` and errors `0`), all hypotheses hold. -/
theorem cond_instance :
    μ[(fun ω => ∑ _l : Unit, (fun (_ : Unit) (_ : Ω) => (1 : ℝ)) () ω *
      (fun (_ : Unit) (_ : Ω) => (0 : ℝ)) () ω) | m] =ᵐ[μ] 0 :=
  cond_unbiased (fun _ => stronglyMeasurable_const)
    (fun _ => (integrable_const (0 : ℝ)).congr (ae_of_all _ fun _ => by simp))
    (fun _ => integrable_const _)
    (fun _ => by rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero])

/-- Hayashi, Review Question 1.3.4(a), p. 32 (the law of total variance), for every linear
combination `a'β̂ = Y`: `Var(Y) = E[Var(Y | X)] + Var[E(Y | X)]` (Mathlib's
`integral_condVar_add_variance_condExp`). -/
theorem review_1_3_4_a (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = μ[Var[Y; μ | m]] + Var[μ[Y | m]; μ] :=
  (integral_condVar_add_variance_condExp hm hY).symm

/-- Hayashi, Review Question 1.3.4(b), p. 32, i.e. (1.3.3): if `β̂` and `b` are both conditionally
unbiased (`E(a'β̂ | X) = E(a'b | X) = a'β`) and `Var(a'β̂ | X) ≥ Var(a'b | X)`, then
`Var(a'β̂) ≥ Var(a'b)`. Applied to every `a` this is `Var(β̂) ≥ Var(b)` in the matrix sense. -/
theorem review_1_3_4_b (hm : m ≤ mΩ) {Y Z : Ω → ℝ} {c : ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hYc : μ[Y | m] =ᵐ[μ] fun _ => c) (hZc : μ[Z | m] =ᵐ[μ] fun _ => c)
    (hle : Var[Z; μ | m] ≤ᵐ[μ] Var[Y; μ | m]) : Var[Z; μ] ≤ Var[Y; μ] := by
  rw [review_1_3_4_a hm hY, review_1_3_4_a hm hZ, variance_congr hYc, variance_congr hZc]
  have := integral_mono_ae integrable_condVar integrable_condVar hle
  linarith

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Returns to scale in electricity supply: the cost-function algebra

Hayashi, *Econometrics* (2000), §1.7, pp. 60–71: the Cobb–Douglas technology (1.7.1) and its
cost function (1.7.2)–(1.7.3), the regression parameters (1.7.5), linear homogeneity in factor
prices, restricted least squares by substitution (1.7.6), the average-cost form (1.7.4′), the
arithmetic of the reported statistics, and Review Questions 1.7.1–1.7.5. The empirical results
(Nerlove's data, (1.7.7)–(1.7.9), Figure 1.7) are not formalised; the printed `F` and `t` values
are checked against the printed inputs.

Proved, for any finite set of inputs (Hayashi has three):
* **duality** (Review Question 1.7.1): with `Q = A·∏ x_j^{α_j}` and `r = Σ α_j`, minimum cost is
  `TC = exp(μ + (1/r)log Q + Σ (α_j/r)log p_j)`, `μ = log r − (log A + Σ α_j log α_j)/r`
  (`cost_min_le`, `cost_min_attained`), which is (1.7.3) in logs and (1.7.2) in levels
  (`eq_1_7_2`);
* (1.7.5), homogeneity `β₃ + β₄ + β₅ = 1`, and the equivalence of linear homogeneity in prices with
  the coefficients summing to one (`eq_1_7_5_homog`, `cost_homog_iff`);
* Review Question 1.7.3: the technology parameters are recovered uniquely (`review_1_7_3`);
* Review Question 1.7.4: `Var(a + c'b) = c'Var(b)c` (`review_1_7_4`);
* (1.7.6) as restricted least squares by substitution and Review Question 1.7.5 (the restricted
  estimates do not depend on which price is the numeraire) (`eq_1_7_6`, `review_1_7_5`);
* (1.7.4′): subtracting `log Q` shifts its coefficient by `−1` and leaves residuals unchanged
  (`eq_1_7_4'`); Review Question 1.7.2 (change of units of output) (`review_1_7_2`);
* the printed `F = 0.57`, `t = −0.65` and `t = −16` match the printed inputs to the printed
  precision (`cost_printed_values`).
-/

namespace Hayashi.FiniteSampleOLS

open Matrix Real

variable {ι : Type*} [Fintype ι]

/-- Hayashi, (1.7.3), p. 63: the intercept `μ = log[r·(A·∏ α_j^{α_j})^{−1/r}]` written in logs,
`μ = log r − (log A + Σ α_j log α_j)/r`, with `r = Σ α_j`. -/
noncomputable def costMu (A : ℝ) (α : ι → ℝ) : ℝ :=
  Real.log (∑ j, α j) - (Real.log A + ∑ j, α j * Real.log (α j)) / ∑ j, α j

/-- Hayashi, (1.7.2)–(1.7.3), p. 62: the Cobb–Douglas cost function
`TC = exp(μ + (1/r)log Q + Σ (α_j/r) log p_j)`. -/
noncomputable def costFn (A : ℝ) (α : ι → ℝ) (Q : ℝ) (p : ι → ℝ) : ℝ :=
  Real.exp (costMu A α + Real.log Q / ∑ j, α j + ∑ j, α j / (∑ i, α i) * Real.log (p j))

/-- Hayashi, Review Question 1.7.1, p. 70 (duality), the lower bound: if `A > 0`, `α_j > 0`,
`p_j > 0`, and the inputs `x_j > 0` produce `Q` (with `A > 0`)
(`log Q = log A + Σ α_j log x_j`, i.e. (1.7.1)),
then their cost is at least `TC`: `Σ p_j x_j ≥ costFn A α Q p` (weighted AM–GM, i.e. Jensen for
the concave logarithm). -/
theorem cost_min_le [Nonempty ι] {A Q : ℝ} {α p x : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hp : ∀ j, 0 < p j) (hx : ∀ j, 0 < x j)
    (hQ : Real.log Q = Real.log A + ∑ j, α j * Real.log (x j)) :
    costFn A α Q p ≤ ∑ j, p j * x j := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  set w : ι → ℝ := fun j => α j / r with hw
  set z : ι → ℝ := fun j => p j * x j / w j with hz
  have hwpos : ∀ j, 0 < w j := fun j => div_pos (hα j) hrpos
  have hzpos : ∀ j, 0 < z j := fun j => div_pos (mul_pos (hp j) (hx j)) (hwpos j)
  have hw1 : ∑ j, w j = 1 := by rw [hw, ← Finset.sum_div, div_self hrpos.ne']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := w) (p := z)
    (fun j _ => (hwpos j).le) hw1 (fun j _ => Set.mem_Ioi.mpr (hzpos j))
  have hsum : ∑ j, w j • z j = ∑ j, p j * x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, hz]; field_simp [(hwpos j).ne']
  rw [hsum] at hJ
  have hlog : ∑ j, w j • Real.log (z j) = costMu A α + Real.log Q / r +
      ∑ j, α j / r * Real.log (p j) := by
    simp only [smul_eq_mul, hz, hw]
    have e : ∀ j, α j / r * Real.log (p j * x j / (α j / r)) = α j / r * Real.log (p j) +
        α j * Real.log (x j) / r + α j / r * Real.log r - α j * Real.log (α j) / r := by
      intro j
      rw [Real.log_div (mul_pos (hp j) (hx j)).ne' (div_pos (hα j) hrpos).ne',
        Real.log_mul (hp j).ne' (hx j).ne', Real.log_div (hα j).ne' hrpos.ne']
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_mul]
    rw [costMu, hQ, ← hr, div_self hrpos.ne']
    ring
  rw [hlog] at hJ
  rw [costFn, ← hr]
  calc Real.exp (costMu A α + Real.log Q / r + ∑ j, α j / r * Real.log (p j))
      ≤ Real.exp (Real.log (∑ j, p j * x j)) := Real.exp_le_exp.mpr hJ
    _ = ∑ j, p j * x j := Real.exp_log (Finset.sum_pos (fun j _ => mul_pos (hp j) (hx j))
          Finset.univ_nonempty)

/-- Hayashi, Review Question 1.7.1, p. 70 (duality), attainment: the inputs
`x_j = (α_j/r)·TC/p_j` produce `Q` and cost exactly `TC`, so `TC` is the minimum cost. -/
theorem cost_min_attained [Nonempty ι] {A Q : ℝ} {α p : ι → ℝ} (hα : ∀ j, 0 < α j)
    (hp : ∀ j, 0 < p j) :
    (∀ j, 0 < α j / (∑ i, α i) * costFn A α Q p / p j) ∧
      Real.log Q = Real.log A + ∑ j, α j * Real.log (α j / (∑ i, α i) * costFn A α Q p / p j) ∧
      ∑ j, p j * (α j / (∑ i, α i) * costFn A α Q p / p j) = costFn A α Q p := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  have hC : 0 < costFn A α Q p := Real.exp_pos _
  refine ⟨fun j => div_pos (mul_pos (div_pos (hα j) hrpos) hC) (hp j), ?_, ?_⟩
  · have e : ∀ j, α j * Real.log (α j / r * costFn A α Q p / p j) = α j * Real.log (α j) -
        α j * Real.log r + α j * Real.log (costFn A α Q p) - α j * Real.log (p j) := by
      intro j
      rw [Real.log_div (mul_pos (div_pos (hα j) hrpos) hC).ne' (hp j).ne',
        Real.log_mul (div_pos (hα j) hrpos).ne' hC.ne', Real.log_div (hα j).ne' hrpos.ne']
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hr]
    rw [costFn, Real.log_exp, costMu, ← hr]
    have hsum : r * ∑ j, α j / r * Real.log (p j) = ∑ j, α j * Real.log (p j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have h2 : r * (Real.log r - (Real.log A + ∑ j, α j * Real.log (α j)) / r + Real.log Q / r +
        ∑ j, α j / r * Real.log (p j)) = r * Real.log r - (Real.log A +
          ∑ j, α j * Real.log (α j)) + Real.log Q + ∑ j, α j * Real.log (p j) := by
      rw [mul_add, mul_add, hsum]
      field_simp
    rw [h2]
    ring
  · have e : ∀ j, p j * (α j / r * costFn A α Q p / p j) = α j / r * costFn A α Q p := fun j => by
      field_simp [(hp j).ne']
    simp only [e, ← Finset.sum_mul, ← Finset.sum_div, ← hr, div_self hrpos.ne', one_mul]

/-- Hayashi, (1.7.2), p. 62: in levels the cost function is
`TC = r·(A·∏ α_j^{α_j})^{−1/r}·Q^{1/r}·∏ p_j^{α_j/r}`. -/
theorem eq_1_7_2 [Nonempty ι] {A Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) {α p : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hp : ∀ j, 0 < p j) :
    costFn A α Q p = (∑ j, α j) * (A * ∏ j, α j ^ α j) ^ (-1 / ∑ j, α j) *
      Q ^ (1 / ∑ j, α j) * ∏ j, p j ^ (α j / ∑ i, α i) := by
  set r := ∑ j, α j with hr
  have hrpos : 0 < r := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  have hprod : 0 < ∏ j, α j ^ α j := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hα j) _
  rw [Real.rpow_def_of_pos (mul_pos hA hprod), Real.rpow_def_of_pos hQ,
    Real.log_mul hA.ne' hprod.ne', Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hα j) _).ne')]
  have hpp : ∏ j, p j ^ (α j / r) = Real.exp (∑ j, α j / r * Real.log (p j)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.rpow_def_of_pos (hp j), mul_comm]
  have hR : ∀ X1 X2 X3 : ℝ, r * Real.exp X1 * Real.exp X2 * Real.exp X3 =
      Real.exp (Real.log r + X1 + X2 + X3) := fun X1 X2 X3 => by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hrpos]
  rw [hpp, hR, costFn, costMu, ← hr]
  congr 1
  simp only [Real.log_rpow (hα _)]
  field_simp
  ring

/-- Hayashi, (1.7.5), p. 63, and p. 65: the regression coefficients of the log cost function are
`β₂ = 1/r` and `β_{2+j} = α_j/r`; the price coefficients sum to one. -/
theorem eq_1_7_5_homog [Nonempty ι] {α : ι → ℝ} (hα : ∀ j, 0 < α j) :
    ∑ j, α j / (∑ i, α i) = 1 := by
  have hrpos : 0 < ∑ i, α i := Finset.sum_pos (fun j _ => hα j) Finset.univ_nonempty
  rw [← Finset.sum_div, div_self hrpos.ne']

/-- Hayashi, p. 65: a log-linear cost function `TC(p) = exp(c + Σ b_j log p_j)` is linearly
homogeneous in factor prices (`TC(λp) = λ·TC(p)` for all `λ > 0`) if and only if the price
coefficients sum to one. -/
theorem cost_homog_iff (c : ℝ) (b p : ι → ℝ) (hp : ∀ j, 0 < p j) :
    (∀ lam : ℝ, 0 < lam → Real.exp (c + ∑ j, b j * Real.log (lam * p j)) =
      lam * Real.exp (c + ∑ j, b j * Real.log (p j))) ↔ ∑ j, b j = 1 := by
  have key : ∀ lam : ℝ, 0 < lam → c + ∑ j, b j * Real.log (lam * p j) =
      (c + ∑ j, b j * Real.log (p j)) + (∑ j, b j) * Real.log lam := fun lam hl => by
    simp only [Real.log_mul hl.ne' (hp _).ne', mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  constructor
  · intro h
    have h2 := h 2 two_pos
    rw [key 2 two_pos, Real.exp_add] at h2
    have hpos := Real.exp_pos (c + ∑ j, b j * Real.log (p j))
    have h3 : Real.exp ((∑ j, b j) * Real.log 2) = 2 :=
      mul_left_cancel₀ hpos.ne' (h2.trans (mul_comm _ _))
    have h4 := congrArg Real.log h3
    rw [Real.log_exp] at h4
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    exact mul_right_cancel₀ hl2 (h4.trans (one_mul _).symm)
  · intro h lam hl
    rw [key lam hl, h, one_mul, Real.exp_add, Real.exp_log hl, mul_comm]

/-- Hayashi, Review Question 1.7.3, p. 70: the technology parameters `(α₁, α₂, α₃)` are determined
uniquely by `(β₂, β₃, β₄)` and `r = α₁ + α₂ + α₃`: `r = 1/β₂`, `α₁ = β₃/β₂`, `α₂ = β₄/β₂`,
`α₃ = (1 − β₃ − β₄)/β₂` (without using `β₅ = α₃/r`); `μ = β₁` then determines `A`. -/
theorem review_1_7_3 {α₁ α₂ α₃ : ℝ} (hr : 0 < α₁ + α₂ + α₃) :
    let β₂ := 1 / (α₁ + α₂ + α₃)
    let β₃ := α₁ / (α₁ + α₂ + α₃)
    let β₄ := α₂ / (α₁ + α₂ + α₃)
    α₁ + α₂ + α₃ = 1 / β₂ ∧ α₁ = β₃ / β₂ ∧ α₂ = β₄ / β₂ ∧ α₃ = (1 - β₃ - β₄) / β₂ := by
  intro β₂ β₃ β₄
  simp only [β₂, β₃, β₄]
  refine ⟨by field_simp, by field_simp, by field_simp, ?_⟩
  field_simp
  ring

/-- Hayashi, Review Question 1.7.4, p. 70: for an affine function `a + c'b` of an estimator `b`
with finite second moments, `Var(a + c'b) = c'Var(b)c` (so the standard error of the restricted
estimate `b₅ = 1 − b₃ − b₄` comes from the restricted `Var(b | X)`). -/
theorem review_1_7_4 {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {k : Type*} [Fintype k] {b : Ω → k → ℝ}
    (hb : ∀ i, MeasureTheory.MemLp (fun ω => b ω i) 2 P) (a : ℝ) (c : k → ℝ) :
    ProbabilityTheory.variance (fun ω => a + c ⬝ᵥ b ω) P = c ⬝ᵥ (varMat P b *ᵥ c) := by
  have hS : MeasureTheory.MemLp (fun ω => ∑ i, c i * b ω i) 2 P :=
    MeasureTheory.memLp_finsetSum _ fun i _ => (hb i).const_mul (c i)
  have hfun : (fun ω => a + c ⬝ᵥ b ω) = fun ω => a + ∑ i, c i * b ω i := rfl
  have hm : AEMeasurable (fun ω => a + ∑ i, c i * b ω i) P :=
    ((MeasureTheory.memLp_const a).add hS).aestronglyMeasurable.aemeasurable
  rw [hfun, ← ProbabilityTheory.covariance_self hm,
    ProbabilityTheory.covariance_const_add_left (hS.integrable one_le_two),
    ProbabilityTheory.covariance_const_add_right (hS.integrable one_le_two),
    ProbabilityTheory.covariance_fun_sum_fun_sum (X := fun i ω => c i * b ω i)
      (Y := fun i ω => c i * b ω i) (fun i => (hb i).const_mul _) (fun i => (hb i).const_mul _)]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right, dotProduct, mulVec, varMat, crossCov, of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The homogeneity restriction `β₃ + β₄ + β₅ = 1` of (1.7.4) as `Rβ = r`. -/
def costR : Matrix (Fin 1) (Fin 5) ℝ := !![0, 0, 1, 1, 1]

/-- The substitution `β = e₅ + Hγ` of (1.7.6) (price of fuel `p₃` as numeraire). -/
def costH : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, -1, -1]

/-- The substitution with the price of capital `p₂` as numeraire (Review Question 1.7.5). -/
def costH' : Matrix (Fin 5) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, -1, -1; 0, 0, 0, 1]

/-- `R(X'X)⁻¹R'` is nonsingular for the homogeneity restriction. -/
theorem cost_W {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (costR * (Xᵀ * X)⁻¹ * costRᵀ).det ≠ 0 := by
  refine rls_W_det_ne_zero X hX costR fun z hz => ?_
  have := congrFun hz 2
  ext i; fin_cases i
  simpa [costR, vecMul, dotProduct] using this

/-- A substitution `β = e_m + H γ` whose first four rows of `H` select `γ` is injective, so `XH`
has full column rank when `X` does. -/
theorem cost_XH {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (H : Matrix (Fin 5) (Fin 4) ℝ) (hH : ∀ γ : Fin 4 → ℝ, H *ᵥ γ = 0 → γ = 0) :
    ((X * H)ᵀ * (X * H)).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  rw [← mulVec_mulVec] at hd
  exact hH d (alg_mulVec_eq_zero X hX hd)

/-- Hayashi, (1.7.6), p. 65: the restricted least squares estimate of (1.7.4) under
`β₃ + β₄ + β₅ = 1` is obtained from the OLS regression of `log(TC/p₃)` on
`(1, log Q, log(p₁/p₃), log(p₂/p₃))`, i.e. of `y − x₅` on `XH`, as `β̂ = e₅ + H·b(XH, y − x₅)`;
in particular `β̂₅ = 1 − β̂₃ − β̂₄`. -/
theorem eq_1_7_6 {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) :
    rlsCoef X y costR ![1] = Pi.single 4 1 + costH *ᵥ olsCoef (X * costH) (y - X *ᵥ Pi.single 4 1)
      ∧ (∀ i, (X * costH) i = ![X i 0, X i 1, X i 2 - X i 4, X i 3 - X i 4]) ∧
      (∀ i, (y - X *ᵥ Pi.single 4 1) i = y i - X i 4) := by
  refine ⟨rls_eq_substitution X hX costR (cost_W X hX) y ![1] (Pi.single 4 1) costH ?_ ?_ ?_
    (cost_XH X hX costH ?_), fun i => ?_, fun i => ?_⟩
  · ext i; fin_cases i; simp [costR, mulVec, dotProduct, Fin.sum_univ_five]
  · ext i j; fin_cases i; fin_cases j <;> simp [costR, costH, mul_apply, Fin.sum_univ_five]
  · intro β hβ
    refine ⟨![β 0, β 1, β 2, β 3], ?_⟩
    have h := congrFun hβ 0
    simp [costR, mulVec, dotProduct, Fin.sum_univ_five] at h
    ext j; fin_cases j <;> simp [costH]
    all_goals linarith
  · intro γ hγ
    ext j
    have := congrFun hγ (Fin.castSucc j)
    fin_cases j <;> simpa [costH, mulVec, dotProduct, Fin.sum_univ_four] using this
  · ext j; fin_cases j <;> simp [costH, mul_apply, Fin.sum_univ_five] <;> ring
  · simp

/-- Hayashi, Review Question 1.7.5, p. 70: subtracting `log p₂` instead of `log p₃` gives a
different transformed regression but the same restricted estimates of `(β₁, …, β₅)` (and hence
the same `SSR`): both are the restricted least squares estimator. -/
theorem review_1_7_5 {n : Type*} [Fintype n] (X : Matrix n (Fin 5) ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) :
    Pi.single 4 1 + costH *ᵥ olsCoef (X * costH) (y - X *ᵥ Pi.single 4 1) =
      Pi.single 3 1 + costH' *ᵥ olsCoef (X * costH') (y - X *ᵥ Pi.single 3 1) := by
  rw [← (eq_1_7_6 X hX y).1]
  refine rls_eq_substitution X hX costR (cost_W X hX) y ![1] (Pi.single 3 1) costH' ?_ ?_ ?_
    (cost_XH X hX costH' ?_)
  · ext i; fin_cases i; simp [costR, mulVec, dotProduct, Fin.sum_univ_five]
  · ext i j; fin_cases i; fin_cases j <;> simp [costR, costH', mul_apply, Fin.sum_univ_five]
  · intro β hβ
    refine ⟨![β 0, β 1, β 2, β 4], ?_⟩
    have h := congrFun hβ 0
    simp [costR, mulVec, dotProduct, Fin.sum_univ_five] at h
    ext j; fin_cases j <;> simp [costH']
    all_goals linarith
  · intro γ hγ
    ext j
    fin_cases j
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 0
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 1
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 2
    · simpa [costH', mulVec, dotProduct, Fin.sum_univ_four] using congrFun hγ 4

/-- Hayashi, (1.7.4′), p. 67: regressing `log(TC/Q) = y − x_j` (here `x_j = log Q`) on the same
regressors shifts the coefficient of `log Q` by `−1` (`β₂ − 1`) and leaves the residuals, the
`SSR` and the standard errors unchanged; only `R²` changes, because the dependent variable
does. -/
theorem eq_1_7_4' {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (j : k) :
    olsCoef X (y - X *ᵥ Pi.single j 1) = olsCoef X y - Pi.single j 1 ∧
      olsResid X (y - X *ᵥ Pi.single j 1) = olsResid X y := by
  have h := alg_ols_add_mulVec X hX y (-Pi.single j 1)
  rw [mulVec_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

/-- Hayashi, Review Question 1.7.2, p. 70 (change of units): if column `i₁` of `X` is shifted by
`t` times column `i₀` (`log(Q/1000) = log Q − log 1000` with `i₀` the constant), i.e.
`X ↦ X(I + tE_{i₀i₁})`, the OLS coefficient on column `i₀` changes by `−t·b_{i₁}`, every other
coefficient is unchanged, and so are the residuals. -/
theorem review_1_7_2 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) {i₀ i₁ : k} (hi : i₀ ≠ i₁) (t : ℝ) :
    olsCoef (X * ((1 : Matrix k k ℝ) + t • Matrix.single i₀ i₁ (1 : ℝ))) y =
        olsCoef X y - (t * olsCoef X y i₁) • Pi.single i₀ 1 ∧
      olsResid (X * ((1 : Matrix k k ℝ) + t • Matrix.single i₀ i₁ (1 : ℝ))) y = olsResid X y := by
  set G : Matrix k k ℝ := 1 + t • Matrix.single i₀ i₁ 1 with hG
  have hE : Matrix.single i₀ i₁ (1 : ℝ) * Matrix.single i₀ i₁ 1 = 0 := by
    rw [Matrix.single_mul_single_of_ne (h := hi.symm)]
  have hGinv : G⁻¹ = 1 - t • Matrix.single i₀ i₁ 1 := by
    apply inv_eq_left_inv
    rw [hG]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hE, smul_zero]
    abel
  have hGd : G.det ≠ 0 := by
    have : G⁻¹ * G = 1 := by
      rw [hGinv, hG]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hE, smul_zero]
      abel
    exact (isUnit_iff_ne_zero.mp (isUnit_det_of_left_inverse this))
  obtain ⟨h1, h2⟩ := alg_ols_mul_right X hX G hGd y
  refine ⟨?_, h2⟩
  rw [h1, hGinv, sub_mulVec, one_mulVec, smul_mulVec, single_mulVec_eq, smul_smul, one_mul]

/-- Hayashi, pp. 22, 66–67: the printed statistics agree with the printed inputs to the printed
precision: `K/n = 2/13 ≈ 0.154`; `F = ((21.640 − 21.552)/1)/(21.552/(145 − 5)) ≈ 0.57`; the
`t`-ratio `−0.22/0.34 ≈ −0.65`; the returns to scale `1/0.72 ≈ 1.4`; and the `t`-ratio
`(0.72 − 1)/0.017 ≈ −16` (it is `−16.47`, printed rounded to an integer). -/
theorem cost_printed_values :
    |(2 : ℝ) / 13 - 0.154| < 0.0005 ∧
    |((21.640 - 21.552) / 1) / (21.552 / (145 - 5)) - (0.57 : ℝ)| < 0.005 ∧
    |(-0.22 : ℝ) / 0.34 - (-0.65)| < 0.005 ∧ |(1 : ℝ) / 0.72 - 1.4| < 0.05 ∧
    |((0.72 : ℝ) - 1) / 0.017 - (-16)| < 0.5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises of Chapter 1

Hayashi, *Econometrics* (2000), Analytical Exercises 1–7, pp. 71–76 (answers to 1 and 7 on
pp. 84–85), stated with the book's numbering. The proofs are in the topic modules; each theorem
here is the book's claim in the book's form.

* Exercise 1 (`b` minimises `SSR`, add-and-subtract): `exercise_1_1`.
* Exercise 2 (the centring annihilator `M₁`): `exercise_1_2`.
* Exercise 3 (deviation-from-the-mean regression): `exercise_1_3_a`, `exercise_1_3_b`.
* Exercise 4 (partitioned regression, Frisch–Waugh): `exercise_1_4_a` … `exercise_1_4_f`, with
  4(b) also by the partitioned inverse (F1's `idem_fwl_inv_block`, `exercise_1_4_b_inverse`) and
  4(d), 4(f)(iv) by the numerical example.
* Exercise 5 (restricted least squares and `F`): `exercise_1_5_a`, `exercise_1_5_b`,
  `exercise_1_5_c`.
* Exercise 6 (`R²` and `F`): `exercise_1_6_a`, `exercise_1_6_b`.
* Exercise 7 (Hausman principle in finite samples): `exercise_1_7_a`; `exercise_1_7_b` corrected
  to linear unbiased estimators, `exercise_1_7_b_hint` (the variance-reduction argument) and
  `exercise_1_7_b_printed_false` (the printed claim for arbitrary unbiased estimators is false);
  `exercise_1_7_c`.
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 1, p. 71: for every hypothetical `β̃`,
`(y − Xβ̃)'(y − Xβ̃) = (y − Xb)'(y − Xb) + (b − β̃)'X'X(b − β̃) ≥ (y − Xb)'(y − Xb)`. -/
theorem exercise_1_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = ssr X y (olsCoef X y) +
      (olsCoef X y - β) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - β)) ∧
    ssr X y (olsCoef X y) ≤ ssr X y β :=
  eq_1_2_1 X hX y β

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 2, p. 71: (a) `M₁` is symmetric and idempotent, (b) `M₁1 = 0`,
(c) `M₁y = y − ȳ1`, (d) `M₁X = X − 1x̄'`. -/
theorem exercise_1_2 [Nonempty n] (y : n → ℝ) (X : Matrix n k ℝ) :
    ((centering n)ᵀ = centering n ∧ centering n * centering n = centering n) ∧
    centering n *ᵥ (fun _ => 1) = 0 ∧
    centering n *ᵥ y = y - (fun _ => sampleMean y) ∧
    centering n * X = X - Matrix.of fun _ j => sampleMean fun i => X i j :=
  fwl_centering_props y X

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 3(a), p. 72: with a constant, the normal equations are
`ȳ − b₁ − x̄₂'b₂ = 0` and `X₂'y − n·b₁·x̄₂ − X₂'X₂b₂ = 0`. -/
theorem exercise_1_3_a [Nonempty n] (X₂ : Matrix n k ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    sampleMean y - olsCoef (fromCols (oneCol n) X₂) y (Sum.inl 0) -
        (fun j => sampleMean fun i => X₂ i j) ⬝ᵥ
          (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) = 0 ∧
      X₂ᵀ *ᵥ y - (Fintype.card n * olsCoef (fromCols (oneCol n) X₂) y (Sum.inl 0)) •
          (fun j => sampleMean fun i => X₂ i j) -
        (X₂ᵀ * X₂) *ᵥ (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) = 0 :=
  fwl_demeaned_normal_equations X₂ hX y

/-- Hayashi, Analytical Exercise 3(b), p. 72: `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'ỹ` with `X̃₂ = M₁X₂`,
`ỹ = M₁y` (generalising Review Question 1.2.3). -/
theorem exercise_1_3_b [Nonempty n] (X₂ : Matrix n k ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols (oneCol n) X₂) y (Sum.inr j)) =
      olsCoef (centering n * X₂) (centering n *ᵥ y) :=
  fwl_demeaned X₂ hX y

variable {k₂ : Type*} [Fintype k₂] [DecidableEq k₂]

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 4(a), p. 73: the normal equations (∗) and (∗∗). -/
theorem exercise_1_4_a (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (X₁ᵀ * X₁) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
        (X₁ᵀ * X₂) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr) = X₁ᵀ *ᵥ y ∧
      (X₂ᵀ * X₁) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inl) +
        (X₂ᵀ * X₂) *ᵥ (olsCoef (fromCols X₁ X₂) y ∘ Sum.inr) = X₂ᵀ *ᵥ y :=
  fwl_normal_equations X₁ X₂ hX y

/-- Hayashi, Analytical Exercise 4(b), p. 73 (**Frisch–Waugh**): `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'ỹ`. -/
theorem exercise_1_4_b (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
      olsCoef (annMat X₁ * X₂) (annMat X₁ *ᵥ y) :=
  (fwl X₁ X₂ h₁ hX y).1

/-- Hayashi, Analytical Exercise 4(b), p. 73, by the partitioned inverse (A.10): the second
diagonal block of `(X'X)⁻¹` is `(X̃₂'X̃₂)⁻¹ = (X₂'M₁X₂)⁻¹` (F1's `idem_fwl_inv_block`). -/
theorem exercise_1_4_b_inverse (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ)
    (h₁ : (X₁ᵀ * X₁).det ≠ 0) (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂)⁻¹.toBlocks₂₂ =
      ((annMat X₁ * X₂)ᵀ * (annMat X₁ * X₂))⁻¹ := by
  have hG : (annMat X₁ * X₂)ᵀ * (annMat X₁ * X₂) = X₂ᵀ * annMat X₁ * X₂ := by
    rw [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat X₁),
      idem_annMat_idempotent X₁ h₁, Matrix.mul_assoc]
  have hd := fwl_gram_det_ne_zero X₁ X₂ hX
  rw [hG] at hd ⊢
  exact (idem_fwl_inv_block X₁ X₂ h₁ hd).2

/-- Hayashi, Analytical Exercise 4(c), p. 73: the residuals from regressing `ỹ` on `X̃₂` equal the
residuals `e` of the full regression. -/
theorem exercise_1_4_c (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    olsResid (annMat X₁ * X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y :=
  (fwl X₁ X₂ h₁ hX y).2

/-- Hayashi, Analytical Exercise 4(d), p. 73: `b₂ = (X̃₂'X̃₂)⁻¹X̃₂'y`; but the residuals and the
`SSR` from regressing `y` on `X̃₂` need not equal `e` and `e'e` (the example of
`fwl_counterexample`: `e = 0` while the residuals are `(1, 1, 1)'`). -/
theorem exercise_1_4_d (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = olsCoef (annMat X₁ * X₂) y ∧
      ∃ (X₂' : Matrix (Fin 3) (Fin 1) ℝ) (y' : Fin 3 → ℝ),
        olsResid (centering (Fin 3) * X₂') y' ≠ olsResid (fromCols (oneCol (Fin 3)) X₂') y' := by
  refine ⟨fwl_coef_y X₁ X₂ h₁ hX y, Matrix.of fun i _ => (i : ℝ), fun i => (i : ℝ), ?_⟩
  obtain ⟨h1, h2, -⟩ := fwl_counterexample
  rw [h1, h2]
  intro h
  have := congrFun h 0
  simp at this

/-- Hayashi, Analytical Exercise 4(e), pp. 73–74: `ỹ'ỹ − e'e = ỹ'X₂(X₂'M₁X₂)⁻¹X₂'ỹ`. -/
theorem exercise_1_4_e (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (annMat X₁ *ᵥ y) ⬝ᵥ (annMat X₁ *ᵥ y) -
        olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y =
      (X₂ᵀ *ᵥ (annMat X₁ *ᵥ y)) ⬝ᵥ
        ((X₂ᵀ * annMat X₁ * X₂)⁻¹ *ᵥ (X₂ᵀ *ᵥ (annMat X₁ *ᵥ y))) :=
  fwl_ssr_diff X₁ X₂ h₁ hX y

/-- Hayashi, Analytical Exercise 4(f), p. 74: (i) `SSR₁ = ỹ'ỹ` (regressing `ỹ` on `X₁` leaves `ỹ`);
(ii) `SSR₂ = e'e` and (iii) `SSR₃ = e'e` (the residuals are `e`); (iv) `SSR₄` (regressing `ỹ` on
`X₂`) need not equal `e'e`: in the example of `fwl_counterexample`, `e = 0` but `SSR₄ = 6/5`. -/
theorem exercise_1_4_f (X₁ : Matrix n k ℝ) (X₂ : Matrix n k₂ ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    olsResid X₁ (annMat X₁ *ᵥ y) = annMat X₁ *ᵥ y ∧
    olsResid (annMat X₁ * X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y ∧
    olsResid (fromCols X₁ X₂) (annMat X₁ *ᵥ y) = olsResid (fromCols X₁ X₂) y ∧
    ∃ (X₂' : Matrix (Fin 3) (Fin 1) ℝ) (y' : Fin 3 → ℝ),
      olsResid (fromCols (oneCol (Fin 3)) X₂') y' = 0 ∧
      olsResid X₂' (centering (Fin 3) *ᵥ y') ⬝ᵥ olsResid X₂' (centering (Fin 3) *ᵥ y') = 6 / 5 :=
  ⟨fwl_ssr_tilde_on_X1 X₁ h₁ y, (fwl_ssr_tilde_on_X X₁ X₂ h₁ hX y).1,
    (fwl_ssr_tilde_on_X X₁ X₂ h₁ hX y).2, _, _, fwl_counterexample.1, fwl_counterexample.2.2⟩

variable {q : Type*} [Fintype q] [DecidableEq q]

omit [DecidableEq n] [Fintype k₂] [DecidableEq k₂] in
/-- Hayashi, Analytical Exercise 5(a), p. 74: `β̂ = b − (X'X)⁻¹R'[R(X'X)⁻¹R']⁻¹(Rb − r)` and
`λ = [R(X'X)⁻¹R']⁻¹(Rb − r)` solve the first-order conditions `X'(y − Xβ̂) = R'λ`, `Rβ̂ = r`
uniquely, and `β̂` minimises `SSR` subject to `Rβ = r`. -/
theorem exercise_1_5_a (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) :
    (Xᵀ *ᵥ (y - X *ᵥ rlsCoef X y R r) = Rᵀ *ᵥ rlsLambda X y R r ∧ R *ᵥ rlsCoef X y R r = r) ∧
    (∀ β μ, Xᵀ *ᵥ (y - X *ᵥ β) = Rᵀ *ᵥ μ → R *ᵥ β = r →
      β = rlsCoef X y R r ∧ μ = rlsLambda X y R r) ∧
    ∀ β, R *ᵥ β = r → ssr X y (rlsCoef X y R r) ≤ ssr X y β :=
  ⟨rls_foc X hX R hW y r, fun _ _ h1 h2 => rls_foc_unique X hX R hW y r h1 h2,
    (rls_min X hX R hW y r).2⟩

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 5(b), p. 75: the four expressions for `SSR_R − SSR_U`. -/
theorem exercise_1_5_b (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ) :
    ssr X y (rlsCoef X y R r) - ssr X y (olsCoef X y) =
        (olsCoef X y - rlsCoef X y R r) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - rlsCoef X y R r)) ∧
      (olsCoef X y - rlsCoef X y R r) ⬝ᵥ ((Xᵀ * X) *ᵥ (olsCoef X y - rlsCoef X y R r)) =
        (R *ᵥ olsCoef X y - r) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) ∧
      (R *ᵥ olsCoef X y - r) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - r)) =
        rlsLambda X y R r ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ rlsLambda X y R r) ∧
      rlsLambda X y R r ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ) *ᵥ rlsLambda X y R r) =
        (y - X *ᵥ rlsCoef X y R r) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ rlsCoef X y R r)) :=
  rls_ssr_diff X hX R hW y r

omit [DecidableEq n] [Fintype k₂] [DecidableEq k₂] in
/-- Hayashi, Analytical Exercise 5(c), p. 75: (1.4.9) = (1.4.11). -/
theorem exercise_1_5_c (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix q k ℝ)
    (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0) (y : n → ℝ) (r : q → ℝ)
    (hnk : (Fintype.card k : ℝ) < Fintype.card n) (hssr : ssr X y (olsCoef X y) ≠ 0) :
    fWald X y R r = fSSR X y R r :=
  eq_1_4_9_eq_1_4_11 X hX R hW y r hnk hssr

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 6(a), p. 75: with the constant-only restricted model,
`β̂ = (ȳ, 0)`, `SSR_R = Σ (yᵢ − ȳ)²` and `(b − β̂)'X'X(b − β̂) = Σ (ŷᵢ − ȳ)²`, so Exercise 5(b) is
the decomposition (1.2.17). -/
theorem exercise_1_6_a [Nonempty n] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ) :
    rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0 = Sum.elim ![sampleMean y] 0 ∧
      ssr (fromCols (oneCol n) X₂) y (rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0) =
        tss y ∧
      (olsCoef (fromCols (oneCol n) X₂) y - rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0) ⬝ᵥ
          (((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂) *ᵥ
            (olsCoef (fromCols (oneCol n) X₂) y -
              rlsCoef (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0)) =
        ∑ i, (fitted (fromCols (oneCol n) X₂) y i - sampleMean y) ^ 2 :=
  rls_constant_only X₂ hX y

omit [DecidableEq n] in
/-- Hayashi, Analytical Exercise 6(b), p. 75: `F = (R²/(K − 1))/((1 − R²)/(n − K))`. -/
theorem exercise_1_6_b [Nonempty n] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X₂)ᵀ * fromCols (oneCol n) X₂).det ≠ 0) (y : n → ℝ)
    (hy : tss y ≠ 0) :
    fSSR (fromCols (oneCol n) X₂) y (rlsSlopeR k₂) 0 =
      (rsq (fromCols (oneCol n) X₂) y / Fintype.card k₂) /
        ((1 - rsq (fromCols (oneCol n) X₂) y) /
          ((Fintype.card n : ℝ) - Fintype.card (Fin 1 ⊕ k₂))) :=
  rls_F_rsq X₂ hX y hy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hayashi, Analytical Exercise 7(a), p. 75: `Cov(β̂_GLS, b − β̂_GLS) = 0`. -/
theorem exercise_1_7_a {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) (β : k → ℝ) :
    crossCov P (fun ω => glsCoef X V (X *ᵥ β + ε ω))
      (fun ω => olsCoef X (X *ᵥ β + ε ω) - glsCoef X V (X *ᵥ β + ε ω)) = 0 :=
  gls_cov_ols_zero X hX hε β

/-- Hayashi, Analytical Exercise 7(b), p. 76, **corrected**: for every *linear* unbiased
`β̃ = Cy`, `Cov(β̂_GLS, β̃ − β̂_GLS) = 0` (no nonsingularity of `Var(q)` is needed). -/
theorem exercise_1_7_b {P : Measure Ω} [IsProbabilityMeasure P] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ} {ε : Ω → n → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments n P ε σ2 V) (C : Matrix k n ℝ)
    (hunb : ∀ β, meanVec P (fun ω => C *ᵥ (X *ᵥ β + ε ω)) = β) (β : k → ℝ) :
    crossCov P (fun ω => glsCoef X V (X *ᵥ β + ε ω))
      (fun ω => C *ᵥ (X *ᵥ β + ε ω) - glsCoef X V (X *ᵥ β + ε ω)) = 0 :=
  gls_cov_linear_zero X hX hε C
    (moments_unbiased_CX X (fun i => (hε.memLp i).integrable one_le_two) hε.mean_zero C hunb) β

omit [DecidableEq n] [DecidableEq k] in
/-- Hayashi, Analytical Exercise 7(b), the hint, p. 76: if `C = Cov(β̂, q) ≠ 0` and `V_q` is
nonsingular, then `β̂ + Hq` with `H = −CV_q⁻¹` has `Var(β̂ + Hq) − Var(β̂) = −CV_q⁻¹C'`, negative in
some direction. -/
theorem exercise_1_7_b_hint [DecidableEq k] {P : Measure Ω} [IsProbabilityMeasure P]
    {u w : Ω → k → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hw : ∀ i, MemLp (fun ω => w ω i) 2 P) (hVq : (varMat P w).PosDef)
    (hC : crossCov P u w ≠ 0) :
    ∃ z : k → ℝ, z ⬝ᵥ ((varMat P (fun ω => u ω + (-(crossCov P u w * (varMat P w)⁻¹)) *ᵥ w ω) -
      varMat P u) *ᵥ z) < 0 :=
  (gls_hint_variance_reduction hu hw hVq hC).2

/-- Hayashi, Analytical Exercise 7(b), p. 76, **as printed is false** for nonlinear unbiased
estimators (`gls_ex7b_printed_false`): with `ε = ±1`, `X = V = 1`, the unbiased
`β̃(y) = y + sin(πy/2)` has `Var(β̃ − β̂_GLS) = 1` and `Cov(β̂_GLS, β̃ − β̂_GLS) = 1` at `β = 0`. -/
theorem exercise_1_7_b_printed_false :
    (∀ β : ℝ, ∫ x, ((β + x) + Real.sin (Real.pi * (β + x) / 2)) ∂glsTwoPoint = β) ∧
      Var[fun x => Real.sin (Real.pi * x / 2); glsTwoPoint] = 1 ∧
      cov[fun x => x, fun x => Real.sin (Real.pi * x / 2); glsTwoPoint] ≠ 0 := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := gls_ex7b_printed_false
  exact ⟨h1, h2, by rw [h3]; norm_num⟩

/-- Hayashi, Analytical Exercise 7(c), p. 76: if the columns of `X` are characteristic vectors of
`V`, then `b = β̂_GLS`. -/
theorem exercise_1_7_c (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {V : Matrix n n ℝ}
    (hV : V.PosDef) (d : k → ℝ) (hVX : V * X = X * diagonal d) (y : n → ℝ) :
    olsCoef X y = glsCoef X V y :=
  gls_ex7c X hX hV d hVX y

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions of Chapter 1

Hayashi, *Econometrics* (2000), the Questions for Review of §§1.1–1.7 (pp. 13–14, 25–26, 31–32,
46, 53–54, 59–60, 70–71) that have provable content, with the book's numbering. Review Questions
whose statements are used inside the topic modules keep their `review_1_s_q` names there:
1.1.3, 1.1.6 and 1.3.4 (`Conditioning`), 1.3.5 and 1.6.1–1.6.4 (`Moments`), 1.4.3 (`Restricted`),
1.4.4, 1.4.5, 1.4.7 (`NormalTheory`), 1.5.1, 1.5.4 (`CramerRao`), 1.5.2, 1.5.3, 1.5.5
(`MaximumLikelihood`), 1.7.2–1.7.5 (`CostFunction`). The others are here; the source map lists
every question, including those without provable content.
-/

namespace Hayashi.FiniteSampleOLS

open Matrix MeasureTheory ProbabilityTheory WithLp Econometrics.MatrixAlgebra
  Econometrics.SamplingDistributions

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hayashi, Review Question 1.1.1, p. 13 (change of units in the semi-log form): measuring the
wage in cents, `log(100·WAGE) = log 100 + log WAGE`, only the intercept changes (by `log 100`). -/
theorem review_1_1_1 {w : ℝ} (hw : 0 < w) (β₁ rest : ℝ) :
    Real.log (100 * w) = β₁ + rest ↔ Real.log w = (β₁ - Real.log 100) + rest := by
  rw [Real.log_mul (by norm_num) hw.ne']
  constructor <;> intro h <;> linarith

/-- The data matrix `[1 ⋮ x]` of the simple regression model. -/
def rqSimpleX (x : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![1, x i]

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.1.5, p. 14: in the simple regression model Assumption 1.3
(`rank X = 2`, i.e. `X'X` nonsingular) holds iff the regressor is not constant,
`xᵢ ≠ xⱼ` for some `i, j`. -/
theorem review_1_1_5 (x : n → ℝ) :
    ((rqSimpleX x)ᵀ * rqSimpleX x).det ≠ 0 ↔ ∃ i j, x i ≠ x j := by
  rw [alg_gram_det_ne_zero_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      have := h ![-x i₀, 1] (by
        ext i; simp [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two, hc i i₀])
      simpa using congrFun this 1
    · have := h ![1, 0] (by ext i; exact absurd ⟨i⟩ hn)
      simpa using congrFun this 0
  · rintro ⟨i, j, hij⟩ d hd
    have hi : d 0 + x i * d 1 = 0 := by
      simpa [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd i
    have hj : d 0 + x j * d 1 = 0 := by
      simpa [rqSimpleX, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hd j
    have h1 : d 1 = 0 := by
      have : d 1 * (x i - x j) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hij
    have h0 : d 0 = 0 := by rw [h1] at hi; linarith
    ext l; fin_cases l <;> simp [h0, h1]

/-- Hayashi, Review Question 1.2.1, p. 25: `X'X` is positive definite if `X` is of full column
rank. -/
theorem review_1_2_1 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) : (Xᵀ * X).PosDef :=
  (alg_gram_posDef_iff X).mpr hX

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Review Question 1.2.2, p. 25: `X'X/n = (1/n)Σ xᵢxᵢ'` and `X'y/n = (1/n)Σ xᵢyᵢ`. -/
theorem review_1_2_2 (X : Matrix n k ℝ) (y : n → ℝ) :
    (Fintype.card n : ℝ)⁻¹ • (Xᵀ * X) = (Fintype.card n : ℝ)⁻¹ • ∑ i, vecMulVec (X i) (X i) ∧
      (Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y) = (Fintype.card n : ℝ)⁻¹ • ∑ i, y i • X i := by
  rw [(eq_1_2_6 X y).1, (eq_1_2_6 X y).2]
  exact ⟨rfl, rfl⟩

/-- Hayashi, Review Question 1.2.3, p. 25 (OLS for the simple regression model): with
`x̄ = (1/n)Σxᵢ` and `ȳ`, `b₂ = Σ(xᵢ − x̄)(yᵢ − ȳ)/Σ(xᵢ − x̄)²` and `b₁ = ȳ − x̄b₂`. -/
theorem review_1_2_3 [Nonempty n] (x y : n → ℝ) (hx : tss x ≠ 0) :
    olsCoef (rqSimpleX x) y =
      ![sampleMean y - sampleMean x *
          ((∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x),
        (∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x] := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsx : ∑ i, x i = Fintype.card n * sampleMean x := by rw [sampleMean, mul_div_cancel₀ _ hn]
  have hsy : ∑ i, y i = Fintype.card n * sampleMean y := by rw [sampleMean, mul_div_cancel₀ _ hn]
  have hdet : ((rqSimpleX x)ᵀ * rqSimpleX x).det ≠ 0 := by
    rw [review_1_1_5]
    by_contra hc
    push Not at hc
    apply hx
    obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
    have hm : sampleMean x = x i₀ := by
      rw [sampleMean, Finset.sum_congr rfl fun i _ => hc i i₀]
      simp [hn]
    simp [tss, hm, hc _ i₀]
  set b₂ := (∑ i, (x i - sampleMean x) * (y i - sampleMean y)) / tss x with hb₂
  have hxy : ∑ i, (x i - sampleMean x) * (y i - sampleMean y) =
      ∑ i, x i * y i - Fintype.card n * sampleMean x * sampleMean y := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hsx, hsy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have htss : tss x = ∑ i, x i ^ 2 - Fintype.card n * sampleMean x ^ 2 := by
    rw [alg_tss_eq]; simp [dotProduct, sq]
  have e0 : ((rqSimpleX x)ᵀ * rqSimpleX x) *ᵥ ![sampleMean y - sampleMean x * b₂, b₂] =
      ![Fintype.card n * (sampleMean y - sampleMean x * b₂) + (∑ i, x i) * b₂,
        (∑ i, x i) * (sampleMean y - sampleMean x * b₂) + (∑ i, x i ^ 2) * b₂] := by
    ext l; fin_cases l
    · simp [rqSimpleX, mulVec, dotProduct, mul_apply, Fin.sum_univ_two, Finset.sum_mul, sq]
      ring
    · simp [rqSimpleX, mulVec, dotProduct, mul_apply, Fin.sum_univ_two, Finset.sum_mul, sq]
  have e1 : (rqSimpleX x)ᵀ *ᵥ y = ![∑ i, y i, ∑ i, x i * y i] := by
    ext l; fin_cases l <;> simp [rqSimpleX, mulVec, dotProduct, mul_comm]
  have hb : b₂ * tss x = ∑ i, x i * y i - Fintype.card n * sampleMean x * sampleMean y := by
    rw [hb₂, div_mul_cancel₀ _ hx, hxy]
  rw [htss] at hb
  refine (alg_normal_eq_unique _ hdet y ?_).symm
  rw [e0, e1, hsx, hsy]
  ext l; fin_cases l
  · change (Fintype.card n : ℝ) * (sampleMean y - sampleMean x * b₂) +
      Fintype.card n * sampleMean x * b₂ = Fintype.card n * sampleMean y
    ring
  · change (Fintype.card n : ℝ) * sampleMean x * (sampleMean y - sampleMean x * b₂) +
      (∑ i, x i ^ 2) * b₂ = ∑ i, x i * y i
    linarith [hb]

/-- Hayashi, Review Question 1.2.4, p. 26: (1.2.9)–(1.2.11), `P` and `M` symmetric and
idempotent, `PX = X`, `MX = 0` (F1's projection API). -/
theorem review_1_2_4 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (projMat X)ᵀ = projMat X ∧ projMat X * projMat X = projMat X ∧
      (annMat X)ᵀ = annMat X ∧ annMat X * annMat X = annMat X ∧
      projMat X * X = X ∧ annMat X * X = 0 :=
  ⟨idem_projMat_transpose X, idem_projMat_idempotent X hX, idem_annMat_transpose X,
    idem_annMat_idempotent X hX, idem_projMat_mul_self X hX, idem_annMat_mul_self X hX⟩

/-- Hayashi, Review Question 1.2.5, p. 26: (a) `ŷ = Py`, `e = My = Mε`; (b) `SSR = ε'Mε`. -/
theorem review_1_2_5 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (ε : n → ℝ) :
    fitted X (X *ᵥ β + ε) = projMat X *ᵥ (X *ᵥ β + ε) ∧
      olsResid X (X *ᵥ β + ε) = annMat X *ᵥ (X *ᵥ β + ε) ∧
      olsResid X (X *ᵥ β + ε) = annMat X *ᵥ ε ∧
      olsResid X (X *ᵥ β + ε) ⬝ᵥ olsResid X (X *ᵥ β + ε) = ε ⬝ᵥ (annMat X *ᵥ ε) :=
  ⟨alg_fitted_eq_proj X _, (alg_resid_eq_ann X _).1, alg_resid_eq_ann_err X hX β ε,
    (eq_1_2_12 X hX β ε).2⟩

/-- Hayashi, Review Question 1.2.6, p. 26: changing the unit of measurement of the dependent
variable or of the regressors does not change `R²`. -/
theorem review_1_2_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) {c : ℝ}
    (hc : c ≠ 0) (G : Matrix k k ℝ) (hG : G.det ≠ 0) :
    rsq X (c • y) = rsq X y ∧ rsq (X * G) y = rsq X y :=
  alg_rsq_units X hX y hc G hG

/-- Hayashi, Review Question 1.2.7, p. 26:
`1 − R² = (1 + nȳ²/Σ(yᵢ − ȳ)²)(1 − R²_uc)`. -/
theorem review_1_2_7 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (hy : tss y ≠ 0) :
    1 - rsq X y = (1 + Fintype.card n * sampleMean y ^ 2 / tss y) * (1 - rsqUc X y) :=
  alg_one_sub_rsq X y hy

/-- Hayashi, Review Question 1.2.8, p. 26: `R²_uc = y'Py/y'y`. -/
theorem review_1_2_8 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hy : y ≠ 0) :
    rsqUc X y = y ⬝ᵥ (projMat X *ᵥ y) / (y ⬝ᵥ y) :=
  alg_rsqUc_proj X hX y hy

/-- Hayashi, Review Questions 1.2.9 and 1.4.2, p. 26 and p. 46: `b`, `SSR`, `s²`, `R²` and
`SE(b_k)` are functions of `S_xx = X'X/n`, `s_xy = X'y/n`, `y'y/n` and `ȳ`:
`b = S_xx⁻¹s_xy`, `SSR/n = y'y/n − s_xy'b`, `R² = 1 − (SSR/n)/(y'y/n − ȳ²)` and
`s²((X'X)⁻¹)_kk = s²(S_xx⁻¹)_kk/n`. -/
theorem review_1_2_9 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (j : k) :
    olsCoef X y = ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ ((Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)) ∧
    olsResid X y ⬝ᵥ olsResid X y / Fintype.card n =
      y ⬝ᵥ y / Fintype.card n - ((Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y)) ⬝ᵥ olsCoef X y ∧
    rsq X y = 1 - (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) /
      (y ⬝ᵥ y / Fintype.card n - sampleMean y ^ 2) ∧
    olsS2 X y * (Xᵀ * X)⁻¹ j j =
      olsS2 X y * ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ j j / Fintype.card n := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hee : olsResid X y ⬝ᵥ olsResid X y = y ⬝ᵥ y - (Xᵀ *ᵥ y) ⬝ᵥ olsCoef X y := by
    have h := eq_1_2_15 X hX y
    rw [alg_fitted_sq X hX y] at h
    rw [olsCoef]; linarith
  have hinv : ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ = (Fintype.card n : ℝ) • (Xᵀ * X)⁻¹ := by
    rw [normal_inv_smul hX (inv_ne_zero hn), inv_inv]
  refine ⟨eq_1_2_5' X hX y, ?_, ?_, ?_⟩
  · rw [hee, smul_dotProduct, smul_eq_mul]; field_simp
  · rw [rsq, alg_tss_eq]
    congr 1
    field_simp
  · rw [hinv, Matrix.smul_apply, smul_eq_mul]
    field_simp

/-- Hayashi, Review Question 1.3.2, p. 32 (a linear unbiased estimator other than OLS): in the
simple regression model, for two observations with `xⱼ ≠ xᵢ`, `β̂₂ = (yⱼ − yᵢ)/(xⱼ − xᵢ)` is
linear in `y` and, since `c'X = (0, 1)`, unbiased for `β₂` (`E(β̂₂) = β₂ + c'E(ε) = β₂`). -/
theorem review_1_3_2 [DecidableEq n] (x : n → ℝ) {i j : n} (hij : x j ≠ x i) (β : Fin 2 → ℝ) :
    (x j - x i)⁻¹ • (Pi.single j 1 - Pi.single i 1 : n → ℝ) ⬝ᵥ (rqSimpleX x *ᵥ β) = β 1 := by
  have hne : x j - x i ≠ 0 := sub_ne_zero.mpr hij
  rw [smul_dotProduct, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  simp only [rqSimpleX, mulVec, dotProduct, of_apply, Fin.sum_univ_two, smul_eq_mul]
  simp
  field_simp

/-- Hayashi, Review Question 1.3.3, p. 32 (what Gauss–Markov does not mean): a constant
estimator `β̂ = c` is (trivially) linear in `y` and has zero variance, smaller than `Var(b)`;
it is biased unless `c = β`. -/
theorem review_1_3_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β c : k → ℝ) {ε : Ω → n → ℝ}
    {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    varMat P (fun _ => c) = 0 ∧
      (varMat P (fun ω => olsCoef X (X *ᵥ β + ε ω)) - varMat P (fun _ => c)).PosSemidef ∧
      (meanVec P (fun _ : Ω => c) = β ↔ c = β) := by
  have h0 : varMat P (fun _ => c) = 0 := by
    ext i j; simp [varMat, crossCov]
  refine ⟨h0, ?_, ?_⟩
  · rw [h0, sub_zero, prop_1_1_b X hX β hε]
    exact ((alg_gram_posDef_iff X).mpr hX).inv.posSemidef.smul hε.σ2_pos.le
  · have : meanVec P (fun _ : Ω => c) = c := by ext i; simp [meanVec]
    rw [this]

/-- Hayashi, Review Question 1.3.6, p. 32: Proposition 1.1(d), `Cov(b, e | X) = 0`. -/
theorem review_1_3_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {ε : Ω → n → ℝ}
    {σ2 : ℝ} (hε : ErrorMoments n P ε σ2 1) :
    crossCov P (fun ω => olsCoef X (X *ᵥ β + ε ω)) (fun ω => olsResid X (X *ᵥ β + ε ω)) = 0 :=
  prop_1_1_d X hX β hε

/-- Hayashi, Review Question 1.3.7, p. 32: (1.2.21), `0 ≤ pᵢ ≤ 1` and `Σ pᵢ = K`. -/
theorem review_1_3_7 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ i, 0 ≤ leverage X i ∧ leverage X i ≤ 1) ∧ ∑ i, leverage X i = Fintype.card k :=
  eq_1_2_21 X hX

/-- Hayashi, Review Question 1.4.1, p. 46: the statistics are distributed independently of `X`:
for any two data matrices of full column rank the `t`-ratio has the same law `t(n − K)`. -/
theorem review_1_4_1 [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}
    (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (X₁ X₂ : Matrix n k ℝ) (h₁ : (X₁ᵀ * X₁).det ≠ 0) (h₂ : (X₂ᵀ * X₂).det ≠ 0)
    (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) (j : k) :
    P.map (fun ω => tRatio X₁ (X₁ *ᵥ β + ofLp (ε ω)) j (β j)) =
      P.map (fun ω => tRatio X₂ (X₂ *ᵥ β + ofLp (ε ω)) j (β j)) := by
  rw [(prop_1_3 hσ hε X₁ h₁ hnk β j (β j) rfl).map_eq,
    (prop_1_3 hσ hε X₂ h₂ hnk β j (β j) rfl).map_eq]

/-- Hayashi, Review Question 1.7.1, p. 70 (duality): the Cobb–Douglas cost function is the
minimum cost of producing `Q`: it bounds the cost of every feasible input vector and is attained
at `x_j = (α_j/r)·TC/p_j`. -/
theorem review_1_7_1 {ι : Type*} [Fintype ι] [Nonempty ι] {A Q : ℝ} {α p : ι → ℝ}
    (hα : ∀ j, 0 < α j) (hp : ∀ j, 0 < p j) :
    (∀ x : ι → ℝ, (∀ j, 0 < x j) → Real.log Q = Real.log A + ∑ j, α j * Real.log (x j) →
      costFn A α Q p ≤ ∑ j, p j * x j) ∧
    ∃ x : ι → ℝ, (∀ j, 0 < x j) ∧ Real.log Q = Real.log A + ∑ j, α j * Real.log (x j) ∧
      ∑ j, p j * x j = costFn A α Q p :=
  ⟨fun _ hx hQ => cost_min_le hα hp hx hQ, _, (cost_min_attained hα hp).1,
    (cost_min_attained hα hp).2.1, (cost_min_attained hα hp).2.2⟩

/-- Hayashi, Review Question 1.7.7(a), p. 70: if the price of capital is the same for all firms,
the regressors of (1.7.4) (a constant and `log p₂` among them) are perfectly multicollinear:
`X'X` is singular. -/
theorem review_1_7_7 (X : Matrix n (Fin 5) ℝ) (h0 : ∀ i, X i 0 = 1) {c : ℝ}
    (h3 : ∀ i, X i 3 = c) : (Xᵀ * X).det = 0 := by
  by_contra h
  have := alg_mulVec_eq_zero X h (d := ![c, 0, 0, -1, 0]) (by
    ext i; simp [mulVec, dotProduct, Fin.sum_univ_five, h0, h3])
  simpa using congrFun this 3

end Hayashi.FiniteSampleOLS

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The classical regression model for random samples

Hayashi, *Econometrics* (2000), §1.1, "The Classical Regression Model for Random Samples",
(1.1.15)–(1.1.17), p. 12, and Review Questions 1.1.2 and 1.1.4, pp. 13–14.

The sample `{yᵢ, xᵢ}` is a random sample: the observations `(yᵢ, xᵢ)` are independent (identical
distribution is not needed for the conditioning steps). Conditioning on the whole regressor
matrix `X` is conditioning on `σ(x₁, …, xₙ) = ⋁ₖ σ(xₖ)`. With the error
`εᵢ = yᵢ − xᵢ'β` of Assumption 1.1:

* (1.1.15): `E(εᵢ | X) = E(εᵢ | xᵢ)`, `E(εᵢ² | X) = E(εᵢ² | xᵢ)` (`eq_1_1_15`) and, Review
  Question 1.1.2, `E(εᵢεⱼ | X) = E(εᵢ | xᵢ)E(εⱼ | xⱼ)` for `i ≠ j` (`review_1_1_2`);
* (1.1.16)–(1.1.17): Assumptions 1.2 and 1.4 reduce to `E(εᵢ | xᵢ) = 0` and
  `E(εᵢ² | xᵢ) = σ²` (`eq_1_1_16_17`);
* Review Question 1.1.4: a random sample of jointly normal pairs `(CONᵢ, YDᵢ)` with common means,
  variances and covariance satisfies Assumptions 1.1, 1.2 and 1.4, with
  `β₂ = Cov(CON, YD)/Var(YD)`, `β₁ = E(CON) − β₂E(YD)` and
  `σ² = Var(CON) − Cov(CON, YD)²/Var(YD)` (`review_1_1_4`).

The engine is F3's conditional independence lemma (`cei_condExp_sample`,
`cei_condExp_mul_sample`, `cei_sample_errors`) and Gaussian conditioning (`gc_biv_condExp`,
`gc_biv_indep`). The positivity `σ² > 0` in (1.1.17) is not part of `review_1_1_4`: it holds iff
the normal pair is non-degenerate.
-/

namespace Hayashi.FiniteSampleOLS

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions

/-- Hayashi, (1.1.15), p. 12, first two lines: for a random sample with Assumption 1.1,
`εᵢ = yᵢ − xᵢ'β`, `E(εᵢ | X) = E(εᵢ | xᵢ)` and `E(εᵢ² | X) = E(εᵢ² | xᵢ)`, where conditioning
on `X` is conditioning on `σ(x₁, …, xₙ)`. -/
theorem eq_1_1_15 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ} (hy : ∀ i, Measurable (y i))
    (hx : ∀ i, Measurable (x i)) (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ)
    (hε2 : ∀ i, Integrable (fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2) μ) (i : ι) :
    μ[fun ω => y i ω - ∑ j, x i ω j * β j | ⨆ l, MeasurableSpace.comap (x l) inferInstance]
        =ᵐ[μ] μ[fun ω => y i ω - ∑ j, x i ω j * β j |
          MeasurableSpace.comap (x i) inferInstance] ∧
      μ[fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2 |
          ⨆ l, MeasurableSpace.comap (x l) inferInstance]
        =ᵐ[μ] μ[fun ω => (y i ω - ∑ j, x i ω j * β j) ^ 2 |
          MeasurableSpace.comap (x i) inferInstance] := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  have hm : Measurable[MeasurableSpace.comap (fun ω => (y i ω, x i ω)) inferInstance]
      (fun ω => y i ω - ∑ j, x i ω j * β j) := hg.comp (Measurable.of_comap_le le_rfl)
  exact ⟨cei_condExp_sample hD hind hXD i hm.stronglyMeasurable (hεi i),
    cei_condExp_sample hD hind hXD i (hm.pow_const 2).stronglyMeasurable (hε2 i)⟩

/-- **Hayashi, Review Question 1.1.2** (p. 13), the last equality of (1.1.15): for a random
sample with `εᵢ = yᵢ − xᵢ'β` and `i ≠ j`, `E(εᵢεⱼ | X) = E(εᵢ | xᵢ)E(εⱼ | xⱼ)`. The book's hint,
`E(εᵢεⱼ | X) = E[εⱼE(εᵢ | X, εⱼ) | X]` with `(εᵢ, xᵢ)` independent of
`(εⱼ, x₁, …, xᵢ₋₁, xᵢ₊₁, …, xₙ)`, is the proof of F3's `cei_condExp_mul_sample`. -/
theorem review_1_1_2 {Ω ι k : Type*} [Fintype k] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ} (hy : ∀ i, Measurable (y i))
    (hx : ∀ i, Measurable (x i)) (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ) {i j : ι} (hij : i ≠ j) :
    μ[(fun ω => y i ω - ∑ l, x i ω l * β l) * (fun ω => y j ω - ∑ l, x j ω l * β l) |
        ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ]
      μ[fun ω => y i ω - ∑ l, x i ω l * β l | MeasurableSpace.comap (x i) inferInstance] *
        μ[fun ω => y j ω - ∑ l, x j ω l * β l | MeasurableSpace.comap (x j) inferInstance] := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  exact cei_condExp_mul_sample hD hind hXD hij
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable (hεi i) (hεi j)

/-- Hayashi, (1.1.16)–(1.1.17), p. 12: for a random sample, Assumption 1.2 reduces to
`E(εᵢ | xᵢ) = 0` and Assumption 1.4 to `E(εᵢ² | xᵢ) = σ²`: these imply `E(εᵢ | X) = 0`,
`E(εᵢεⱼ | X) = 0` for `i ≠ j` and `E(εᵢ² | X) = σ²`, i.e. `E(εε' | X) = σ²Iₙ` ((1.1.14)). -/
theorem eq_1_1_16_17 {Ω ι k : Type*} [Fintype k] [DecidableEq ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {y : ι → Ω → ℝ} {x : ι → Ω → k → ℝ}
    (hy : ∀ i, Measurable (y i)) (hx : ∀ i, Measurable (x i))
    (hind : iIndepFun (fun i ω => (y i ω, x i ω)) μ) (β : k → ℝ)
    {σ2 : ℝ} (hεi : ∀ i, Integrable (fun ω => y i ω - ∑ j, x i ω j * β j) μ)
    (hε2 : ∀ i, Integrable ((fun ω => y i ω - ∑ j, x i ω j * β j) *
      (fun ω => y i ω - ∑ j, x i ω j * β j)) μ)
    (h12 : ∀ i, μ[fun ω => y i ω - ∑ j, x i ω j * β j |
      MeasurableSpace.comap (x i) inferInstance] =ᵐ[μ] 0)
    (h14 : ∀ i, μ[(fun ω => y i ω - ∑ j, x i ω j * β j) *
      (fun ω => y i ω - ∑ j, x i ω j * β j) | MeasurableSpace.comap (x i) inferInstance]
        =ᵐ[μ] fun _ => σ2) :
    (∀ i, μ[fun ω => y i ω - ∑ j, x i ω j * β j |
      ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ] 0) ∧
    (∀ i i', μ[(fun ω => y i ω - ∑ j, x i ω j * β j) *
        (fun ω => y i' ω - ∑ j, x i' ω j * β j) |
          ⨆ l, MeasurableSpace.comap (x l) inferInstance] =ᵐ[μ]
        fun _ => if i = i' then σ2 else 0) := by
  have hD : ∀ l, Measurable fun ω => (y l ω, x l ω) := fun l => (hy l).prodMk (hx l)
  have hXD : ∀ l, MeasurableSpace.comap (x l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_snd.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (y l ω, x l ω)) inferInstance] (x l))
  have hg : Measurable fun p : ℝ × (k → ℝ) => p.1 - ∑ j, p.2 j * β j := by fun_prop
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors (ε := fun i ω => y i ω - ∑ j, x i ω j * β j) hD hind
    hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hεi hε2 h12
  refine ⟨h1, fun i i' => ?_⟩
  by_cases hii : i = i'
  · subst hii
    simpa using (h3 i).trans (h14 i)
  · refine (h2 i i' hii).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hii]

/-- **Hayashi, Review Question 1.1.4** (p. 14), normally distributed random sample: let the
pairs `(YDᵢ, CONᵢ)` be independent across `i`, each jointly normal with the same means
`E(YD) = m_x`, `E(CON) = m_y`, variances `v_x ≠ 0`, `v_y` and covariance `c` (the identical
distribution of the random sample). With `β₂ = c/v_x`, `β₁ = m_y − β₂m_x` and
`εᵢ = CONᵢ − β₁ − β₂YDᵢ` (Assumption 1.1 by construction): `E(εᵢ | YD₁, …, YDₙ) = 0`
(Assumption 1.2), and `E(εᵢεⱼ | YD) = σ²` if `i = j` and `0` otherwise, with
`σ² = v_y − c²/v_x` (Assumption 1.4). -/
theorem review_1_1_4 {Ω ι : Type*} [DecidableEq ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hY : ∀ i, Measurable (Y i)) (hG : ∀ i, HasGaussianLaw (fun ω => (X i ω, Y i ω)) μ)
    (hind : iIndepFun (fun i ω => (X i ω, Y i ω)) μ) {mx my vx vy c : ℝ} (hvx : vx ≠ 0)
    (hmx : ∀ i, μ[X i] = mx) (hmy : ∀ i, μ[Y i] = my) (hvX : ∀ i, Var[X i; μ] = vx)
    (hvY : ∀ i, Var[Y i; μ] = vy) (hc : ∀ i, cov[Y i, X i; μ] = c) {β₁ β₂ : ℝ}
    (hβ₂ : β₂ = c / vx) (hβ₁ : β₁ = my - β₂ * mx) :
    (∀ i, μ[fun ω => Y i ω - (β₁ + β₂ * X i ω) |
      ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ] 0) ∧
    (∀ i j, μ[(fun ω => Y i ω - (β₁ + β₂ * X i ω)) * (fun ω => Y j ω - (β₁ + β₂ * X j ω)) |
        ⨆ l, MeasurableSpace.comap (X l) inferInstance] =ᵐ[μ]
        fun _ => if i = j then vy - c ^ 2 / vx else 0) := by
  have hD : ∀ l, Measurable fun ω => (X l ω, Y l ω) := fun l => (hX l).prodMk (hY l)
  have hXD : ∀ l, MeasurableSpace.comap (X l) inferInstance ≤
      MeasurableSpace.comap (fun ω => (X l ω, Y l ω)) inferInstance := fun l =>
    Measurable.comap_le (measurable_fst.comp (Measurable.of_comap_le le_rfl) :
      Measurable[MeasurableSpace.comap (fun ω => (X l ω, Y l ω)) inferInstance] (X l))
  have hg : Measurable fun p : ℝ × ℝ => p.2 - (β₁ + β₂ * p.1) := by fun_prop
  -- moments of a single observation
  have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => (hG i).fst.memLp_two
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => (hG i).snd.memLp_two
  have hε2 : ∀ i, MemLp (fun ω => Y i ω - (β₁ + β₂ * X i ω)) 2 μ := fun i =>
    (hY2 i).sub ((memLp_const β₁).add ((hX2 i).const_mul β₂))
  have hεi : ∀ i, Integrable (fun ω => Y i ω - (β₁ + β₂ * X i ω)) μ := fun i =>
    (hε2 i).integrable one_le_two
  have hεε : ∀ i, Integrable ((fun ω => Y i ω - (β₁ + β₂ * X i ω)) *
      (fun ω => Y i ω - (β₁ + β₂ * X i ω))) μ := fun i => (hε2 i).integrable_mul (hε2 i)
  have hb : ∀ i, cov[Y i, X i; μ] / Var[X i; μ] = β₂ := fun i => by rw [hc, hvX, hβ₂]
  -- Assumption 1.2 for one observation: `E(εᵢ | YDᵢ) = 0`
  have hmean : ∀ i, μ[fun ω => Y i ω - (β₁ + β₂ * X i ω) |
      MeasurableSpace.comap (X i) inferInstance] =ᵐ[μ] 0 := by
    intro i
    have hle : MeasurableSpace.comap (X i) inferInstance ≤ mΩ := (hX i).comap_le
    have hlin : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
        (fun ω => β₁ + β₂ * X i ω) :=
      (measurable_const.add (measurable_const.mul
        (Measurable.of_comap_le le_rfl))).stronglyMeasurable
    have hlini : Integrable (fun ω => β₁ + β₂ * X i ω) μ :=
      (integrable_const β₁).add (((hX2 i).integrable one_le_two).const_mul β₂)
    have h1 := condExp_sub (m := MeasurableSpace.comap (X i) inferInstance)
      ((hY2 i).integrable one_le_two) hlini
    have h2 := gc_biv_condExp (hG i) (by rw [hvX]; exact hvx) (hX i) (hY i)
    rw [condExp_of_stronglyMeasurable hle hlin hlini] at h1
    filter_upwards [h1, h2] with ω h1 h2
    rw [show (fun ω => Y i ω - (β₁ + β₂ * X i ω)) = Y i - fun ω => β₁ + β₂ * X i ω from rfl,
      h1, Pi.sub_apply, h2, hb, hmy, hmx, hβ₁, Pi.zero_apply]
    ring
  -- Assumption 1.4 for one observation: `E(εᵢ² | YDᵢ) = σ²`
  have hsq : ∀ i, μ[(fun ω => Y i ω - (β₁ + β₂ * X i ω)) *
      (fun ω => Y i ω - (β₁ + β₂ * X i ω)) | MeasurableSpace.comap (X i) inferInstance]
        =ᵐ[μ] fun _ => vy - c ^ 2 / vx := by
    intro i
    obtain ⟨ε, hεdef⟩ : ∃ ε : Ω → ℝ, ε = fun ω => Y i ω - (β₁ + β₂ * X i ω) := ⟨_, rfl⟩
    rw [← hεdef]
    have hind1 : IndepFun (X i) ε μ := by
      have h := (gc_biv_indep (hG i) (by rw [hvX]; exact hvx)).comp measurable_id
        (measurable_id.sub_const β₁)
      rw [hb] at h
      convert h using 1
      · rfl
      · rw [hεdef]
        funext ω
        simp only [Function.comp_apply, id]
        ring
    have hεm : Measurable ε := by
      rw [hεdef]; exact (hY i).sub (measurable_const.add (measurable_const.mul (hX i)))
    have hεεm : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] (ε * ε) :=
      ((Measurable.of_comap_le le_rfl).mul (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq hεm.comap_le (hX i).comap_le hεεm
      ((IndepFun_iff_Indep _ _ μ).1 hind1.symm)
    refine hce.trans (Filter.EventuallyEq.of_eq (funext fun _ => ?_))
    have hm0 : μ[ε] = 0 := by
      have hXb : Integrable (fun ω => β₂ * X i ω) μ :=
        ((hX2 i).integrable one_le_two).const_mul β₂
      have hlin1 : Integrable (fun ω => β₁ + β₂ * X i ω) μ := (integrable_const β₁).add hXb
      simp only [hεdef]
      rw [integral_sub ((hY2 i).integrable one_le_two) hlin1,
        integral_add (integrable_const β₁) hXb, integral_const_mul, integral_const, hmy, hmx,
        hβ₁]
      simp
    have hvar : Var[ε; μ] = ∫ ω, (ε * ε) ω ∂μ := by
      rw [variance_eq_integral hεm.aemeasurable, hm0]
      simp [pow_two]
    have hvar2 : Var[ε; μ] = vy - c ^ 2 / vx := by
      have e : ε = fun ω => (Y i ω - β₂ * X i ω) - β₁ := by
        rw [hεdef]; funext ω; ring
      have hW2 : MemLp (fun ω => Y i ω - β₂ * X i ω) 2 μ := (hY2 i).sub ((hX2 i).const_mul β₂)
      rw [e, variance_sub_const hW2.aestronglyMeasurable,
        variance_fun_sub (hY2 i) ((hX2 i).const_mul β₂), covariance_const_mul_right,
        variance_const_mul, hvY, hvX, hc, hβ₂]
      field_simp
      ring
    rw [← hvar, hvar2]
  -- lift to the whole sample
  obtain ⟨h1, h2, h3⟩ := cei_sample_errors (ε := fun i ω => Y i ω - (β₁ + β₂ * X i ω)) hD
    hind hXD (fun l => (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable) hεi hεε
    hmean
  refine ⟨h1, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using (h3 i).trans (hsq i)
  · refine (h2 i j hij).trans (Filter.EventuallyEq.of_eq ?_)
    funext ω
    simp [hij]

end Hayashi.FiniteSampleOLS

set_option linter.style.longLine false
#print axioms Hayashi.FiniteSampleOLS.ssr
#print axioms Hayashi.FiniteSampleOLS.olsCoef
#print axioms Hayashi.FiniteSampleOLS.olsResid
#print axioms Hayashi.FiniteSampleOLS.fitted
#print axioms Hayashi.FiniteSampleOLS.olsS2
#print axioms Hayashi.FiniteSampleOLS.sampleMean
#print axioms Hayashi.FiniteSampleOLS.rsqUc
#print axioms Hayashi.FiniteSampleOLS.tss
#print axioms Hayashi.FiniteSampleOLS.rsq
#print axioms Hayashi.FiniteSampleOLS.leverage
#print axioms Hayashi.FiniteSampleOLS.alg_dot_mulVec
#print axioms Hayashi.FiniteSampleOLS.alg_quad_gram
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_2
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_3_grad
#print axioms Hayashi.FiniteSampleOLS.alg_ssr_add_subtract
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_3
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_3'
#print axioms Hayashi.FiniteSampleOLS.alg_normal_eq_unique
#print axioms Hayashi.FiniteSampleOLS.alg_normal_eq_unique'
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_1
#print axioms Hayashi.FiniteSampleOLS.alg_mulVec_eq_zero
#print axioms Hayashi.FiniteSampleOLS.alg_dot_self_eq_zero
#print axioms Hayashi.FiniteSampleOLS.alg_ols_unique_min
#print axioms Hayashi.FiniteSampleOLS.alg_gram_det_ne_zero_iff
#print axioms Hayashi.FiniteSampleOLS.alg_fitted_sq
#print axioms Hayashi.FiniteSampleOLS.alg_gram_posDef_iff
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_6
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_5'
#print axioms Hayashi.FiniteSampleOLS.alg_fitted_eq_proj
#print axioms Hayashi.FiniteSampleOLS.alg_resid_eq_ann
#print axioms Hayashi.FiniteSampleOLS.alg_resid_eq_ann_err
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_12
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_14
#print axioms Hayashi.FiniteSampleOLS.alg_fitted_dot_resid
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_15
#print axioms Hayashi.FiniteSampleOLS.alg_dot_self_nonneg
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_16
#print axioms Hayashi.FiniteSampleOLS.alg_rsqUc_proj
#print axioms Hayashi.FiniteSampleOLS.alg_sum_resid_eq_zero
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_17
#print axioms Hayashi.FiniteSampleOLS.alg_rsq_bounds
#print axioms Hayashi.FiniteSampleOLS.alg_tss_eq
#print axioms Hayashi.FiniteSampleOLS.alg_one_sub_rsq
#print axioms Hayashi.FiniteSampleOLS.alg_rsq_le_rsqUc
#print axioms Hayashi.FiniteSampleOLS.alg_rsq_neg_example
#print axioms Hayashi.FiniteSampleOLS.alg_ols_smul
#print axioms Hayashi.FiniteSampleOLS.alg_ols_add_mulVec
#print axioms Hayashi.FiniteSampleOLS.alg_ols_mul_right
#print axioms Hayashi.FiniteSampleOLS.alg_rsq_units
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_20
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_21
#print axioms Hayashi.FiniteSampleOLS.alg_leave_one_out
#print axioms Hayashi.FiniteSampleOLS.alg_sum_ne
#print axioms Hayashi.FiniteSampleOLS.eq_1_2_19
#print axioms Hayashi.FiniteSampleOLS.oneCol
#print axioms Hayashi.FiniteSampleOLS.centering
#print axioms Hayashi.FiniteSampleOLS.fwl_oneCol_gram
#print axioms Hayashi.FiniteSampleOLS.fwl_ols_oneCol
#print axioms Hayashi.FiniteSampleOLS.fwl_centering_props
#print axioms Hayashi.FiniteSampleOLS.fwl_transpose_mulVec
#print axioms Hayashi.FiniteSampleOLS.fwl_gram_det_ne_zero
#print axioms Hayashi.FiniteSampleOLS.fwl
#print axioms Hayashi.FiniteSampleOLS.fwl_normal_equations
#print axioms Hayashi.FiniteSampleOLS.fwl_tilde_transpose
#print axioms Hayashi.FiniteSampleOLS.fwl_coef_y
#print axioms Hayashi.FiniteSampleOLS.fwl_ssr_diff
#print axioms Hayashi.FiniteSampleOLS.fwl_ssr_tilde_on_X1
#print axioms Hayashi.FiniteSampleOLS.fwl_ssr_tilde_on_X
#print axioms Hayashi.FiniteSampleOLS.fwl_demeaned
#print axioms Hayashi.FiniteSampleOLS.fwl_demeaned_normal_equations
#print axioms Hayashi.FiniteSampleOLS.fwl_counterexample
#print axioms Hayashi.FiniteSampleOLS.rlsLambda
#print axioms Hayashi.FiniteSampleOLS.rlsCoef
#print axioms Hayashi.FiniteSampleOLS.fWald
#print axioms Hayashi.FiniteSampleOLS.fSSR
#print axioms Hayashi.FiniteSampleOLS.tRatio
#print axioms Hayashi.FiniteSampleOLS.review_1_4_3
#print axioms Hayashi.FiniteSampleOLS.rls_W_transpose
#print axioms Hayashi.FiniteSampleOLS.rls_foc
#print axioms Hayashi.FiniteSampleOLS.rls_foc_unique
#print axioms Hayashi.FiniteSampleOLS.rls_ssr_decomp
#print axioms Hayashi.FiniteSampleOLS.rls_min
#print axioms Hayashi.FiniteSampleOLS.rls_eq_of_min
#print axioms Hayashi.FiniteSampleOLS.rls_ssr_diff
#print axioms Hayashi.FiniteSampleOLS.eq_1_4_9_eq_1_4_11
#print axioms Hayashi.FiniteSampleOLS.rls_W_det_ne_zero
#print axioms Hayashi.FiniteSampleOLS.rls_F_eq_t_sq
#print axioms Hayashi.FiniteSampleOLS.rls_example_1_5
#print axioms Hayashi.FiniteSampleOLS.rls_eq_substitution
#print axioms Hayashi.FiniteSampleOLS.rls_sum_sq_const
#print axioms Hayashi.FiniteSampleOLS.rlsSlopeR
#print axioms Hayashi.FiniteSampleOLS.rls_slopeR_inj
#print axioms Hayashi.FiniteSampleOLS.rls_constant_only
#print axioms Hayashi.FiniteSampleOLS.rls_F_rsq
#print axioms Hayashi.FiniteSampleOLS.meanVec
#print axioms Hayashi.FiniteSampleOLS.crossCov
#print axioms Hayashi.FiniteSampleOLS.varMat
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.mk
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.memLp
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.mean_zero
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.var_eq
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.σ2_pos
#print axioms Hayashi.FiniteSampleOLS.ErrorMoments.posDef
#print axioms Hayashi.FiniteSampleOLS.moments_meanVec_affine
#print axioms Hayashi.FiniteSampleOLS.moments_crossCov_affine
#print axioms Hayashi.FiniteSampleOLS.moments_varMat_affine
#print axioms Hayashi.FiniteSampleOLS.moments_ols_affine
#print axioms Hayashi.FiniteSampleOLS.prop_1_1_a
#print axioms Hayashi.FiniteSampleOLS.moments_A_At
#print axioms Hayashi.FiniteSampleOLS.prop_1_1_b
#print axioms Hayashi.FiniteSampleOLS.moments_gm_matrix
#print axioms Hayashi.FiniteSampleOLS.moments_unbiased_CX
#print axioms Hayashi.FiniteSampleOLS.prop_1_1_c
#print axioms Hayashi.FiniteSampleOLS.eq_1_3_1
#print axioms Hayashi.FiniteSampleOLS.prop_1_1_d
#print axioms Hayashi.FiniteSampleOLS.moments_second
#print axioms Hayashi.FiniteSampleOLS.moments_quadForm
#print axioms Hayashi.FiniteSampleOLS.prop_1_2
#print axioms Hayashi.FiniteSampleOLS.review_1_3_5
#print axioms Hayashi.FiniteSampleOLS.moments_gaussian
#print axioms Hayashi.FiniteSampleOLS.glsCoef
#print axioms Hayashi.FiniteSampleOLS.gls_det_ne_zero
#print axioms Hayashi.FiniteSampleOLS.review_1_6_4
#print axioms Hayashi.FiniteSampleOLS.prop_1_7_a
#print axioms Hayashi.FiniteSampleOLS.gls_AVAt
#print axioms Hayashi.FiniteSampleOLS.prop_1_7_b
#print axioms Hayashi.FiniteSampleOLS.prop_1_7_c
#print axioms Hayashi.FiniteSampleOLS.gls_scale
#print axioms Hayashi.FiniteSampleOLS.eq_1_6_2
#print axioms Hayashi.FiniteSampleOLS.eq_1_6_5
#print axioms Hayashi.FiniteSampleOLS.gls_transformed_errors
#print axioms Hayashi.FiniteSampleOLS.review_1_6_1
#print axioms Hayashi.FiniteSampleOLS.review_1_6_2
#print axioms Hayashi.FiniteSampleOLS.review_1_6_3
#print axioms Hayashi.FiniteSampleOLS.gls_wls
#print axioms Hayashi.FiniteSampleOLS.gls_cov_linear_zero
#print axioms Hayashi.FiniteSampleOLS.gls_cov_ols_zero
#print axioms Hayashi.FiniteSampleOLS.moments_varMat_add
#print axioms Hayashi.FiniteSampleOLS.gls_hint_variance_reduction
#print axioms Hayashi.FiniteSampleOLS.glsTwoPoint
#print axioms Hayashi.FiniteSampleOLS.gls_twoPoint_integral
#print axioms Hayashi.FiniteSampleOLS.gls_ex7b_printed_false
#print axioms Hayashi.FiniteSampleOLS.gls_ex7c
#print axioms Hayashi.FiniteSampleOLS.normal_cov_psd
#print axioms Hayashi.FiniteSampleOLS.normal_linear
#print axioms Hayashi.FiniteSampleOLS.eq_1_4_2
#print axioms Hayashi.FiniteSampleOLS.normal_var_pos
#print axioms Hayashi.FiniteSampleOLS.eq_1_4_3
#print axioms Hayashi.FiniteSampleOLS.normal_q_chiSq
#print axioms Hayashi.FiniteSampleOLS.normal_indep
#print axioms Hayashi.FiniteSampleOLS.normal_s2_eq
#print axioms Hayashi.FiniteSampleOLS.prop_1_3
#print axioms Hayashi.FiniteSampleOLS.normal_t_size
#print axioms Hayashi.FiniteSampleOLS.eq_1_4_6
#print axioms Hayashi.FiniteSampleOLS.normal_inv_smul
#print axioms Hayashi.FiniteSampleOLS.prop_1_4
#print axioms Hayashi.FiniteSampleOLS.normal_F_size
#print axioms Hayashi.FiniteSampleOLS.review_1_4_4
#print axioms Hayashi.FiniteSampleOLS.review_1_4_7
#print axioms Hayashi.FiniteSampleOLS.pValueT
#print axioms Hayashi.FiniteSampleOLS.normal_pvalue_iff
#print axioms Hayashi.FiniteSampleOLS.eq_1_4_7
#print axioms Hayashi.FiniteSampleOLS.review_1_4_5
#print axioms Hayashi.FiniteSampleOLS.normal_pvalueF_iff
#print axioms Hayashi.FiniteSampleOLS.logLik
#print axioms Hayashi.FiniteSampleOLS.concLogLik
#print axioms Hayashi.FiniteSampleOLS.ml_conc_max
#print axioms Hayashi.FiniteSampleOLS.ml_logLik_eq
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_6
#print axioms Hayashi.FiniteSampleOLS.prop_1_5
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_7
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_8
#print axioms Hayashi.FiniteSampleOLS.review_1_5_3
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_13a
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_13b
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_14a
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_14b
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_14c
#print axioms Hayashi.FiniteSampleOLS.review_1_5_5
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_17
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_19
#print axioms Hayashi.FiniteSampleOLS.ml_F_strictMono
#print axioms Hayashi.FiniteSampleOLS.review_1_5_2_sep
#print axioms Hayashi.FiniteSampleOLS.cr_varMat_posSemidef
#print axioms Hayashi.FiniteSampleOLS.cramer_rao_cov
#print axioms Hayashi.FiniteSampleOLS.review_1_5_1
#print axioms Hayashi.FiniteSampleOLS.cramer_rao
#print axioms Hayashi.FiniteSampleOLS.crClamp
#print axioms Hayashi.FiniteSampleOLS.cr_clamp_props
#print axioms Hayashi.FiniteSampleOLS.cr_twoPoint_memLp
#print axioms Hayashi.FiniteSampleOLS.cr_instance
#print axioms Hayashi.FiniteSampleOLS.cr_instance_apply
#print axioms Hayashi.FiniteSampleOLS.cr_errorMoments
#print axioms Hayashi.FiniteSampleOLS.cr_E_dot_dot
#print axioms Hayashi.FiniteSampleOLS.cr_odd_integral
#print axioms Hayashi.FiniteSampleOLS.cr_chisq_moments
#print axioms Hayashi.FiniteSampleOLS.scoreBeta
#print axioms Hayashi.FiniteSampleOLS.scoreGamma
#print axioms Hayashi.FiniteSampleOLS.cr_W_chiSq
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_15
#print axioms Hayashi.FiniteSampleOLS.review_1_5_4
#print axioms Hayashi.FiniteSampleOLS.eq_1_5_16
#print axioms Hayashi.FiniteSampleOLS.cr_info_beta
#print axioms Hayashi.FiniteSampleOLS.prop_1_6
#print axioms Hayashi.FiniteSampleOLS.cr_ols_regular
#print axioms Hayashi.FiniteSampleOLS.cr_prop_1_6_instance
#print axioms Hayashi.FiniteSampleOLS.cr_sigma2_bound
#print axioms Hayashi.FiniteSampleOLS.cr_sigma2_instance
#print axioms Hayashi.FiniteSampleOLS.cr_s2_not_attained
#print axioms Hayashi.FiniteSampleOLS.eq_1_1_8
#print axioms Hayashi.FiniteSampleOLS.eq_1_1_9
#print axioms Hayashi.FiniteSampleOLS.cond_cov_zero
#print axioms Hayashi.FiniteSampleOLS.cond_ar1
#print axioms Hayashi.FiniteSampleOLS.review_1_1_3
#print axioms Hayashi.FiniteSampleOLS.review_1_1_6
#print axioms Hayashi.FiniteSampleOLS.cond_unbiased
#print axioms Hayashi.FiniteSampleOLS.eq_1_3_2
#print axioms Hayashi.FiniteSampleOLS.cond_instance
#print axioms Hayashi.FiniteSampleOLS.review_1_3_4_a
#print axioms Hayashi.FiniteSampleOLS.review_1_3_4_b
#print axioms Hayashi.FiniteSampleOLS.costMu
#print axioms Hayashi.FiniteSampleOLS.costFn
#print axioms Hayashi.FiniteSampleOLS.cost_min_le
#print axioms Hayashi.FiniteSampleOLS.cost_min_attained
#print axioms Hayashi.FiniteSampleOLS.eq_1_7_2
#print axioms Hayashi.FiniteSampleOLS.eq_1_7_5_homog
#print axioms Hayashi.FiniteSampleOLS.cost_homog_iff
#print axioms Hayashi.FiniteSampleOLS.review_1_7_3
#print axioms Hayashi.FiniteSampleOLS.review_1_7_4
#print axioms Hayashi.FiniteSampleOLS.costR
#print axioms Hayashi.FiniteSampleOLS.costH
#print axioms Hayashi.FiniteSampleOLS.costH'
#print axioms Hayashi.FiniteSampleOLS.cost_W
#print axioms Hayashi.FiniteSampleOLS.cost_XH
#print axioms Hayashi.FiniteSampleOLS.eq_1_7_6
#print axioms Hayashi.FiniteSampleOLS.review_1_7_5
#print axioms Hayashi.FiniteSampleOLS.eq_1_7_4'
#print axioms Hayashi.FiniteSampleOLS.review_1_7_2
#print axioms Hayashi.FiniteSampleOLS.cost_printed_values
#print axioms Hayashi.FiniteSampleOLS.exercise_1_1
#print axioms Hayashi.FiniteSampleOLS.exercise_1_2
#print axioms Hayashi.FiniteSampleOLS.exercise_1_3_a
#print axioms Hayashi.FiniteSampleOLS.exercise_1_3_b
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_a
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_b
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_b_inverse
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_c
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_d
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_e
#print axioms Hayashi.FiniteSampleOLS.exercise_1_4_f
#print axioms Hayashi.FiniteSampleOLS.exercise_1_5_a
#print axioms Hayashi.FiniteSampleOLS.exercise_1_5_b
#print axioms Hayashi.FiniteSampleOLS.exercise_1_5_c
#print axioms Hayashi.FiniteSampleOLS.exercise_1_6_a
#print axioms Hayashi.FiniteSampleOLS.exercise_1_6_b
#print axioms Hayashi.FiniteSampleOLS.exercise_1_7_a
#print axioms Hayashi.FiniteSampleOLS.exercise_1_7_b
#print axioms Hayashi.FiniteSampleOLS.exercise_1_7_b_hint
#print axioms Hayashi.FiniteSampleOLS.exercise_1_7_b_printed_false
#print axioms Hayashi.FiniteSampleOLS.exercise_1_7_c
#print axioms Hayashi.FiniteSampleOLS.review_1_1_1
#print axioms Hayashi.FiniteSampleOLS.rqSimpleX
#print axioms Hayashi.FiniteSampleOLS.review_1_1_5
#print axioms Hayashi.FiniteSampleOLS.review_1_2_1
#print axioms Hayashi.FiniteSampleOLS.review_1_2_2
#print axioms Hayashi.FiniteSampleOLS.review_1_2_3
#print axioms Hayashi.FiniteSampleOLS.review_1_2_4
#print axioms Hayashi.FiniteSampleOLS.review_1_2_5
#print axioms Hayashi.FiniteSampleOLS.review_1_2_6
#print axioms Hayashi.FiniteSampleOLS.review_1_2_7
#print axioms Hayashi.FiniteSampleOLS.review_1_2_8
#print axioms Hayashi.FiniteSampleOLS.review_1_2_9
#print axioms Hayashi.FiniteSampleOLS.review_1_3_2
#print axioms Hayashi.FiniteSampleOLS.review_1_3_3
#print axioms Hayashi.FiniteSampleOLS.review_1_3_6
#print axioms Hayashi.FiniteSampleOLS.review_1_3_7
#print axioms Hayashi.FiniteSampleOLS.review_1_4_1
#print axioms Hayashi.FiniteSampleOLS.review_1_7_1
#print axioms Hayashi.FiniteSampleOLS.review_1_7_7
#print axioms Hayashi.FiniteSampleOLS.eq_1_1_15
#print axioms Hayashi.FiniteSampleOLS.review_1_1_2
#print axioms Hayashi.FiniteSampleOLS.eq_1_1_16_17
#print axioms Hayashi.FiniteSampleOLS.review_1_1_4
