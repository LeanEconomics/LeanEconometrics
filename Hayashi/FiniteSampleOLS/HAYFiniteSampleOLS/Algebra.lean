/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFMatrixAlgebra.Idempotent
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul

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
