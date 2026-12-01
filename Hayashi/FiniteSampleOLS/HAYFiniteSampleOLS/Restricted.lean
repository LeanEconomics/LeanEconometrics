/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Partitioned
import EMFMatrixAlgebra.Loewner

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
