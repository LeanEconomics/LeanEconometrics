import HAYFiniteSampleOLS.Restricted
import HAYFiniteSampleOLS.NormalTheory
import EMFSamplingDistributions.GaussianQuadratic
import EMFSamplingDistributions.StudentF
import EMFMatrixAlgebra.Loewner
import HANAsymptoticLeastSquares.JointDistribution
import HANAsymptoticLeastSquares.Functions
import EMFExtremumEstimators.Trinity
import EMFExtremumEstimators.Constrained
import EMFMatrixAlgebra.Calculus
import EMFAsymptotics.HeterogeneousCLT
import HANAsymptoticLeastSquares.Inference
import EMFAsymptotics.IndependentJoint
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Constrained least squares

Hansen, *Econometrics* (2022), §§8.1–8.3, pp. 196–199, and Exercises 8.1–8.3, 8.4(a), 8.5 and
8.22(a), pp. 218–220.

Hansen writes `q` linear restrictions as `R'β = c` with `R` of size `k × q` and rank `q`. Hayashi
(Chapter 1, `Hayashi.FiniteSampleOLS`) writes the same restrictions as `Rβ = r` with `R` of size
`q × k`; Hansen's constrained least squares estimator is therefore Hayashi's restricted least
squares estimator for the transposed matrix, and its first-order conditions, closed form and
minimising property are corollaries of Hayashi's `rls_foc`, `rls_foc_unique`, `rls_min` and
`rls_eq_of_min`.

Proved:
* `R'(X'X)⁻¹R > 0` for `X` of full column rank and `R` of rank `q` (p. 197, `cls_posDef`);
* (8.4) the expansion of `SSE(β)` (`eq_8_4`);
* (8.3) the CLS estimator minimises `SSE` over `R'β = c`, uniquely (`eq_8_3`);
* (8.6)–(8.7) the Lagrange first-order conditions with `λ̃ = [R'(X'X)⁻¹R]⁻¹(R'β̂ − c)`, and their
  unique solution (`eq_8_6_8_7`); (8.8) the closed form (`eq_8_8`); (8.9) the same formula with
  `Q̂_XX = n⁻¹X'X` (`eq_8_9`); Exercise 8.5, `R'β̃ = c` (`exercise_8_5`);
* (8.13) with an exclusion restriction (8.2) the CLS estimator is `(β̃₁, 0)` with `β̃₁` the short
  regression (8.12) (`eq_8_13`, Exercise 8.1 `exercise_8_1`), proved from the definition (8.3) by
  substitution (Hayashi's `rls_eq_substitution`) rather than by the book's block-inverse algebra;
* Exercise 8.2 (`β₁ = c`: OLS of `Y − X₁'c` on `X₂`, `exercise_8_2`), Exercise 8.3
  (`β₁ = −β₂`: OLS on `X₁ − X₂`, `exercise_8_3`), Exercise 8.4(a) (`β = 0`: `α̃ = Ȳ`,
  `exercise_8_4_a`) and Exercise 8.22(a) (`β₁ = 2β₂`: OLS on `2X₁ + X₂`, `exercise_8_22_a`).
  The ratio form `β₁/β₂ = 2` of Exercise 8.22 excludes `β₂ = 0`; on that set the CLS problem can
  have no solution (`exercise_8_22_ratio_no_min`, corrections item 7).
-/

namespace Hansen.RestrictedEstimation

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hansen, (8.8), p. 198: the constrained least squares estimator of `β` under `R'β = c`
(`R` is `k × q`). It is Hayashi's restricted least squares estimator for `Rβ = r` with `R'` in
place of `R`. -/
noncomputable def clsCoef (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    k → ℝ :=
  rlsCoef X y Rᵀ c

/-- Hansen, p. 197: the Lagrange multiplier `λ̃_cls = [R'(X'X)⁻¹R]⁻¹(R'β̂ − c)` (a `q`-vector). -/
noncomputable def clsLambda (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    q → ℝ :=
  rlsLambda X y Rᵀ c

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Hansen, (8.4), p. 197: `SSE(β) = Σ(Yᵢ − Xᵢ'β)² = Y'Y − 2Y'Xβ + β'X'Xβ`. -/
theorem eq_8_4 (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = y ⬝ᵥ y - 2 * (y ⬝ᵥ (X *ᵥ β)) + β ⬝ᵥ ((Xᵀ * X) *ᵥ β) := by
  rw [eq_1_2_2, alg_dot_mulVec X y β]

omit [DecidableEq q] in
/-- Hansen, p. 197: if `X'X > 0` and `R` (`k × q`) has rank `q`, then `R'(X'X)⁻¹R > 0` (in
particular it is invertible). Corollary of Hayashi's Review Question 1.4.3. -/
theorem cls_posDef (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) : (Rᵀ * (Xᵀ * X)⁻¹ * R).PosDef := by
  have h := review_1_4_3 X hX Rᵀ (by rw [rank_transpose, hR])
  rwa [transpose_transpose] at h

/-- The nonsingularity of `R'(X'X)⁻¹R` used throughout. -/
theorem cls_det_ne_zero (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) : (Rᵀ * (Xᵀ * X)⁻¹ * R).det ≠ 0 :=
  (cls_posDef X hX R hR).det_pos.ne'

omit [Fintype q] [DecidableEq q] in
/-- `R'(X'X)⁻¹R` written as Hayashi's `R(X'X)⁻¹R'` for the transposed matrix. -/
theorem cls_W_eq (X : Matrix n k ℝ) (R : Matrix k q ℝ) :
    Rᵀ * (Xᵀ * X)⁻¹ * Rᵀᵀ = Rᵀ * (Xᵀ * X)⁻¹ * R := by
  rw [transpose_transpose]

/-- Hansen, (8.3), p. 197: the CLS estimator satisfies the constraint and minimises `SSE(β)` over
`{β : R'β = c}`, and it is the only such minimiser. Corollary of Hayashi's `rls_min` and
`rls_eq_of_min`. -/
theorem eq_8_3 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (y : n → ℝ) (c : q → ℝ) :
    (Rᵀ *ᵥ clsCoef X y R c = c ∧ ∀ β, Rᵀ *ᵥ β = c → ssr X y (clsCoef X y R c) ≤ ssr X y β) ∧
      ∀ β, Rᵀ *ᵥ β = c → (∀ β', Rᵀ *ᵥ β' = c → ssr X y β ≤ ssr X y β') →
        β = clsCoef X y R c := by
  have hW : (Rᵀ * (Xᵀ * X)⁻¹ * Rᵀᵀ).det ≠ 0 := by
    rw [cls_W_eq]; exact cls_det_ne_zero X hX R hR
  exact ⟨rls_min X hX Rᵀ hW y c, fun β hβ hmin => rls_eq_of_min X hX Rᵀ hW y c hβ hmin⟩

/-- Hansen, (8.6)–(8.7), pp. 197–198: the CLS estimator and `λ̃_cls` solve the first-order
conditions `−X'Y + X'Xβ̃ + Rλ̃ = 0` and `R'β̃ − c = 0` of the Lagrangian (8.5), and they are the
only solution. Corollary of Hayashi's `rls_foc` and `rls_foc_unique`. -/
theorem eq_8_6_8_7 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (y : n → ℝ) (c : q → ℝ) :
    (-(Xᵀ *ᵥ y) + (Xᵀ * X) *ᵥ clsCoef X y R c + R *ᵥ clsLambda X y R c = 0 ∧
      Rᵀ *ᵥ clsCoef X y R c - c = 0) ∧
    ∀ β μ, -(Xᵀ *ᵥ y) + (Xᵀ * X) *ᵥ β + R *ᵥ μ = 0 → Rᵀ *ᵥ β - c = 0 →
      β = clsCoef X y R c ∧ μ = clsLambda X y R c := by
  have hW : (Rᵀ * (Xᵀ * X)⁻¹ * Rᵀᵀ).det ≠ 0 := by
    rw [cls_W_eq]; exact cls_det_ne_zero X hX R hR
  have hfoc : ∀ β μ, (-(Xᵀ *ᵥ y) + (Xᵀ * X) *ᵥ β + R *ᵥ μ = 0 ↔
      Xᵀ *ᵥ (y - X *ᵥ β) = Rᵀᵀ *ᵥ μ) := fun β μ => by
    rw [transpose_transpose, mulVec_sub, mulVec_mulVec]
    constructor
    · intro h; rw [← sub_eq_zero, ← neg_eq_zero, ← h]; abel
    · intro h; rw [← h]; abel
  obtain ⟨h1, h2⟩ := rls_foc X hX Rᵀ hW y c
  refine ⟨⟨(hfoc _ _).2 h1, sub_eq_zero.2 h2⟩, fun β μ hb hc => ?_⟩
  exact rls_foc_unique X hX Rᵀ hW y c ((hfoc β μ).1 hb) (sub_eq_zero.1 hc)

/-- Hansen, (8.8), p. 198: `β̃_cls = β̂_ols − (X'X)⁻¹R[R'(X'X)⁻¹R]⁻¹(R'β̂_ols − c)`. -/
theorem eq_8_8 (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    clsCoef X y R c = olsCoef X y -
      ((Xᵀ * X)⁻¹ * R * (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ olsCoef X y - c) := by
  rw [clsCoef, rlsCoef, rlsLambda, transpose_transpose]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, p. 197: `λ̃_cls = [R'(X'X)⁻¹R]⁻¹(R'β̂ − c)`. -/
theorem cls_lambda_eq (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    clsLambda X y R c = (Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c) := by
  rw [clsLambda, rlsLambda, transpose_transpose]

/-- `(aA)⁻¹ = a⁻¹A⁻¹` for `a ≠ 0` (also when `A` is singular, both sides being `0`). -/
theorem cls_inv_smul (A : Matrix k k ℝ) {a : ℝ} (ha : a ≠ 0) : (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · have := Matrix.inv_smul' A (Units.mk0 a ha) h
    rw [Units.smul_def, Units.val_mk0, Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0] at this
    exact this
  · have h2 : ¬ IsUnit (a • A).det := by
      rw [det_smul, IsUnit.mul_iff]
      exact fun h' => h h'.2
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h2, smul_zero]

/-- The weight `A⁻¹R(R'A⁻¹R)⁻¹` is unchanged when `A` is multiplied by a nonzero scalar. -/
theorem cls_weight_smul (A : Matrix k k ℝ) (R : Matrix k q ℝ) {a : ℝ} (ha : a ≠ 0) :
    (a • A)⁻¹ * R * (Rᵀ * (a • A)⁻¹ * R)⁻¹ = A⁻¹ * R * (Rᵀ * A⁻¹ * R)⁻¹ := by
  rw [cls_inv_smul A ha]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [cls_inv_smul _ (inv_ne_zero ha), Matrix.mul_smul, smul_smul, inv_inv, inv_mul_cancel₀ ha,
    one_smul]

/-- Hansen, (8.9), p. 198: with `Q̂_XX = n⁻¹X'X`,
`β̃_cls = β̂_ols − Q̂_XX⁻¹R(R'Q̂_XX⁻¹R)⁻¹(R'β̂_ols − c)`. -/
theorem eq_8_9 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    clsCoef X y R c = olsCoef X y -
      (((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * R *
        (Rᵀ * ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ olsCoef X y - c) := by
  rw [cls_weight_smul _ _ (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)), eq_8_8]

/-- Hansen, Exercise 8.5, p. 218: `β̃_cls` of (8.8) satisfies the constraint, `R'β̃_cls = c`. -/
theorem exercise_8_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (y : n → ℝ) (c : q → ℝ) :
    Rᵀ *ᵥ clsCoef X y R c = c :=
  (eq_8_3 X hX R hR y c).1.1

/-! ### Reparametrised restrictions -/

/-- `X'X > 0` and an injective `H` give `(XH)'(XH) > 0`. -/
theorem cls_gram_mul_det {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (H : Matrix k m ℝ) (hH : Function.Injective H.mulVec) :
    ((X * H)ᵀ * (X * H)).det ≠ 0 := by
  have hA : (Xᵀ * X).PosDef := (alg_gram_posDef_iff X).mpr hX
  have h := hA.conjTranspose_mul_mul_same hH
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have e : (X * H)ᵀ * (X * H) = Hᵀ * (Xᵀ * X) * H := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  exact h.det_pos.ne'

/-- CLS by substitution (Hansen, §8.3, p. 199: "the estimator can be found by applying least
squares to a reparameterized equation"): if `R` is injective (rank `q`), `R'β₀ = c`, `R'H = 0`,
`H` is injective and every solution of `R'β = c` is `β₀ + Hγ`, then
`β̃_cls = β₀ + H·β̂(XH, Y − Xβ₀)`. Corollary of Hayashi's `rls_eq_substitution`. -/
theorem cls_substitution {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix k q ℝ) (hR : Function.Injective R.mulVec)
    (y : n → ℝ) (c : q → ℝ) (β₀ : k → ℝ) (H : Matrix k m ℝ) (h0 : Rᵀ *ᵥ β₀ = c)
    (hRH : Rᵀ * H = 0) (hspan : ∀ β, Rᵀ *ᵥ β = c → ∃ γ, β = β₀ + H *ᵥ γ)
    (hH : Function.Injective H.mulVec) :
    clsCoef X y R c = β₀ + H *ᵥ olsCoef (X * H) (y - X *ᵥ β₀) := by
  have hW : (Rᵀ * (Xᵀ * X)⁻¹ * Rᵀᵀ).det ≠ 0 := by
    refine rls_W_det_ne_zero X hX Rᵀ fun z hz => hR ?_
    rw [mulVec_zero, ← vecMul_transpose]; exact hz
  exact rls_eq_substitution X hX Rᵀ hW y c β₀ H h0 hRH hspan (cls_gram_mul_det X hX H hH)

/-! ### Exclusion restrictions -/

variable {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

omit [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂] in
/-- The injection `β₁ ↦ (β₁, β₂)` with a prescribed second block. -/
theorem cls_fromRows_mulVec {m : Type*} [Fintype m] (A : Matrix k₁ m ℝ)
    (B : Matrix k₂ m ℝ) (γ : m → ℝ) :
    fromRows A B *ᵥ γ = Sum.elim (A *ᵥ γ) (B *ᵥ γ) := by
  funext i; cases i <;> rfl

/-- Hansen, (8.2), p. 196: the selector `R = [0; I_{k₂}]`, so that `R'β = β₂`. -/
def exclR (k₁ k₂ : Type*) [DecidableEq k₂] : Matrix (k₁ ⊕ k₂) k₂ ℝ := fromRows 0 1

omit [DecidableEq k₁] in
/-- `R'β = β₂` for the selector (8.2). -/
theorem cls_exclR_mulVec (β : k₁ ⊕ k₂ → ℝ) :
    (exclR k₁ k₂)ᵀ *ᵥ β = fun j => β (Sum.inr j) := by
  funext j
  simp [exclR, mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.one_apply]

omit [Fintype k₁] [DecidableEq k₁] in
/-- The selector (8.2) has full column rank (`R` injective). -/
theorem cls_exclR_injective : Function.Injective (exclR k₁ k₂).mulVec := by
  intro a b hab
  funext j
  have := congrFun hab (Sum.inr j)
  simpa [exclR, cls_fromRows_mulVec] using this

/-- Hansen, (8.12)–(8.13), p. 199, and Exercise 8.1, p. 218: under the exclusion restriction
`β₂ = 0` ((8.2) with `c = 0`) the CLS estimator in `Y = X₁'β₁ + X₂'β₂ + e` is `(β̃₁, 0)`, where
`β̃₁ = (X₁'X₁)⁻¹X₁'Y` is the OLS regression of `Y` on `X₁` alone. -/
theorem eq_8_13 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    clsCoef (fromCols X₁ X₂) y (exclR k₁ k₂) 0 = Sum.elim (olsCoef X₁ y) 0 := by
  have hH : Function.Injective (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ)).mulVec := by
    intro a b hab
    have := congrFun hab
    funext j
    simpa [cls_fromRows_mulVec] using this (Sum.inl j)
  have h := cls_substitution (fromCols X₁ X₂) hX (exclR k₁ k₂) cls_exclR_injective y 0 0
    (fromRows 1 0) (by rw [mulVec_zero])
    (by rw [exclR, transpose_fromRows, fromCols_mul_fromRows]; simp)
    (fun β hβ => ⟨fun j => β (Sum.inl j), by
      rw [cls_exclR_mulVec] at hβ
      funext i
      cases i with
      | inl j => simp
      | inr j => simpa [cls_fromRows_mulVec] using congrFun hβ j⟩) hH
  rw [h, fromCols_mul_fromRows]
  simp

/-- Hansen, Exercise 8.1, p. 218: the CLS estimator under `β₂ = 0` is the OLS regression of `Y`
on `X₁`. -/
theorem exercise_8_1 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => clsCoef (fromCols X₁ X₂) y (exclR k₁ k₂) 0 (Sum.inl j)) = olsCoef X₁ y ∧
      (fun j => clsCoef (fromCols X₁ X₂) y (exclR k₁ k₂) 0 (Sum.inr j)) = 0 := by
  rw [eq_8_13 X₁ X₂ hX y]
  exact ⟨rfl, rfl⟩

/-- The selector `R = [I_{k₁}; 0]`, so that `R'β = β₁` (Exercise 8.2). -/
def exclR₁ (k₁ k₂ : Type*) [DecidableEq k₁] : Matrix (k₁ ⊕ k₂) k₁ ℝ := fromRows 1 0

/-- Hansen, Exercise 8.2, p. 218: under `β₁ = c` the CLS estimator in
`Y = X₁'β₁ + X₂'β₂ + e` is `(c, β̃₂)` with `β̃₂` the OLS regression of `Y − X₁'c` on `X₂`. -/
theorem exercise_8_2 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) (c : k₁ → ℝ) :
    clsCoef (fromCols X₁ X₂) y (exclR₁ k₁ k₂) c =
      Sum.elim c (olsCoef X₂ (y - X₁ *ᵥ c)) := by
  have hRm : ∀ β : k₁ ⊕ k₂ → ℝ, (exclR₁ k₁ k₂)ᵀ *ᵥ β = fun j => β (Sum.inl j) := fun β => by
    funext j
    simp [exclR₁, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  have hR : Function.Injective (exclR₁ k₁ k₂).mulVec := by
    intro a b hab
    funext j
    have := congrFun hab (Sum.inl j)
    simpa [exclR₁, cls_fromRows_mulVec] using this
  have hH : Function.Injective (fromRows (0 : Matrix k₁ k₂ ℝ) (1 : Matrix k₂ k₂ ℝ)).mulVec := by
    intro a b hab
    have := congrFun hab
    funext j
    simpa [cls_fromRows_mulVec] using this (Sum.inr j)
  have h := cls_substitution (fromCols X₁ X₂) hX (exclR₁ k₁ k₂) hR y c (Sum.elim c 0)
    (fromRows 0 1) (by rw [hRm]; rfl)
    (by rw [exclR₁, transpose_fromRows, fromCols_mul_fromRows]; simp)
    (fun β hβ => ⟨fun j => β (Sum.inr j), by
      rw [hRm] at hβ
      funext i
      cases i with
      | inl j => simpa [cls_fromRows_mulVec] using congrFun hβ j
      | inr j => simp⟩) hH
  have hXb : fromCols X₁ X₂ *ᵥ Sum.elim c 0 = X₁ *ᵥ c := by
    funext i; simp [mulVec, dotProduct, Fintype.sum_sum_type, fromCols]
  rw [h, fromCols_mul_fromRows, hXb]
  funext i
  cases i <;> simp

/-- The restriction matrix of `β₁ + β₂ = 0` (`β₁ = −β₂`, Exercise 8.3): `R = [I; I]`. -/
def sumR (k₁ : Type*) [DecidableEq k₁] : Matrix (k₁ ⊕ k₁) k₁ ℝ := fromRows 1 1

/-- Hansen, Exercise 8.3, p. 218: with `β₁`, `β₂` of the same dimension, the CLS estimator under
`β₁ = −β₂` is `(β̃₁, −β̃₁)` where `β̃₁` is the OLS regression of `Y` on `X₁ − X₂`. -/
theorem exercise_8_3 (X₁ X₂ : Matrix n k₁ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    clsCoef (fromCols X₁ X₂) y (sumR k₁) 0 =
      Sum.elim (olsCoef (X₁ - X₂) y) (-olsCoef (X₁ - X₂) y) := by
  have hRm : ∀ β : k₁ ⊕ k₁ → ℝ, (sumR k₁)ᵀ *ᵥ β = fun j => β (Sum.inl j) + β (Sum.inr j) :=
    fun β => by
      funext j
      simp [sumR, mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
  have hR : Function.Injective (sumR k₁).mulVec := by
    intro a b hab
    funext j
    have := congrFun hab (Sum.inl j)
    simpa [sumR, cls_fromRows_mulVec] using this
  have hH : Function.Injective (fromRows (1 : Matrix k₁ k₁ ℝ) (-1 : Matrix k₁ k₁ ℝ)).mulVec := by
    intro a b hab
    have := congrFun hab
    funext j
    simpa [cls_fromRows_mulVec] using this (Sum.inl j)
  have h := cls_substitution (fromCols X₁ X₂) hX (sumR k₁) hR y 0 0
    (fromRows 1 (-1)) (by rw [mulVec_zero])
    (by rw [sumR, transpose_fromRows, fromCols_mul_fromRows]; simp)
    (fun β hβ => ⟨fun j => β (Sum.inl j), by
      rw [hRm] at hβ
      funext i
      cases i with
      | inl j => simp
      | inr j =>
        have : β (Sum.inl j) + β (Sum.inr j) = 0 := by simpa using congrFun hβ j
        simp only [zero_add, cls_fromRows_mulVec, Sum.elim_inr, neg_mulVec, one_mulVec,
          Pi.neg_apply]
        linarith⟩) hH
  have e : X₁ * (1 : Matrix k₁ k₁ ℝ) + X₂ * (-1 : Matrix k₁ k₁ ℝ) = X₁ - X₂ := by
    rw [Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one, sub_eq_add_neg]
  rw [h, fromCols_mul_fromRows, e]
  funext i
  cases i
  · simp
  · simp [neg_mulVec]

/-! ### Single-regressor least squares -/

/-- The `n × 1` data matrix of a single regressor `z`. -/
def colMat (z : n → ℝ) : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => z i

omit [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- OLS on a single regressor: `β̂ = z'y/z'z`. -/
theorem cls_ols_colMat (z : n → ℝ) (y : n → ℝ) :
    olsCoef (colMat z) y = fun _ => (z ⬝ᵥ y) / (z ⬝ᵥ z) := by
  have hg : (colMat z)ᵀ * colMat z = !![z ⬝ᵥ z] := by
    ext i j; fin_cases i; fin_cases j; simp [colMat, mul_apply, dotProduct]
  funext i
  fin_cases i
  rw [olsCoef, hg]
  simp [mulVec, dotProduct, colMat, Ring.inverse_eq_inv', div_eq_inv_mul,
    Finset.mul_sum]

/-- Hansen, Exercise 8.4(a), p. 218: in `Y = α + X'β + e` under `β = 0` the CLS estimator of `α`
is the sample mean `Ȳ` (and `β̃ = 0`). -/
theorem exercise_8_4_a [Nonempty n] (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (colMat fun _ : n => (1 : ℝ)) X₂)ᵀ *
      fromCols (colMat fun _ : n => (1 : ℝ)) X₂).det ≠ 0) (y : n → ℝ) :
    clsCoef (fromCols (colMat fun _ : n => (1 : ℝ)) X₂) y (exclR (Fin 1) k₂) 0 =
      Sum.elim (fun _ => sampleMean y) 0 := by
  rw [eq_8_13 _ X₂ hX y, cls_ols_colMat]
  congr 2
  funext _
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [sampleMean, dotProduct]

/-- The restriction `β₁ − 2β₂ = 0` of Exercise 8.22 (`k = 2`, `q = 1`). -/
def ratioR : Matrix (Fin 2) (Fin 1) ℝ := !![1; -2]

/-- Hansen, Exercise 8.22(a), p. 220: in `Y = X₁β₁ + X₂β₂ + e` (scalar regressors) under
`β₁ = 2β₂` the CLS estimator is `β̃₂ = Σ(2X₁ᵢ + X₂ᵢ)Yᵢ/Σ(2X₁ᵢ + X₂ᵢ)²`, `β̃₁ = 2β̃₂`: least
squares of `Y` on `2X₁ + X₂`. -/
theorem exercise_8_22_a (X : Matrix n (Fin 2) ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    clsCoef X y ratioR 0 =
      ![2 * ((fun i => 2 * X i 0 + X i 1) ⬝ᵥ y / ((fun i => 2 * X i 0 + X i 1) ⬝ᵥ
          (fun i => 2 * X i 0 + X i 1))),
        (fun i => 2 * X i 0 + X i 1) ⬝ᵥ y / ((fun i => 2 * X i 0 + X i 1) ⬝ᵥ
          (fun i => 2 * X i 0 + X i 1))] := by
  have hRm : ∀ β : Fin 2 → ℝ, ratioRᵀ *ᵥ β = fun _ => β 0 - 2 * β 1 := fun β => by
    funext j; fin_cases j; simp [ratioR, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hR : Function.Injective ratioR.mulVec := by
    intro a b hab
    funext j; fin_cases j
    have := congrFun hab 0
    simpa [ratioR, mulVec, dotProduct] using this
  set H : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1] with hHdef
  have hH : Function.Injective H.mulVec := by
    intro a b hab
    funext j; fin_cases j
    have := congrFun hab 1
    simpa [hHdef, mulVec, dotProduct] using this
  have h := cls_substitution X hX ratioR hR y 0 0 H (by rw [mulVec_zero])
    (by ext i j; fin_cases i; fin_cases j; simp [ratioR, hHdef, mul_apply, Fin.sum_univ_two])
    (fun β hβ => ⟨fun _ => β 1, by
      rw [hRm] at hβ
      have := congrFun hβ 0
      simp only [Pi.zero_apply] at this
      funext i; fin_cases i
      · simp [hHdef, dotProduct]; linarith
      · simp [hHdef, dotProduct]⟩) hH
  have hXH : X * H = colMat fun i => 2 * X i 0 + X i 1 := by
    ext i j; fin_cases j; simp [hHdef, colMat, mul_apply, Fin.sum_univ_two]; ring
  rw [h, hXH, mulVec_zero, sub_zero, cls_ols_colMat]
  funext i; fin_cases i <;> simp [hHdef, dotProduct]

/-- Hansen, Exercise 8.22, p. 220, read literally (corrections item 7): over the ratio set
`{β : β₁/β₂ = 2}` (which excludes `β₂ = 0`) the least squares problem can have no minimiser.
With `X = I₂` and `Y = (1, −2)'`, `SSE(2t, t) = (2t − 1)² + (t + 2)² = 5t² + 5` has infimum `5`
over `t ≠ 0`, attained only at the excluded `t = 0`. -/
theorem exercise_8_22_ratio_no_min :
    ¬ ∃ β : Fin 2 → ℝ, β 0 / β 1 = 2 ∧
      ∀ β' : Fin 2 → ℝ, β' 0 / β' 1 = 2 →
        ssr (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -2] β ≤ ssr 1 ![1, -2] β' := by
  rintro ⟨β, hβ, hmin⟩
  have hb1 : β 1 ≠ 0 := by
    intro h; rw [h, div_zero] at hβ; norm_num at hβ
  have hb0 : β 0 = 2 * β 1 := by
    field_simp at hβ; linarith
  have hssr : ∀ t : ℝ, ssr (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, -2] ![2 * t, t] = 5 * t ^ 2 + 5 :=
    fun t => by simp [ssr, dotProduct, Fin.sum_univ_two]; ring
  have hβeq : β = ![2 * β 1, β 1] := by
    funext i; fin_cases i <;> simp [hb0]
  set s := |β 1| / 2 with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (abs_ne_zero.2 hb1) two_ne_zero
  have h := hmin ![2 * s, s] (by simp [hs0])
  rw [hβeq, hssr, hssr] at h
  have : s ^ 2 < β 1 ^ 2 := by
    rw [hs, div_pow, sq_abs]
    have := pow_pos (abs_pos.2 hb1) 2
    rw [sq_abs] at this
    linarith
  linarith

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Minimum distance and efficient minimum distance: the algebra

Hansen, *Econometrics* (2022), §8.5, (8.24) of §8.6, §§8.8–8.9, §8.11, §8.13 and §8.16,
pp. 202–218, with Exercises 8.4(b), 8.10, 8.14–8.17 and 8.18(a), pp. 218–220.

The minimum distance estimator minimises `J(β) = n(β̂ − β)'Ŵ(β̂ − β)` over `R'β = c`; everything
here is deterministic matrix algebra in `β̂`, `Ŵ`, `V_β` (the limits are in `Asymptotics`).

Proved:
* (8.21) `SSE(β) = nσ̂² + J⁰(β)` (`eq_8_21`); (8.22)–(8.23) the Lagrange conditions and the closed
  form, which is the unique constrained minimiser of `J` (`eq_8_22`, `eq_8_23`); Exercise 8.10:
  with `Ŵ = Q̂_XX` it is CLS (`exercise_8_10`);
* `β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` when `R'β = c` (`md_sub`), and (8.24):
  `(I − W⁻¹R(R'W⁻¹R)⁻¹R')V_β(I − W⁻¹R(R'W⁻¹R)⁻¹R')' = V_β(W)` (`eq_8_24`);
* Exercise 8.14 (`V_β(V_β⁻¹) = V_β,emd`, `exercise_8_14`), (8.27) (Exercise 8.15, `eq_8_27`) and
  (8.28) (`eq_8_28`, through the identity `V_β(W) − V_β,emd = (P_W − P_V)V_β(P_W − P_V)'`,
  `md_diff_eq`); the reparametrised form of (8.28) is F1's efficient-weight sandwich inequality
  `loewner_sandwich` (`md_sandwich`);
* §8.16: the block computations of the proof of (8.28), with the corrected `(2,2)` block
  (`sec_8_16_blocks`) and a counterexample to the printed one (`sec_8_16_printed_false`,
  corrections item 1);
* the Hausman equality (8.37) in its algebraic form (`eq_8_37_alg`);
* (8.30)–(8.31) for the exclusion restriction (`eq_8_30`, `eq_8_31`), Exercise 8.4(b)
  (`exercise_8_4_b`), and the numbers (8.32)–(8.34) of the heteroskedastic design of §7.4
  (`eq_8_32_8_34`, Exercise 8.17);
* Exercise 8.18(a): EMD under `β₁ = β₂` with independent samples is
  `(V̂₁⁻¹ + V̂₂⁻¹)⁻¹(V̂₁⁻¹β̂₁ + V̂₂⁻¹β̂₂)`, with variance `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`);
* (8.38)–(8.39): the minimum distance projection `β*_md` is the constrained minimiser of
  `(β − β₀)'W(β − β₀)` (`eq_8_38_argmin`).
-/

namespace Hansen.RestrictedEstimation

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS

variable {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hansen, (8.19), p. 202: the minimum distance criterion `J(β) = n(β̂ − β)'Ŵ(β̂ − β)`. -/
noncomputable def mdJ (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (β : k → ℝ) : ℝ :=
  nn * ((b - β) ⬝ᵥ (W *ᵥ (b - β)))

/-- Hansen, (8.23), p. 203: `β̃_md = β̂ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(R'β̂ − c)`. -/
noncomputable def mdCoef (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    k → ℝ :=
  b - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)

/-- Hansen, (8.22), p. 203: `λ̃_md = n(R'Ŵ⁻¹R)⁻¹(R'β̂ − c)`. -/
noncomputable def mdLambda (nn : ℝ) (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) : q → ℝ :=
  nn • ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c))

/-- The linear map `Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` of (8.40). -/
noncomputable def mdP (W : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  1 - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ

/-- Hansen, (8.24), p. 204: `V_β(W) = V_β − W⁻¹R(R'W⁻¹R)⁻¹R'V_β − V_βR(R'W⁻¹R)⁻¹R'W⁻¹
+ W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹`. -/
noncomputable def mdV (V W : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  V - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V - V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ +
    W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹

/-- Hansen, (8.26), p. 206: `V_β,emd = V_β − V_βR(R'V_βR)⁻¹R'V_β`. -/
noncomputable def emdV (V : Matrix k k ℝ) (R : Matrix k q ℝ) : Matrix k k ℝ :=
  V - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V

omit [Fintype q] [DecidableEq q] in
/-- `(W⁻¹)' = W⁻¹` for symmetric `W`. -/
theorem md_inv_transpose {W : Matrix k k ℝ} (hW : Wᵀ = W) : W⁻¹ᵀ = W⁻¹ := by
  rw [transpose_nonsing_inv, hW]

omit [DecidableEq k] in
/-- `(R'WR)⁻¹` is symmetric for symmetric `W` (in right-associated form). -/
theorem md_lam_transpose {W : Matrix k k ℝ} (hW : Wᵀ = W) (R : Matrix k q ℝ) :
    (Rᵀ * (W * R))⁻¹ᵀ = (Rᵀ * (W * R))⁻¹ := by
  rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hW,
    Matrix.mul_assoc]

omit [DecidableEq k] [DecidableEq q] in
/-- `R'WR > 0` for `W > 0` and `R` of rank `q` (Hansen, p. 197). -/
theorem md_RWR_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (Rᵀ * W * R).PosDef :=
  (theorem_A_4_1 W R).2 hW hR

omit [DecidableEq q] in
/-- `R'W⁻¹R > 0` for `W > 0` and `R` of rank `q`. -/
theorem md_RWiR_posDef {W : Matrix k k ℝ} (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (Rᵀ * W⁻¹ * R).PosDef :=
  md_RWR_posDef hW.inv hR

/-- Exercise 8.5 for minimum distance: `R'β̃_md = c` whenever `R'Ŵ⁻¹R` is nonsingular. -/
theorem md_constraint (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) : Rᵀ *ᵥ mdCoef b W R c = c := by
  have hu := isUnit_iff_ne_zero.mpr hRW
  have e : Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c)) =
      ((Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [mdCoef, mulVec_sub, e, mul_nonsing_inv _ hu, one_mulVec]
  abel

/-- Hansen, (8.40), first two lines: if `R'β = c`, then
`β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` (an exact identity). -/
theorem md_sub (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) {β : k → ℝ} {c : q → ℝ}
    (hβ : Rᵀ *ᵥ β = c) : mdCoef b W R c - β = mdP W R *ᵥ (b - β) := by
  rw [mdCoef, mdP, sub_mulVec, one_mulVec, ← hβ, ← mulVec_sub]
  simp only [mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Hansen, (8.39)–(8.40): for any `c*`, with `β*ₙ = β − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(c* − c)` and
`R'β = c*`, `β̃_md − β*ₙ = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)`. -/
theorem md_sub_pseudo (b : k → ℝ) (W : Matrix k k ℝ) (R : Matrix k q ℝ) {β : k → ℝ}
    {c cs : q → ℝ} (hβ : Rᵀ *ᵥ β = cs) :
    mdCoef b W R c - (β - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (cs - c)) =
      mdP W R *ᵥ (b - β) := by
  rw [← md_sub b W R hβ, mdCoef, mdCoef, ← hβ]
  simp only [mulVec_sub]
  abel

/-! ### Minimisation -/

omit [DecidableEq q] in
/-- The Pythagorean decomposition behind (8.23): for `R'β = c` and symmetric invertible `W`,
`(β̂ − β)'W(β̂ − β) = (β̂ − β̃)'W(β̂ − β̃) + (β̃ − β)'W(β̃ − β)`. -/
theorem md_decomp [DecidableEq q] (b : k → ℝ) {W : Matrix k k ℝ} (hWt : Wᵀ = W)
    (hW : W.det ≠ 0) (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ)
    {β : k → ℝ} (hβ : Rᵀ *ᵥ β = c) :
    (b - β) ⬝ᵥ (W *ᵥ (b - β)) =
      (b - mdCoef b W R c) ⬝ᵥ (W *ᵥ (b - mdCoef b W R c)) +
        (mdCoef b W R c - β) ⬝ᵥ (W *ᵥ (mdCoef b W R c - β)) := by
  have hWu := isUnit_iff_ne_zero.mpr hW
  set d := b - mdCoef b W R c with hd
  set u := mdCoef b W R c - β with hu
  have hdv : d = (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) := by
    rw [hd, mdCoef, sub_sub_cancel]
  have hWd : W *ᵥ d = R *ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c)) := by
    rw [hdv, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hRu : Rᵀ *ᵥ u = 0 := by
    rw [hu, mulVec_sub, md_constraint b W R c hRW, hβ, sub_self]
  have hcross : d ⬝ᵥ (W *ᵥ u) = 0 := by
    rw [alg_dot_mulVec, hWt, hWd, dotProduct_comm, alg_dot_mulVec, hRu, zero_dotProduct]
  have hsplit : b - β = d + u := by rw [hd, hu]; abel
  have hcross' : u ⬝ᵥ (W *ᵥ d) = 0 := by
    rw [alg_dot_mulVec, hWt, dotProduct_comm]; exact hcross
  rw [hsplit, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross, hcross']
  ring

/-- Hansen, (8.23), p. 203 (with the definition of `β̃_md` on p. 203): for `Ŵ > 0`, `R` of rank
`q` and `n > 0`, `β̃_md` satisfies `R'β̃_md = c`, minimises `J(β)` over `R'β = c`, and is the only
minimiser. -/
theorem eq_8_23 {nn : ℝ} (hn : 0 < nn) (b : k → ℝ) {W : Matrix k k ℝ} (hW : W.PosDef)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) :
    (Rᵀ *ᵥ mdCoef b W R c = c ∧
      ∀ β, Rᵀ *ᵥ β = c → mdJ nn b W (mdCoef b W R c) ≤ mdJ nn b W β) ∧
    ∀ β, Rᵀ *ᵥ β = c → (∀ β', Rᵀ *ᵥ β' = c → mdJ nn b W β ≤ mdJ nn b W β') →
      β = mdCoef b W R c := by
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hRW : (Rᵀ * W⁻¹ * R).det ≠ 0 := (md_RWiR_posDef hW hR).det_pos.ne'
  have hdet : W.det ≠ 0 := hW.det_pos.ne'
  have hc := md_constraint b W R c hRW
  have hnn : ∀ v : k → ℝ, 0 ≤ v ⬝ᵥ (W *ᵥ v) := fun v => by
    have := hW.posSemidef.dotProduct_mulVec_nonneg v
    simpa using this
  refine ⟨⟨hc, fun β hβ => ?_⟩, fun β hβ hmin => ?_⟩
  · rw [mdJ, mdJ, md_decomp b hWt hdet R hRW c hβ]
    have := hnn (mdCoef b W R c - β)
    nlinarith
  · have h1 := hmin _ hc
    rw [mdJ, mdJ, md_decomp b hWt hdet R hRW c hβ] at h1
    have h0 : (mdCoef b W R c - β) ⬝ᵥ (W *ᵥ (mdCoef b W R c - β)) = 0 := by
      have := hnn (mdCoef b W R c - β)
      nlinarith
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos (x := mdCoef b W R c - β)
      (sub_ne_zero.mpr (Ne.symm hne))
    simp only [star_trivial] at hpos
    linarith

/-- Hansen, (8.22)–(8.23), p. 203 (Exercise 8.10): the pair `(β̃_md, λ̃_md)` solves the first-order
conditions `−nŴ(β̂ − β) + Rλ = 0`, `R'β − c = 0` of `½J(β) + λ'(R'β − c)`, and is their only
solution. -/
theorem eq_8_22 {nn : ℝ} (hn : nn ≠ 0) (b : k → ℝ) {W : Matrix k k ℝ} (hW : W.det ≠ 0)
    (R : Matrix k q ℝ) (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (c : q → ℝ) :
    (-(nn • (W *ᵥ (b - mdCoef b W R c))) + R *ᵥ mdLambda nn b W R c = 0 ∧
      Rᵀ *ᵥ mdCoef b W R c - c = 0) ∧
    ∀ β μ, -(nn • (W *ᵥ (b - β))) + R *ᵥ μ = 0 → Rᵀ *ᵥ β - c = 0 →
      β = mdCoef b W R c ∧ μ = mdLambda nn b W R c := by
  have hWu := isUnit_iff_ne_zero.mpr hW
  have hRu := isUnit_iff_ne_zero.mpr hRW
  have hWd : W *ᵥ (b - mdCoef b W R c) = R *ᵥ ((Rᵀ * W⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ b - c)) := by
    rw [mdCoef, sub_sub_cancel, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hWu, Matrix.one_mul]
  refine ⟨⟨?_, sub_eq_zero.mpr (md_constraint b W R c hRW)⟩, fun β μ h1 h2 => ?_⟩
  · rw [hWd, mdLambda, mulVec_smul, neg_add_eq_zero]
  · have hb : b - β = nn⁻¹ • (W⁻¹ *ᵥ (R *ᵥ μ)) := by
      have : nn • (W *ᵥ (b - β)) = R *ᵥ μ := neg_add_eq_zero.mp h1
      rw [← this, mulVec_smul, smul_smul, inv_mul_cancel₀ hn, one_smul, mulVec_mulVec,
        nonsing_inv_mul _ hWu, one_mulVec]
    have hμ : μ = mdLambda nn b W R c := by
      have e : Rᵀ *ᵥ b - c = nn⁻¹ • ((Rᵀ * W⁻¹ * R) *ᵥ μ) := by
        have : Rᵀ *ᵥ b - c = Rᵀ *ᵥ (b - β) := by rw [mulVec_sub, sub_eq_zero.mp h2]
        rw [this, hb, mulVec_smul]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [mdLambda, e, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hRu, one_mulVec, smul_smul,
        mul_inv_cancel₀ hn, one_smul]
    refine ⟨?_, hμ⟩
    have : β = b - nn⁻¹ • (W⁻¹ *ᵥ (R *ᵥ μ)) := by rw [← hb]; abel
    rw [this, hμ, mdLambda, mdCoef, mulVec_smul, mulVec_smul, smul_smul, inv_mul_cancel₀ hn,
      one_smul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

variable {n : Type*} [Fintype n]

/-- Hansen, (8.21), p. 203: with `σ̂² = n⁻¹ Σ êᵢ²` and `J⁰(β) = n(β̂ − β)'Q̂_XX(β̂ − β)`,
`Q̂_XX = n⁻¹X'X`, `SSE(β) = nσ̂² + J⁰(β)`. -/
theorem eq_8_21 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (β : k → ℝ) :
    ssr X y β = Fintype.card n * (olsResid X y ⬝ᵥ olsResid X y / Fintype.card n) +
      mdJ (Fintype.card n) (olsCoef X y) ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)) β := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [(eq_1_2_1 X hX y β).1, mdJ, smul_mulVec, dotProduct_smul, smul_eq_mul, ssr, ← olsResid]
  field_simp

/-- Hansen, Exercise 8.10, p. 219 (and p. 203): the minimum distance estimator with
`Ŵ = Q̂_XX = n⁻¹X'X` is the CLS estimator. -/
theorem exercise_8_10 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    mdCoef (olsCoef X y) ((Fintype.card n : ℝ)⁻¹ • (Xᵀ * X)) R c = clsCoef X y R c := by
  rw [eq_8_9, mdCoef]

/-! ### Asymptotic variances: (8.24)–(8.28) -/

/-- Hansen, (8.24), p. 204: `(Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R')V_β(Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R')' = V_β(W)` for
symmetric `W`. -/
theorem eq_8_24 (V : Matrix k k ℝ) {W : Matrix k k ℝ} (hW : Wᵀ = W) (R : Matrix k q ℝ) :
    mdP W R * V * (mdP W R)ᵀ = mdV V W R := by
  have hWi := md_inv_transpose hW
  have hL := md_lam_transpose (W := W⁻¹) hWi R
  simp only [mdP, mdV, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, hWi, hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

omit [DecidableEq k] in
/-- `V_β,emd` is symmetric when `V_β` is. -/
theorem md_emdV_transpose {V : Matrix k k ℝ} (hV : Vᵀ = V) (R : Matrix k q ℝ) :
    (emdV V R)ᵀ = emdV V R := by
  have hL := md_lam_transpose hV R
  simp only [emdV, transpose_sub, transpose_mul, transpose_transpose, hV, Matrix.mul_assoc, hL]

omit [DecidableEq k] in
/-- `R'V_β,emd = 0` and `V_β,emd R = 0`. -/
theorem md_emdV_R {V : Matrix k k ℝ} {R : Matrix k q ℝ} (hRV : (Rᵀ * V * R).det ≠ 0) :
    Rᵀ * emdV V R = 0 ∧ emdV V R * R = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hRV
  constructor
  · have e : Rᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) = (Rᵀ * V * R) * (Rᵀ * V * R)⁻¹ * (Rᵀ * V) :=
      by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.mul_sub, e, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  · have e : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R = V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) :=
      by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.sub_mul, e, nonsing_inv_mul _ hu, Matrix.mul_one, sub_self]

/-- Hansen, Exercise 8.14, p. 219: (8.26) is (8.24) with `W = V_β⁻¹`: `V_β(V_β⁻¹) = V_β,emd`. -/
theorem exercise_8_14 {V : Matrix k k ℝ} (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) : mdV V V⁻¹ R = emdV V R := by
  have hu := isUnit_iff_ne_zero.mpr hRV
  rw [mdV, emdV, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)]
  have key : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V =
      V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
    have e : V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V =
        V * R * ((Rᵀ * V * R)⁻¹ * (Rᵀ * V * R)) * (Rᵀ * V * R)⁻¹ * Rᵀ * V := by
      simp only [Matrix.mul_assoc]
    rw [e, nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [key]
  abel

omit [DecidableEq k] in
/-- Hansen, (8.27), p. 206 (Exercise 8.15): `V_β,emd ≤ V_β` for `V_β > 0` and `R` of rank `q`:
`V_β − V_β,emd = V_βR(R'V_βR)⁻¹R'V_β ≥ 0`. -/
theorem eq_8_27 {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (V - emdV V R).PosSemidef := by
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hP := (md_RWR_posDef hV hR).inv.posSemidef.mul_mul_conjTranspose_same (V * R)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hVt] at hP
  have e : V - emdV V R = V * R * (Rᵀ * V * R)⁻¹ * (Rᵀ * V) := by
    rw [emdV, sub_sub_cancel]; simp only [Matrix.mul_assoc]
  rwa [e]

/-- The key identity behind (8.28): with `P_W = Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'`,
`V_β(W) − V_β,emd = (P_W − P_{V⁻¹})V_β(P_W − P_{V⁻¹})'` (for symmetric invertible `V_β`, `W`). -/
theorem md_diff_eq {V W : Matrix k k ℝ} (hVt : Vᵀ = V) (hV : V.det ≠ 0) (hWt : Wᵀ = W)
    (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) :
    (mdP W R - mdP V⁻¹ R) * V * (mdP W R - mdP V⁻¹ R)ᵀ = mdV V W R - emdV V R := by
  have hVu := isUnit_iff_ne_zero.mpr hV
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ hVu
  have hVit : (V⁻¹)ᵀ = V⁻¹ := md_inv_transpose hVt
  have hBV : mdP V⁻¹ R * V = emdV V R := by
    rw [mdP, hVi, Matrix.sub_mul, Matrix.one_mul, emdV]
  obtain ⟨hRE, hER⟩ := md_emdV_R hRV
  have hEt := md_emdV_transpose hVt R
  -- `E P' = E` for `P = P_W` and `P = P_{V⁻¹}`
  have hEP : ∀ U : Matrix k k ℝ, emdV V R * (1 - U * R * (Rᵀ * U * R)⁻¹ * Rᵀ)ᵀ = emdV V R :=
    fun U => by
      rw [transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one]
      have : emdV V R * (U * R * (Rᵀ * U * R)⁻¹ * Rᵀ)ᵀ = 0 := by
        rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, hER, Matrix.zero_mul]
      rw [this, sub_zero]
  have hBVB : mdP V⁻¹ R * V * (mdP V⁻¹ R)ᵀ = emdV V R := by rw [hBV, mdP, hEP]
  have hBVA : mdP V⁻¹ R * V * (mdP W R)ᵀ = emdV V R := by rw [hBV, mdP, hEP]
  have hAVB : mdP W R * V * (mdP V⁻¹ R)ᵀ = emdV V R := by
    have := congrArg transpose hBVA
    rwa [transpose_mul, transpose_mul, transpose_transpose, hVt, hEt, ← Matrix.mul_assoc]
      at this
  have hAVA := eq_8_24 V hWt R
  rw [transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAVA, hAVB,
    hBVA, hBVB]
  abel

/-- Hansen, (8.28), p. 206 (proved in §8.16, p. 217): for `V_β > 0`, any `W > 0` and `R` of rank
`q`, `V_β,emd ≤ V_β(W)`. -/
theorem eq_8_28 {V W : Matrix k k ℝ} (hV : V.PosDef) (hW : W.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) : (mdV V W R - emdV V R).PosSemidef := by
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  rw [← md_diff_eq hVt hV.det_pos.ne' hWt R (md_RWR_posDef hV hR).det_pos.ne']
  have := hV.posSemidef.mul_mul_conjTranspose_same (mdP W R - mdP V⁻¹ R)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- Hansen, (8.27) as a consequence of (8.28): with `W = V_β⁻¹`, `V_β(W)` equals `V_β,emd`
(Exercise 8.14), so (8.28) is an equality there; and `V_β,emd ≤ V_β`. -/
theorem md_emd_le {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) :
    mdV V V⁻¹ R = emdV V R ∧ (V - emdV V R).PosSemidef :=
  ⟨exercise_8_14 hV.det_pos.ne' R (md_RWR_posDef hV hR).det_pos.ne', eq_8_27 hV hR⟩

/-- The reparametrised form of (8.28) (Hansen, §8.16): if the restricted parameter space is
`{β₀ + Gγ}` (`R'G = 0`), minimum distance estimation of `γ` with weight `W` has asymptotic
variance `(G'WG)⁻¹G'WV_βWG(G'WG)⁻¹`, and `W = V_β⁻¹` is optimal. This is F1's efficient-weight
sandwich inequality (`loewner_sandwich`), cited here. -/
theorem md_sandwich {m : Type*} [Fintype m] [DecidableEq m] {V W : Matrix k k ℝ} (hV : V.PosDef)
    (hW : Wᵀ = W) (G : Matrix k m ℝ) (hGW : (Gᵀ * W * G).det ≠ 0)
    (hGV : (Gᵀ * V⁻¹ * G).det ≠ 0) :
    ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * V * W * G) * (Gᵀ * W * G)⁻¹ -
      (Gᵀ * V⁻¹ * G)⁻¹).PosSemidef :=
  loewner_sandwich hV hW G hGW hGV

/-! ### §8.16: the block computation -/

/-- Hansen, §8.16, p. 217, proof of (8.28), with the corrected `(2,2)` block: if `R'_⊥V_βR = 0`
then `R'V*_β = 0`, `R'_⊥V*_βR_⊥ = R'_⊥V_βR_⊥`, `R'V_β(W) = 0` and
`R'_⊥V_β(W)R_⊥ = R'_⊥V_βR_⊥ + R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥` (the book prints `W`
for `W⁻¹`), so `C'(V_β(W) − V*_β)C` has the single nonzero block
`R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥`. -/
theorem sec_8_16_blocks {m : Type*} {V W : Matrix k k ℝ} (hVt : Vᵀ = V)
    (hWt : Wᵀ = W) (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) (Rp : Matrix k m ℝ) (hp : Rpᵀ * V * R = 0) :
    Rᵀ * emdV V R = 0 ∧ Rpᵀ * emdV V R * Rp = Rpᵀ * V * Rp ∧
      Rᵀ * mdV V W R = 0 ∧
      Rpᵀ * mdV V W R * Rp = Rpᵀ * V * Rp +
        Rpᵀ * W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * V * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ * Rp := by
  have hu := isUnit_iff_ne_zero.mpr hRW
  have hRE := (md_emdV_R hRV).1
  have hpt : Rᵀ * V * Rp = 0 := by
    have := congrArg transpose hp
    rwa [transpose_mul, transpose_mul, transpose_transpose, hVt, transpose_zero,
      ← Matrix.mul_assoc] at this
  have hRP : Rᵀ * mdP W R = 0 := by
    have e : Rᵀ * (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ) =
        (Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ := by simp only [Matrix.mul_assoc]
    rw [mdP, Matrix.mul_sub, Matrix.mul_one, e, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  refine ⟨hRE, ?_, ?_, ?_⟩
  · have e : Rpᵀ * (V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) * Rp =
        (Rpᵀ * V * R) * (Rᵀ * V * R)⁻¹ * (Rᵀ * V * Rp) := by simp only [Matrix.mul_assoc]
    rw [emdV, Matrix.mul_sub, Matrix.sub_mul, e, hp, Matrix.zero_mul, Matrix.zero_mul, sub_zero,
      Matrix.mul_assoc]
  · rw [← eq_8_24 V hWt R, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRP, Matrix.zero_mul,
      Matrix.zero_mul]
  · rw [← eq_8_24 V hWt R]
    have hWi := md_inv_transpose hWt
    have hL := md_lam_transpose (W := W⁻¹) hWi R
    simp only [mdP, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, hWi, hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have e1 : Rpᵀ * (V * (R * ((Rᵀ * (W⁻¹ * R))⁻¹ * (Rᵀ * (W⁻¹ * Rp))))) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.zero_mul]
    have e2 : Rpᵀ * (W⁻¹ * (R * ((Rᵀ * (W⁻¹ * R))⁻¹ * (Rᵀ * (V * Rp))))) = 0 := by
      have : Rᵀ * (V * Rp) = 0 := by rw [← Matrix.mul_assoc]; exact hpt
      rw [this, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
    rw [e1, e2]
    abel

/-- Hansen, §8.16, p. 217, **as printed: false** (corrections item 1). With `k = 2`, `q = 1`,
`R = (1, 0)'`, `R_⊥ = (0, 1)'`, `V_β = I₂` (so `R'_⊥V_βR = 0`) and `W = [[2, 1], [1, 1]]`, the
printed `(2,2)` term `R'_⊥WR(R'WR)⁻¹R'V_βR(R'WR)⁻¹R'WR_⊥ = 1/4` differs from the correct
`R'_⊥W⁻¹R(R'W⁻¹R)⁻¹R'V_βR(R'W⁻¹R)⁻¹R'W⁻¹R_⊥ = 1`. -/
theorem sec_8_16_printed_false :
    let R : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Rp : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    Rpᵀ * W * R * (Rᵀ * W * R)⁻¹ * Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * R *
        (Rᵀ * W * R)⁻¹ * Rᵀ * W * Rp = !![1 / 4] ∧
      Rpᵀ * W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * R *
        (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ * W⁻¹ * Rp = !![1] ∧
      (!![1 / 4] : Matrix (Fin 1) (Fin 1) ℝ) ≠ !![1] := by
  intro R Rp W
  have hWi : W⁻¹ = !![1, -1; -1, 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have h1 : Rᵀ * W * R = !![2] := by
    ext i j; fin_cases i; fin_cases j; simp [R, W, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : Rᵀ * W⁻¹ * R = !![1] := by
    rw [hWi]; ext i j; fin_cases i; fin_cases j; simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  have i1 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  have i2 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, i1]
    ext i j; fin_cases i; fin_cases j
    simp [R, Rp, W, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [h2, i2, hWi]
    ext i j; fin_cases i; fin_cases j
    simp [R, Rp, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this

/-! ### The Hausman equality (8.37), algebraic form -/

/-- Hansen, §8.11, p. 208: `√n(β̂ − β̃_emd) = V̂_βR(R'V̂_βR)⁻¹√n(R'β̂ − c)`, and the variance
of the limit `V_βR(R'V_βR)⁻¹R'V_β` equals `V_β − V_β,emd` (the Hausman equality (8.37)):
`(Iₖ − P_{V⁻¹})V_β(Iₖ − P_{V⁻¹})' = V_β − V_β,emd`. -/
theorem eq_8_37_alg {V : Matrix k k ℝ} (hVt : Vᵀ = V) (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V * R).det ≠ 0) (b : k → ℝ) (c : q → ℝ) :
    b - mdCoef b V⁻¹ R c = (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ b - c) ∧
      (1 - mdP V⁻¹ R) * V * (1 - mdP V⁻¹ R)ᵀ = V - emdV V R := by
  have hVu := isUnit_iff_ne_zero.mpr hV
  have hu := isUnit_iff_ne_zero.mpr hRV
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ hVu
  refine ⟨by rw [mdCoef, hVi, sub_sub_cancel], ?_⟩
  have hL := md_lam_transpose hVt R
  rw [mdP, hVi, sub_sub_cancel, emdV, sub_sub_cancel]
  simp only [transpose_mul, transpose_transpose, hVt, Matrix.mul_assoc, hL]
  have e : R * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * (V * (R * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * V)))))) =
      R * (((Rᵀ * (V * R))⁻¹ * (Rᵀ * (V * R))) * ((Rᵀ * (V * R))⁻¹ * (Rᵀ * V))) := by
    simp only [Matrix.mul_assoc]
  have hu' : IsUnit (Rᵀ * (V * R)).det := by rw [← Matrix.mul_assoc]; exact hu
  rw [e, nonsing_inv_mul _ hu', Matrix.one_mul]

/-! ### (8.38): the minimum distance projection -/

/-- Hansen, (8.38), p. 213: the minimum distance projection
`β*_md = β₀ − W⁻¹R(R'W⁻¹R)⁻¹(c* − c)` (with `R'β₀ = c*`) is the vector satisfying `R'β = c` closest
to `β₀` in the norm `(β − β₀)'W(β − β₀)`, and the only minimiser. -/
theorem eq_8_38_argmin (β₀ : k → ℝ) {W : Matrix k k ℝ} (hW : W.PosDef) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hβ₀ : Rᵀ *ᵥ β₀ = cs) :
    mdCoef β₀ W R c = β₀ - (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ (cs - c) ∧
      Rᵀ *ᵥ mdCoef β₀ W R c = c ∧
      (∀ β, Rᵀ *ᵥ β = c → mdJ 1 β₀ W (mdCoef β₀ W R c) ≤ mdJ 1 β₀ W β) ∧
      ∀ β, Rᵀ *ᵥ β = c → (∀ β', Rᵀ *ᵥ β' = c → mdJ 1 β₀ W β ≤ mdJ 1 β₀ W β') →
        β = mdCoef β₀ W R c := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := eq_8_23 one_pos β₀ hW R hR c
  exact ⟨by rw [mdCoef, hβ₀], h1, h2, h3⟩

/-! ### Exclusion restrictions revisited: (8.30)–(8.34) -/

variable {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]

omit [DecidableEq k₁] in
/-- `R'VR = V₂₂` for the selector (8.2). -/
theorem md_exclR_RVR (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (exclR k₁ k₂)ᵀ * V * exclR k₁ k₂ = V.toBlocks₂₂ := by
  ext i j
  simp [exclR, mul_apply, Fintype.sum_sum_type, transpose_fromRows, fromCols, toBlocks₂₂,
    Matrix.one_apply]

omit [DecidableEq k₁] in
/-- `VR = [V₁₂; V₂₂]` for the selector (8.2). -/
theorem md_exclR_VR (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    V * exclR k₁ k₂ = fromRows V.toBlocks₁₂ V.toBlocks₂₂ := by
  ext i j
  cases i <;> simp [exclR, mul_apply, Fintype.sum_sum_type, toBlocks₁₂, toBlocks₂₂,
    Matrix.one_apply]

/-- Hansen, (8.30), p. 207 (Exercise 8.16): under the exclusion restriction `β₂ = 0` the
efficient minimum distance estimator of `β₁` is `β̄₁ = β̂₁ − V̂₁₂V̂₂₂⁻¹β̂₂`. -/
theorem eq_8_30 (b : k₁ ⊕ k₂ → ℝ) {V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ} (hV : V.det ≠ 0) :
    (fun i => mdCoef b V⁻¹ (exclR k₁ k₂) 0 (Sum.inl i)) =
      (fun i => b (Sum.inl i)) - (V.toBlocks₁₂ * V.toBlocks₂₂⁻¹) *ᵥ (fun j => b (Sum.inr j)) := by
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)
  rw [mdCoef, hVi, md_exclR_RVR, md_exclR_VR, cls_exclR_mulVec, sub_zero]
  funext i
  simp [mulVec, dotProduct, mul_apply]

omit [DecidableEq k₁] in
/-- Hansen, (8.31), p. 207 (Exercise 8.16): under the exclusion restriction the efficient
minimum distance estimator of `β₁` has asymptotic variance `V₁₁ − V₁₂V₂₂⁻¹V₂₁`, the `(1,1)` block
of `V_β,emd`. -/
theorem eq_8_31 (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (emdV V (exclR k₁ k₂)).toBlocks₁₁ =
      V.toBlocks₁₁ - V.toBlocks₁₂ * V.toBlocks₂₂⁻¹ * V.toBlocks₂₁ := by
  have hRV : (exclR k₁ k₂)ᵀ * V = fromCols V.toBlocks₂₁ V.toBlocks₂₂ := by
    ext i j
    cases j <;> simp [exclR, mul_apply, Fintype.sum_sum_type, transpose_fromRows, fromCols,
      toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]
  have e : V * exclR k₁ k₂ * ((exclR k₁ k₂)ᵀ * V * exclR k₁ k₂)⁻¹ * (exclR k₁ k₂)ᵀ * V =
      fromRows V.toBlocks₁₂ V.toBlocks₂₂ * V.toBlocks₂₂⁻¹ *
        fromCols V.toBlocks₂₁ V.toBlocks₂₂ := by
    rw [md_exclR_RVR, md_exclR_VR, Matrix.mul_assoc _ _ V, hRV]
  rw [emdV, e]
  ext i j
  simp [toBlocks₁₁, mul_apply]

/-- Hansen, Exercise 8.4(b), p. 218: in `Y = α + X'β + e` under `β = 0`, the efficient minimum
distance estimator of `α` is `α̃ = α̂ − V̂_αβV̂_ββ⁻¹β̂` (`(8.30)` with `β₁ = α`). -/
theorem exercise_8_4_b (b : Fin 1 ⊕ k₂ → ℝ) {V : Matrix (Fin 1 ⊕ k₂) (Fin 1 ⊕ k₂) ℝ}
    (hV : V.det ≠ 0) :
    mdCoef b V⁻¹ (exclR (Fin 1) k₂) 0 (Sum.inl 0) =
      b (Sum.inl 0) - ((V.toBlocks₁₂ * V.toBlocks₂₂⁻¹) *ᵥ (fun j => b (Sum.inr j))) 0 := by
  have := congrFun (eq_8_30 b hV) 0
  simpa using this

/-- The selector `R = (0, 1)'` of the exclusion `β₂ = 0` for `k = 2`. -/
def exclR2 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Hansen, (8.32)–(8.34), p. 207 (Exercise 8.17), for the heteroskedastic design of §7.4
(`Q₁₁ = Q₂₂ = 1`, `Q₁₂ = 1/2`, `Ω₁₁ = Ω₂₂ = 1`, `Ω₁₂ = 7/8`, see Hansen Ch 7's
`jd_example_moments`): `Q₁₁·₂ = 3/4`, `avar[β̂₁] = 2/3`, `avar[β̃₁] = 1` (CLS, the `(1,1)` entry of
`V_β(Q_XX)`) and `avar[β̄₁] = 5/8` (EMD, the `(1,1)` entry of `V_β,emd`). -/
theorem eq_8_32_8_34 :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := !![1, 7 / 8; 7 / 8, 1]
    Q 0 0 - Q 0 1 * (Q 1 1)⁻¹ * Q 1 0 = 3 / 4 ∧
      (Q⁻¹ * Ω * Q⁻¹) 0 0 = 2 / 3 ∧
      mdV (Q⁻¹ * Ω * Q⁻¹) Q exclR2 0 0 = 1 ∧
      emdV (Q⁻¹ * Ω * Q⁻¹) exclR2 0 0 = 5 / 8 := by
  intro Q Ω
  have hQi : Q⁻¹ = (4 / 3 : ℝ) • !![1, -1 / 2; -1 / 2, 1] :=
    Hansen.AsymptoticLeastSquares.jd_example_qinv
  have hV : Q⁻¹ * Ω * Q⁻¹ = (2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] :=
    Hansen.AsymptoticLeastSquares.jd_example_vbeta.2
  have h1 : exclR2ᵀ * Q⁻¹ * exclR2 = !![4 / 3] := by
    rw [hQi]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : exclR2ᵀ * (Q⁻¹ * Ω * Q⁻¹) * exclR2 = !![2 / 3] := by
    rw [hV]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]
  have i1 : (!![4 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 4] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have i2 : (!![2 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hQt : Qᵀ = Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hRt : exclR2ᵀ = (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j; fin_cases i; fin_cases j <;> simp [exclR2]
  have f1 : Q⁻¹ * exclR2 = !![-2 / 3; 4 / 3] := by
    rw [hQi]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have f2 : (!![-2 / 3; 4 / 3] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![3 / 4] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![-1 / 2; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have f3 : (!![-1 / 2; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) =
      !![0, -1 / 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP : mdP Q exclR2 = !![1, 1 / 2; 0, 0] := by
    rw [mdP, h1, i1, f1, f2, hRt, f3]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have g1 : ((2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] : Matrix (Fin 2) (Fin 2) ℝ) * exclR2 =
      !![1 / 6; 2 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have g2 : (!![1 / 6; 2 / 3] : Matrix (Fin 2) (Fin 1) ℝ) * (!![3 / 2] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![1 / 4; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
  have g3 : (!![1 / 4; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) =
      !![0, 1 / 4; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨by simp [Q]; norm_num, by rw [hV]; simp, ?_, ?_⟩
  · rw [← eq_8_24 _ hQt, hP, hV]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [emdV, h2, i2, hV, g1, g2, hRt, g3]
    simp
    norm_num

/-! ### Exercise 8.18: two independent samples -/

/-- The restriction `β₁ − β₂ = 0` on the stacked `(β₁, β₂)`: `R = [I; −I]`. -/
def diffR (k : Type*) [DecidableEq k] : Matrix (k ⊕ k) k ℝ := fromRows 1 (-1)

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `(V₁⁻¹ + V₂⁻¹)⁻¹ = V₂(V₁ + V₂)⁻¹V₁` for nonsingular `V₁`, `V₂`, `V₁ + V₂`. -/
theorem md_inv_add_inv [DecidableEq k] {V₁ V₂ : Matrix k k ℝ} (h₁ : V₁.det ≠ 0)
    (h₂ : V₂.det ≠ 0) (h₁₂ : (V₁ + V₂).det ≠ 0) :
    (V₁⁻¹ + V₂⁻¹)⁻¹ = V₂ * (V₁ + V₂)⁻¹ * V₁ := by
  have u₁ := isUnit_iff_ne_zero.mpr h₁
  have u₂ := isUnit_iff_ne_zero.mpr h₂
  have u₁₂ := isUnit_iff_ne_zero.mpr h₁₂
  refine Matrix.inv_eq_right_inv ?_
  have e : (V₁⁻¹ + V₂⁻¹) * V₂ = V₁⁻¹ * (V₁ + V₂) := by
    rw [Matrix.add_mul, nonsing_inv_mul _ u₂, Matrix.mul_add, nonsing_inv_mul _ u₁, add_comm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc V₁⁻¹, mul_nonsing_inv _ u₁₂,
    Matrix.mul_one, nonsing_inv_mul _ u₁]

omit [Fintype q] [DecidableEq q] in
/-- Hansen, Exercise 8.18(a), p. 219: with independent samples, `V̂ = diag(V̂₁, V̂₂)` and the
restriction `β₁ = β₂`, the efficient minimum distance estimator of the common `β` is
`β̃ = (V̂₁⁻¹ + V̂₂⁻¹)⁻¹(V̂₁⁻¹β̂₁ + V̂₂⁻¹β̂₂)`, and (for part (b)) the `(1,1)` block of `V_β,emd` is
`(V₁⁻¹ + V₂⁻¹)⁻¹`. -/
theorem exercise_8_18_a (b₁ b₂ : k → ℝ) {V₁ V₂ : Matrix k k ℝ} (h₁ : V₁.det ≠ 0)
    (h₂ : V₂.det ≠ 0) (h₁₂ : (V₁ + V₂).det ≠ 0) :
    (fun i => mdCoef (Sum.elim b₁ b₂) (fromBlocks V₁ 0 0 V₂)⁻¹ (diffR k) 0 (Sum.inl i)) =
        (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) ∧
      (fun i => mdCoef (Sum.elim b₁ b₂) (fromBlocks V₁ 0 0 V₂)⁻¹ (diffR k) 0 (Sum.inr i)) =
        (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) ∧
      (emdV (fromBlocks V₁ 0 0 V₂) (diffR k)).toBlocks₁₁ = (V₁⁻¹ + V₂⁻¹)⁻¹ := by
  have u₁ := isUnit_iff_ne_zero.mpr h₁
  have u₂ := isUnit_iff_ne_zero.mpr h₂
  have u₁₂ := isUnit_iff_ne_zero.mpr h₁₂
  have hinv := md_inv_add_inv h₁ h₂ h₁₂
  set V := fromBlocks V₁ 0 0 V₂ with hVdef
  have hdet : V.det ≠ 0 := by rw [hVdef, det_fromBlocks_zero₂₁]; exact mul_ne_zero h₁ h₂
  have hVi : V⁻¹⁻¹ = V := nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hVR : V * diffR k = fromRows V₁ (-V₂) := by
    rw [hVdef, diffR, fromBlocks_mul_fromRows]; simp
  have hRV : (diffR k)ᵀ * V = fromCols V₁ (-V₂) := by
    rw [hVdef, diffR, transpose_fromRows, fromCols_mul_fromBlocks]; simp
  have hRVR : (diffR k)ᵀ * V * diffR k = V₁ + V₂ := by
    rw [Matrix.mul_assoc, hVR, diffR, transpose_fromRows, fromCols_mul_fromRows]
    simp
  have hRb : (diffR k)ᵀ *ᵥ Sum.elim b₁ b₂ = b₁ - b₂ := by
    rw [diffR, transpose_fromRows]
    funext i
    simp [mulVec, dotProduct, fromCols, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
  set S := (V₁ + V₂)⁻¹ with hS
  have hTS : (V₁ + V₂) * S = 1 := mul_nonsing_inv _ u₁₂
  have hST : S * (V₁ + V₂) = 1 := nonsing_inv_mul _ u₁₂
  have hsum : V₂ * S = 1 - V₁ * S := by
    rw [eq_sub_iff_add_eq, ← Matrix.add_mul, add_comm, hTS]
  have hsum' : V₁ * S = 1 - V₂ * S := by rw [hsum]; abel
  have e2 : V₂ * S * V₁ = V₁ * S * V₂ := by
    calc V₂ * S * V₁ = (V₁ + V₂) * S * V₁ - V₁ * S * V₁ := by
          rw [Matrix.add_mul, Matrix.add_mul]; abel
      _ = V₁ - V₁ * S * V₁ := by rw [hTS, Matrix.one_mul]
      _ = V₁ * S * (V₁ + V₂) - V₁ * S * V₁ := by
          rw [Matrix.mul_assoc V₁ S (V₁ + V₂), hST, Matrix.mul_one]
      _ = V₁ * S * V₂ := by rw [Matrix.mul_add]; abel
  have hrhs : (V₁⁻¹ + V₂⁻¹)⁻¹ *ᵥ (V₁⁻¹ *ᵥ b₁ + V₂⁻¹ *ᵥ b₂) =
      (V₂ * S) *ᵥ b₁ + (V₁ * S) *ᵥ b₂ := by
    rw [hinv, mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ V₁ V₁⁻¹,
      mul_nonsing_inv _ u₁, Matrix.mul_one, e2, Matrix.mul_assoc _ V₂ V₂⁻¹,
      mul_nonsing_inv _ u₂, Matrix.mul_one]
  have hmd : mdCoef (Sum.elim b₁ b₂) V⁻¹ (diffR k) 0 = Sum.elim b₁ b₂ -
      Sum.elim ((V₁ * S) *ᵥ (b₁ - b₂)) ((-V₂ * S) *ᵥ (b₁ - b₂)) := by
    rw [mdCoef, hVi, hVR, hRVR, hRb, sub_zero, fromRows_mul, fromRows_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmd, hrhs]
    funext i
    simp only [Pi.sub_apply, Sum.elim_inl]
    rw [hsum, sub_mulVec, one_mulVec, mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [hmd, hrhs]
    funext i
    simp only [Pi.sub_apply, Sum.elim_inr, neg_mul, neg_mulVec, Pi.neg_apply]
    rw [hsum', sub_mulVec, one_mulVec, mulVec_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · have e : V * diffR k * ((diffR k)ᵀ * V * diffR k)⁻¹ * (diffR k)ᵀ * V =
        fromBlocks (V₁ * S * V₁) (V₁ * S * -V₂) (-V₂ * S * V₁) (-V₂ * S * -V₂) := by
      rw [hRVR, hVR, Matrix.mul_assoc _ _ V, hRV, fromRows_mul, fromRows_mul_fromCols]
    rw [emdV, e, hinv]
    ext i j
    have h1 : V₁ - V₁ * S * V₁ = V₂ * S * V₁ := by
      rw [hsum, Matrix.sub_mul, Matrix.one_mul]
    have := congrFun (congrFun h1 i) j
    simpa [toBlocks₁₁, hVdef] using this

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic distribution of minimum distance estimators

Hansen, *Econometrics* (2022), §§8.6–8.8, 8.10–8.11, 8.13 and 8.15, pp. 203–217, with Exercises
8.11–8.13, p. 219.

The sample is Hansen Chapter 7's: i.i.d. pairs `(Yᵢ, Xᵢ)` under Assumption 7.1 or 7.2, with
`β̂ = Q̂_XX⁻¹Q̂_XY` (`olsB`), `β = Q_XX⁻¹Q_XY` (`projCoef`) and `V_β = Q_XX⁻¹ΩQ_XX⁻¹` (`avar`).

Proved (each Hansen-numbered theorem is also stated for an arbitrary `√n`-asymptotically normal
`β̂`, `md_consistent`, `md_asymptotic`):
* Assumptions 8.1–8.2 (`Assumption81`, `Assumption82`; Assumption 8.2 also records that `Ŵ` is
  measurable, which convergence in distribution needs);
* **Theorem 8.6** (Exercise 8.11): `β̃_md →p β` (`theorem_8_6`);
* **Theorem 8.7** (Exercise 8.12): `√n(β̃_md − β) →d N(0, V_β(W))`, (8.24) (`theorem_8_7`);
* **Theorem 8.8** (Exercise 8.13): CLS, `Ŵ = Q̂_XX`, `V_cls = V_β(Q_XX)` (`theorem_8_8`);
* (8.25) and **Theorem 8.9**: the efficient minimum distance estimator `Ŵ = V̂_β⁻¹` (`V̂_β` the
  HC0 estimator) has limit `N(0, V_β,emd)` with (8.26)–(8.28) (`eq_8_25`, `theorem_8_9`);
* the Hausman equality (8.37) (`eq_8_37`);
* §§8.7, 8.10: the plug-in variance estimators are consistent (`sec_8_7_consistent`, `eq_8_35`);
* §8.13: under a misspecified constraint `β̃_md →p β*_md` (8.38) and
  `√n(β̃_md − β*ₙ) →d N(0, V_β(W))` (8.39)–(8.40) (`eq_8_38`, `eq_8_40`);
* §8.13, local alternatives (8.41)–(8.43): under `R'βₙ = c + n^{−1/2}δ` and (8.42),
  `√n(β̃_md − βₙ) →d N(−δ*, V_β(W))`, `δ* = W⁻¹R(R'W⁻¹R)⁻¹δ` (`eq_8_43`); the printed `N(δ*, ·)`
  has the wrong sign (`eq_8_43_printed_false`, corrections item 10);
* §8.15: at the boundary `√n max(β̂, 0) →d max(Z, 0)` (`sec_8_15_half_normal`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Econometrics.MatrixAlgebra
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω]
variable {k q : Type*} [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- The minimum distance estimator (8.23) on `EuclideanSpace` vectors. -/
noncomputable def mdE (b : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    EuclideanSpace ℝ k :=
  toLp 2 (mdCoef (ofLp b) W R c)

variable (R : Matrix k q ℝ) (β : EuclideanSpace ℝ k) (c : q → ℝ) in
/-- Hansen, **Assumption 8.1** (p. 203): `R'β = c` with `R` of size `k × q` and rank `q`. -/
structure Assumption81 : Prop where
  /-- `rank(R) = q`. -/
  rank : R.rank = Fintype.card q
  /-- `R'β = c`. -/
  constraint : Rᵀ *ᵥ ofLp β = c

variable (P : Measure Ω) (Wh : ℕ → Ω → Matrix k k ℝ) (W : Matrix k k ℝ) in
/-- Hansen, **Assumption 8.2** (p. 204): `Ŵ →p W > 0`. The weight matrices are also taken to be
measurable (needed for convergence in distribution of `β̃_md`). -/
structure Assumption82 : Prop where
  /-- `Ŵ →p W`. -/
  plim : PlimMat P Wh W
  /-- `W > 0`. -/
  posDef : W.PosDef
  /-- `Ŵ` is measurable. -/
  meas : ∀ n, Measurable (Wh n)

/-! ### Algebraic and analytic tools -/

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `M(ax) = a(Mx)`. -/
theorem asy_mulVecE_smul {ι : Type*} (M : Matrix ι k ℝ) (a : ℝ) (v : EuclideanSpace ℝ k) :
    mulVecE M (a • v) = a • mulVecE M v := by
  simp [mulVecE, mulVec_smul]

/-- `β̃_md − β = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')(β̂ − β)` on `EuclideanSpace` when `R'β = c`. -/
theorem asy_mdE_sub (b β : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) : mdE b W R c - β = mulVecE (mdP W R) (b - β) := by
  rw [mdE, mulVecE, WithLp.ofLp_sub, ← md_sub (ofLp b) W R hβ, WithLp.toLp_sub,
    WithLp.toLp_ofLp]

/-- The `√n`-scaled form of `asy_mdE_sub`. -/
theorem asy_mdE_sqrt (nn : ℝ) (b β : EuclideanSpace ℝ k) (W : Matrix k k ℝ) (R : Matrix k q ℝ)
    {c : q → ℝ} (hβ : Rᵀ *ᵥ ofLp β = c) :
    nn • (mdE b W R c - β) = mulVecE (mdP W R) (nn • (b - β)) := by
  rw [asy_mdE_sub b β W R hβ, asy_mulVecE_smul]

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- Products of matrix-valued functions continuous at a point are continuous there. -/
theorem asy_continuousAt_mul {α a b d : Type*} [TopologicalSpace α] [Fintype b]
    {f : α → Matrix a b ℝ} {g : α → Matrix b d ℝ} {z : α} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun w => f w * g w) z :=
  ContinuousAt.comp (g := fun p : Matrix a b ℝ × Matrix b d ℝ => p.1 * p.2)
    (Continuous.continuousAt (continuous_fst.matrix_mul continuous_snd)) (hf.prodMk hg)

/-- `W ↦ W⁻¹R(R'W⁻¹R)⁻¹` is continuous at a `W₀` with `W₀` and `R'W₀⁻¹R` nonsingular. -/
theorem asy_continuousAt_mdM {W₀ : Matrix k k ℝ} (hW : W₀.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W₀⁻¹ * R).det ≠ 0) :
    ContinuousAt (fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) W₀ := by
  have h1 : ContinuousAt (fun W : Matrix k k ℝ => W⁻¹) W₀ := cmt_continuousAt_matrix_inv hW
  have h2 : ContinuousAt (fun W : Matrix k k ℝ => Rᵀ * W⁻¹ * R) W₀ :=
    asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const h1) continuousAt_const
  have h3 : ContinuousAt (fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹) W₀ :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹)
      (f := fun W : Matrix k k ℝ => Rᵀ * W⁻¹ * R) (cmt_continuousAt_matrix_inv hRW) h2
  exact asy_continuousAt_mul (asy_continuousAt_mul h1 continuousAt_const) h3

/-- `W ↦ Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` is continuous at such a `W₀`. -/
theorem asy_continuousAt_mdP {W₀ : Matrix k k ℝ} (hW : W₀.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W₀⁻¹ * R).det ≠ 0) : ContinuousAt (fun W : Matrix k k ℝ => mdP W R) W₀ :=
  continuousAt_const.sub (asy_continuousAt_mul (asy_continuousAt_mdM hW R hRW)
    continuousAt_const)

/-- `W ↦ Iₖ − W⁻¹R(R'W⁻¹R)⁻¹R'` is measurable. -/
theorem asy_measurable_mdP (R : Matrix k q ℝ) : Measurable (fun W : Matrix k k ℝ => mdP W R) := by
  have h1 : Measurable fun W : Matrix k k ℝ => W⁻¹ := setup_measurable_inv
  have h3 : Measurable fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul measurable_const
      h1) measurable_const)
  have h4 : Measurable fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * Rᵀ :=
    setup_measurable_matMul (setup_measurable_matMul (setup_measurable_matMul h1
      measurable_const) h3) measurable_const
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [mdP, Matrix.sub_apply]
  exact measurable_const.sub h4.eval_matrix

/-! ### Theorems 8.6–8.7 for an arbitrary estimator -/

/-- Theorem 8.6 for any consistent `β̂`: if `β̂ →p β`, `Ŵ →p W` with `W > 0` and Assumption 8.1
holds, then `β̃_md →p β`. -/
theorem md_consistent {P : Measure Ω} {bh : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} (hb : TendstoInMeasure P bh atTop (fun _ => β))
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (hWp : PlimMat P Wh W) (hW : W.PosDef)
    {R : Matrix k q ℝ} {c : q → ℝ} (h81 : Assumption81 R β c) :
    TendstoInMeasure P (fun n ω => mdE (bh n ω) (Wh n ω) R c) atTop (fun _ => β) := by
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) hWp
      (asy_continuousAt_mdP hW.det_pos.ne' R
      (md_RWiR_posDef hW h81.rank).det_pos.ne')
  have he : TendstoInMeasure P (fun n ω => bh n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 hb
  have h := trin_isop_mulVecE hPp he
  rw [modes_tendstoInMeasure_iff_sub]
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  exact (asy_mdE_sub (bh n ω) β (Wh n ω) R h81.constraint).symm

/-- Theorem 8.7 for any `√n`-asymptotically normal `β̂`: if `√n(β̂ − β) →d N(0, V)`,
Assumptions 8.1–8.2 hold and `β̂` is measurable, then `√n(β̃_md − β) →d N(0, V_β(W))` with
`V_β(W)` of (8.24). -/
theorem md_asymptotic {P : Measure Ω} [IsProbabilityMeasure P]
    {bh : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} {V : Matrix k k ℝ}
    (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (h82 : Assumption82 P Wh W) {R : Matrix k q ℝ} {c : q → ℝ} (h81 : Assumption81 R β c) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (mdV V W R)) := by
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R
      (md_RWiR_posDef hW h81.rank).det_pos.ne')
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (bh n ω - β))) P := fun n => by
    have hA : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (bh n ω - β)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA.aemeasurable.prodMk hB)
    exact hC
  have h := lemma_2_4_c_gaussian hV hclt hPp hm
  rw [eq_8_24 V hWt R] at h
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - β)) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (bh n ω - β)) := by
    funext n ω; exact asy_mdE_sqrt _ _ _ _ R h81.constraint
  rw [e]
  exact h

/-! ### Hansen's Theorems 8.6–8.9 -/

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- Hansen, **Theorem 8.6** (Consistency, p. 204; Exercise 8.11): under Assumptions 7.1, 8.1 and
8.2, `β̃_md →p β`. -/
theorem theorem_8_6 [IsProbabilityMeasure P] (h : Assumption71 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInMeasure P (fun n ω => mdE (olsB y x n ω) (Wh n ω) R c) atTop
      (fun _ => projCoef P y x) :=
  md_consistent (theorem_7_1 h).2.2.2.2 h82.plim h82.posDef h81

/-- Hansen, **Theorem 8.7** (Asymptotic Normality, p. 204; Exercise 8.12): under Assumptions
7.2, 8.1 and 8.2, `√n(β̃_md − β) →d N(0, V_β(W))` with `V_β(W)` given by (8.24) and
`V_β = Q_XX⁻¹ΩQ_XX⁻¹`. -/
theorem theorem_8_7 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c - projCoef P y x)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) W R)) := by
  have hA := h.toAssumption71
  exact md_asymptotic (normal_avar_posSemidef h) (theorem_7_3 h)
    (fun n => (setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable) h82 h81

omit [DecidableEq k] in
/-- The CLS weight `Ŵ = Q̂_XX`, `W = Q_XX` satisfies Assumption 8.2 under Assumption 7.1. -/
theorem asy_assumption82_sxx [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    Assumption82 P (sxx x) (sigmaXX P x) := by
  classical
  exact ⟨(theorem_7_1 h).1, h.posDef, setup_measurable_sxx h.meas_x⟩

/-- Hansen, **Theorem 8.8** (Asymptotic Distribution of CLS Estimator, p. 204; Exercise 8.13):
under Assumptions 7.2 and 8.1, the CLS estimator (the minimum distance estimator with
`Ŵ = Q̂_XX`, Exercise 8.10) satisfies `√n(β̃_cls − β) →d N(0, V_cls)`,
`V_cls = V_β(Q_XX)`. -/
theorem theorem_8_8 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    {c : q → ℝ} (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (sxx x n ω) R c - projCoef P y x)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) (sigmaXX P x) R)) :=
  theorem_8_7 h h81 (asy_assumption82_sxx h.toAssumption71)

/-- Hansen, (8.25), p. 205: with `Ŵ = V̂_β⁻¹`,
`β̃_emd = β̂ − V̂_βR(R'V̂_βR)⁻¹(R'β̂ − c)`. -/
theorem eq_8_25 (b : EuclideanSpace ℝ k) {V : Matrix k k ℝ} (hV : V.det ≠ 0) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    mdE b V⁻¹ R c = toLp 2 (ofLp b - (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ ofLp b - c)) := by
  rw [mdE, mdCoef, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV)]

/-- The efficient weight `Ŵ = V̂_β⁻¹` (HC0) satisfies Assumption 8.2 with `W = V_β⁻¹` under
Assumption 7.2 and `V_β > 0`. -/
theorem asy_assumption82_emd [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) :
    Assumption82 P (fun n ω => (vHC0 y x n ω)⁻¹) (avar P y x (projCoef P y x))⁻¹ := by
  have hA := h.toAssumption71
  exact ⟨cmt_plimMat_inv (theorem_7_6 h).2 hV.det_pos.ne', hV.inv,
    fun n => setup_measurable_inv.comp (func_measurable_vHC0 hA.meas_y hA.meas_x n)⟩

/-- Hansen, **Theorem 8.9** (Efficient Minimum Distance Estimator, p. 206): under Assumptions
7.2 and 8.1 (and `V_β > 0`), the estimator (8.25) with `V̂_β` the HC0 estimator satisfies
`√n(β̃_emd − β) →d N(0, V_β,emd)` with (8.26) `V_β,emd = V_β − V_βR(R'V_βR)⁻¹R'V_β`;
(8.27) `V_β,emd ≤ V_β`; and (8.28) `V_β,emd ≤ V_β(W)` for every `W > 0`. -/
theorem theorem_8_9 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c - projCoef P y x)) atTop id
        (fun _ => P) (multivariateGaussian 0 (emdV (avar P y x (projCoef P y x)) R)) ∧
      (avar P y x (projCoef P y x) - emdV (avar P y x (projCoef P y x)) R).PosSemidef ∧
      ∀ W : Matrix k k ℝ, W.PosDef →
        (mdV (avar P y x (projCoef P y x)) W R - emdV (avar P y x (projCoef P y x)) R).PosSemidef
      := by
  refine ⟨?_, eq_8_27 hV h81.rank, fun W hW => eq_8_28 hV hW h81.rank⟩
  have h1 := theorem_8_7 h h81 (asy_assumption82_emd h hV)
  rwa [exercise_8_14 hV.det_pos.ne' R (md_RWR_posDef hV h81.rank).det_pos.ne'] at h1

/-- Hansen, §8.11, (8.37), p. 208 (the Hausman equality): under the conditions of Theorem 8.9,
`√n(β̂ − β̃_emd) →d N(0, V_βR(R'V_βR)⁻¹R'V_β)`, and this asymptotic variance is
`avar[β̂] − avar[β̃_emd] = V_β − V_β,emd`. -/
theorem eq_8_37 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    (hV : (avar P y x (projCoef P y x)).PosDef) {R : Matrix k q ℝ} {c : q → ℝ}
    (h81 : Assumption81 R (projCoef P y x) c) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (olsB y x n ω - mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c)) atTop id
        (fun _ => P) (multivariateGaussian 0
          (avar P y x (projCoef P y x) - emdV (avar P y x (projCoef P y x)) R)) := by
  set V := avar P y x (projCoef P y x) with hVdef
  have hA := h.toAssumption71
  have h82 := asy_assumption82_emd h hV
  have hVt : Vᵀ = V := (loewner_isHermitian_iff V).mp hV.isHermitian
  have hPp : PlimMat P (fun n ω => 1 - mdP ((vHC0 y x n ω)⁻¹) R) (1 - mdP V⁻¹ R) := by
    have h1 := cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP h82.posDef.det_pos.ne' R
      (md_RWiR_posDef h82.posDef h81.rank).det_pos.ne')
    exact cmt_plimMat_comp (g := fun M : Matrix k k ℝ => 1 - M) h1
      (continuousAt_const.sub continuousAt_id)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (1 - mdP ((vHC0 y x n ω)⁻¹) R)
      (√(n : ℝ) • (olsB y x n ω - projCoef P y x))) P := fun n => by
    have hA' : Measurable (fun ω => 1 - mdP ((vHC0 y x n ω)⁻¹) R) := by
      refine Measurable.of_eval_matrix _ fun i j => ?_
      simp only [Matrix.sub_apply]
      exact measurable_const.sub ((asy_measurable_mdP R).comp (h82.meas n)).eval_matrix
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
        ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA'.aemeasurable.prodMk hB)
    exact hC
  have hc := lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h) hPp hm
  rw [(eq_8_37_alg hVt hV.det_pos.ne' R (md_RWR_posDef hV h81.rank).det_pos.ne'
    (ofLp (projCoef P y x)) c).2] at hc
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω -
      mdE (olsB y x n ω) (vHC0 y x n ω)⁻¹ R c)) = fun (n : ℕ) ω =>
      mulVecE (1 - mdP ((vHC0 y x n ω)⁻¹) R) (√(n : ℝ) • (olsB y x n ω - projCoef P y x)) := by
    funext n ω
    have hsub : ∀ (A B : Matrix k k ℝ) v, mulVecE (A - B) v = mulVecE A v - mulVecE B v :=
      fun A B v => by simp [mulVecE, sub_mulVec]
    have hone : ∀ v, mulVecE (1 : Matrix k k ℝ) v = v := fun v => by simp [mulVecE]
    rw [hsub, hone, ← asy_mdE_sqrt _ _ _ _ R h81.constraint, ← smul_sub]
    congr 1
    abel
  rw [e]
  exact hc

/-! ### Misspecification: (8.38)–(8.40) -/

omit [DecidableEq k] [Fintype q] [DecidableEq q] in
/-- `Dₙ →p D₀` gives `Dₙv →p D₀v` for a fixed vector `v`. -/
theorem asy_plim_mulVecE_const {ι : Type*} [Fintype ι] {P : Measure Ω}
    {D : ℕ → Ω → Matrix ι k ℝ} {D₀ : Matrix ι k ℝ} (hD : PlimMat P D D₀)
    (v : EuclideanSpace ℝ k) :
    TendstoInMeasure P (fun n ω => mulVecE (D n ω) v) atTop (fun _ => mulVecE D₀ v) := by
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro i
  rw [modes_tendstoInMeasure_iff_sub]
  have h := slutsky_isop_finset_sum Finset.univ (P := P)
    (u := fun j n ω => (D n ω i j - D₀ i j) * v j) fun j _ => by
      have h1 := modes_tendstoInMeasure_iff_sub.1 (hD i j)
      have h2 := cmt_plim_mul (β := 0) (γ := v j) h1
        (modes_tendstoInMeasure_of_tendsto_const (P := P) (a := fun _ : ℕ => v j)
          tendsto_const_nhds)
      rw [zero_mul] at h2
      exact h2
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [slutsky_mulVecE_apply, ← Finset.sum_sub_distrib, sub_mul]

/-- Hansen, (8.38), p. 213: if the constraint is misspecified, `R'β = c*` with possibly
`c* ≠ c`, then under Assumptions 7.1 and 8.2 (and `rank R = q`),
`β̃_md →p β*_md = β − W⁻¹R(R'W⁻¹R)⁻¹(c* − c)` (the minimum distance projection of
`eq_8_38_argmin`). -/
theorem eq_8_38 [IsProbabilityMeasure P] (h : Assumption71 P y x) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hcs : Rᵀ *ᵥ ofLp (projCoef P y x) = cs)
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInMeasure P (fun n ω => mdE (olsB y x n ω) (Wh n ω) R c) atTop
      (fun _ => projCoef P y x - mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 (cs - c))) := by
  set β := projCoef P y x with hβdef
  have hW := h82.posDef
  have hRW := (md_RWiR_posDef hW hR).det_pos.ne'
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R hRW)
  have hMp : PlimMat P (fun n ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
      (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) h82.plim
      (asy_continuousAt_mdM hW.det_pos.ne' R hRW)
  have he : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (theorem_7_1 h).2.2.2.2
  have h1 := trin_isop_mulVecE hPp he
  have h2 := modes_tendstoInMeasure_iff_sub.1 (asy_plim_mulVecE_const hMp (toLp 2 (cs - c)))
  have h2' : TendstoInMeasure P (fun n ω => mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)
      (toLp 2 (cs - c)) - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
        (toLp 2 (cs - c))) atTop 0 := by
    have hn : TendstoInMeasure P (fun n ω => -(mulVecE ((Wh n ω)⁻¹ * R *
        (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 (cs - c)) - mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹)
          (toLp 2 (cs - c)))) atTop 0 := by
      rw [tendstoInMeasure_iff_norm] at h2 ⊢
      simpa only [Pi.zero_apply, sub_zero, norm_neg] using h2
    exact hn.congr_left fun n => Eventually.of_forall fun ω => neg_sub _ _
  rw [modes_tendstoInMeasure_iff_sub]
  have h3 := stochorder_isop_add (E := EuclideanSpace ℝ k) h1 h2'
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  have hid := md_sub_pseudo (ofLp (olsB y x n ω)) (Wh n ω) R (c := c) hcs
  simp only
  rw [mdE, mulVecE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, Pi.sub_apply]
  ring

/-- Hansen, (8.39)–(8.40), p. 213: under a misspecified constraint (`R'β = c*`) and Assumptions
7.2 and 8.2, with the pseudo-true value `β*ₙ = β − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹(c* − c)`,
`√n(β̃_md − β*ₙ) →d N(0, V_β(W))`. -/
theorem eq_8_40 [IsProbabilityMeasure P] (h : Assumption72 P y x) {R : Matrix k q ℝ}
    (hR : R.rank = Fintype.card q) {c cs : q → ℝ} (hcs : Rᵀ *ᵥ ofLp (projCoef P y x) = cs)
    {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ} (h82 : Assumption82 P Wh W) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c -
        (projCoef P y x - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
          (toLp 2 (cs - c))))) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) W R)) := by
  set β := projCoef P y x with hβdef
  have hA := h.toAssumption71
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R (md_RWiR_posDef hW hR).det_pos.ne')
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (olsB y x n ω - β))) P := fun n => by
    have hA' : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - β)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
        ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA'.aemeasurable.prodMk hB)
    exact hC
  have hc := lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h) hPp hm
  rw [eq_8_24 _ hWt R] at hc
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (olsB y x n ω) (Wh n ω) R c -
        (β - mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 (cs - c))))) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (olsB y x n ω - β)) := by
    funext n ω
    have hid := md_sub_pseudo (ofLp (olsB y x n ω)) (Wh n ω) R (c := c) hcs
    rw [asy_mulVecE_smul]
    congr 1
    rw [mdE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
    ext i
    simp only [PiLp.sub_apply, Pi.sub_apply]
  rw [e]
  exact hc

/-! ### Variance estimation: §§8.7 and 8.10 -/

omit [DecidableEq k] in
/-- `V ↦ V_β,emd = V − VR(R'VR)⁻¹R'V` is continuous at `V₀` with `R'V₀R` nonsingular. -/
theorem asy_continuousAt_emdV {V₀ : Matrix k k ℝ} (R : Matrix k q ℝ)
    (hRV : (Rᵀ * V₀ * R).det ≠ 0) : ContinuousAt (fun V : Matrix k k ℝ => emdV V R) V₀ := by
  have hL : ContinuousAt (fun V : Matrix k k ℝ => (Rᵀ * V * R)⁻¹) V₀ :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹) (f := fun V : Matrix k k ℝ => Rᵀ * V * R)
      (cmt_continuousAt_matrix_inv hRV)
      (asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const continuousAt_id)
        continuousAt_const)
  exact continuousAt_id.sub (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
    (asy_continuousAt_mul continuousAt_id continuousAt_const) hL) continuousAt_const)
    continuousAt_id)

omit [DecidableEq k] in
/-- Hansen, (8.35), p. 208: if `Ṽ_β →p V_β` with `R'V_βR` nonsingular, then the plug-in
estimator `Ṽ_β,emd = Ṽ_β − Ṽ_βR(R'Ṽ_βR)⁻¹R'Ṽ_β` is consistent for `V_β,emd`. -/
theorem eq_8_35 {Vh : ℕ → Ω → Matrix k k ℝ} {V : Matrix k k ℝ} (hV : PlimMat P Vh V)
    (R : Matrix k q ℝ) (hRV : (Rᵀ * V * R).det ≠ 0) :
    PlimMat P (fun n ω => emdV (Vh n ω) R) (emdV V R) :=
  cmt_plimMat_comp (g := fun V : Matrix k k ℝ => emdV V R) hV (asy_continuousAt_emdV R hRV)

/-- Hansen, §8.7, p. 205: if `Ṽ_β →p V_β` and `Ŵ →p W` (here `Q̂_XX →p Q_XX`) with `W`,
`R'W⁻¹R` nonsingular, the plug-in `Ṽ_cls = V_β(W)` evaluated at `(Ṽ_β, Ŵ)` is consistent for
`V_β(W)` (for CLS, `V_cls`). -/
theorem sec_8_7_consistent {Vh Wh : ℕ → Ω → Matrix k k ℝ} {V W : Matrix k k ℝ}
    (hV : PlimMat P Vh V) (hW : PlimMat P Wh W) (hWd : W.det ≠ 0) (R : Matrix k q ℝ)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) :
    PlimMat P (fun n ω => mdV (Vh n ω) (Wh n ω) R) (mdV V W R) := by
  have hWi : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => p.2⁻¹) (V, W) :=
    ContinuousAt.comp (g := fun M : Matrix k k ℝ => M⁻¹) (f := Prod.snd)
      (cmt_continuousAt_matrix_inv hWd) continuousAt_snd
  have hL : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => (Rᵀ * p.2⁻¹ * R)⁻¹) (V, W) :=
    ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹)
      (f := fun p : Matrix k k ℝ × Matrix k k ℝ => Rᵀ * p.2⁻¹ * R)
      (cmt_continuousAt_matrix_inv hRW)
      (asy_continuousAt_mul (asy_continuousAt_mul continuousAt_const hWi) continuousAt_const)
  have hV1 : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => p.1) (V, W) := continuousAt_fst
  have hc : ContinuousAt (fun p : Matrix k k ℝ × Matrix k k ℝ => mdV p.1 p.2 R) (V, W) := by
    unfold mdV
    refine ((hV1.sub ?_).sub ?_).add ?_
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hWi continuousAt_const) hL) continuousAt_const) hV1
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hV1 continuousAt_const) hL) continuousAt_const) hWi
    · exact asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul (asy_continuousAt_mul
        (asy_continuousAt_mul hWi continuousAt_const) hL) continuousAt_const) hV1)
        continuousAt_const) hL) continuousAt_const) hWi
  exact cmt_plimMat_comp₂ (g := fun p : Matrix k k ℝ × Matrix k k ℝ => mdV p.1 p.2 R) hV hW hc

/-! ### §8.15: the boundary case -/

omit [DecidableEq k] [Fintype k] [Fintype q] [DecidableEq q] in
/-- Hansen, §8.15, p. 217: if `√n(β̂ − β) →d Z ~ N(0, V_β)` with `β = 0` on the boundary of
`β ≥ 0`, then the constrained estimator `β̃ = max[β̂, 0]` satisfies `√n β̃ →d max[Z, 0]` (a
"half-normal" law). -/
theorem sec_8_15_half_normal [IsProbabilityMeasure P] {bh : ℕ → Ω → ℝ} {v : NNReal}
    (hb : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * bh n ω) atTop id (fun _ => P)
      (gaussianReal 0 v)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * max (bh n ω) 0) atTop id (fun _ => P)
      ((gaussianReal 0 v).map fun z => max z 0) := by
  have h := hb.continuous_comp (g := fun z : ℝ => max z 0) (continuous_id.max continuous_const)
  have e : (fun (n : ℕ) ω => √(n : ℝ) * max (bh n ω) 0) =
      fun (n : ℕ) ω => max (√(n : ℝ) * bh n ω) 0 := by
    funext n ω
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
  rw [e]
  exact slutsky_tendstoInDistribution_id_of_hasLaw h
    ⟨(continuous_id.max continuous_const).measurable.aemeasurable, rfl⟩

/-! ### Local alternatives: (8.41)–(8.43) -/

/-- `W ↦ W⁻¹R(R'W⁻¹R)⁻¹` is measurable. -/
theorem asy_measurable_mdM (R : Matrix k q ℝ) :
    Measurable (fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) := by
  have h1 : Measurable fun W : Matrix k k ℝ => W⁻¹ := setup_measurable_inv
  have h3 : Measurable fun W : Matrix k k ℝ => (Rᵀ * W⁻¹ * R)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul measurable_const
      h1) measurable_const)
  exact setup_measurable_matMul (setup_measurable_matMul h1 measurable_const) h3

/-- The local-alternative decomposition (Hansen, p. 214, corrected sign): if
`R'βₙ = c + n^{−1/2}δ`, then
`√n(β̃_md − βₙ) = (Iₖ − Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹R')√n(β̂ − βₙ) − √n·Ŵ⁻¹R(R'Ŵ⁻¹R)⁻¹n^{−1/2}δ`. -/
theorem asy_local_decomp (nn : ℝ) (b βn : EuclideanSpace ℝ k) (W : Matrix k k ℝ)
    (R : Matrix k q ℝ) {c δ : q → ℝ} (hloc : Rᵀ *ᵥ ofLp βn = c + nn⁻¹ • δ) :
    nn • (mdE b W R c - βn) = mulVecE (mdP W R) (nn • (b - βn)) -
      nn • mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (nn⁻¹ • toLp 2 δ) := by
  have hid := md_sub_pseudo (ofLp b) W R (c := c) hloc
  have e : mdE b W R c - βn = mulVecE (mdP W R) (b - βn) -
      mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (nn⁻¹ • toLp 2 δ) := by
    rw [mdE, mulVecE, mulVecE, WithLp.ofLp_sub, ← hid]
    ext i
    simp only [PiLp.sub_apply, Pi.sub_apply, add_sub_cancel_left, WithLp.ofLp_smul]
    ring
  rw [e, smul_sub, asy_mulVecE_smul (mdP W R) nn]

/-- Hansen, (8.43), p. 214, **with the corrected sign** (corrections item 10): under local
misspecification `R'βₙ = c + n^{−1/2}δ` (8.41), if `√n(β̂ − βₙ) →d N(0, V_β)` ((8.42)) and
Assumption 8.2 holds with `rank R = q`, then `√n(β̃_md − βₙ) →d N(−δ*, V_β(W))` with
`δ* = W⁻¹R(R'W⁻¹R)⁻¹δ`. -/
theorem eq_8_43 {P : Measure Ω} [IsProbabilityMeasure P] {bh : ℕ → Ω → EuclideanSpace ℝ k}
    {βn : ℕ → EuclideanSpace ℝ k} {V : Matrix k k ℝ} (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - βn n)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix k k ℝ} {W : Matrix k k ℝ}
    (h82 : Assumption82 P Wh W) {R : Matrix k q ℝ} (hR : R.rank = Fintype.card q)
    {c δ : q → ℝ} (hloc : ∀ n : ℕ, Rᵀ *ᵥ ofLp (βn n) = c + (√(n : ℝ))⁻¹ • δ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - βn n))
      atTop id (fun _ => P) (multivariateGaussian
        (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (mdV V W R)) := by
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  have hRW := (md_RWiR_posDef hW hR).det_pos.ne'
  have hPp : PlimMat P (fun n ω => mdP (Wh n ω) R) (mdP W R) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => mdP W R) h82.plim
      (asy_continuousAt_mdP hW.det_pos.ne' R hRW)
  have hMp : PlimMat P (fun n ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹)
      (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) :=
    cmt_plimMat_comp (g := fun W : Matrix k k ℝ => W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) h82.plim
      (asy_continuousAt_mdM hW.det_pos.ne' R hRW)
  -- the leading term
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (mdP (Wh n ω) R)
      (√(n : ℝ) • (bh n ω - βn n))) P := fun n => by
    have hA : Measurable (fun ω => mdP (Wh n ω) R) := (asy_measurable_mdP R).comp (h82.meas n)
    have hB : AEMeasurable (fun ω => √(n : ℝ) • (bh n ω - βn n)) P :=
      (continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const _)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := k)).comp_aemeasurable
      (hA.aemeasurable.prodMk hB)
    exact hC
  have hX := lemma_2_4_c_gaussian hV hclt hPp hm
  rw [eq_8_24 V hWt R] at hX
  -- the bias term converges in probability to `−δ*`
  set Z : ℕ → Ω → EuclideanSpace ℝ k := fun n ω =>
    -(√(n : ℝ) • mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) ((√(n : ℝ))⁻¹ • toLp 2 δ))
    with hZdef
  have hZ : TendstoInMeasure P Z atTop
      (fun _ => -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) := by
    have h1 := asy_plim_mulVecE_const hMp (toLp 2 δ)
    have h2 : TendstoInMeasure P (fun n ω =>
        -mulVecE ((Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) (toLp 2 δ)) atTop
        (fun _ => -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) := by
      rw [tendstoInMeasure_iff_norm] at h1 ⊢
      simpa only [← neg_sub', norm_neg] using h1
    refine h2.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun ω => ?_
    have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
    simp only [hZdef]
    rw [asy_mulVecE_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hZm : ∀ n, AEMeasurable (Z n) P := fun n => by
    have hM : Measurable (fun ω => (Wh n ω)⁻¹ * R * (Rᵀ * (Wh n ω)⁻¹ * R)⁻¹) :=
      (asy_measurable_mdM R).comp (h82.meas n)
    have hC := (setup_measurable_mulVecE (ι := k) (κ := q)).comp
      (hM.prodMk (measurable_const (a := (√(n : ℝ))⁻¹ • toLp 2 δ)))
    exact ((continuous_const_smul (√(n : ℝ))).measurable.comp hC).neg.aemeasurable
  have hsum := lemma_2_4_a hX hZ hZm
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ k =>
      x + -mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ))
      (multivariateGaussian (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (mdV V W R))
      (multivariateGaussian 0 (mdV V W R)) := by
    have hS : (mdV V W R).PosSemidef := by
      rw [← eq_8_24 V hWt R]
      have := hV.mul_mul_conjTranspose_same (mdP W R)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have hmap := Econometrics.SamplingDistributions.gq_affine (0 : EuclideanSpace ℝ k) hS
      (-mulVecE (W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) (toLp 2 δ)) (1 : Matrix k k ℝ)
    simp only [one_mulVec, WithLp.toLp_ofLp, WithLp.ofLp_zero, mulVec_zero, WithLp.toLp_zero,
      add_zero, Matrix.one_mul, transpose_one, Matrix.mul_one] at hmap
    refine ⟨(continuous_id.add continuous_const).measurable.aemeasurable, ?_⟩
    rw [← hmap]
    congr 1
    funext x
    rw [add_comm]
  have hfin := slutsky_tendstoInDistribution_id_of_hasLaw hsum hlaw
  have e : (fun (n : ℕ) ω => √(n : ℝ) • (mdE (bh n ω) (Wh n ω) R c - βn n)) =
      fun (n : ℕ) ω => mulVecE (mdP (Wh n ω) R) (√(n : ℝ) • (bh n ω - βn n)) + Z n ω := by
    funext n ω
    rw [asy_local_decomp _ _ _ _ R (hloc n), hZdef, sub_eq_add_neg]
  rw [e]
  exact hfin

/-- Hansen, (8.43), p. 214, **as printed: false** (corrections item 10). Since `R'β̃_md = c`
exactly, `R'√n(β̃_md − βₙ) = −δ` for every `n ≥ 1` (whenever `R'Ŵ⁻¹R` is nonsingular), while the
printed centring `δ* = W⁻¹R(R'W⁻¹R)⁻¹δ` has `R'δ* = +δ`; so for `δ ≠ 0` the limit cannot be
`N(δ*, V_β(W))` (whose `R'`-image is concentrated at `δ`). -/
theorem eq_8_43_printed_false {n : ℕ} (hn : 1 ≤ n) (b βn : EuclideanSpace ℝ k)
    (Wn W : Matrix k k ℝ) (R : Matrix k q ℝ) (hRWn : (Rᵀ * Wn⁻¹ * R).det ≠ 0)
    (hRW : (Rᵀ * W⁻¹ * R).det ≠ 0) {c δ : q → ℝ}
    (hloc : Rᵀ *ᵥ ofLp βn = c + (√(n : ℝ))⁻¹ • δ) :
    Rᵀ *ᵥ ofLp (√(n : ℝ) • (mdE b Wn R c - βn)) = -δ ∧
      Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ) = δ := by
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  constructor
  · rw [WithLp.ofLp_smul, WithLp.ofLp_sub, mulVec_smul, mulVec_sub, mdE, WithLp.ofLp_toLp,
      md_constraint _ _ R c hRWn, hloc, sub_add_cancel_left, smul_neg, smul_smul,
      mul_inv_cancel₀ hs, one_smul]
  · have e : Rᵀ *ᵥ ((W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ) =
        ((Rᵀ * W⁻¹ * R) * (Rᵀ * W⁻¹ * R)⁻¹) *ᵥ δ := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [e, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRW), one_mulVec]

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear and inequality constraints

Hansen, *Econometrics* (2022), §§8.14–8.16, pp. 215–218: (8.44)–(8.48), Assumption 8.3,
Theorem 8.10 and its proof (8.52)–(8.54), and the single non-negativity constraint of §8.15.

Proved:
* consistency of the minimum distance estimator over **any** constraint set containing the true
  `β` (`nl_consistent`): Hansen's proof of Theorem 8.10 assumes it ("this can be shown with more
  effort"); here it follows from `J(β̃) ≤ J(β)` and `Ŵ →p W > 0`;
* Assumption 8.3 (`Assumption83`, with "continuously differentiable at `β`" read as strict
  differentiability on a ball around `β` and continuity of the Jacobian at `β`);
* **Theorem 8.10** (`theorem_8_10`): under Assumptions 7.2-type asymptotic normality of `β̂`,
  8.2 (with a symmetric `Ŵ`) and 8.3, every measurable minimiser `β̃` of `J` subject to
  `r(β) = 0` satisfies `√n(β̃ − β) →d N(0, V_β(W))`, `R = ∂r(β)'/∂β`; the proof is the book's:
  the row-wise mean value expansion (8.52) (F6's `eq_7_3_5`), the Lagrange condition (F6's
  `eq_7_4_15`) and (8.54), on events whose probability tends to one; the CLS case is `Ŵ = Q̂_XX`
  by (8.21); `V_β(W)` is minimised at `W = V_β⁻¹` by (8.28);
* §8.15: with a single constraint `β₁ ≥ 0`, if `β̂₁ < 0` the inequality-constrained least
  squares estimator satisfies `β̃₁ = 0`, i.e. it is the CLS estimator under `β₁ = 0`
  (`sec_8_15_boundary`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp Metric
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Econometrics.MatrixAlgebra
  Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Consistency over an arbitrary constraint set -/

/-- `|x'Ax − x'Bx| ≤ (Σᵢⱼ |Aᵢⱼ − Bᵢⱼ|) x'x`. -/
theorem nl_quad_dev {k : Type*} [Fintype k] (A B : Matrix k k ℝ) (x : k → ℝ) :
    |x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x)| ≤ (∑ i, ∑ j, |A i j - B i j|) * (x ⬝ᵥ x) := by
  have hxx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    have h1 : x i ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      have := Finset.single_le_sum (f := fun l => x l * x l) (fun l _ => mul_self_nonneg (x l))
        (Finset.mem_univ i)
      simpa [sq] using this
    have h2 : x j ^ 2 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      have := Finset.single_le_sum (f := fun l => x l * x l) (fun l _ => mul_self_nonneg (x l))
        (Finset.mem_univ j)
      simpa [sq] using this
    rw [abs_mul]
    nlinarith [abs_nonneg (x i), abs_nonneg (x j), sq_abs (x i), sq_abs (x j)]
  have e : x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (B *ᵥ x) = ∑ i, ∑ j, (A i j - B i j) * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)

/-- If `Xₙ →p a` with `a ≠ 0`, then `P[Xₙ = 0] → 0`. -/
theorem nl_prob_eq_zero {P : Measure Ω} {X : ℕ → Ω → ℝ} {a : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ => a)) (ha : a ≠ 0) :
    Tendsto (fun n => P {ω | X n ω = 0}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX |a| (abs_pos.2 ha)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [hω, Real.dist_eq, zero_sub, abs_neg]

/-- Hansen, proof of Theorem 8.10, p. 217 ("for simplicity we assume that the constrained
estimator is consistent … this can be shown with more effort"), proved: if `β̂ →p β`,
`Ŵ →p W > 0` and, for every `n` and `ω`, `β̃` minimises `J(θ) = (β̂ − θ)'Ŵ(β̂ − θ)` over a set
`S` containing `β`, then `β̃ →p β`. No measurability is needed and `S` is arbitrary (linear,
nonlinear or inequality constraints). -/
theorem nl_consistent {k : Type*} [Fintype k] [Nonempty k] {P : Measure Ω}
    {bh βt : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
    (hb : TendstoInMeasure P bh atTop (fun _ => β)) {Wh : ℕ → Ω → Matrix k k ℝ}
    {W : Matrix k k ℝ} (hWp : PlimMat P Wh W) (hW : W.PosDef)
    {S : Set (EuclideanSpace ℝ k)} (hβS : β ∈ S)
    (hmin : ∀ n ω, ∀ θ ∈ S, ofLp (bh n ω - βt n ω) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - βt n ω)) ≤
      ofLp (bh n ω - θ) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - θ))) :
    TendstoInMeasure P βt atTop (fun _ => β) := by
  classical
  set m := lambdaMin hW.isHermitian with hm
  have hm0 : 0 < m := hclt_lambdaMin_pos hW
  -- `vₙ = β̂ − β →p 0`
  have hv : TendstoInMeasure P (fun n ω => bh n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 hb
  -- `Qₙ = vₙ'Ŵvₙ →p 0`
  have hQ : TendstoInMeasure P (fun n ω => ofLp (bh n ω - β) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - β)))
      atTop (fun _ => 0) := by
    have hWm := cmt_plimMat_iff.1 hWp
    have hv' : TendstoInMeasure P (fun n ω => bh n ω - β) atTop (fun _ => 0) := hv
    have h := theorem_6_6_pair hWm hv'
      (g := fun p : (k → k → ℝ) × EuclideanSpace ℝ k =>
        ofLp p.2 ⬝ᵥ ((Matrix.of p.1) *ᵥ ofLp p.2)) (by
          refine Continuous.continuousAt ?_
          have h1 : Continuous fun p : (k → k → ℝ) × EuclideanSpace ℝ k => ofLp p.2 :=
            (PiLp.continuous_ofLp 2 _).comp continuous_snd
          exact h1.dotProduct (Continuous.matrix_mulVec continuous_fst h1))
    simpa using h
  -- `δₙ = Σᵢⱼ |Ŵᵢⱼ − Wᵢⱼ| →p 0`
  have hδ : TendstoInMeasure P (fun n ω => ∑ i, ∑ j, |Wh n ω i j - W i j|) atTop 0 := by
    refine slutsky_isop_finset_sum Finset.univ fun i _ => ?_
    refine slutsky_isop_finset_sum Finset.univ fun j _ => ?_
    have h1 := modes_tendstoInMeasure_iff_sub.1 (hWp i j)
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] using h1
  rw [tendstoInMeasure_iff_norm] at hQ hδ ⊢
  intro ε hε
  have hε2 : 0 < m * ε ^ 2 / 8 := by positivity
  have hm2 : 0 < m / 2 := by positivity
  -- `‖β̃ − β‖ ≥ ε` forces `δₙ ≥ m/2` or `Qₙ ≥ mε²/8`
  have hsum := (hδ _ hm2).add (hQ _ hε2)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_le] at h1 h2
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
  set u := ofLp (bh n ω - βt n ω) with hu
  set v := ofLp (bh n ω - β) with hvdef
  have hQv : v ⬝ᵥ (Wh n ω *ᵥ v) < m * ε ^ 2 / 8 := by
    rw [Real.norm_eq_abs] at h2; exact (le_abs_self _).trans_lt h2
  have huv := hmin n ω β hβS
  -- lower bounds for the quadratic forms in `Ŵ`
  have hlow : ∀ z : k → ℝ, (m / 2) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (Wh n ω *ᵥ z) := fun z => by
    have hd := nl_quad_dev (Wh n ω) W z
    have hl := hclt_lambdaMin_le hW.isHermitian z
    have hzz : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have := neg_abs_le (z ⬝ᵥ (Wh n ω *ᵥ z) - z ⬝ᵥ (W *ᵥ z))
    nlinarith
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hQv0 : 0 ≤ v ⬝ᵥ (Wh n ω *ᵥ v) := le_trans (by nlinarith [hlow v]) (hlow v)
  have huu : u ⬝ᵥ u < ε ^ 2 / 4 := by
    have := hlow u
    nlinarith
  have hvv' : v ⬝ᵥ v < ε ^ 2 / 4 := by
    have := hlow v
    nlinarith
  have hsq : ∀ w : EuclideanSpace ℝ k, ofLp w ⬝ᵥ ofLp w < ε ^ 2 / 4 → ‖w‖ < ε / 2 :=
    fun w hw => by
      have h1 := hclt_norm_sq_eq_dotProduct w
      have h2 : ‖w‖ ^ 2 < (ε / 2) ^ 2 := by rw [h1]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have hu2 := hsq _ huu
  have hv2 := hsq _ hvv'
  have e : βt n ω - β = (bh n ω - β) - (bh n ω - βt n ω) := by abel
  have htri := norm_sub_le (bh n ω - β) (bh n ω - βt n ω)
  rw [e] at hω
  linarith

/-! ### Assumption 8.3 and Theorem 8.10 -/

variable {p r : ℕ}

variable (rf : (Fin p → ℝ) → Fin r → ℝ) (Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ)
  (β : Fin p → ℝ) in
/-- Hansen, **Assumption 8.3** (p. 215), for `r : ℝᵏ → ℝ^q` with derivatives `Dr`:
1. `r(β) = 0`; 2. `r` is continuously differentiable at `β` (read as: strictly differentiable at
every point of a ball around `β`, with Jacobian continuous at `β`); 3. `R' = ∂r(β)/∂β'` has rank
`q`. -/
structure Assumption83 : Prop where
  /-- 8.3.1: `r(β) = 0`. -/
  zero : rf β = 0
  /-- 8.3.2: strict differentiability near `β`. -/
  diff : ∃ ρ > 0, ∀ θ ∈ ball β ρ, ∀ j, HasStrictFDerivAt (fun θ' => rf θ' j) (Dr θ j) θ
  /-- 8.3.2: the Jacobian is continuous at `β`. -/
  cont : ∀ i j, ContinuousAt (fun θ => gm_jacobian (Dr θ) i j) β
  /-- 8.3.3: `rank(R) = q`. -/
  rank : (gm_jacobian (Dr β)).rank = r

/-- The gradient of the negated criterion `Q(θ) = −(c − θ)'W(c − θ)` (symmetric `W`):
`Q` is strictly differentiable with `∂Q(θ)/∂θⱼ = 2[W(c − θ)]ⱼ`. -/
theorem nl_fderiv_quad (c : Fin p → ℝ) {W : Matrix (Fin p) (Fin p) ℝ} (hW : Wᵀ = W)
    (θ : Fin p → ℝ) :
    HasStrictFDerivAt (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ'))))
        (fderiv ℝ (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ')))) θ) θ ∧
      ∀ j, fderiv ℝ (fun θ' => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ')))) θ (Pi.single j 1) =
        2 * (W *ᵥ (c - θ)) j := by
  set Q := fun θ' : Fin p → ℝ => -((c - θ') ⬝ᵥ (W *ᵥ (c - θ'))) with hQdef
  have hQc : ContDiff ℝ 1 Q := by simp only [hQdef, dotProduct, mulVec]; fun_prop
  have hs : HasStrictFDerivAt Q (fderiv ℝ Q θ) θ := hQc.contDiffAt.hasStrictFDerivAt one_ne_zero
  refine ⟨hs, fun j => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => θ + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add θ
  have h1 : HasDerivAt (fun t : ℝ => Q (θ + t • Pi.single j 1)) (fderiv ℝ Q θ (Pi.single j 1))
      0 :=
    hs.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hf := theorem_A_6_3 W (c - θ) j
  have hf0 : HasDerivAt (fun t : ℝ => (c - θ + t • Pi.single j 1) ⬝ᵥ
      (W *ᵥ (c - θ + t • Pi.single j 1))) (((W + Wᵀ) *ᵥ (c - θ)) j) (-(0 : ℝ)) := by
    rw [neg_zero]; exact hf
  have h2' := (hf0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).neg
  have h2 : HasDerivAt (fun t : ℝ => Q (θ + t • Pi.single j 1))
      (-(((W + Wᵀ) *ᵥ (c - θ)) j * -1)) 0 := by
    refine h2'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have h3 : c - (θ + t • Pi.single j 1) = c - θ + (-t) • Pi.single j 1 := by
      rw [neg_smul]; abel
    simp only [hQdef, Function.comp_apply, Pi.neg_apply, h3]
  have := h1.unique h2
  rw [this, hW, add_mulVec]
  simp only [Pi.add_apply]
  ring

/-- `Aₙ →p A₀` gives `det Aₙ →p det A₀`. -/
theorem nl_plim_det {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {A : ℕ → Ω → Matrix ι ι ℝ} {A₀ : Matrix ι ι ℝ} (hA : PlimMat P A A₀) :
    TendstoInMeasure P (fun n ω => (A n ω).det) atTop (fun _ => A₀.det) := by
  have h := cmt_plimMat_comp
    (g := fun M : Matrix ι ι ℝ => (Matrix.of fun (_ : Unit) (_ : Unit) => M.det)) hA
    (continuous_pi fun _ => continuous_pi fun _ => continuous_id.matrix_det).continuousAt
  exact h () ()

/-- `P[ρ ≤ ‖θ̃ₙ − θ‖] → 0` for `θ̃ →p θ` (the event that `θ̃` leaves a ball). -/
theorem nl_prob_not_mem_ball {E : Type*} [PseudoMetricSpace E] {P : Measure Ω}
    {X : ℕ → Ω → E} {x : E} (hX : TendstoInMeasure P X atTop (fun _ => x)) {ρ : ℝ}
    (hρ : 0 < ρ) : Tendsto (fun n => P {ω | X n ω ∉ ball x ρ}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hX
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX ρ hρ)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, mem_ball, not_lt] at hω ⊢
  exact hω

/-- Hansen, **Theorem 8.10** (p. 216) and its proof in §8.16 (pp. 217–218), (8.52)–(8.54), for the
minimum distance estimator (8.46): suppose `√n(β̂ − β) →d N(0, V_β)` (Theorem 7.3 under
Assumption 7.2), Assumption 8.2 holds with symmetric `Ŵ`, and Assumption 8.3 holds. If, for
every `n`, `β̃` is a measurable minimiser of `J(θ) = n(β̂ − θ)'Ŵ(β̂ − θ)` over `r(θ) = 0`, then
`√n(β̃ − β) →d N(0, V_β(W))` with `V_β(W)` of (8.24) for `R = ∂r(β)'/∂β`. The consistency
of `β̃`, assumed in the book, is proved (`nl_consistent`). -/
theorem theorem_8_10 [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {bh : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosSemidef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Wh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {W : Matrix (Fin p) (Fin p) ℝ} (h82 : Assumption82 P Wh W)
    (hWs : ∀ n ω, (Wh n ω)ᵀ = Wh n ω) {rf : (Fin p → ℝ) → Fin r → ℝ}
    {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ} (h83 : Assumption83 rf Dr (ofLp β))
    {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hβtm : ∀ n, AEMeasurable (βt n) P)
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      ofLp (bh n ω - βt n ω) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - βt n ω)) ≤
        ofLp (bh n ω - θ) ⬝ᵥ (Wh n ω *ᵥ ofLp (bh n ω - θ))) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (mdV V W (gm_jacobian (Dr (ofLp β)))ᵀ)) := by
  classical
  obtain ⟨ρ, hρ, hdiff⟩ := h83.diff
  have hW := h82.posDef
  have hWt : Wᵀ = W := (loewner_isHermitian_iff W).mp hW.isHermitian
  set A₀ := gm_jacobian (Dr (ofLp β)) with hA₀
  set R := A₀ᵀ with hRdef
  have hRrank : R.rank = Fintype.card (Fin r) := by
    rw [hRdef, rank_transpose, Fintype.card_fin]; exact h83.rank
  have hRinj := (loewner_rank_eq_card_iff_injective R).1 hRrank
  -- consistency (assumed in the book)
  have hb : TendstoInMeasure P bh atTop (fun _ => β) :=
    stochorder_tendstoInMeasure_of_sqrt_tendstoInDistribution hclt
  have hcons : TendstoInMeasure P βt atTop (fun _ => β) :=
    nl_consistent hb h82.plim hW (S := {θ | rf (ofLp θ) = 0}) h83.zero
      (fun n ω θ hθ => (hmin n ω).2 θ hθ)
  have hcons' : TendstoInMeasure P (fun n ω => ofLp (βt n ω)) atTop (fun _ => ofLp β) :=
    theorem_6_6 hcons (PiLp.continuous_ofLp 2 _).continuousAt
  -- the mean values of (8.52)
  have hmv : ∀ n ω, ∃ s : Fin r → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) ∧
      (ofLp (βt n ω) ∈ ball (ofLp β) ρ → rf (ofLp (βt n ω)) = rf (ofLp β) +
        (mvJac Dr (ofLp β) (ofLp (βt n ω)) s) *ᵥ (ofLp (βt n ω) - ofLp β)) := by
    intro n ω
    by_cases h : ofLp (βt n ω) ∈ ball (ofLp β) ρ
    · obtain ⟨s, hs, heq⟩ := eq_7_3_5 (fun θ hθ i => (hdiff θ hθ i).hasFDerivAt) h
      exact ⟨s, hs, fun _ => heq⟩
    · exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun h' => absurd h' h⟩
  choose s hs hseq using hmv
  set Rs : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ :=
    fun n ω => mvJac Dr (ofLp β) (ofLp (βt n ω)) (s n ω) with hRsdef
  set Rh : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ :=
    fun n ω => gm_jacobian (Dr (ofLp (βt n ω))) with hRhdef
  -- probability limits of the random Jacobians
  have hRh : PlimMat P Rh A₀ := fun i j =>
    theorem_6_6 hcons' (g := fun θ => gm_jacobian (Dr θ) i j) (h83.cont i j)
  have hRs : PlimMat P Rs A₀ := fun i j => by
    have hθ : TendstoInMeasure P (fun n ω => ofLp β + s n ω i • (ofLp (βt n ω) - ofLp β))
        atTop (fun _ => ofLp β) :=
      mv_consistent hcons' (fun n ω => mv_dist_le (hs n ω i))
    exact theorem_6_6 hθ (g := fun θ => gm_jacobian (Dr θ) i j) (h83.cont i j)
  have hWi : PlimMat P (fun n ω => (Wh n ω)⁻¹) W⁻¹ := cmt_plimMat_inv h82.plim hW.det_pos.ne'
  have hRht : PlimMat P (fun n ω => (Rh n ω)ᵀ) R := fun i j => hRh j i
  have hMp : PlimMat P (fun n ω => Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ) (Rᵀ * W⁻¹ * R) := by
    have := cmt_plimMat_mul (cmt_plimMat_mul hRs hWi) hRht
    rwa [hRdef, transpose_transpose]
  have hMdet : (Rᵀ * W⁻¹ * R).det ≠ 0 := (md_RWiR_posDef hW hRrank).det_pos.ne'
  have hMi : PlimMat P (fun n ω => (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹) (Rᵀ * W⁻¹ * R)⁻¹ :=
    cmt_plimMat_inv hMp hMdet
  set An : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω => 1 - (Wh n ω)⁻¹ * (Rh n ω)ᵀ *
    (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹ * Rs n ω with hAndef
  have hAn : PlimMat P An (mdP W R) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hWi hRht) hMi) hRs
    have h2 := cmt_plimMat_comp (g := fun M : Matrix (Fin p) (Fin p) ℝ => 1 - M) h1
      (continuousAt_const.sub continuousAt_id)
    have e : (1 : Matrix (Fin p) (Fin p) ℝ) - W⁻¹ * R * (Rᵀ * W⁻¹ * R)⁻¹ * A₀ = mdP W R := by
      rw [mdP, hRdef, transpose_transpose]
    rw [← e]
    exact h2
  -- the event on which the identity (8.54) holds
  set E : ℕ → Set Ω := fun n => {ω | ofLp (βt n ω) ∈ ball (ofLp β) ρ ∧
    (Rh n ω * (Rh n ω)ᵀ).det ≠ 0 ∧ (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ).det ≠ 0 ∧
    (Wh n ω).det ≠ 0} with hEdef
  have hE : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0) := by
    have h1 := nl_prob_not_mem_ball hcons' hρ
    have h2 := nl_prob_eq_zero (nl_plim_det (cmt_plimMat_mul hRh (fun i j => hRh j i)))
      (by rw [hA₀]; exact trin_det_mul_transpose (by rw [← hA₀, ← hRdef]; exact hRinj))
    have h3 := nl_prob_eq_zero (nl_plim_det hMp) hMdet
    have h4 := nl_prob_eq_zero (nl_plim_det h82.plim) hW.det_pos.ne'
    have hsum := ((h1.add h2).add h3).add h4
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
        le_rfl))
    simp only [hEdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  -- (8.54): `β̃ − β = Âₙ(β̂ − β)` on the event
  have hid : ∀ n ω, ω ∈ E n → ofLp (βt n ω - β) = An n ω *ᵥ ofLp (bh n ω - β) := by
    intro n ω ⟨hball, hdet1, hdet2, hdetW⟩
    have hWu := isUnit_iff_ne_zero.mpr hdetW
    have hMu := isUnit_iff_ne_zero.mpr hdet2
    set θt := ofLp (βt n ω) with hθt
    set d := ofLp (bh n ω - β) with hd
    -- (8.53): `R*'(β̃ − β) = 0`
    have hRs0 : Rs n ω *ᵥ (θt - ofLp β) = 0 := by
      have h := hseq n ω hball
      rw [(hmin n ω).1, h83.zero, zero_add] at h
      exact h.symm
    -- the Lagrange condition: `Ŵ(β̂ − β̃) = R̂λ`
    obtain ⟨γ, hγ⟩ := eq_7_4_15 (Θ := Set.univ)
      (Q := fun θ' => -((ofLp (bh n ω) - θ') ⬝ᵥ (Wh n ω *ᵥ (ofLp (bh n ω) - θ'))))
      (a := rf) (θt := θt) (fun θ hθ => by
        simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq] at hθ
        have := (hmin n ω).2 (toLp 2 θ) (by simpa using hθ)
        simp only [neg_le_neg_iff]
        simpa [WithLp.ofLp_sub, hθt] using this) (hmin n ω).1 Filter.univ_mem
      (nl_fderiv_quad (ofLp (bh n ω)) (hWs n ω) θt).1 (fun i => hdiff θt hball i) hdet1
    have hgrad := (nl_fderiv_quad (ofLp (bh n ω)) (hWs n ω) θt).2
    have hfoc : Wh n ω *ᵥ (ofLp (bh n ω) - θt) = (Rh n ω)ᵀ *ᵥ ((-(1 / 2 : ℝ)) • γ) := by
      funext j
      have h := hγ j
      rw [hgrad j] at h
      simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, hRhdef]
      have : ∑ i, γ i * gm_jacobian (Dr θt) i j =
          ∑ i, gm_jacobian (Dr θt) i j * γ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this] at h
      rw [show ∑ x, gm_jacobian (Dr θt) x j * (-(1 / 2) * γ x) =
          -(1 / 2) * ∑ x, gm_jacobian (Dr θt) x j * γ x by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
      have e : (Wh n ω *ᵥ (ofLp (bh n ω) - θt)) j = ∑ x, Wh n ω j x * (ofLp (bh n ω) - θt) x :=
        rfl
      rw [← e]
      linarith
    set lam := (-(1 / 2 : ℝ)) • γ with hlam
    have hbt : ofLp (bh n ω) - θt = (Wh n ω)⁻¹ *ᵥ ((Rh n ω)ᵀ *ᵥ lam) := by
      rw [← hfoc, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
    have hsplit : θt - ofLp β = d - (Wh n ω)⁻¹ *ᵥ ((Rh n ω)ᵀ *ᵥ lam) := by
      rw [← hbt, hd, WithLp.ofLp_sub]; abel
    have hlam' : lam = (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ)⁻¹ *ᵥ (Rs n ω *ᵥ d) := by
      have h0 : Rs n ω *ᵥ d = (Rs n ω * (Wh n ω)⁻¹ * (Rh n ω)ᵀ) *ᵥ lam := by
        have := hRs0
        rw [hsplit, mulVec_sub, sub_eq_zero] at this
        rw [this]
        simp only [mulVec_mulVec, Matrix.mul_assoc]
      rw [h0, mulVec_mulVec, nonsing_inv_mul _ hMu, one_mulVec]
    rw [WithLp.ofLp_sub, hsplit, hlam', hAndef]
    simp only [sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- the limit of the leading term
  have hX : TendstoInDistribution (fun (n : ℕ) ω => mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)))
      atTop id (fun _ => P) (multivariateGaussian 0 (mdV V W R)) := by
    have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE ((fun _ _ => mdP W R) n ω)
        (√(n : ℝ) • (bh n ω - β))) P := fun n =>
      (slutsky_continuous_mulVecE (mdP W R)).measurable.comp_aemeasurable
        ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β))
    have h := lemma_2_4_c_gaussian hV hclt (an_plimMat_const (P := P) (mdP W R)) hm
    rwa [eq_8_24 V hWt R] at h
  -- the remainder is `o_p(1)`
  have hD : TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) -
      mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β))) atTop 0 := by
    have hD0 : PlimMat P (fun n ω => An n ω - mdP W R) 0 := fun i j =>
      modes_tendstoInMeasure_iff_sub.1 (hAn i j)
    have h1 := slutsky_isop_mulVecE hclt hD0
    have h2 : TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) -
        mulVecE (An n ω) (√(n : ℝ) • (bh n ω - β))) atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE
        (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
      intro hEω
      have hz : √(n : ℝ) • (βt n ω - β) - mulVecE (An n ω) (√(n : ℝ) • (bh n ω - β)) = 0 := by
        rw [asy_mulVecE_smul, ← smul_sub]
        have : βt n ω - β - mulVecE (An n ω) (bh n ω - β) = 0 := by
          rw [mulVecE, ← hid n ω hEω, WithLp.toLp_ofLp, sub_self]
        rw [this, smul_zero]
      rw [hz, norm_zero] at hω
      exact absurd hω (not_le.2 hε)
    have h3 := stochorder_isop_add (E := EuclideanSpace ℝ (Fin p)) h1 h2
    refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp only
    rw [slutsky_mulVecE_sub]
    abel
  have hDm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (βt n ω - β) -
      mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β))) P := fun n =>
    ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
      ((hβtm n).sub_const β)).sub
        ((slutsky_continuous_mulVecE (mdP W R)).measurable.comp_aemeasurable
        ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable ((hbm n).sub_const β)))
  have hfin := eq_2_1_7 hX hD hDm
  refine (show (fun (n : ℕ) ω => mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)) +
      (√(n : ℝ) • (βt n ω - β) - mulVecE (mdP W R) (√(n : ℝ) • (bh n ω - β)))) =
      fun (n : ℕ) ω => √(n : ℝ) • (βt n ω - β) by
    funext n ω; abel) ▸ hfin

/-- Hansen, **Theorem 8.10** (p. 216) in the book's setting: under Assumptions 7.2, 8.2 (with
symmetric `Ŵ`) and 8.3, a measurable minimum distance estimator under `r(β) = 0` satisfies
`√n(β̃ − β) →d N(0, V_β(W))`, `V_β = Q_XX⁻¹ΩQ_XX⁻¹`. -/
theorem theorem_8_10_ols [NeZero p] {P : Measure Ω} [IsProbabilityMeasure P]
    {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (h : Hansen.AsymptoticLeastSquares.Assumption72 P y x)
    {Wh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {W : Matrix (Fin p) (Fin p) ℝ}
    (h82 : Assumption82 P Wh W) (hWs : ∀ n ω, (Wh n ω)ᵀ = Wh n ω)
    {rf : (Fin p → ℝ) → Fin r → ℝ} {Dr : (Fin p → ℝ) → Fin r → (Fin p → ℝ) →L[ℝ] ℝ}
    (h83 : Assumption83 rf Dr (ofLp (Hansen.AsymptoticLeastSquares.projCoef P y x)))
    {βt : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hβtm : ∀ n, AEMeasurable (βt n) P)
    (hmin : ∀ n ω, rf (ofLp (βt n ω)) = 0 ∧ ∀ θ : EuclideanSpace ℝ (Fin p), rf (ofLp θ) = 0 →
      ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - βt n ω) ⬝ᵥ
          (Wh n ω *ᵥ ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - βt n ω)) ≤
        ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - θ) ⬝ᵥ
          (Wh n ω *ᵥ ofLp (Hayashi.LargeSampleTheory.olsB y x n ω - θ))) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (βt n ω - Hansen.AsymptoticLeastSquares.projCoef P y x)) atTop id
      (fun _ => P) (multivariateGaussian 0
        (mdV (Hayashi.LargeSampleTheory.avar P y x (Hansen.AsymptoticLeastSquares.projCoef P y x))
          W (gm_jacobian (Dr (ofLp (Hansen.AsymptoticLeastSquares.projCoef P y x))))ᵀ)) := by
  have hA := h.toAssumption71
  exact theorem_8_10 (Hansen.AsymptoticLeastSquares.normal_avar_posSemidef h)
    (Hansen.AsymptoticLeastSquares.theorem_7_3 h)
    (fun n => (Hayashi.LargeSampleTheory.setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable)
    h82 hWs h83 hβtm hmin

/-! ### §8.15: a single non-negativity constraint -/

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, §8.15, p. 216 (the algorithm for a single constraint `βⱼ ≥ 0`): if `β̂ⱼ ≥ 0` the
inequality-constrained least squares estimator is `β̂`; if `β̂ⱼ < 0`, every minimiser `β̃` of
`SSE` over `{βⱼ ≥ 0}` has `β̃ⱼ = 0`, i.e. it is least squares with the regressor `Xⱼ` removed
(`βⱼ = 0` imposed). -/
theorem sec_8_15_boundary (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (j : k)
    {βt : k → ℝ} (hβt : 0 ≤ βt j)
    (hmin : ∀ β : k → ℝ, 0 ≤ β j → Hayashi.FiniteSampleOLS.ssr X y βt ≤
      Hayashi.FiniteSampleOLS.ssr X y β) :
    (0 ≤ Hayashi.FiniteSampleOLS.olsCoef X y j → βt = Hayashi.FiniteSampleOLS.olsCoef X y) ∧
      (Hayashi.FiniteSampleOLS.olsCoef X y j < 0 → βt j = 0) := by
  set b := Hayashi.FiniteSampleOLS.olsCoef X y with hb
  have hA : (Xᵀ * X).PosDef := (Hayashi.FiniteSampleOLS.alg_gram_posDef_iff X).mpr hX
  have hdec : ∀ β, Hayashi.FiniteSampleOLS.ssr X y β = Hayashi.FiniteSampleOLS.ssr X y b +
      (b - β) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - β)) := fun β => (Hayashi.FiniteSampleOLS.eq_1_2_1 X hX y β).1
  have hpos : ∀ v : k → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := fun v hv => by
    have := hA.dotProduct_mulVec_pos hv
    simpa using this
  constructor
  · intro hbj
    have h1 := hmin b hbj
    rw [hdec βt, hdec b, sub_self, zero_dotProduct, add_zero] at h1
    by_contra hne
    have := hpos (b - βt) (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  · intro hbj
    by_contra hne
    have hβj : 0 < βt j := lt_of_le_of_ne hβt (Ne.symm hne)
    set t := βt j / (βt j - b j) with ht
    have hd : 0 < βt j - b j := by linarith
    have ht0 : 0 < t := div_pos hβj hd
    have ht1 : t < 1 := (div_lt_one hd).2 (by linarith)
    set βs := βt + t • (b - βt) with hβs
    have hβsj : βs j = 0 := by
      simp only [hβs, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ht]
      field_simp
      ring
    have h1 := hmin βs (le_of_eq hβsj.symm)
    have hbs : b - βs = (1 - t) • (b - βt) := by rw [hβs]; module
    rw [hdec βt, hdec βs, hbs, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at h1
    have hne' : b - βt ≠ 0 := fun h0 => by
      have := congrFun h0 j
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      linarith
    have hD := hpos _ hne'
    have hlt : (1 - t) * ((1 - t) * ((b - βt) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βt)))) <
        (b - βt) ⬝ᵥ ((Xᵀ * X) *ᵥ (b - βt)) := by
      have h01 : 0 < 1 - t := by linarith
      have h02 : (1 - t) * (1 - t) < 1 := by nlinarith
      nlinarith
    linarith

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Non-vacuity: models satisfying the hypotheses of Chapter 8

Hansen, *Econometrics* (2022), Chapter 8. Every hypothesis bundle of the chapter is shown to be
satisfiable:

* **the homoskedastic Gaussian model with a concrete `R`** (`inst_gaussian_model`): `n = 3`,
  `k = 2`, `X = [[1, 0], [0, 1], [1, 1]]`, the exclusion `R = (0, 1)'`, `e ~ N(0, I₃)` on its own
  law; `X'X` is nonsingular, `R` has rank `1`, Hayashi's `ErrorMoments` holds (Theorems 8.2–8.4)
  and `V⁰_β̃ = ((X'X)⁻¹ − A)σ²` has `[V⁰]₁₁ = 1/2 > 0` (part 4 of Theorem 8.5) and `[V⁰]₂₂ = 0`
  for the excluded coefficient (`inst_gaussian_vzero`);
* **Assumptions 7.2, 8.1, 8.2 and `V_β > 0`** (`inst_asymptotic`): Hansen Ch 7's heteroskedastic
  design (`insthP`: `X = Z`, `Y = ZU` with `Z, U` independent `N(0, 1)`, `β = 0`, `V_β = E Z⁴`)
  with `R = 1`, `c = 0` and `Ŵ = 1`, so Theorems 8.6–8.9, (8.37) and (8.40) apply;
* **Assumption 8.3 and the hypotheses of Theorem 8.10** (`inst_theorem_8_10`): the same design
  with `r(β) = β`, `Ŵ = 1` and `β̃ = 0`;
* the heteroskedastic design of §7.4 used in (8.32)–(8.34) is `eq_8_32_8_34`.
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares Miao.StructuralEstimation

/-- The regressor matrix `X = [[1, 0], [0, 1], [1, 1]]` of the Gaussian instance. -/
def instX : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

/-- `X'X = [[2, 1], [1, 2]]`. -/
theorem inst_gram : instXᵀ * instX = !![2, 1; 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [instX, mul_apply, Fin.sum_univ_three] <;>
    norm_num

/-- `(X'X)⁻¹ = (1/3)[[2, −1], [−1, 2]]`. -/
theorem inst_gram_inv : (instXᵀ * instX)⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
  rw [inst_gram]
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> norm_num

/-- `X'X` is nonsingular. -/
theorem inst_gram_det : (instXᵀ * instX).det ≠ 0 := by
  rw [inst_gram, det_fin_two_of]; norm_num

/-- The exclusion `R = (0, 1)'` has rank `1`. -/
theorem inst_exclR2_rank : exclR2.rank = Fintype.card (Fin 1) := by
  refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
  funext i; fin_cases i
  have := congrFun hab 1
  simpa [exclR2, mulVec, dotProduct] using this

/-- `V⁰_β̃/σ² = (X'X)⁻¹ − A = [[1/2, 0], [0, 0]]` in the Gaussian instance. -/
theorem inst_gaussian_vzero : clsV0 instX exclR2 = !![1 / 2, 0; 0, 0] := by
  have h1 : exclR2ᵀ * (instXᵀ * instX)⁻¹ * exclR2 = !![2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i; fin_cases j
    simp [exclR2, mul_apply, Fin.sum_univ_two]; norm_num
  have i1 : (!![2 / 3] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![3 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have f1 : (instXᵀ * instX)⁻¹ * exclR2 = !![-1 / 3; 2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [exclR2, mul_apply, Fin.sum_univ_two] <;> norm_num
  have f2 : (!![-1 / 3; 2 / 3] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![3 / 2] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![-1 / 2; 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]; norm_num
  have f3 : exclR2ᵀ * (instXᵀ * instX)⁻¹ = !![-1 / 3, 2 / 3] := by
    rw [inst_gram_inv]; ext i j; fin_cases i; fin_cases j <;>
      simp [exclR2, mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA : clsA instX exclR2 = !![1 / 6, -1 / 3; -1 / 3, 2 / 3] := by
    rw [clsA, h1, i1, f1, f2, Matrix.mul_assoc, f3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> norm_num
  rw [clsV0, hA, inst_gram_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Non-vacuity of Theorems 8.1–8.5 (`inst_gaussian_model`): on `ℝ³` with its standard Gaussian
law, `e = id ~ N(0, I₃)`, the design `X` and the exclusion `R` satisfy every hypothesis of
Theorems 8.1–8.5 (including `[V⁰]₁₁ > 0` for the `t`-statistic of the first coefficient), and the
Gaussian error satisfies Hayashi's `ErrorMoments` (homoskedasticity with `σ² = 1`). -/
theorem inst_gaussian_model :
    HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∧
      (instXᵀ * instX).det ≠ 0 ∧ exclR2.rank = Fintype.card (Fin 1) ∧
      0 < Fintype.card (Fin 1) ∧ 0 < clsV0 instX exclR2 0 0 ∧
      ErrorMoments (Fin 3) (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
        (fun x : EuclideanSpace ℝ (Fin 3) => fun i => x i) 1 1 := by
  refine ⟨HasLaw.id, inst_gram_det, inst_exclR2_rank, by simp, ?_,
    moments_gaussian one_pos PosDef.one⟩
  rw [inst_gaussian_vzero]; simp

/-- Non-vacuity of Assumption 8.2: a constant positive definite weight. -/
theorem inst_assumption82_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Type*}
    {W : Matrix k k ℝ} (hW : W.PosDef) : Assumption82 P (fun _ _ => W) W :=
  ⟨an_plimMat_const W, hW, fun _ => measurable_const⟩

/-- Non-vacuity of Theorems 8.6–8.9, (8.37), (8.38) and (8.40): Hansen Ch 7's heteroskedastic
design satisfies Assumption 7.2 with `V_β > 0`; with `R = 1`, `c = 0` Assumption 8.1 holds and
`Ŵ = 1` satisfies Assumption 8.2. -/
theorem inst_asymptotic :
    Assumption72 insthP insthY insthX ∧
      (avar insthP insthY insthX (projCoef insthP insthY insthX)).PosDef ∧
      Assumption81 (1 : Matrix (Fin 1) (Fin 1) ℝ) (projCoef insthP insthY insthX) 0 ∧
      Assumption82 insthP (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 := by
  obtain ⟨h72, -, h74⟩ := insth_assumption74
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h74
  refine ⟨h72, h74, ⟨Matrix.rank_one, ?_⟩, inst_assumption82_const PosDef.one⟩
  rw [insth_projCoef]; simp

/-- The Jacobian functionals of the linear restriction `r(θ) = θ` (`k = q = 1`). -/
noncomputable def instDr : (Fin 1 → ℝ) → Fin 1 → (Fin 1 → ℝ) →L[ℝ] ℝ :=
  fun _ _ => ContinuousLinearMap.proj 0

/-- Non-vacuity of Assumption 8.3 and of Theorem 8.10: in the heteroskedastic design of Ch 7 with
`r(θ) = θ` (so `β = 0` satisfies the constraint), `Ŵ = 1` and `β̃ = 0`, every hypothesis of
`theorem_8_10_ols` holds. -/
theorem inst_theorem_8_10 :
    Assumption72 insthP insthY insthX ∧
      Assumption82 insthP (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ∧
      (∀ (n : ℕ) (ω : ℕ → ℝ × ℝ), ((fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) n ω)ᵀ = 1) ∧
      Assumption83 (fun θ : Fin 1 → ℝ => θ) instDr (ofLp (projCoef insthP insthY insthX)) ∧
      (∀ _ : ℕ, AEMeasurable (fun (_ : ℕ → ℝ × ℝ) => (0 : EuclideanSpace ℝ (Fin 1))) insthP) ∧
      ∀ (n : ℕ) (ω : ℕ → ℝ × ℝ), ofLp (0 : EuclideanSpace ℝ (Fin 1)) = 0 ∧
        ∀ θ : EuclideanSpace ℝ (Fin 1), ofLp θ = 0 →
          ofLp (olsB insthY insthX n ω - 0) ⬝ᵥ
              ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ofLp (olsB insthY insthX n ω - 0)) ≤
            ofLp (olsB insthY insthX n ω - θ) ⬝ᵥ
              ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ofLp (olsB insthY insthX n ω - θ)) := by
  have hjac : ∀ θ, gm_jacobian (instDr θ) = 1 := fun θ => by
    ext i j; fin_cases i; fin_cases j; simp [gm_jacobian, instDr]
  refine ⟨insth_assumption72, inst_assumption82_const PosDef.one, fun _ _ => transpose_one,
    ⟨by rw [insth_projCoef]; rfl, ⟨1, one_pos, fun θ _ j => ?_⟩, fun i j => ?_, ?_⟩,
    fun _ => aemeasurable_const, fun n ω => ⟨by simp, fun θ hθ => ?_⟩⟩
  · have : (fun θ' : Fin 1 → ℝ => θ' j) = fun θ' => instDr θ j θ' := by
      funext θ'; fin_cases j; simp [instDr]
    rw [this]
    exact (instDr θ j).hasStrictFDerivAt
  · simp only [hjac]; exact continuousAt_const
  · rw [hjac]; exact Matrix.rank_one
  · have : θ = 0 := by
      apply (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).injective
      simpa using hθ
    rw [this]

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 8

Hansen, *Econometrics* (2022), §8.17, Exercises 8.1–8.22, pp. 218–220. Exercises whose answer is a
numbered result of the chapter are proved there (see the source map): 8.1 `exercise_8_1`, 8.2
`exercise_8_2`, 8.3 `exercise_8_3`, 8.4 `exercise_8_4_a`, `exercise_8_4_b`, 8.5 `exercise_8_5`,
8.6–8.9 `theorem_8_1`–`theorem_8_4`, 8.10 `eq_8_22`, `eq_8_23`, `exercise_8_10`, 8.11–8.13
`theorem_8_6`–`theorem_8_8`, 8.14 `exercise_8_14`, 8.15 `eq_8_27`, 8.16 `eq_8_30`, `eq_8_31`,
8.17 `eq_8_32_8_34`, 8.18(a) `exercise_8_18_a`, 8.22(a) `exercise_8_22_a`.

Proved here:
* Exercise 8.18(b): given joint asymptotic normality of the two independent OLS estimators,
  `√n(β̃ − β) →d N(0, V_β,emd)` whose `β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_b`);
* Exercise 8.20: (b) `g(x) = Σⱼ jβⱼx^{j−1}` is the derivative of `m` (`exercise_8_20_b`); (c) the
  linear estimator `ĝ(x) = h(x)'β̂` is asymptotically `N(0, h'V_βh)` (`exercise_8_20_c`); (e) for
  `p = 2`, `m` is concave iff `β₂ ≤ 0` (`exercise_8_20_e`); (f) `m` is nondecreasing on
  `[x_L, x_U]` iff `β₁ + 2β₂x_L ≥ 0` and `β₁ + 2β₂x_U ≥ 0` (`exercise_8_20_f`);
* Exercise 8.21(a): `σ̂² ≤ σ̃²` and `σ̂² ≤ σ̄²` in every sample, so the anticipated ordering
  `σ̄² < σ̃² < σ̂²` is impossible (`exercise_8_21_a`);
* Exercise 8.22(b): the CLS estimator under `β₁ = 2β₂` is `√n`-asymptotically normal with
  `V_cls` (`exercise_8_22_b`).
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS
  Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, Exercise 8.18(b), p. 219: if the stacked OLS estimators `(β̂₁, β̂₂)` of two independent
samples satisfy `√n((β̂₁, β̂₂) − (β, β)) →d N(0, diag(V₁, V₂))` and `V̂ →p diag(V₁, V₂) > 0`, the
efficient minimum distance estimator under `β₁ = β₂` satisfies `√n(β̃ − (β, β)) →d N(0, V_emd)`,
and the `β`-block of `V_emd` is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] {bh : ℕ → Ω → EuclideanSpace ℝ (k ⊕ k)} (β : k → ℝ)
    {V₁ V₂ : Matrix k k ℝ} (hV : (fromBlocks V₁ 0 0 V₂).PosDef)
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (bh n ω - toLp 2 (Sum.elim β β)))
      atTop id (fun _ => P) (multivariateGaussian 0 (fromBlocks V₁ 0 0 V₂)))
    (hbm : ∀ n, AEMeasurable (bh n) P) {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks V₁ 0 0 V₂)) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (bh n ω) (Vh n ω)⁻¹ (diffR k) 0 - toLp 2 (Sum.elim β β))) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV (fromBlocks V₁ 0 0 V₂) (diffR k))) := by
  have hR : (diffR k).rank = Fintype.card k := by
    refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
    funext j
    have := congrFun hab (Sum.inl j)
    simpa [diffR, cls_fromRows_mulVec] using this
  have h81 : Assumption81 (diffR k) (toLp 2 (Sum.elim β β)) 0 := by
    refine ⟨hR, ?_⟩
    rw [diffR, transpose_fromRows]
    funext i
    simp [mulVec, dotProduct, fromCols, Fintype.sum_sum_type, Matrix.one_apply]
  have h82 : Assumption82 P (fun n ω => (Vh n ω)⁻¹) (fromBlocks V₁ 0 0 V₂)⁻¹ :=
    ⟨cmt_plimMat_inv hVh hV.det_pos.ne', hV.inv,
      fun n => setup_measurable_inv.comp (hVm n)⟩
  have h := md_asymptotic hV.posSemidef hclt hbm h82 h81
  rwa [exercise_8_14 hV.det_pos.ne' _ (md_RWR_posDef hV hR).det_pos.ne'] at h

/-- Hansen, Exercise 8.20(b), p. 220: with `m(x) = Σⱼ₌₀ᵖ βⱼxʲ`, `g(x) = m'(x) = Σⱼ jβⱼx^{j−1}`. -/
theorem exercise_8_20_b (p : ℕ) (β : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (fun u => ∑ j ∈ Finset.range (p + 1), β j * u ^ j)
      (∑ j ∈ Finset.range (p + 1), β j * (j * x ^ (j - 1))) x := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (hasDerivAt_pow j x).const_mul (β j)

/-- Hansen, Exercise 8.20(c), p. 220: `ĝ(x) = h'β̂` with `h = (0, 1, 2x, …, px^{p−1})` is linear in
`β̂`, so under Assumption 7.2 `√n(ĝ(x) − g(x)) →d N(0, h'V_βh)` (written for the `1 × k` matrix
with row `h'`). -/
theorem exercise_8_20_c {k : Type*} [Fintype k] [DecidableEq k] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (h : Assumption72 P y x) (hv : k → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => mulVecE (Matrix.of fun (_ : Fin 1) j => hv j)
        (√(n : ℝ) • (olsB y x n ω - projCoef P y x))) atTop id (fun _ => P)
      (multivariateGaussian 0 ((Matrix.of fun (_ : Fin 1) j => hv j) *
        avar P y x (projCoef P y x) * (Matrix.of fun (_ : Fin 1) j => hv j)ᵀ)) := by
  have hA := h.toAssumption71
  refine lemma_2_4_c_gaussian (normal_avar_posSemidef h) (theorem_7_3 h)
    (an_plimMat_const _) fun n => ?_
  exact (slutsky_continuous_mulVecE _).measurable.comp_aemeasurable
    ((continuous_const_smul (√(n : ℝ))).measurable.comp_aemeasurable
      ((setup_measurable_olsB hA.meas_y hA.meas_x n).aemeasurable.sub_const _))

/-- Hansen, Exercise 8.20(e), p. 220: for `p = 2`, `m(x) = β₀ + β₁x + β₂x²` is concave iff
`β₂ ≤ 0` (the constraint to impose). -/
theorem exercise_8_20_e (β₀ β₁ β₂ : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => β₀ + β₁ * x + β₂ * x ^ 2) ↔ β₂ ≤ 0 := by
  constructor
  · intro hc
    have h := hc.2 (Set.mem_univ (-1)) (Set.mem_univ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    nlinarith
  · intro h2
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    have : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    nlinarith

/-- Hansen, Exercise 8.20(f), p. 220: for `p = 2` and `x_L < x_U`, `m(u)` is nondecreasing on
`[x_L, x_U]` iff `g(x_L) = β₁ + 2β₂x_L ≥ 0` and `g(x_U) = β₁ + 2β₂x_U ≥ 0` (two linear inequality
constraints). -/
theorem exercise_8_20_f (β₀ β₁ β₂ : ℝ) {xL xU : ℝ} (hxx : xL < xU) :
    MonotoneOn (fun u : ℝ => β₀ + β₁ * u + β₂ * u ^ 2) (Set.Icc xL xU) ↔
      0 ≤ β₁ + 2 * β₂ * xL ∧ 0 ≤ β₁ + 2 * β₂ * xU := by
  have hdiff : ∀ u v : ℝ, (β₀ + β₁ * v + β₂ * v ^ 2) - (β₀ + β₁ * u + β₂ * u ^ 2) =
      (v - u) * (β₁ + β₂ * (u + v)) := fun u v => by ring
  constructor
  · intro hm
    have key : ∀ u v, u ∈ Set.Icc xL xU → v ∈ Set.Icc xL xU → u < v →
        0 ≤ β₁ + β₂ * (u + v) := fun u v hu hv huv => by
      have h := hm hu hv huv.le
      have h' := hdiff u v
      have hpos : 0 < v - u := by linarith
      by_contra hneg
      rw [not_le] at hneg
      nlinarith
    -- endpoints by a limiting argument along `u + v → 2x_L` and `u + v → 2x_U`
    constructor
    · by_contra hneg
      rw [not_le] at hneg
      set d := β₁ + 2 * β₂ * xL with hd
      rcases eq_or_ne β₂ 0 with h0 | h0
      · have := key xL xU ⟨le_rfl, hxx.le⟩ ⟨hxx.le, le_rfl⟩ hxx
        rw [h0] at this hd; simp at this hd; linarith
      · set t := min (xU - xL) (-d / (2 * |β₂|)) with ht
        have hdneg : 0 < -d := by linarith
        have htpos : 0 < t := lt_min (by linarith) (div_pos hdneg (by positivity))
        have hmin1 := min_le_left (xU - xL) (-d / (2 * |β₂|))
        have hv : xL + t ∈ Set.Icc xL xU := ⟨by linarith, by linarith⟩
        have := key xL (xL + t) ⟨le_rfl, hxx.le⟩ hv (by linarith)
        have hle : β₂ * t ≤ |β₂| * t := mul_le_mul_of_nonneg_right (le_abs_self _) htpos.le
        have ht2 : |β₂| * t ≤ -d / 2 := by
          have := min_le_right (xU - xL) (-d / (2 * |β₂|))
          have hb : 0 < |β₂| := abs_pos.2 h0
          calc |β₂| * t ≤ |β₂| * (-d / (2 * |β₂|)) := mul_le_mul_of_nonneg_left this hb.le
            _ = -d / 2 := by field_simp
        nlinarith
    · by_contra hneg
      rw [not_le] at hneg
      set d := β₁ + 2 * β₂ * xU with hd
      rcases eq_or_ne β₂ 0 with h0 | h0
      · have := key xL xU ⟨le_rfl, hxx.le⟩ ⟨hxx.le, le_rfl⟩ hxx
        rw [h0] at this hd; simp at this hd; linarith
      · set t := min (xU - xL) (-d / (2 * |β₂|)) with ht
        have hdneg : 0 < -d := by linarith
        have htpos : 0 < t := lt_min (by linarith) (div_pos hdneg (by positivity))
        have hmin1 := min_le_left (xU - xL) (-d / (2 * |β₂|))
        have hu : xU - t ∈ Set.Icc xL xU := ⟨by linarith, by linarith⟩
        have := key (xU - t) xU hu ⟨hxx.le, le_rfl⟩ (by linarith)
        have hle : -(β₂ * t) ≤ |β₂| * t := by
          have := neg_abs_le β₂
          nlinarith
        have ht2 : |β₂| * t ≤ -d / 2 := by
          have := min_le_right (xU - xL) (-d / (2 * |β₂|))
          have hb : 0 < |β₂| := abs_pos.2 h0
          calc |β₂| * t ≤ |β₂| * (-d / (2 * |β₂|)) := mul_le_mul_of_nonneg_left this hb.le
            _ = -d / 2 := by field_simp
        nlinarith
  · rintro ⟨hL, hU⟩ u hu v hv huv
    have h' := hdiff u v
    -- `β₁ + β₂(u + v)` is a convex combination of the endpoint values
    have hmid : 0 ≤ β₁ + β₂ * (u + v) := by
      have hs1 : 2 * xL ≤ u + v := by linarith [hu.1, hv.1]
      have hs2 : u + v ≤ 2 * xU := by linarith [hu.2, hv.2]
      set w := (u + v - 2 * xL) / (2 * xU - 2 * xL) with hw
      have hden : 0 < 2 * xU - 2 * xL := by linarith
      have hw0 : 0 ≤ w := div_nonneg (by linarith) hden.le
      have hw1 : w ≤ 1 := (div_le_one hden).2 (by linarith)
      have hw2 : w * (2 * xU - 2 * xL) = u + v - 2 * xL := by
        rw [hw]; exact div_mul_cancel₀ _ hden.ne'
      have hcomb : β₁ + β₂ * (u + v) =
          (1 - w) * (β₁ + 2 * β₂ * xL) + w * (β₁ + 2 * β₂ * xU) := by
        linear_combination (-β₂) * hw2
      rw [hcomb]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - w) hL
      have := mul_nonneg hw0 hU
      linarith
    have : 0 ≤ (v - u) * (β₁ + β₂ * (u + v)) := mul_nonneg (by linarith) hmid
    linarith

/-- Hansen, Exercise 8.21(a), p. 220: OLS minimises the sum of squared residuals, so in every
sample `σ̂² ≤ σ̃²` and `σ̂² ≤ σ̄²` for the CLS and EMD (indeed any) estimators; the anticipated
ordering `σ̄² < σ̃² < σ̂²` is impossible. -/
theorem exercise_8_21_a {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (βt βb : k → ℝ) :
    ssr X y (olsCoef X y) / Fintype.card n ≤ ssr X y βt / Fintype.card n ∧
      ssr X y (olsCoef X y) / Fintype.card n ≤ ssr X y βb / Fintype.card n ∧
      ¬ (ssr X y βb / Fintype.card n < ssr X y βt / Fintype.card n ∧
        ssr X y βt / Fintype.card n < ssr X y (olsCoef X y) / Fintype.card n) := by
  have h1 := (eq_1_2_1 X hX y βt).2
  have h2 := (eq_1_2_1 X hX y βb).2
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  refine ⟨div_le_div_of_nonneg_right h1 hn, div_le_div_of_nonneg_right h2 hn, ?_⟩
  rintro ⟨-, h⟩
  exact absurd (div_le_div_of_nonneg_right h1 hn) (not_le.2 h)

/-- Hansen, Exercise 8.22(b), p. 220: under Assumption 7.2 with `k = 2` and a true coefficient
satisfying `β₁ = 2β₂`, the CLS estimator imposing `β₁ − 2β₂ = 0` satisfies
`√n(β̃ − β) →d N(0, V_cls)` (Theorem 8.8); `β̃₁` is its first coordinate. -/
theorem exercise_8_22_b {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (h : Assumption72 P y x)
    (hβ : projCoef P y x 0 = 2 * projCoef P y x 1) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        √(n : ℝ) • (mdE (olsB y x n ω) (sxx x n ω) ratioR 0 - projCoef P y x)) atTop id
      (fun _ => P) (multivariateGaussian 0 (mdV (avar P y x (projCoef P y x)) (sigmaXX P x) ratioR))
      := by
  refine theorem_8_8 h ⟨?_, ?_⟩
  · refine (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective _).2 fun a b hab => ?_
    funext j; fin_cases j
    have := congrFun hab 0
    simpa [ratioR, mulVec, dotProduct] using this
  · funext j; fin_cases j
    simp [ratioR, mulVec, dotProduct, Fin.sum_univ_two, hβ]

end Hansen.RestrictedEstimation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 8.18(b) from the independence of the two samples

Hansen, *Econometrics* (2022), §8.17, Exercise 8.18(b), p. 219.

`exercise_8_18_b` derives the limit of the efficient minimum distance estimator under
`β₁ = β₂` from the joint asymptotic normality of the stacked OLS estimators `(β̂₁, β̂₂)`. Here
that joint step is proved from the independence of the two samples, with F4's
`indjoint_stack_gaussian` (`Xₙ ⟂ Yₙ`, `Xₙ →d N(0, V₁)`, `Yₙ →d N(0, V₂)` give
`(Xₙ', Yₙ')' →d N(0, diag(V₁, V₂))`).

* `indsamp_indepFun_olsB`: least squares estimators computed from two independent samples are
  independent (each is measurable with respect to the σ-algebra of its own sample).
* `exercise_8_18_b_indep`: Exercise 8.18(b) for independent estimators `β̂₁`, `β̂₂` with
  `√n(β̂ⱼ − β) →d N(0, Vⱼ)`.
* `exercise_8_18_b_ols`: Exercise 8.18(b) for OLS on two independent samples satisfying
  Assumption 7.2 with a common projection coefficient `β₁ = β₂`.
-/

namespace Hansen.RestrictedEstimation

open Matrix MeasureTheory ProbabilityTheory Filter Topology WithLp
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hansen.AsymptoticLeastSquares

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-- Least squares estimators from two independent samples `(Y₁ᵢ, X₁ᵢ)` and `(Y₂ᵢ, X₂ᵢ)` are
independent: `β̂₁ₙ` is a function of the first sample and `β̂₂ₙ` of the second. -/
theorem indsamp_indepFun_olsB {P : Measure Ω} {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k}
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P) (n : ℕ) :
    IndepFun (olsB y₁ x₁ n) (olsB y₂ x₂ n) P := by
  set W₁ : Ω → ℕ → ℝ × EuclideanSpace ℝ k := fun ω t => (y₁ t ω, x₁ t ω)
  set W₂ : Ω → ℕ → ℝ × EuclideanSpace ℝ k := fun ω t => (y₂ t ω, x₂ t ω)
  set m₁ : MeasurableSpace Ω := MeasurableSpace.comap W₁ inferInstance
  set m₂ : MeasurableSpace Ω := MeasurableSpace.comap W₂ inferInstance
  have hW₁ : Measurable[m₁] W₁ := comap_measurable W₁
  have hW₂ : Measurable[m₂] W₂ := comap_measurable W₂
  have hb₁ : Measurable[m₁] (olsB y₁ x₁ n) :=
    setup_measurable_olsB (mΩ := m₁)
      (fun t => measurable_fst.comp ((measurable_pi_apply t).comp hW₁))
      (fun t => measurable_snd.comp ((measurable_pi_apply t).comp hW₁)) n
  have hb₂ : Measurable[m₂] (olsB y₂ x₂ n) :=
    setup_measurable_olsB (mΩ := m₂)
      (fun t => measurable_fst.comp ((measurable_pi_apply t).comp hW₂))
      (fun t => measurable_snd.comp ((measurable_pi_apply t).comp hW₂)) n
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 hind)
      (measurable_iff_comap_le.1 hb₁)) (measurable_iff_comap_le.1 hb₂))

/-- Hansen, Exercise 8.18(b), p. 219, from independence: if `β̂₁ₙ ⟂ β̂₂ₙ` (two independent
samples), `√n(β̂ⱼ − β) →d N(0, Vⱼ)`, `diag(V₁, V₂) > 0` and `V̂ →p diag(V₁, V₂)`, the efficient
minimum distance estimator `β̃` under `β₁ = β₂` computed from the stacked `(β̂₁, β̂₂)` satisfies
`√n(β̃ − (β, β)) →d N(0, V_emd)`, whose `β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k} (β : k → ℝ) {V₁ V₂ : Matrix k k ℝ}
    (hV : (fromBlocks V₁ 0 0 V₂).PosDef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - toLp 2 β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₁))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - toLp 2 β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V₂))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) (hbm₁ : ∀ n, Measurable (b₁ n))
    (hbm₂ : ∀ n, Measurable (b₂ n)) {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks V₁ 0 0 V₂)) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (toLp 2 (Sum.elim (ofLp (b₁ n ω)) (ofLp (b₂ n ω)))) (Vh n ω)⁻¹ (diffR k) 0 -
          toLp 2 (Sum.elim β β))) atTop id (fun _ => P)
      (multivariateGaussian 0 (emdV (fromBlocks V₁ 0 0 V₂) (diffR k))) := by
  have hV₁ : V₁.PosSemidef := by
    convert hV.posSemidef.submatrix Sum.inl using 1
    ext i j
    rfl
  have hV₂ : V₂.PosSemidef := by
    convert hV.posSemidef.submatrix Sum.inr using 1
    ext i j
    rfl
  have hφ : ∀ n : ℕ, Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - toLp 2 β) :=
    fun _ => by fun_prop
  have hst := indjoint_stack_gaussian hV₁ hV₂ h₁ h₂ fun n => (hind n).comp (hφ n) (hφ n)
  have hg : Continuous fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k =>
      (toLp 2 (Sum.elim (ofLp p.1) (ofLp p.2)) : EuclideanSpace ℝ (k ⊕ k)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    · exact (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have he : (fun (n : ℕ) ω => (toLp 2 (Sum.elim (ofLp (√(n : ℝ) • (b₁ n ω - toLp 2 β)))
      (ofLp (√(n : ℝ) • (b₂ n ω - toLp 2 β)))) : EuclideanSpace ℝ (k ⊕ k))) =
      fun (n : ℕ) ω => √(n : ℝ) • (toLp 2 (Sum.elim (ofLp (b₁ n ω)) (ofLp (b₂ n ω))) -
        toLp 2 (Sum.elim β β)) := by
    funext n ω
    ext i
    rcases i with i | i <;> simp
  rw [he] at hst
  exact exercise_8_18_b β hV hst
    (fun n => (hg.measurable.comp ((hbm₁ n).prodMk (hbm₂ n))).aemeasurable) hVh hVm

/-- Hansen, **Exercise 8.18(b)**, p. 219: two independent samples `(Y₁ᵢ, X₁ᵢ)`, `(Y₂ᵢ, X₂ᵢ)`
each satisfying Assumption 7.2, with a common projection coefficient `β₁ = β₂ = β`; OLS on each
sample, and `V̂ →p diag(V₁, V₂) > 0` with `Vⱼ` the asymptotic variance of `β̂ⱼ`. The efficient
minimum distance estimator under `β₁ = β₂` satisfies `√n(β̃ − (β, β)) →d N(0, V_emd)`, whose
`β`-block is `(V₁⁻¹ + V₂⁻¹)⁻¹` (`exercise_8_18_a`). -/
theorem exercise_8_18_b_ols {P : Measure Ω} [IsProbabilityMeasure P] {y₁ y₂ : ℕ → Ω → ℝ}
    {x₁ x₂ : ℕ → Ω → EuclideanSpace ℝ k} (hA₁ : Assumption72 P y₁ x₁)
    (hA₂ : Assumption72 P y₂ x₂) (hβ : projCoef P y₂ x₂ = projCoef P y₁ x₁)
    (hind : IndepFun (fun ω t => (y₁ t ω, x₁ t ω)) (fun ω t => (y₂ t ω, x₂ t ω)) P)
    (hV : (fromBlocks (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0
      (avar P y₂ x₂ (projCoef P y₂ x₂))).PosDef)
    {Vh : ℕ → Ω → Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hVh : PlimMat P Vh (fromBlocks (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0
      (avar P y₂ x₂ (projCoef P y₂ x₂)))) (hVm : ∀ n, Measurable (Vh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (mdE (toLp 2 (Sum.elim (ofLp (olsB y₁ x₁ n ω)) (ofLp (olsB y₂ x₂ n ω)))) (Vh n ω)⁻¹
          (diffR k) 0 - toLp 2 (Sum.elim (ofLp (projCoef P y₁ x₁)) (ofLp (projCoef P y₁ x₁)))))
      atTop id (fun _ => P) (multivariateGaussian 0 (emdV (fromBlocks
        (avar P y₁ x₁ (projCoef P y₁ x₁)) 0 0 (avar P y₂ x₂ (projCoef P y₂ x₂))) (diffR k))) := by
  have h₁ := theorem_7_3 hA₁
  have h₂ := theorem_7_3 hA₂
  rw [hβ] at h₂ hV hVh ⊢
  have hm₁ := setup_olsAssumptions hA₁.toAssumption71
  have hm₂ := setup_olsAssumptions hA₂.toAssumption71
  exact exercise_8_18_b_indep (ofLp (projCoef P y₁ x₁)) hV h₁ h₂ (indsamp_indepFun_olsB hind)
    (fun n => setup_measurable_olsB hm₁.meas_y hm₁.meas_x n)
    (fun n => setup_measurable_olsB hm₂.meas_y hm₂.meas_x n) hVh hVm

end Hansen.RestrictedEstimation

set_option linter.style.longLine false
#print axioms Hansen.RestrictedEstimation.clsCoef
#print axioms Hansen.RestrictedEstimation.clsLambda
#print axioms Hansen.RestrictedEstimation.eq_8_4
#print axioms Hansen.RestrictedEstimation.cls_posDef
#print axioms Hansen.RestrictedEstimation.cls_det_ne_zero
#print axioms Hansen.RestrictedEstimation.cls_W_eq
#print axioms Hansen.RestrictedEstimation.eq_8_3
#print axioms Hansen.RestrictedEstimation.eq_8_6_8_7
#print axioms Hansen.RestrictedEstimation.eq_8_8
#print axioms Hansen.RestrictedEstimation.cls_lambda_eq
#print axioms Hansen.RestrictedEstimation.cls_inv_smul
#print axioms Hansen.RestrictedEstimation.cls_weight_smul
#print axioms Hansen.RestrictedEstimation.eq_8_9
#print axioms Hansen.RestrictedEstimation.exercise_8_5
#print axioms Hansen.RestrictedEstimation.cls_gram_mul_det
#print axioms Hansen.RestrictedEstimation.cls_substitution
#print axioms Hansen.RestrictedEstimation.cls_fromRows_mulVec
#print axioms Hansen.RestrictedEstimation.exclR
#print axioms Hansen.RestrictedEstimation.cls_exclR_mulVec
#print axioms Hansen.RestrictedEstimation.cls_exclR_injective
#print axioms Hansen.RestrictedEstimation.eq_8_13
#print axioms Hansen.RestrictedEstimation.exercise_8_1
#print axioms Hansen.RestrictedEstimation.exclR₁
#print axioms Hansen.RestrictedEstimation.exercise_8_2
#print axioms Hansen.RestrictedEstimation.sumR
#print axioms Hansen.RestrictedEstimation.exercise_8_3
#print axioms Hansen.RestrictedEstimation.colMat
#print axioms Hansen.RestrictedEstimation.cls_ols_colMat
#print axioms Hansen.RestrictedEstimation.exercise_8_4_a
#print axioms Hansen.RestrictedEstimation.ratioR
#print axioms Hansen.RestrictedEstimation.exercise_8_22_a
#print axioms Hansen.RestrictedEstimation.exercise_8_22_ratio_no_min
#print axioms Hansen.RestrictedEstimation.clsA
#print axioms Hansen.RestrictedEstimation.clsM
#print axioms Hansen.RestrictedEstimation.clsL
#print axioms Hansen.RestrictedEstimation.clsS2
#print axioms Hansen.RestrictedEstimation.clsV0
#print axioms Hansen.RestrictedEstimation.clsT
#print axioms Hansen.RestrictedEstimation.cls_inv_gram_transpose
#print axioms Hansen.RestrictedEstimation.cls_clsA_transpose
#print axioms Hansen.RestrictedEstimation.cls_clsA_gram
#print axioms Hansen.RestrictedEstimation.cls_clsA_gram_inv
#print axioms Hansen.RestrictedEstimation.cls_clsL_mul_transpose
#print axioms Hansen.RestrictedEstimation.theorem_8_1
#print axioms Hansen.RestrictedEstimation.cls_affine
#print axioms Hansen.RestrictedEstimation.theorem_8_2
#print axioms Hansen.RestrictedEstimation.theorem_8_3
#print axioms Hansen.RestrictedEstimation.eq_8_17
#print axioms Hansen.RestrictedEstimation.theorem_8_4
#print axioms Hansen.RestrictedEstimation.eq_8_18
#print axioms Hansen.RestrictedEstimation.cls_clsL_mul_clsM
#print axioms Hansen.RestrictedEstimation.cls_rank_clsM
#print axioms Hansen.RestrictedEstimation.cls_card_le
#print axioms Hansen.RestrictedEstimation.theorem_8_5
#print axioms Hansen.RestrictedEstimation.cls_vzero_excluded
#print axioms Hansen.RestrictedEstimation.cls_indep_diff
#print axioms Hansen.RestrictedEstimation.mdJ
#print axioms Hansen.RestrictedEstimation.mdCoef
#print axioms Hansen.RestrictedEstimation.mdLambda
#print axioms Hansen.RestrictedEstimation.mdP
#print axioms Hansen.RestrictedEstimation.mdV
#print axioms Hansen.RestrictedEstimation.emdV
#print axioms Hansen.RestrictedEstimation.md_inv_transpose
#print axioms Hansen.RestrictedEstimation.md_lam_transpose
#print axioms Hansen.RestrictedEstimation.md_RWR_posDef
#print axioms Hansen.RestrictedEstimation.md_RWiR_posDef
#print axioms Hansen.RestrictedEstimation.md_constraint
#print axioms Hansen.RestrictedEstimation.md_sub
#print axioms Hansen.RestrictedEstimation.md_sub_pseudo
#print axioms Hansen.RestrictedEstimation.md_decomp
#print axioms Hansen.RestrictedEstimation.eq_8_23
#print axioms Hansen.RestrictedEstimation.eq_8_22
#print axioms Hansen.RestrictedEstimation.eq_8_21
#print axioms Hansen.RestrictedEstimation.exercise_8_10
#print axioms Hansen.RestrictedEstimation.eq_8_24
#print axioms Hansen.RestrictedEstimation.md_emdV_transpose
#print axioms Hansen.RestrictedEstimation.md_emdV_R
#print axioms Hansen.RestrictedEstimation.exercise_8_14
#print axioms Hansen.RestrictedEstimation.eq_8_27
#print axioms Hansen.RestrictedEstimation.md_diff_eq
#print axioms Hansen.RestrictedEstimation.eq_8_28
#print axioms Hansen.RestrictedEstimation.md_emd_le
#print axioms Hansen.RestrictedEstimation.md_sandwich
#print axioms Hansen.RestrictedEstimation.sec_8_16_blocks
#print axioms Hansen.RestrictedEstimation.sec_8_16_printed_false
#print axioms Hansen.RestrictedEstimation.eq_8_37_alg
#print axioms Hansen.RestrictedEstimation.eq_8_38_argmin
#print axioms Hansen.RestrictedEstimation.md_exclR_RVR
#print axioms Hansen.RestrictedEstimation.md_exclR_VR
#print axioms Hansen.RestrictedEstimation.eq_8_30
#print axioms Hansen.RestrictedEstimation.eq_8_31
#print axioms Hansen.RestrictedEstimation.exercise_8_4_b
#print axioms Hansen.RestrictedEstimation.exclR2
#print axioms Hansen.RestrictedEstimation.eq_8_32_8_34
#print axioms Hansen.RestrictedEstimation.diffR
#print axioms Hansen.RestrictedEstimation.md_inv_add_inv
#print axioms Hansen.RestrictedEstimation.exercise_8_18_a
#print axioms Hansen.RestrictedEstimation.mdE
#print axioms Hansen.RestrictedEstimation.Assumption81
#print axioms Hansen.RestrictedEstimation.Assumption81.mk
#print axioms Hansen.RestrictedEstimation.Assumption81.rank
#print axioms Hansen.RestrictedEstimation.Assumption81.constraint
#print axioms Hansen.RestrictedEstimation.Assumption82
#print axioms Hansen.RestrictedEstimation.Assumption82.mk
#print axioms Hansen.RestrictedEstimation.Assumption82.plim
#print axioms Hansen.RestrictedEstimation.Assumption82.posDef
#print axioms Hansen.RestrictedEstimation.Assumption82.meas
#print axioms Hansen.RestrictedEstimation.asy_mulVecE_smul
#print axioms Hansen.RestrictedEstimation.asy_mdE_sub
#print axioms Hansen.RestrictedEstimation.asy_mdE_sqrt
#print axioms Hansen.RestrictedEstimation.asy_continuousAt_mul
#print axioms Hansen.RestrictedEstimation.asy_continuousAt_mdM
#print axioms Hansen.RestrictedEstimation.asy_continuousAt_mdP
#print axioms Hansen.RestrictedEstimation.asy_measurable_mdP
#print axioms Hansen.RestrictedEstimation.md_consistent
#print axioms Hansen.RestrictedEstimation.md_asymptotic
#print axioms Hansen.RestrictedEstimation.theorem_8_6
#print axioms Hansen.RestrictedEstimation.theorem_8_7
#print axioms Hansen.RestrictedEstimation.asy_assumption82_sxx
#print axioms Hansen.RestrictedEstimation.theorem_8_8
#print axioms Hansen.RestrictedEstimation.eq_8_25
#print axioms Hansen.RestrictedEstimation.asy_assumption82_emd
#print axioms Hansen.RestrictedEstimation.theorem_8_9
#print axioms Hansen.RestrictedEstimation.eq_8_37
#print axioms Hansen.RestrictedEstimation.asy_plim_mulVecE_const
#print axioms Hansen.RestrictedEstimation.eq_8_38
#print axioms Hansen.RestrictedEstimation.eq_8_40
#print axioms Hansen.RestrictedEstimation.asy_continuousAt_emdV
#print axioms Hansen.RestrictedEstimation.eq_8_35
#print axioms Hansen.RestrictedEstimation.sec_8_7_consistent
#print axioms Hansen.RestrictedEstimation.sec_8_15_half_normal
#print axioms Hansen.RestrictedEstimation.asy_measurable_mdM
#print axioms Hansen.RestrictedEstimation.asy_local_decomp
#print axioms Hansen.RestrictedEstimation.eq_8_43
#print axioms Hansen.RestrictedEstimation.eq_8_43_printed_false
#print axioms Hansen.RestrictedEstimation.nl_quad_dev
#print axioms Hansen.RestrictedEstimation.nl_prob_eq_zero
#print axioms Hansen.RestrictedEstimation.nl_consistent
#print axioms Hansen.RestrictedEstimation.Assumption83
#print axioms Hansen.RestrictedEstimation.Assumption83.mk
#print axioms Hansen.RestrictedEstimation.Assumption83.zero
#print axioms Hansen.RestrictedEstimation.Assumption83.diff
#print axioms Hansen.RestrictedEstimation.Assumption83.cont
#print axioms Hansen.RestrictedEstimation.Assumption83.rank
#print axioms Hansen.RestrictedEstimation.nl_fderiv_quad
#print axioms Hansen.RestrictedEstimation.nl_plim_det
#print axioms Hansen.RestrictedEstimation.nl_prob_not_mem_ball
#print axioms Hansen.RestrictedEstimation.theorem_8_10
#print axioms Hansen.RestrictedEstimation.theorem_8_10_ols
#print axioms Hansen.RestrictedEstimation.sec_8_15_boundary
#print axioms Hansen.RestrictedEstimation.instX
#print axioms Hansen.RestrictedEstimation.inst_gram
#print axioms Hansen.RestrictedEstimation.inst_gram_inv
#print axioms Hansen.RestrictedEstimation.inst_gram_det
#print axioms Hansen.RestrictedEstimation.inst_exclR2_rank
#print axioms Hansen.RestrictedEstimation.inst_gaussian_vzero
#print axioms Hansen.RestrictedEstimation.inst_gaussian_model
#print axioms Hansen.RestrictedEstimation.inst_assumption82_const
#print axioms Hansen.RestrictedEstimation.inst_asymptotic
#print axioms Hansen.RestrictedEstimation.instDr
#print axioms Hansen.RestrictedEstimation.inst_theorem_8_10
#print axioms Hansen.RestrictedEstimation.exercise_8_18_b
#print axioms Hansen.RestrictedEstimation.exercise_8_20_b
#print axioms Hansen.RestrictedEstimation.exercise_8_20_c
#print axioms Hansen.RestrictedEstimation.exercise_8_20_e
#print axioms Hansen.RestrictedEstimation.exercise_8_20_f
#print axioms Hansen.RestrictedEstimation.exercise_8_21_a
#print axioms Hansen.RestrictedEstimation.exercise_8_22_b
#print axioms Hansen.RestrictedEstimation.indsamp_indepFun_olsB
#print axioms Hansen.RestrictedEstimation.exercise_8_18_b_indep
#print axioms Hansen.RestrictedEstimation.exercise_8_18_b_ols
