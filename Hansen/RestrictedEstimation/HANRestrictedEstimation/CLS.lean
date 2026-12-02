/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Restricted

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
