/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Moments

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
