/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresAlgebra.Residuals

/-!
# Regression components and residual regression

Hansen, *Econometrics* (2022), §§3.16–3.18, pp. 77–81.

The regressor matrix is partitioned as `X = [X₁ X₂]` (`fromCols X₁ X₂`, columns indexed by
`k₁ ⊕ k₂`), and `β̂ = (β̂₁, β̂₂)` is read off with `Sum.inl`, `Sum.inr`. The Frisch–Waugh–Lovell
theorem itself is proved in Hayashi Chapter 1 (`Hayashi.FiniteSampleOLS.fwl`, Analytical
Exercise 1.4); here it is stated in Hansen's form, together with the components that Hayashi
does not give.

Proved:
* `X₁'X₁` and `X₂'X₂` are nonsingular when `X'X` is (`prt_gram_blocks`); swapping the blocks
  permutes the coefficients and leaves the residuals unchanged (`prt_swap_det`, `prt_ols_swap`);
* (3.32) (`eq_3_32`); the concentration argument (3.34): the inner minimum over `β₂` is
  `(Y − X₁β₁)'M₂(Y − X₁β₁)`, attained at the regression of `Y − X₁β₁` on `X₂`, and `β̂₁`
  minimises it (`eq_3_34`);
* **Theorem 3.4**: `β̂₁ = (X₁'M₂X₁)⁻¹X₁'M₂Y`, `β̂₂ = (X₂'M₁X₂)⁻¹X₂'M₁Y` (`theorem_3_4`);
* §3.17, the alternative derivation through the partitioned inverse (3.39): the Schur
  complements `Q̂₁₁·₂ = n⁻¹X₁'M₂X₁`, `Q̂₁Y·₂ = n⁻¹X₁'M₂Y`, `Q̂₂₂·₁`, `Q̂₂Y·₁`, and
  `β̂₁ = Q̂₁₁·₂⁻¹Q̂₁Y·₂`, `β̂₂ = Q̂₂₂·₁⁻¹Q̂₂Y·₁` (`eq_3_39`);
* **Theorem 3.5** (Frisch–Waugh–Lovell), all three steps (`theorem_3_5`).

The demeaning application (p. 81) is `eq_3_18` in `Residuals`. The printed §3.17 attaches the
labels (3.38) and (3.37) to the wrong coefficients (corrections, item 4).
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k₁ k₂ : Type*} [Fintype n] [DecidableEq n] [Fintype k₁] [DecidableEq k₁]
  [Fintype k₂] [DecidableEq k₂]

omit [DecidableEq n] in
/-- `X₁'X₁` and `X₂'X₂` are nonsingular when `X = [X₁ X₂]` has full column rank. -/
theorem prt_gram_blocks (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    (X₁ᵀ * X₁).det ≠ 0 ∧ (X₂ᵀ * X₂).det ≠ 0 := by
  have hinj := (alg_gram_det_ne_zero_iff _).mp hX
  constructor
  · rw [alg_gram_det_ne_zero_iff]
    intro c hc
    have := hinj (Sum.elim c 0) (by rw [fromCols_mulVec_sumElim, hc, mulVec_zero, add_zero])
    funext j
    exact congrFun this (Sum.inl j)
  · rw [alg_gram_det_ne_zero_iff]
    intro c hc
    have := hinj (Sum.elim 0 c) (by rw [fromCols_mulVec_sumElim, hc, mulVec_zero, zero_add])
    funext j
    exact congrFun this (Sum.inr j)

omit [DecidableEq n] in
/-- `[X₂ X₁]` has full column rank when `[X₁ X₂]` has. -/
theorem prt_swap_det (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    ((fromCols X₂ X₁)ᵀ * fromCols X₂ X₁).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro d hd
  have h0 : fromCols X₁ X₂ *ᵥ Sum.elim (d ∘ Sum.inr) (d ∘ Sum.inl) = 0 := by
    rw [fromCols_mulVec_sumElim, add_comm, ← fromCols_mulVec, hd]
  have := (alg_gram_det_ne_zero_iff _).mp hX _ h0
  funext j
  cases j with
  | inl j => exact congrFun this (Sum.inr j)
  | inr j => exact congrFun this (Sum.inl j)

omit [DecidableEq n] in
/-- Regressing on `[X₂ X₁]` instead of `[X₁ X₂]` permutes the coefficients and leaves the
residuals unchanged. -/
theorem prt_ols_swap (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    olsCoef (fromCols X₂ X₁) y = Sum.elim (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j))
        (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) ∧
      olsResid (fromCols X₂ X₁) y = olsResid (fromCols X₁ X₂) y := by
  set b := olsCoef (fromCols X₁ X₂) y with hb
  have hfit : fromCols X₂ X₁ *ᵥ Sum.elim (fun j => b (Sum.inr j)) (fun j => b (Sum.inl j)) =
      fromCols X₁ X₂ *ᵥ b := by
    rw [fromCols_mulVec_sumElim, fromCols_mulVec, add_comm]
    rfl
  have hc : olsCoef (fromCols X₂ X₁) y =
      Sum.elim (fun j => b (Sum.inr j)) (fun j => b (Sum.inl j)) := by
    refine (alg_normal_eq_unique' _ (prt_swap_det X₁ X₂ hX) y ?_).symm
    have h := (eq_1_2_3 _ hX y).2
    rw [olsResid, fwl_transpose_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h
    rw [hfit, fwl_transpose_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
    exact ⟨h.2, h.1⟩
  refine ⟨hc, ?_⟩
  rw [olsResid, hc, hfit]
  rfl

omit [DecidableEq n] in
/-- Hansen, (3.31)–(3.32), p. 77: `Y = Xβ̂ + ê = X₁β̂₁ + X₂β̂₂ + ê`. -/
theorem eq_3_32 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (y : n → ℝ) :
    y = X₁ *ᵥ (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) +
      X₂ *ᵥ (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) + olsResid (fromCols X₁ X₂) y := by
  rw [olsResid, fromCols_mulVec]
  simp only [Function.comp_def]
  abel

/-- The coefficient block `β̂₂ = (X₂'M₁X₂)⁻¹X₂'M₁Y` (from Hayashi's `fwl_coef_y`). -/
theorem prt_coef_inr (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
      (X₂ᵀ * annMat X₁ * X₂)⁻¹ *ᵥ ((X₂ᵀ * annMat X₁) *ᵥ y) := by
  obtain ⟨h₁, -⟩ := prt_gram_blocks X₁ X₂ hX
  rw [fwl_coef_y X₁ X₂ h₁ hX y, olsCoef]
  have hv : (annMat X₁ * X₂)ᵀ = X₂ᵀ * annMat X₁ := by
    rw [transpose_mul, idem_annMat_transpose]
  have hG : (annMat X₁ * X₂)ᵀ * (annMat X₁ * X₂) = X₂ᵀ * annMat X₁ * X₂ := by
    rw [hv, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat X₁), idem_annMat_idempotent X₁ h₁,
      ← Matrix.mul_assoc]
  rw [hG, hv]

/-- Hansen, **Theorem 3.4** (p. 79): the least squares estimator of (3.32) has the algebraic
solution `β̂₁ = (X₁'M₂X₁)⁻¹(X₁'M₂Y)` (3.37) and `β̂₂ = (X₂'M₁X₂)⁻¹(X₂'M₁Y)` (3.38), with
`M₁`, `M₂` the annihilators (3.36), (3.35) of `X₁`, `X₂`. -/
theorem theorem_3_4 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) =
        (X₁ᵀ * annMat X₂ * X₁)⁻¹ *ᵥ ((X₁ᵀ * annMat X₂) *ᵥ y) ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        (X₂ᵀ * annMat X₁ * X₂)⁻¹ *ᵥ ((X₂ᵀ * annMat X₁) *ᵥ y) := by
  refine ⟨?_, prt_coef_inr X₁ X₂ hX y⟩
  rw [← prt_coef_inr X₂ X₁ (prt_swap_det X₁ X₂ hX) y, (prt_ols_swap X₁ X₂ hX y).1]
  rfl

/-- Hansen, (3.34) and pp. 78–79, the concentration argument: for every `β₁`, the inner
minimum of `SSE(β₁, β₂)` over `β₂` is `(Y − X₁β₁)'M₂(Y − X₁β₁)`, attained by the regression of
`Y − X₁β₁` on `X₂`; and `β̂₁` minimises this concentrated criterion. -/
theorem eq_3_34 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (∀ β₁ β₂, (y - X₁ *ᵥ β₁) ⬝ᵥ (annMat X₂ *ᵥ (y - X₁ *ᵥ β₁)) ≤
        ssr (fromCols X₁ X₂) y (Sum.elim β₁ β₂)) ∧
      (∀ β₁, ssr (fromCols X₁ X₂) y (Sum.elim β₁ (olsCoef X₂ (y - X₁ *ᵥ β₁))) =
        (y - X₁ *ᵥ β₁) ⬝ᵥ (annMat X₂ *ᵥ (y - X₁ *ᵥ β₁))) ∧
      ∀ β₁, (y - X₁ *ᵥ fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) ⬝ᵥ
          (annMat X₂ *ᵥ (y - X₁ *ᵥ fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j))) ≤
        (y - X₁ *ᵥ β₁) ⬝ᵥ (annMat X₂ *ᵥ (y - X₁ *ᵥ β₁)) := by
  obtain ⟨-, h₂⟩ := prt_gram_blocks X₁ X₂ hX
  have hsplit : ∀ β₁ β₂, ssr (fromCols X₁ X₂) y (Sum.elim β₁ β₂) =
      ssr X₂ (y - X₁ *ᵥ β₁) β₂ := by
    intro β₁ β₂
    have : y - (X₁ *ᵥ β₁ + X₂ *ᵥ β₂) = y - X₁ *ᵥ β₁ - X₂ *ᵥ β₂ := by abel
    rw [ssr, ssr, fromCols_mulVec_sumElim, this]
  have hmin : ∀ r : n → ℝ, ssr X₂ r (olsCoef X₂ r) = r ⬝ᵥ (annMat X₂ *ᵥ r) := by
    intro r
    rw [(idem_sum_of_squares X₂ h₂ r).2, ← (alg_resid_eq_ann X₂ r).1]
    rfl
  have hconc : ∀ β₁, (y - X₁ *ᵥ β₁) ⬝ᵥ (annMat X₂ *ᵥ (y - X₁ *ᵥ β₁)) =
      ssr (annMat X₂ * X₁) (annMat X₂ *ᵥ y) β₁ := by
    intro β₁
    rw [(idem_sum_of_squares X₂ h₂ _).2, ssr, mulVec_sub, mulVec_mulVec]
  refine ⟨fun β₁ β₂ => ?_, fun β₁ => by rw [hsplit, hmin], fun β₁ => ?_⟩
  · rw [hsplit, ← hmin]
    exact (eq_1_2_1 X₂ h₂ _ β₂).2
  · have hb : (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) =
        olsCoef (annMat X₂ * X₁) (annMat X₂ *ᵥ y) := by
      rw [← (fwl X₂ X₁ h₂ (prt_swap_det X₁ X₂ hX) y).1, (prt_ols_swap X₁ X₂ hX y).1]
      rfl
    rw [hconc, hconc, hb]
    exact (eq_1_2_1 _ (fwl_gram_det_ne_zero X₂ X₁ (prt_swap_det X₁ X₂ hX)) _ β₁).2

omit [DecidableEq n] [DecidableEq k₁] in
/-- `(cA)⁻¹ = c⁻¹A⁻¹` for a nonzero scalar `c` and a nonsingular matrix `A`. -/
theorem prt_inv_smul {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) (hA : A.det ≠ 0)
    {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]

omit [Fintype k₁] [DecidableEq k₁] in
/-- The Schur complement `A₁₁ − A₁₂A₂₂⁻¹A₂₁` of the scaled moments `cX'X`, and the matching
`c(X₁'Y − X₁'X₂(X₂'X₂)⁻¹X₂'Y)`, are `cX₁'M₂X₁` and `cX₁'M₂Y`. -/
theorem prt_schur (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ) (h₂ : (X₂ᵀ * X₂).det ≠ 0)
    (y : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    c • (X₁ᵀ * X₁) - c • (X₁ᵀ * X₂) * (c • (X₂ᵀ * X₂))⁻¹ * (c • (X₂ᵀ * X₁)) =
        c • (X₁ᵀ * annMat X₂ * X₁) ∧
      c • (X₁ᵀ *ᵥ y) - (c • (X₁ᵀ * X₂) * (c • (X₂ᵀ * X₂))⁻¹) *ᵥ (c • (X₂ᵀ *ᵥ y)) =
        c • ((X₁ᵀ * annMat X₂) *ᵥ y) := by
  rw [prt_inv_smul _ h₂ hc]
  have hM : X₁ᵀ * annMat X₂ = X₁ᵀ - X₁ᵀ * X₂ * (X₂ᵀ * X₂)⁻¹ * X₂ᵀ := by
    simp only [annMat, projMat, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hcc : c * (c⁻¹ * c) = c := by field_simp
  constructor
  · rw [hM, Matrix.sub_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, Matrix.mul_assoc]
    rw [smul_sub]
  · rw [hM, sub_mulVec]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, mulVec_smul, smul_smul, hcc,
      mulVec_mulVec, Matrix.mul_assoc]
    rw [smul_sub]

/-- Hansen, (3.39) and §3.17, pp. 79–80 (the alternative derivation of Theorem 3.4): with
`Q̂ = cX'X`, `Q̂_XY = cX'Y` for `c = 1/n` (any `c ≠ 0`), the partitioned inverse gives
`β̂₁ = Q̂₁₁·₂⁻¹Q̂₁Y·₂` and `β̂₂ = Q̂₂₂·₁⁻¹Q̂₂Y·₁`, where
`Q̂₁₁·₂ = Q̂₁₁ − Q̂₁₂Q̂₂₂⁻¹Q̂₂₁ = cX₁'M₂X₁`,
`Q̂₁Y·₂ = Q̂₁Y − Q̂₁₂Q̂₂₂⁻¹Q̂₂Y = cX₁'M₂Y`,
and symmetrically for `Q̂₂₂·₁`, `Q̂₂Y·₁`. -/
theorem eq_3_39 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    c • (X₁ᵀ * X₁) - c • (X₁ᵀ * X₂) * (c • (X₂ᵀ * X₂))⁻¹ * (c • (X₂ᵀ * X₁)) =
        c • (X₁ᵀ * annMat X₂ * X₁) ∧
      c • (X₁ᵀ *ᵥ y) - (c • (X₁ᵀ * X₂) * (c • (X₂ᵀ * X₂))⁻¹) *ᵥ (c • (X₂ᵀ *ᵥ y)) =
        c • ((X₁ᵀ * annMat X₂) *ᵥ y) ∧
      c • (X₂ᵀ * X₂) - c • (X₂ᵀ * X₁) * (c • (X₁ᵀ * X₁))⁻¹ * (c • (X₁ᵀ * X₂)) =
        c • (X₂ᵀ * annMat X₁ * X₂) ∧
      c • (X₂ᵀ *ᵥ y) - (c • (X₂ᵀ * X₁) * (c • (X₁ᵀ * X₁))⁻¹) *ᵥ (c • (X₁ᵀ *ᵥ y)) =
        c • ((X₂ᵀ * annMat X₁) *ᵥ y) ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inl j)) =
        (c • (X₁ᵀ * annMat X₂ * X₁))⁻¹ *ᵥ (c • ((X₁ᵀ * annMat X₂) *ᵥ y)) ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        (c • (X₂ᵀ * annMat X₁ * X₂))⁻¹ *ᵥ (c • ((X₂ᵀ * annMat X₁) *ᵥ y)) := by
  obtain ⟨h₁, h₂⟩ := prt_gram_blocks X₁ X₂ hX
  obtain ⟨s₁, s₂⟩ := prt_schur X₁ X₂ h₂ y hc
  obtain ⟨s₃, s₄⟩ := prt_schur X₂ X₁ h₁ y hc
  obtain ⟨t₁, t₂⟩ := theorem_3_4 X₁ X₂ hX y
  have hd₁ : (X₁ᵀ * annMat X₂ * X₁).det ≠ 0 := by
    have := fwl_gram_det_ne_zero X₂ X₁ (prt_swap_det X₁ X₂ hX)
    rwa [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat X₂),
      idem_annMat_idempotent X₂ h₂, ← Matrix.mul_assoc] at this
  have hd₂ : (X₂ᵀ * annMat X₁ * X₂).det ≠ 0 := by
    have := fwl_gram_det_ne_zero X₁ X₂ hX
    rwa [transpose_mul, idem_annMat_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (annMat X₁),
      idem_annMat_idempotent X₁ h₁, ← Matrix.mul_assoc] at this
  refine ⟨s₁, s₂, s₃, s₄, ?_, ?_⟩
  · rw [t₁, prt_inv_smul _ hd₁ hc, mulVec_smul, smul_mulVec, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  · rw [t₂, prt_inv_smul _ hd₂ hc, mulVec_smul, smul_mulVec, smul_smul, mul_inv_cancel₀ hc,
      one_smul]

/-- Hansen, **Theorem 3.5** (Frisch–Waugh–Lovell, p. 80): (1) regressing `Y` on `X₁` gives the
residuals `ẽ₁ = M₁Y`; (2) regressing each column of `X₂` on `X₁` gives the residuals
`X̃₂ = M₁X₂`; (3) regressing `ẽ₁` on `X̃₂` gives the OLS estimate `β̂₂` and the OLS residuals `ê`
of the full regression (3.32). The core is Hayashi's `fwl`. -/
theorem theorem_3_5 (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    olsResid X₁ y = annMat X₁ *ᵥ y ∧
      (∀ j, (fun i => (annMat X₁ * X₂) i j) = olsResid X₁ fun i => X₂ i j) ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        olsCoef (annMat X₁ * X₂) (olsResid X₁ y) ∧
      olsResid (annMat X₁ * X₂) (olsResid X₁ y) = olsResid (fromCols X₁ X₂) y := by
  obtain ⟨h₁, -⟩ := prt_gram_blocks X₁ X₂ hX
  have he : olsResid X₁ y = annMat X₁ *ᵥ y := (alg_resid_eq_ann X₁ y).1
  refine ⟨he, fun j => ?_, by rw [he]; exact (fwl X₁ X₂ h₁ hX y).1,
    by rw [he]; exact (fwl X₁ X₂ h₁ hX y).2⟩
  rw [(alg_resid_eq_ann X₁ _).1]
  rfl

end Hansen.LeastSquaresAlgebra
