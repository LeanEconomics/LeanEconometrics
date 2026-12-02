/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Criterion
import HANHypothesisTesting.TTests
import HANNormalRegression.Likelihood

/-!
# Score tests in the normal regression model

Hansen, *Econometrics* (2022), §9.16, pp. 236–237.

For the normal regression log-likelihood `ℓₙ(β, σ²)` (Hayashi's `logLik`, Hansen (5.2)) and the
linear hypothesis `R'β = θ₀`:
* the constrained maximum likelihood estimator of `β` is constrained least squares, for every
  `σ² > 0` (`score_cls_mle`);
* the derivative and Hessian of `ℓₙ` in `β` at `(β̃, σ̃²)` are `X'ẽ/σ̃²` and `−X'X/σ̃²`
  (`score_gradient`, `score_hessian`, as directional derivatives);
* `X'ẽ = X'X(β̂ − β̃) = R[R'(X'X)⁻¹R]⁻¹(R'β̂ − θ₀)` (`score_Xte`);
* the score statistic `S = (∂ℓ/∂β)'(−∂²ℓ/∂β∂β')⁻¹(∂ℓ/∂β)` equals
  `(R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/σ̃²` (`score_eq`), and
  `S = n(σ̃² − σ̂²)/σ̃² = n(1 − σ̂²/σ̃²) = n(1 − 1/(1 + qF/(n − k)))` (`score_eq_F`), a strictly
  increasing function of `F` (`score_strictMono`), so the score test and the F test coincide.

The Wald-type statistic with a restricted-residual covariance estimator (p. 237) is a definition
and is not restated.
-/

namespace Hansen.HypothesisTesting

open Matrix
open Hansen.RestrictedEstimation Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k q : Type*} [Fintype n] [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]

/-- Hansen, p. 237: the restricted estimator `σ̃² = n⁻¹Σẽᵢ²`, `ẽ = Y − Xβ̃_cls`. -/
noncomputable def sigmaTilde2 (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) :
    ℝ :=
  ssr X y (clsCoef X y R c) / Fintype.card n

/-- Hansen, p. 236: the score statistic
`S = (∂ℓₙ/∂β)'(−∂²ℓₙ/∂β∂β')⁻¹(∂ℓₙ/∂β)` at `(β̃, σ̃²)`, with gradient `X'ẽ/σ̃²` and negative
Hessian `X'X/σ̃²`. -/
noncomputable def scoreStat (X : Matrix n k ℝ) (y : n → ℝ) (R : Matrix k q ℝ) (c : q → ℝ) : ℝ :=
  ((sigmaTilde2 X y R c)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c))) ⬝ᵥ
    (((sigmaTilde2 X y R c)⁻¹ • (Xᵀ * X))⁻¹ *ᵥ
      ((sigmaTilde2 X y R c)⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c))))

/-- Hansen, p. 237: under a linear hypothesis the constrained maximum likelihood estimator of `β`
is constrained least squares: for every `σ² > 0`, `ℓₙ(β, σ²) ≤ ℓₙ(β̃_cls, σ²)` whenever
`R'β = θ₀`. -/
theorem score_cls_mle (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (β : k → ℝ) (hβ : Rᵀ *ᵥ β = c) :
    logLik X y β γ ≤ logLik X y (clsCoef X y R c) γ := by
  have h := (eq_8_3 X hX R hR y c).1.2 β hβ
  simp only [logLik]
  have : ssr X y (clsCoef X y R c) / (2 * γ) ≤ ssr X y β / (2 * γ) :=
    div_le_div_of_nonneg_right h (by linarith)
  linarith

omit [DecidableEq k] in
/-- Hansen, p. 237: the derivative of `ℓₙ(β, σ²)` in `β` is `X'(Y − Xβ)/σ²` (as the directional
derivative in every direction `d`; Hayashi (1.5.13a)). -/
theorem score_gradient (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (β + t • d) γ)
      ((γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d) 0 := by
  rw [smul_dotProduct, smul_eq_mul]
  exact eq_1_5_13a X y β d γ

omit [DecidableEq k] in
/-- Hansen, p. 237: the Hessian of `ℓₙ(β, σ²)` in `β` is `−X'X/σ²`: the derivative of the
directional derivative `t ↦ (X'(Y − X(β + td))/σ²)'d` is `−d'X'Xd/σ²`. -/
theorem score_hessian (X : Matrix n k ℝ) (y : n → ℝ) (β d : k → ℝ) (γ : ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ (β + t • d)))) ⬝ᵥ d)
      (-((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d)) t₀ := by
  have hform : (fun t : ℝ => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ (β + t • d)))) ⬝ᵥ d) =
      fun t => (γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d - t * ((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d) := by
    funext t
    simp only [mulVec_add, mulVec_smul, sub_add_eq_sub_sub, mulVec_sub, smul_sub, sub_dotProduct,
      smul_mulVec, ← mulVec_mulVec, smul_dotProduct, smul_eq_mul]
    ring
  rw [hform]
  have h := ((hasDerivAt_id t₀).mul_const ((γ⁻¹ • (Xᵀ * X)) *ᵥ d ⬝ᵥ d)).const_sub
    ((γ⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d)
  simpa using h

/-- Hansen, p. 237: `X'ẽ = X'X(β̂ − β̃) = R[R'(X'X)⁻¹R]⁻¹(R'β̂ − θ₀)`. -/
theorem score_Xte (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (R : Matrix k q ℝ)
    (c : q → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) = (Xᵀ * X) *ᵥ (olsCoef X y - clsCoef X y R c) ∧
      Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) =
        R *ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) := by
  have h1 : Xᵀ *ᵥ (y - X *ᵥ clsCoef X y R c) = (Xᵀ * X) *ᵥ (olsCoef X y - clsCoef X y R c) := by
    rw [mulVec_sub, mulVec_sub, (eq_1_2_3 X hX y).1, mulVec_mulVec]
  refine ⟨h1, ?_⟩
  rw [h1, eq_8_8, sub_sub_cancel, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul, ← mulVec_mulVec]

/-- Hansen, p. 237: the score statistic of a linear hypothesis in the normal regression model is
the homoskedastic Wald statistic with `s²` replaced by `σ̃²`:
`S = (R'β̂ − θ₀)'(R'(X'X)⁻¹R)⁻¹(R'β̂ − θ₀)/σ̃²`. -/
theorem score_eq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (R : Matrix k q ℝ)
    (hR : R.rank = Fintype.card q) (c : q → ℝ) (hσ : sigmaTilde2 X y R c ≠ 0) :
    scoreStat X y R c =
      (Rᵀ *ᵥ olsCoef X y - c) ⬝ᵥ ((Rᵀ * (Xᵀ * X)⁻¹ * R)⁻¹ *ᵥ (Rᵀ *ᵥ olsCoef X y - c)) /
        sigmaTilde2 X y R c := by
  set γ := sigmaTilde2 X y R c
  set d := Rᵀ *ᵥ olsCoef X y - c
  have hRW : (Rᵀ * (Xᵀ * X)⁻¹ * R).det ≠ 0 := cls_det_ne_zero X hX R hR
  have hinv : (γ⁻¹ • (Xᵀ * X))⁻¹ = γ • (Xᵀ * X)⁻¹ := by
    rw [ttest_inv_smul (inv_ne_zero hσ), inv_inv]
  rw [scoreStat, (score_Xte X hX y R c).2, hinv]
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [crit_quad_core _ R hRW d, show sigmaTilde2 X y R c = γ from rfl]
  field_simp

/-- Hansen, p. 237: `S = n(σ̃² − σ̂²)/σ̃² = n(1 − σ̂²/σ̃²) = n(1 − 1/(1 + qF/(n − k)))`, with `F`
the F statistic (9.13). -/
theorem score_eq_F [Nonempty n] [Nonempty q] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (R : Matrix k q ℝ) (hR : R.rank = Fintype.card q) (c : q → ℝ)
    (hnk : (Fintype.card n : ℝ) - Fintype.card k ≠ 0) (hs : ssr X y (olsCoef X y) ≠ 0)
    (hσ : sigmaTilde2 X y R c ≠ 0) :
    scoreStat X y R c = Fintype.card n *
        (sigmaTilde2 X y R c - ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c ∧
      scoreStat X y R c = Fintype.card n *
        (1 - (ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c) ∧
      scoreStat X y R c = Fintype.card n *
        (1 - 1 / (1 + Fintype.card q / ((Fintype.card n : ℝ) - Fintype.card k) *
          fStat X y R c)) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hdiff := crit_ssr_diff X hX y R hR c
  have hS := score_eq X hX y R hR c hσ
  rw [← hdiff] at hS
  have hσ' : ssr X y (clsCoef X y R c) ≠ 0 := by
    intro h0
    apply hσ
    rw [sigmaTilde2, h0, zero_div]
  have h1 : scoreStat X y R c = Fintype.card n *
      (sigmaTilde2 X y R c - ssr X y (olsCoef X y) / Fintype.card n) / sigmaTilde2 X y R c := by
    rw [hS, sigmaTilde2]
    field_simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    field_simp
  · have e : 1 + Fintype.card q / ((Fintype.card n : ℝ) - Fintype.card k) * fStat X y R c =
        ssr X y (clsCoef X y R c) / ssr X y (olsCoef X y) := by
      rw [fStat, critS2]
      field_simp
      ring
    rw [e, hS, sigmaTilde2, one_div_div]
    field_simp

/-- Hansen, p. 237: `F ↦ n(1 − 1/(1 + qF/(n − k)))` is strictly increasing on `F ≥ 0` (for
`n > k`, `q ≥ 1`), so "reject for large `S`" and "reject for large `F`" are the same test. -/
theorem score_strictMono {nn qq nk : ℝ} (hn : 0 < nn) (hq : 0 < qq) (hnk : 0 < nk) :
    StrictMonoOn (fun F : ℝ => nn * (1 - 1 / (1 + qq / nk * F))) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ hF₂ h12
  simp only [Set.mem_Ici] at hF₁ hF₂
  have ha : 0 < qq / nk := div_pos hq hnk
  have h1 : 0 < 1 + qq / nk * F₁ := by positivity
  have h2 : 1 + qq / nk * F₁ < 1 + qq / nk * F₂ := by
    have := mul_lt_mul_of_pos_left h12 ha
    linarith
  have h3 : 1 / (1 + qq / nk * F₂) < 1 / (1 + qq / nk * F₁) := one_div_lt_one_div_of_lt h1 h2
  simp only
  nlinarith

end Hansen.HypothesisTesting
