/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Inference
import HANMachineLearning.TreesBagging
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exercises (Hansen, §29.24)

Hansen, *Econometrics* (2022), §29.24, p. 956, Exercises 29.1–29.8 (29.9–29.10 are empirical).

Proved:
* Exercise 29.1: Theorem 29.1 (`exercise_29_1`);
* Exercise 29.2: (29.7) is the Mallows criterion of the linear smoother
  `A = X(X'X + Λ)⁻¹X'`, and its adjusted form is unbiased for the regression fit (Hansen Ch 28
  `theorem_28_5`) (`exercise_29_2`);
* Exercise 29.3: (29.8) and (29.9) (`exercise_29_3`);
* Exercise 29.4: ridge is least squares on the data augmented by `p` zeros in `Y` and the rows
  `λ^{1/2}Iₚ` in `X` (`exercise_29_4`);
* Exercise 29.5: least squares has the higher in-sample `R²` (`ridgeRsq`, `exercise_29_5`);
* Exercise 29.6: with duplicated regressors `(X, X)` ridge needs no linear independence and
  gives `β̂₁ = β̂₂ = ½(X'X + (λ/2)Iₚ)⁻¹X'Y` (`exercise_29_6`);
* Exercise 29.7: with duplicated regressors, `(β̂₁, β̂₂)` is a Lasso estimator iff `β̂₁ + β̂₂` is
  a Lasso estimator for `X` and the split is sign-consistent; the split is indeterminate (every
  `(tŝ, (1 − t)ŝ)`, `t ∈ [0, 1]`), the sum is determined (it is `β̂_Lasso` when that is unique)
  (`exercise_29_7`, `exercise_29_7_indeterminate`, `exercise_29_7_sum`);
* Exercise 29.8: for `X ≥ 0` the sample splits `{X ≤ γ}` and `{X² ≤ γ'}` are the same family, so
  adding `X²` to a regression tree adds nothing (`exercise_29_8`).
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory Hayashi.FiniteSampleOLS

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, Exercise 29.1, p. 956: prove Theorem 29.1 (`theorem_29_1`, by Sherman–Morrison as
in Theorem 3.7). -/
theorem exercise_29_1 [DecidableEq n] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ)
    (hA : (Xᵀ * X + Λ).det ≠ 0) (Y : n → ℝ) (i : n) (hi : ridgeLev X Λ i ≠ 1) :
    ridgeLooResid X Λ Y i = (1 - ridgeLev X Λ i)⁻¹ * ridgeResid X Λ Y i :=
  theorem_29_1 X Λ hA Y i hi

/-- Hansen, Exercise 29.2, p. 956: (29.7) is the Mallows criterion (28.14) for ridge regression,
a linear smoother with `A = X(X'X + Λ)⁻¹X'`; with homoskedastic errors and `E[σ̃²] = σ²`, its
adjusted form `C − e'e` is unbiased for the regression fit `R` (Hansen Ch 28 `theorem_28_5`). -/
theorem exercise_29_2 [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (m : n → ℝ) {e : Ω → n → ℝ}
    {σ2 : ℝ} (he : ErrorMoments n P e σ2 1) {s2t : Ω → ℝ} (hs : Integrable s2t P)
    (hs2 : ∫ ω, s2t ω ∂P = σ2) :
    (∀ s2 Y, ridgeMallows X Λ s2 Y =
      Hansen.ModelSelection.mallowsCp (X * (Xᵀ * X + Λ)⁻¹ * Xᵀ) s2 Y) ∧
    ∫ ω, (ridgeMallows X Λ (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω) ∂P =
      Hansen.ModelSelection.mallowsR P (X * (Xᵀ * X + Λ)⁻¹ * Xᵀ) m e := by
  refine ⟨fun s2 Y => eq_29_7 X Λ s2 Y, ?_⟩
  simp only [eq_29_7]
  exact Hansen.ModelSelection.theorem_28_5 he _ m hs hs2

/-- Hansen, Exercise 29.3, p. 956: the conditional bias (29.8) and variance (29.9) of ridge. -/
theorem exercise_29_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    meanVec P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) - β =
        -lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ β) ∧
      varMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) =
        (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X + lam • 1)⁻¹ :=
  ⟨eq_29_8 X hlam β (fun i => (hL i).integrable one_le_two) h0, eq_29_9 X lam β hL hD⟩

/-- Hansen, Exercise 29.4, p. 956: ridge regression is least squares on the augmented data
`(Y, 0)` and `(X; λ^{1/2}Iₚ)`. -/
theorem exercise_29_4 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Y : n → ℝ) :
    olsCoef (fromRows X (Real.sqrt lam • (1 : Matrix k k ℝ))) (Sum.elim Y 0) =
      ridgeCoef X (lam • 1) Y := by
  have h1 : (fromRows X (Real.sqrt lam • (1 : Matrix k k ℝ)))ᵀ *
      fromRows X (Real.sqrt lam • (1 : Matrix k k ℝ)) = Xᵀ * X + lam • 1 := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, transpose_one, smul_mul_smul,
      Matrix.one_mul, Real.mul_self_sqrt hlam]
  have h2 : (fromRows X (Real.sqrt lam • (1 : Matrix k k ℝ)))ᵀ *ᵥ Sum.elim Y 0 = Xᵀ *ᵥ Y := by
    rw [transpose_fromRows, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
  rw [olsCoef, h1, h2, ridgeCoef]

/-- Hansen, Exercise 29.5, p. 956: the regression `R²` of an estimator `b`,
`1 − Σᵢ(Yᵢ − Xᵢ'b)²/Σᵢ(Yᵢ − Ȳ)²`. -/
noncomputable def ridgeRsq (X : Matrix n k ℝ) (Y : n → ℝ) (b : k → ℝ) : ℝ :=
  1 - ssr X Y b / tss Y

/-- Hansen, Exercise 29.5, p. 956: least squares produces the higher regression `R²`: for every
coefficient vector, in particular ridge, `R²(β̂_ridge) ≤ R²(β̂_ols)` (least squares minimises
`SSE`, Hayashi (1.2.1)). -/
theorem exercise_29_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (Y : n → ℝ) (htss : 0 < tss Y)
    (lam : ℝ) : ridgeRsq X Y (ridgeCoef X (lam • 1) Y) ≤ rsq X Y := by
  have h := (eq_1_2_1 X hX Y (ridgeCoef X (lam • 1) Y)).2
  have he : olsResid X Y ⬝ᵥ olsResid X Y = ssr X Y (olsCoef X Y) := rfl
  rw [ridgeRsq, rsq, he]
  have := div_le_div_of_nonneg_right h htss.le
  linarith

/-- Hansen, Exercise 29.6, p. 956: ridge does not need linearly independent columns. For the
duplicated regressors `X̃ = (X, X)` and `λ > 0`, the ridge coefficients are
`β̂₁ = β̂₂ = ½(X'X + λ̃Iₚ)⁻¹X'Y` with `λ̃ = λ/2`. -/
theorem exercise_29_6 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (Y : n → ℝ) :
    ridgeCoef (fromCols X X) (lam • 1) Y =
      Sum.elim ((1 / 2 : ℝ) • ((Xᵀ * X + (lam / 2) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y)))
        ((1 / 2 : ℝ) • ((Xᵀ * X + (lam / 2) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) := by
  set b := (1 / 2 : ℝ) • ((Xᵀ * X + (lam / 2) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y))
  set Xd := fromCols X X
  have hpd : (Xdᵀ * Xd + lam • 1).PosDef := ridge_posDef Xd (ridge_smul_one_posDef hlam)
  have hpd2 : (Xᵀ * X + (lam / 2) • 1).PosDef :=
    ridge_posDef X (ridge_smul_one_posDef (by linarith))
  have hu := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hu2 := isUnit_iff_ne_zero.mpr hpd2.det_pos.ne'
  have hw : (2 : ℝ) • b = (Xᵀ * X + (lam / 2) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y) := by
    simp only [b, smul_smul]; norm_num
  have hA2 : (Xᵀ * X + (lam / 2) • 1) *ᵥ ((Xᵀ * X + (lam / 2) • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y)) =
      Xᵀ *ᵥ Y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu2, one_mulVec]
  have V : Xᵀ *ᵥ ((2 : ℝ) • (X *ᵥ b)) + lam • b = Xᵀ *ᵥ Y := by
    have h := hA2
    rw [← hw] at h
    rw [← h]
    simp only [mulVec_smul, mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec]
    module
  have key : (Xdᵀ * Xd + lam • 1) *ᵥ Sum.elim b b = Xdᵀ *ᵥ Y := by
    have e1 : Xd *ᵥ Sum.elim b b = (2 : ℝ) • (X *ᵥ b) := by
      rw [fromCols_mulVec_sumElim, two_smul]
    rw [add_mulVec, ← mulVec_mulVec, e1, smul_mulVec, one_mulVec, transpose_fromCols,
      fromRows_mulVec, fromRows_mulVec]
    ext (i | i) <;>
    · have := congrFun V i
      simpa only [Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] using this
  rw [ridgeCoef, ← key, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

omit [DecidableEq k] in
/-- The Lasso criterion with duplicated regressors: `SSE₁` at `(b₁, b₂)` is
`SSE(b₁ + b₂) + λ(‖b₁‖₁ + ‖b₂‖₁)`. -/
theorem ex_dup_lassoSSE (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (b₁ b₂ : k → ℝ) :
    lassoSSE (fromCols X X) Y lam (Sum.elim b₁ b₂) =
      ssr X Y (b₁ + b₂) + lam * (l1Norm b₁ + l1Norm b₂) := by
  simp only [lassoSSE, ssr, fromCols_mulVec_sumElim, ← mulVec_add, l1Norm,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

omit [DecidableEq k] in
/-- `‖b₁‖₁ + ‖b₂‖₁ ≥ ‖b₁ + b₂‖₁`, with equality iff `|b₁ⱼ| + |b₂ⱼ| = |b₁ⱼ + b₂ⱼ|` for all `j`. -/
theorem ex_l1_add_eq_iff (b₁ b₂ : k → ℝ) :
    l1Norm (b₁ + b₂) ≤ l1Norm b₁ + l1Norm b₂ ∧
      (l1Norm b₁ + l1Norm b₂ ≤ l1Norm (b₁ + b₂) ↔ ∀ j, |b₁ j| + |b₂ j| = |b₁ j + b₂ j|) := by
  have hle : ∀ j, |b₁ j + b₂ j| ≤ |b₁ j| + |b₂ j| := fun j => abs_add_le _ _
  have hs : l1Norm b₁ + l1Norm b₂ - l1Norm (b₁ + b₂) =
      ∑ j, (|b₁ j| + |b₂ j| - |b₁ j + b₂ j|) := by
    simp only [l1Norm, Pi.add_apply, sum_sub_distrib, sum_add_distrib]
  refine ⟨by linarith [sum_nonneg fun j (_ : j ∈ univ) => sub_nonneg.mpr (hle j)], ?_⟩
  constructor
  · intro h j
    have h0 : ∑ j, (|b₁ j| + |b₂ j| - |b₁ j + b₂ j|) = 0 := by
      have := sum_nonneg fun j (_ : j ∈ univ) => sub_nonneg.mpr (hle j)
      linarith
    have := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (hle j)).mp h0 j (mem_univ _)
    linarith
  · intro h
    have : ∑ j, (|b₁ j| + |b₂ j| - |b₁ j + b₂ j|) = 0 :=
      sum_eq_zero fun j _ => by rw [h j]; ring
    linarith

omit [DecidableEq k] in
/-- Hansen, Exercise 29.7, p. 956: with duplicated regressors `(X, X)` and `λ > 0`, `(b₁, b₂)` is
a Lasso estimator iff `b₁ + b₂` is a Lasso estimator for `X` and the split is sign-consistent
(`|b₁ⱼ| + |b₂ⱼ| = |b₁ⱼ + b₂ⱼ|` for all `j`). -/
theorem exercise_29_7 (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (b₁ b₂ : k → ℝ) :
    IsLasso (fromCols X X) Y lam (Sum.elim b₁ b₂) ↔
      IsLasso X Y lam (b₁ + b₂) ∧ ∀ j, |b₁ j| + |b₂ j| = |b₁ j + b₂ j| := by
  have hsplit : ∀ c : k ⊕ k → ℝ, c = Sum.elim (fun j => c (Sum.inl j)) fun j => c (Sum.inr j) :=
    fun c => by ext (j | j) <;> rfl
  constructor
  · intro h
    have hsum : lassoSSE X Y lam (b₁ + b₂) ≤ lassoSSE (fromCols X X) Y lam (Sum.elim b₁ b₂) := by
      rw [ex_dup_lassoSSE, lassoSSE]
      have := mul_le_mul_of_nonneg_left (ex_l1_add_eq_iff b₁ b₂).1 hlam.le
      linarith
    have hmin : IsLasso X Y lam (b₁ + b₂) := fun c => by
      have := h (Sum.elim c 0)
      rw [ex_dup_lassoSSE, ex_dup_lassoSSE, add_zero] at this
      have h0 : l1Norm (0 : k → ℝ) = 0 := by simp [l1Norm]
      rw [h0, add_zero] at this
      rw [ex_dup_lassoSSE] at hsum
      exact hsum.trans (by simpa only [lassoSSE] using this)
    refine ⟨hmin, (ex_l1_add_eq_iff b₁ b₂).2.mp ?_⟩
    have := h (Sum.elim (b₁ + b₂) 0)
    rw [ex_dup_lassoSSE, ex_dup_lassoSSE, add_zero] at this
    have h0 : l1Norm (0 : k → ℝ) = 0 := by simp [l1Norm]
    rw [h0, add_zero] at this
    have := le_of_mul_le_mul_left (by linarith : lam * (l1Norm b₁ + l1Norm b₂) ≤
      lam * l1Norm (b₁ + b₂)) hlam
    exact this
  · rintro ⟨hmin, hsign⟩ c
    rw [hsplit c, ex_dup_lassoSSE, ex_dup_lassoSSE]
    have heq : l1Norm b₁ + l1Norm b₂ = l1Norm (b₁ + b₂) :=
      le_antisymm ((ex_l1_add_eq_iff b₁ b₂).2.mpr hsign) (ex_l1_add_eq_iff b₁ b₂).1
    have h1 := hmin ((fun j => c (Sum.inl j)) + fun j => c (Sum.inr j))
    have h2 := mul_le_mul_of_nonneg_left
      (ex_l1_add_eq_iff (fun j => c (Sum.inl j)) fun j => c (Sum.inr j)).1 hlam.le
    simp only [lassoSSE] at h1
    rw [heq]
    linarith

omit [DecidableEq k] in
/-- Hansen, Exercise 29.7, p. 956: the individual coefficients are indeterminate: if `ŝ` is a
Lasso estimator for `X` then every split `(tŝ, (1 − t)ŝ)`, `t ∈ [0, 1]`, is a Lasso estimator for
`(X, X)`; when `ŝ ≠ 0` the splits `t = 0` and `t = 1` differ. -/
theorem exercise_29_7_indeterminate (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {s : k → ℝ} (hs : IsLasso X Y lam s) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLasso (fromCols X X) Y lam (Sum.elim (t • s) ((1 - t) • s))) ∧
      (s ≠ 0 → Sum.elim ((0 : ℝ) • s) ((1 - 0 : ℝ) • s) ≠
        Sum.elim ((1 : ℝ) • s) ((1 - 1 : ℝ) • s)) := by
  refine ⟨fun t ht => ?_, fun hs0 h => ?_⟩
  · rw [exercise_29_7 X Y hlam]
    refine ⟨by rw [← add_smul]; simpa using hs, fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, show t + (1 - t) = 1 by ring, one_mul, abs_mul, abs_mul,
      abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
    ring
  · apply hs0
    have := congrArg (fun v : k ⊕ k → ℝ => fun j => v (Sum.inr j)) h
    funext j
    have := congrFun this j
    simpa using this

omit [DecidableEq k] in
/-- Hansen, Exercise 29.7, p. 956: the sum is determined: if the Lasso for `X` is unique (e.g.
`X'X > 0`, `lasso_unique_of_posDef`), every duplicated-regressor Lasso estimator has
`β̂₁ + β̂₂ = β̂_Lasso`. -/
theorem exercise_29_7_sum (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βL : k → ℝ} (huniq : ∀ β, IsLasso X Y lam β → β = βL) {b₁ b₂ : k → ℝ}
    (h : IsLasso (fromCols X X) Y lam (Sum.elim b₁ b₂)) : b₁ + b₂ = βL :=
  huniq _ ((exercise_29_7 X Y hlam b₁ b₂).mp h).1

omit [Fintype n] [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 29.8, p. 956: for a regressor `X ≥ 0`, every sample split `{X ≤ γ}` is a
split `{X² ≤ γ'}` and conversely, so the regression tree's candidate splits (and hence the tree)
are unchanged by adding `X²`: the suggestion does not make sense. -/
theorem exercise_29_8 (x : n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∀ γ, ∃ γ', ∀ i, (x i ≤ γ ↔ x i ^ 2 ≤ γ')) ∧ (∀ γ', ∃ γ, ∀ i, (x i ^ 2 ≤ γ' ↔ x i ≤ γ)) := by
  refine ⟨fun γ => ?_, fun γ' => ?_⟩
  · rcases le_or_gt 0 γ with hγ | hγ
    · exact ⟨γ ^ 2, fun i => (pow_le_pow_iff_left₀ (hx i) hγ two_ne_zero).symm⟩
    · refine ⟨-1, fun i => ⟨fun h => by linarith [hx i], fun h => by nlinarith [sq_nonneg (x i)]⟩⟩
  · rcases le_or_gt 0 γ' with hγ | hγ
    · refine ⟨Real.sqrt γ', fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := Real.sqrt_le_sqrt h
        rwa [Real.sqrt_sq (hx i)] at this
      · have := pow_le_pow_left₀ (hx i) h 2
        rwa [Real.sq_sqrt hγ] at this
    · refine ⟨-1, fun i => ⟨fun h => by nlinarith [sq_nonneg (x i)], fun h => by linarith [hx i]⟩⟩

end Hansen.MachineLearning
