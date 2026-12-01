/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Algebra
import Mathlib.Data.Matrix.ColumnRowPartitioned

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
