/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANMachineLearning.Norms
import HANModelSelection.Mallows
import EMFMatrixAlgebra.Basic

/-!
# Ridge regression (Hansen, §29.5)

Hansen, *Econometrics* (2022), §29.5, pp. 925–928: the ridge estimator, its penalised and
constrained (dual) characterisations, group penalties, the leave-one-out formula (Theorem 29.1)
and the Mallows criterion (29.7).

The data are a fixed `n × p` regressor matrix `X` and a vector `Y`. For a penalty matrix `Λ`
(`Λ = λIₚ` or Hansen's group form `diag{λ₁Iₚ₁, …, λ_GIₚ_G}`) the ridge estimator is
`β̂_ridge = (X'X + Λ)⁻¹X'Y` (`ridgeCoef`), and the penalised criterion is
`SSE(β) + β'Λβ` (`ridgeSSE`; `Λ = λIₚ` gives Hansen's `SSE₂(β, λ)`).

Proved:
* `X'X + λIₚ > 0` for `λ > 0` (so ridge is defined even when `p > n`), and the spectral argument
  `X'X + λIₚ = H'(D + λIₚ)H` with `rⱼ + λ > 0` (`ridge_posDef`, `ridge_spectral`);
* the penalised criterion decomposes as `SSE₂(β) = SSE₂(β̂) + (β − β̂)'(X'X + Λ)(β − β̂)`, so the
  first-order condition (29.5) characterises `β̂_ridge`, its unique minimiser (`ridge_sse_decomp`,
  `eq_29_5`, `ridge_isMin`, `ridge_unique_min`);
* the constrained (dual) problem: `β̂_ridge` minimises `SSE` over `β'β ≤ τ` with
  `τ = Y'X(X'X + λIₚ)⁻¹(X'X + λIₚ)⁻¹X'Y` (`ridge_constrained`, `ridge_tau_eq`);
* group penalties (`ridge_group_penalty`, `ridge_group_isMin`);
* **Theorem 29.1** (leave-one-out prediction errors), with the cross-validation criterion in
  closed form (`theorem_29_1`, `ridge_loo_lev_lt_one`, `theorem_29_1_posDef`, `ridge_cv_eq`);
  the printed leave-one-out estimator has `Σ_{j≠i}XⱼYᵢ` for `Σ_{j≠i}XⱼYⱼ`
  (`theorem_29_1_printed_false`);
* (29.7): ridge is a linear smoother `m̂ = AY`, `A = X(X'X + Λ)⁻¹X'`, and (29.7) is Mallows'
  `Cₚ` for it (`ridge_fitted_linear`, `eq_29_7`);
* ridge is not invariant to rescaling the regressors (`ridge_not_scale_invariant`), and with
  orthonormal regressors `β̂_ridge = (1 + λ)⁻¹β̂_ols` (`ridge_orthonormal`).
-/

namespace Hansen.MachineLearning

open Matrix Finset Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 925: the ridge estimator `β̂_ridge = (X'X + Λ)⁻¹X'Y` for a penalty matrix `Λ`
(`Λ = λIₚ`, or the group form of p. 927). -/
noncomputable def ridgeCoef (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) : k → ℝ :=
  (Xᵀ * X + Λ)⁻¹ *ᵥ (Xᵀ *ᵥ Y)

/-- Hansen, p. 925: the penalised sum of squared errors `SSE(β) + β'Λβ`; with `Λ = λIₚ` this
is `SSE₂(β, λ) = (Y − Xβ)'(Y − Xβ) + λβ'β`. -/
def ridgeSSE (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) (β : k → ℝ) : ℝ :=
  ssr X Y β + β ⬝ᵥ (Λ *ᵥ β)

/-- Hansen, p. 927: the ridge residuals `êᵢ(λ) = Yᵢ − Xᵢ'β̂_ridge(λ)`. -/
noncomputable def ridgeResid (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) (i : n) : ℝ :=
  Y i - X i ⬝ᵥ ridgeCoef X Λ Y

/-- Hansen, (29.6), p. 927: the ridge leverage `Xᵢ'(X'X + Λ)⁻¹Xᵢ`. -/
noncomputable def ridgeLev (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (i : n) : ℝ :=
  X i ⬝ᵥ ((Xᵀ * X + Λ)⁻¹ *ᵥ X i)

/-- Hansen, p. 927: the leave-one-out ridge estimator
`β̂₋ᵢ(λ) = (Σ_{j≠i}XⱼXⱼ' + Λ)⁻¹(Σ_{j≠i}XⱼYⱼ)`, ridge on the sample without observation `i`. -/
noncomputable def ridgeLooCoef [DecidableEq n] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ)
    (i : n) : k → ℝ :=
  ridgeCoef (X.submatrix (fun j : {j // j ≠ i} => j.1) id) Λ (fun j => Y j.1)

/-- Hansen, p. 927: the leave-one-out ridge prediction error `ẽᵢ(λ) = Yᵢ − Xᵢ'β̂₋ᵢ(λ)`. -/
noncomputable def ridgeLooResid [DecidableEq n] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ)
    (Y : n → ℝ) (i : n) : ℝ :=
  Y i - X i ⬝ᵥ ridgeLooCoef X Λ Y i

/-- Hansen, p. 927: the cross-validation criterion `CV(λ) = Σᵢ ẽᵢ(λ)²`. -/
noncomputable def ridgeCV [DecidableEq n] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) :
    ℝ :=
  ∑ i, ridgeLooResid X Λ Y i ^ 2

/-- Hansen, (29.7), p. 927: the Mallows criterion for ridge regression,
`C(λ) = Σᵢ êᵢ(λ)² + 2σ̂² tr((X'X + Λ)⁻¹X'X)`. -/
noncomputable def ridgeMallows (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (s2 : ℝ) (Y : n → ℝ) : ℝ :=
  ∑ i, ridgeResid X Λ Y i ^ 2 + 2 * s2 * ((Xᵀ * X + Λ)⁻¹ * (Xᵀ * X)).trace

omit [Fintype k] [DecidableEq k] in
/-- `X'X` is positive semidefinite. -/
theorem ridge_gram_posSemidef [Finite k] (X : Matrix n k ℝ) : (Xᵀ * X).PosSemidef := by
  have := posSemidef_conjTranspose_mul_self X
  rwa [conjTranspose_eq_transpose_of_trivial] at this

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 925: for `λ > 0` (more generally for any `Λ > 0`) the matrix `X'X + Λ` is
positive definite, so `β̂_ridge` is well defined for any `p`, even `p > n`. -/
theorem ridge_posDef [Finite k] (X : Matrix n k ℝ) {Λ : Matrix k k ℝ} (hΛ : Λ.PosDef) :
    (Xᵀ * X + Λ).PosDef :=
  PosDef.posSemidef_add (ridge_gram_posSemidef X) hΛ

omit [Fintype k] in
/-- `λIₚ > 0` for `λ > 0`. -/
theorem ridge_smul_one_posDef {lam : ℝ} (hlam : 0 < lam) : (lam • (1 : Matrix k k ℝ)).PosDef :=
  PosDef.one.smul hlam

/-- Hansen, p. 925, the spectral argument: if `X'X = H'DH` with `H` orthonormal and
`D = diag{r₁, …, rₚ}`, then `X'X + λIₚ = H'(D + λIₚ)H`, and every `rⱼ + λ > 0` for `λ > 0`. -/
theorem ridge_spectral (X : Matrix n k ℝ) (H : Matrix k k ℝ) (r : k → ℝ) (hH : Hᵀ * H = 1)
    (hD : Xᵀ * X = Hᵀ * diagonal r * H) {lam : ℝ} (hlam : 0 < lam) :
    Xᵀ * X + lam • 1 = Hᵀ * (diagonal r + lam • 1) * H ∧ ∀ j, 0 < r j + lam := by
  have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
  refine ⟨?_, fun j => ?_⟩
  · rw [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hH]
  · have hM : H * (Hᵀ * diagonal r * H * Hᵀ) = diagonal r := by
      rw [show H * (Hᵀ * diagonal r * H * Hᵀ) = (H * Hᵀ) * diagonal r * (H * Hᵀ) by
        simp only [Matrix.mul_assoc], hH', Matrix.one_mul, Matrix.mul_one]
    have hr : r j = (X *ᵥ (Hᵀ *ᵥ Pi.single j 1)) ⬝ᵥ (X *ᵥ (Hᵀ *ᵥ Pi.single j 1)) := by
      rw [Hayashi.FiniteSampleOLS.alg_quad_gram, hD, mulVec_mulVec, mulVec_transpose,
        ← dotProduct_mulVec, mulVec_mulVec, hM]
      simp [dotProduct, mulVec_diagonal, Pi.single_apply]
    have : 0 ≤ r j := by
      rw [hr]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    linarith

omit [DecidableEq k] in
/-- The expansion `SSE(β) + β'Λβ = Y'Y − 2(X'Y)'β + β'(X'X + Λ)β`. -/
theorem ridge_sse_expand (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) (β : k → ℝ) :
    ridgeSSE X Λ Y β = Y ⬝ᵥ Y - 2 * ((Xᵀ *ᵥ Y) ⬝ᵥ β) + β ⬝ᵥ ((Xᵀ * X + Λ) *ᵥ β) := by
  rw [ridgeSSE, eq_1_2_2, add_mulVec, dotProduct_add]
  ring

/-- The normal equations of ridge regression: `(X'X + Λ)β̂_ridge = X'Y`. -/
theorem ridge_normal_eq (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (hA : (Xᵀ * X + Λ).det ≠ 0)
    (Y : n → ℝ) : (Xᵀ * X + Λ) *ᵥ ridgeCoef X Λ Y = Xᵀ *ᵥ Y := by
  rw [ridgeCoef, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

/-- Hansen, p. 925: for a symmetric penalty, the penalised criterion decomposes as
`SSE₂(β) = SSE₂(β̂_ridge) + (β − β̂_ridge)'(X'X + Λ)(β − β̂_ridge)`. -/
theorem ridge_sse_decomp (X : Matrix n k ℝ) {Λ : Matrix k k ℝ} (hΛ : Λᵀ = Λ)
    (hA : (Xᵀ * X + Λ).det ≠ 0) (Y : n → ℝ) (β : k → ℝ) :
    ridgeSSE X Λ Y β = ridgeSSE X Λ Y (ridgeCoef X Λ Y) +
      (β - ridgeCoef X Λ Y) ⬝ᵥ ((Xᵀ * X + Λ) *ᵥ (β - ridgeCoef X Λ Y)) := by
  set A := Xᵀ * X + Λ with hAdef
  set b := ridgeCoef X Λ Y
  have hb : A *ᵥ b = Xᵀ *ᵥ Y := ridge_normal_eq X Λ hA Y
  have hAs : Aᵀ = A := by rw [hAdef, transpose_add, transpose_mul, transpose_transpose, hΛ]
  have hsym : ∀ u v : k → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hAs, dotProduct_comm]
  rw [ridge_sse_expand, ridge_sse_expand, ← hb]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm (A *ᵥ b) β, dotProduct_comm (A *ᵥ b) b, hsym b β]
  ring

/-- Hansen, (29.5), p. 925: the first-order condition `−2X'(Y − Xβ) + 2Λβ = 0` holds exactly at
`β = β̂_ridge` (for `Λ = λIₚ` this is `−2X'(Y − Xβ) + 2λβ = 0`). -/
theorem eq_29_5 (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (hA : (Xᵀ * X + Λ).det ≠ 0) (Y : n → ℝ)
    (β : k → ℝ) :
    -(2 : ℝ) • (Xᵀ *ᵥ (Y - X *ᵥ β)) + (2 : ℝ) • (Λ *ᵥ β) = 0 ↔ β = ridgeCoef X Λ Y := by
  have hu : IsUnit (Xᵀ * X + Λ).det := isUnit_iff_ne_zero.mpr hA
  have key : -(2 : ℝ) • (Xᵀ *ᵥ (Y - X *ᵥ β)) + (2 : ℝ) • (Λ *ᵥ β) =
      (2 : ℝ) • ((Xᵀ * X + Λ) *ᵥ β - Xᵀ *ᵥ Y) := by
    rw [mulVec_sub, add_mulVec, mulVec_mulVec]
    module
  rw [key, smul_eq_zero, sub_eq_zero]
  simp only [two_ne_zero, false_or]
  constructor
  · intro h
    rw [ridgeCoef, ← h, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  · rintro rfl
    exact ridge_normal_eq X Λ hA Y

/-- Hansen, p. 925: for a positive definite `X'X + Λ` (e.g. `λ > 0`) and symmetric `Λ`,
`β̂_ridge` minimises the penalised criterion. -/
theorem ridge_isMin (X : Matrix n k ℝ) {Λ : Matrix k k ℝ} (hΛ : Λᵀ = Λ)
    (hA : (Xᵀ * X + Λ).PosDef) (Y : n → ℝ) (β : k → ℝ) :
    ridgeSSE X Λ Y (ridgeCoef X Λ Y) ≤ ridgeSSE X Λ Y β := by
  rw [ridge_sse_decomp X hΛ hA.det_pos.ne' Y β]
  have := hA.posSemidef.dotProduct_mulVec_nonneg (β - ridgeCoef X Λ Y)
  simp only [star_trivial] at this
  linarith

/-- Hansen, p. 925: the minimiser of the penalised criterion is unique. -/
theorem ridge_unique_min (X : Matrix n k ℝ) {Λ : Matrix k k ℝ} (hΛ : Λᵀ = Λ)
    (hA : (Xᵀ * X + Λ).PosDef) (Y : n → ℝ) (β : k → ℝ)
    (hβ : ridgeSSE X Λ Y β ≤ ridgeSSE X Λ Y (ridgeCoef X Λ Y)) : β = ridgeCoef X Λ Y := by
  rw [ridge_sse_decomp X hΛ hA.det_pos.ne' Y β] at hβ
  by_contra hne
  have := hA.dotProduct_mulVec_pos (x := β - ridgeCoef X Λ Y) (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- Hansen, pp. 925–926, the dual (constrained) problem: with `τ = β̂'β̂`, the ridge estimator
minimises `SSE(β)` over the ball `β'β ≤ τ` (`λ ≥ 0`, `X'X + λIₚ > 0`). -/
theorem ridge_constrained (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hA : (Xᵀ * X + lam • 1).PosDef) (Y : n → ℝ) (β : k → ℝ)
    (hβ : β ⬝ᵥ β ≤ ridgeCoef X (lam • 1) Y ⬝ᵥ ridgeCoef X (lam • 1) Y) :
    ssr X Y (ridgeCoef X (lam • 1) Y) ≤ ssr X Y β := by
  have h := ridge_isMin X (by simp) hA Y β
  simp only [ridgeSSE, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
  nlinarith

/-- Hansen, p. 926: the constraint level matching `λ` is
`τ = Y'X(X'X + λIₚ)⁻¹(X'X + λIₚ)⁻¹X'Y = β̂_ridge'β̂_ridge`. -/
theorem ridge_tau_eq (X : Matrix n k ℝ) (lam : ℝ) (Y : n → ℝ) :
    ridgeCoef X (lam • 1) Y ⬝ᵥ ridgeCoef X (lam • 1) Y =
      (Xᵀ *ᵥ Y) ⬝ᵥ (((Xᵀ * X + lam • 1)⁻¹)ᵀ *ᵥ ((Xᵀ * X + lam • 1)⁻¹ *ᵥ (Xᵀ *ᵥ Y))) := by
  rw [ridgeCoef, dotProduct_mulVec (Xᵀ *ᵥ Y), vecMul_transpose]

/-- Hansen, p. 927, group penalties: with regressor groups `g : k → G` and penalties `λ_g`,
`Σ_g λ_g β_g'β_g = β'Λβ` for `Λ = diag{λ_{g(j)}}` (Hansen's `diag{λ₁Iₚ₁, …, λ_GIₚ_G}`). -/
theorem ridge_group_penalty {G : Type*} [Fintype G] [DecidableEq G] (g : k → G) (lam : G → ℝ)
    (β : k → ℝ) :
    ∑ c, lam c * ∑ j ∈ univ.filter (fun j => g j = c), β j ^ 2 =
      β ⬝ᵥ (diagonal (fun j => lam (g j)) *ᵥ β) := by
  simp only [mulVec_diagonal, dotProduct, mul_sum]
  rw [← sum_fiberwise univ g (fun j => β j * (lam (g j) * β j))]
  refine sum_congr rfl fun c _ => sum_congr rfl fun j hj => ?_
  rw [(mem_filter.mp hj).2]
  ring

/-- Hansen, p. 927: with positive group penalties the group-ridge estimator
`(X'X + Λ)⁻¹X'Y` minimises `SSE + Σ_g λ_g β_g'β_g`. -/
theorem ridge_group_isMin {G : Type*} [Fintype G] [DecidableEq G] (X : Matrix n k ℝ) (g : k → G)
    {lam : G → ℝ} (hlam : ∀ c, 0 < lam c) (Y : n → ℝ) (β : k → ℝ) :
    ssr X Y (ridgeCoef X (diagonal fun j => lam (g j)) Y) +
        ∑ c, lam c * ∑ j ∈ univ.filter (fun j => g j = c),
          ridgeCoef X (diagonal fun j => lam (g j)) Y j ^ 2 ≤
      ssr X Y β + ∑ c, lam c * ∑ j ∈ univ.filter (fun j => g j = c), β j ^ 2 := by
  rw [ridge_group_penalty, ridge_group_penalty]
  have hΛ : (diagonal fun j => lam (g j)).PosDef := by
    rw [posDef_diagonal_iff]; exact fun j => hlam (g j)
  exact ridge_isMin X (by simp) (ridge_posDef X hΛ) Y β

/-- **Theorem 29.1** (Hansen, (29.6), p. 927): if `X'X + Λ` is invertible and
`Xᵢ'(X'X + Λ)⁻¹Xᵢ ≠ 1`, the leave-one-out ridge prediction error is
`ẽᵢ(λ) = (1 − Xᵢ'(X'X + Λ)⁻¹Xᵢ)⁻¹êᵢ(λ)`. Proof by Sherman–Morrison (F1 `eq_A_2`), as for
Theorem 3.7 (Exercise 29.1). -/
theorem theorem_29_1 [DecidableEq n] (X : Matrix n k ℝ) (Λ : Matrix k k ℝ)
    (hA : (Xᵀ * X + Λ).det ≠ 0) (Y : n → ℝ) (i : n) (hi : ridgeLev X Λ i ≠ 1) :
    ridgeLooResid X Λ Y i = (1 - ridgeLev X Λ i)⁻¹ * ridgeResid X Λ Y i := by
  set A := Xᵀ * X + Λ with hAdef
  set b := X i
  set h := ridgeLev X Λ i with hh
  have hhb : b ⬝ᵥ (A⁻¹ *ᵥ b) = h := rfl
  have h1 : 1 - h ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  obtain ⟨hM, hv⟩ := Hansen.LeastSquaresAlgebra.lev_loo_moments X Y i
  have hAd : (X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ *
      X.submatrix (fun j : {j // j ≠ i} => j.1) id + Λ = A - vecMulVec b b := by
    rw [hM, hAdef]; abel
  have hinv := eq_A_2 A hA b (by rw [hhb]; exact h1)
  have hloo : ridgeLooCoef X Λ Y i =
      (A - vecMulVec b b)⁻¹ *ᵥ (Xᵀ *ᵥ Y - Y i • b) := by
    rw [ridgeLooCoef, ridgeCoef, hAd, hv]
  set v := Xᵀ *ᵥ Y - Y i • b
  set q := b ⬝ᵥ (A⁻¹ *ᵥ v)
  have hq : q = X i ⬝ᵥ ridgeCoef X Λ Y - Y i * h := by
    simp only [q, v, ridgeCoef, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hhb, b, A]
  have hrank : (A⁻¹ * vecMulVec b b * A⁻¹) *ᵥ v = q • (A⁻¹ *ᵥ b) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul]
  have hxl : X i ⬝ᵥ ridgeLooCoef X Λ Y i = (1 - h)⁻¹ * q := by
    rw [hloo, hinv, add_mulVec, smul_mulVec, hrank, dotProduct_add, dotProduct_smul,
      dotProduct_smul, hhb]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [ridgeLooResid, hxl, hq, ridgeResid]
  field_simp
  ring

/-- Hansen, p. 927: for a positive definite penalty the leave-one-out ridge estimator is always
defined: `Xᵢ'(X'X + Λ)⁻¹Xᵢ < 1`, since `det(X'X + Λ − XᵢXᵢ') = det(X'X + Λ)(1 − hᵢ) > 0`. -/
theorem ridge_loo_lev_lt_one (X : Matrix n k ℝ) {Λ : Matrix k k ℝ}
    (hΛ : Λ.PosDef) (i : n) : ridgeLev X Λ i < 1 := by
  classical
  set Xd := X.submatrix (fun j : {j // j ≠ i} => j.1) id
  have hpd : (Xdᵀ * Xd + Λ).PosDef := ridge_posDef Xd hΛ
  have hA := ridge_posDef X hΛ
  obtain ⟨hM, -⟩ := Hansen.LeastSquaresAlgebra.lev_loo_moments X (fun _ => 0) i
  have hAd : Xdᵀ * Xd + Λ = (Xᵀ * X + Λ) + (-1 : ℝ) • vecMulVec (X i) (X i) := by
    rw [hM, neg_one_smul]; abel
  have hdet := basic_det_add_smul_vecMulVec (Xᵀ * X + Λ) hA.det_pos.ne' (X i) (-1)
  rw [← hAd] at hdet
  have h1 := hpd.det_pos
  have h2 := hA.det_pos
  rw [hdet] at h1
  have h3 : 0 < 1 + -1 * (X i ⬝ᵥ ((Xᵀ * X + Λ)⁻¹ *ᵥ X i)) := (pos_iff_pos_of_mul_pos h1).mp h2
  simp only [ridgeLev]
  linarith

/-- **Theorem 29.1** for a positive definite penalty (`λ > 0`), with no further condition. -/
theorem theorem_29_1_posDef [DecidableEq n] (X : Matrix n k ℝ) {Λ : Matrix k k ℝ}
    (hΛ : Λ.PosDef) (Y : n → ℝ) (i : n) :
    ridgeLooResid X Λ Y i = (1 - ridgeLev X Λ i)⁻¹ * ridgeResid X Λ Y i :=
  theorem_29_1 X Λ (ridge_posDef X hΛ).det_pos.ne' Y i (ridge_loo_lev_lt_one X hΛ i).ne

/-- Hansen, p. 927: the cross-validation criterion in closed form,
`CV(λ) = Σᵢ (1 − Xᵢ'(X'X + Λ)⁻¹Xᵢ)⁻²êᵢ(λ)²`, computed from one ridge fit. -/
theorem ridge_cv_eq [DecidableEq n] (X : Matrix n k ℝ) {Λ : Matrix k k ℝ} (hΛ : Λ.PosDef)
    (Y : n → ℝ) :
    ridgeCV X Λ Y = ∑ i, ((1 - ridgeLev X Λ i)⁻¹) ^ 2 * ridgeResid X Λ Y i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [theorem_29_1_posDef X hΛ Y i, mul_pow]

/-- Hansen, p. 927, printed error: the leave-one-out estimator is printed as
`(Σ_{j≠i}XⱼXⱼ' + Λ)⁻¹(Σ_{j≠i}XⱼYᵢ)` (with `Yᵢ` for `Yⱼ`). With that definition Theorem 29.1
fails: for `n = 2`, `p = 1`, `X = (1, 1)'`, `Y = (0, 1)'`, `Λ = 1`, observation `1` has printed
prediction error `0` while `(1 − h₁)⁻¹ê₁ = −1/2` (which is the true leave-one-out error). -/
theorem theorem_29_1_printed_false :
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let Y : Fin 2 → ℝ := ![0, 1]
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let printedCoef : Fin 1 → ℝ := fun _ => (1 + 1 : ℝ)⁻¹ * (X 1 0 * Y 0)
    Y 0 - X 0 ⬝ᵥ printedCoef ≠ (1 - ridgeLev X Λ 0)⁻¹ * ridgeResid X Λ Y 0 ∧
      ridgeLooResid X Λ Y 0 = (1 - ridgeLev X Λ 0)⁻¹ * ridgeResid X Λ Y 0 := by
  intro X Y Λ printedCoef
  have hpd : (Λ).PosDef := PosDef.one
  refine ⟨?_, theorem_29_1_posDef X hpd Y 0⟩
  have hA : Xᵀ * X + Λ = !![3] := by
    ext i j; fin_cases i; fin_cases j; simp [X, Λ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hinv : (Xᵀ * X + Λ)⁻¹ = !![1 / 3] := by
    rw [hA]; ext i j; fin_cases i; fin_cases j; simp
  have hlev : ridgeLev X Λ 0 = 1 / 3 := by
    simp [ridgeLev, hinv, X, dotProduct, mulVec]
  have hres : ridgeResid X Λ Y 0 = -(1 / 3) := by
    simp [ridgeResid, ridgeCoef, hinv, X, Y, dotProduct, mulVec, Fin.sum_univ_two]
  rw [hlev, hres]
  simp [printedCoef, X, Y, dotProduct]
  norm_num

/-- Hansen, (29.7), p. 927: ridge is a linear smoother, `Xβ̂_ridge = AY` with
`A = X(X'X + Λ)⁻¹X'`. -/
theorem ridge_fitted_linear (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (Y : n → ℝ) :
    X *ᵥ ridgeCoef X Λ Y = (X * (Xᵀ * X + Λ)⁻¹ * Xᵀ) *ᵥ Y := by
  rw [ridgeCoef, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, (29.7), p. 927: the ridge Mallows criterion is Mallows' `Cₚ` (28.14) for the linear
smoother `A = X(X'X + Λ)⁻¹X'`, since `tr A = tr((X'X + Λ)⁻¹X'X)`. -/
theorem eq_29_7 (X : Matrix n k ℝ) (Λ : Matrix k k ℝ) (s2 : ℝ) (Y : n → ℝ) :
    ridgeMallows X Λ s2 Y =
      Hansen.ModelSelection.mallowsCp (X * (Xᵀ * X + Λ)⁻¹ * Xᵀ) s2 Y := by
  rw [ridgeMallows, Hansen.ModelSelection.mallowsCp, ← ridge_fitted_linear]
  congr 1
  · simp only [ridgeResid, dotProduct, sq, Pi.sub_apply, mulVec]
  · have ht : ((Xᵀ * X + Λ)⁻¹ * (Xᵀ * X)).trace = (X * (Xᵀ * X + Λ)⁻¹ * Xᵀ).trace := by
      rw [trace_mul_comm (X * (Xᵀ * X + Λ)⁻¹) Xᵀ, ← Matrix.mul_assoc Xᵀ X,
        trace_mul_comm (Xᵀ * X)]
    rw [ht]

/-- Hansen, p. 928: ridge regression is not invariant to rescaling the regressors: with
`n = p = 1`, `X = 1`, `Y = 1`, `λ = 1`, ridge gives `1/2`, but on the regressor `2X` it gives
`2/5 ≠ (1/2)/2`. -/
theorem ridge_not_scale_invariant :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y : Fin 1 → ℝ := fun _ => 1
    ridgeCoef ((2 : ℝ) • X) 1 Y 0 ≠ (1 / 2) * ridgeCoef X 1 Y 0 := by
  intro X Y
  have h1 : (Xᵀ * X + 1)⁻¹ = !![1 / 2] := by
    ext i j; fin_cases i; fin_cases j; simp [X]; norm_num
  have h2 : (((2 : ℝ) • X)ᵀ * ((2 : ℝ) • X) + 1)⁻¹ = !![1 / 5] := by
    ext i j; fin_cases i; fin_cases j; simp [X]; norm_num
  simp only [ridgeCoef, h1, h2]
  simp [X, Y, mulVec, dotProduct]
  norm_num

/-- Hansen, p. 932: with orthonormal regressors `X'X = Iₚ`, `β̂_ridge = (1 + λ)⁻¹β̂_ols`. -/
theorem ridge_orthonormal (X : Matrix n k ℝ) (hX : Xᵀ * X = 1) {lam : ℝ} (hlam : 0 ≤ lam)
    (Y : n → ℝ) : ridgeCoef X (lam • 1) Y = (1 + lam)⁻¹ • olsCoef X Y := by
  have h1 : (1 + lam) ≠ 0 := by linarith
  have hinv : (Xᵀ * X + lam • 1)⁻¹ = (1 + lam)⁻¹ • (1 : Matrix k k ℝ) := by
    refine inv_eq_left_inv ?_
    rw [hX, smul_mul_assoc, Matrix.one_mul, show (1 : Matrix k k ℝ) + lam • 1 = (1 + lam) • 1 by
      rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ h1, one_smul]
  rw [ridgeCoef, olsCoef, hinv, hX, inv_one, smul_mulVec, one_mulVec]

end Hansen.MachineLearning
