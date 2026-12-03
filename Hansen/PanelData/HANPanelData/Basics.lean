/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYPanelData.FixedEffects
import Mathlib.Data.Matrix.Block

/-!
# Panel notation, the within transformation and dummy-variable regression

Hansen, *Econometrics* (2022), §§17.2–17.4, 17.8–17.9, 17.11, 17.16–17.17, pp. 602–604,
609–615, 620.

An (unbalanced) panel has `N` individuals, indexed by a finite type `N`; individual `i` is
observed in the periods of a finite type `τ i` (`Tᵢ = card (τ i)`, Hansen's `Sᵢ`). The full sample
is indexed by the dependent pair type `Σ i, τ i`, so `n = Σᵢ Tᵢ` (`pnl_card`). Individual `i` has
the `Tᵢ × k` regressor matrix `Xᵢ` and the `Tᵢ`-vector `Yᵢ`; `pnlStack`, `pnlStackV` stack them
into `X` and `Y` (§17.3), and full-sample block-diagonal matrices are Mathlib's
`Matrix.blockDiagonal'`. The individual within operator `Mᵢ = Iᵢ − 1ᵢ(1ᵢ'1ᵢ)⁻¹1ᵢ'` is Hayashi's
`withinQ (τ i)` (Hayashi Ch 5, `HAYPanelData.Within`).

Proved:
* the stacking identities `X'AY = Σᵢ Xᵢ'AᵢYᵢ` for block-diagonal `A` and the inverse of a
  block-diagonal matrix (`pnl_stack_gram_blk`, `pnl_blk_inv`);
* §17.4, p. 603: the three forms of the pooled estimator (`pnl_pool_eq`);
* §17.8: the dummy matrix `D = diag{1_{T₁}, …, 1_{T_N}}` (`pnlD`), `D'D = diag(Tᵢ)`, and
  `M_D = I_n − D(D'D)⁻¹D' = diag{M₁, …, M_N}` (`pnl_annMat_D`), hence (17.19) (`eq_17_19`);
  (17.20)–(17.22): averaging and demeaning eliminate `uᵢ` (`eq_17_20`, `eq_17_22`); time-invariant
  regressors are annihilated (`pnl_time_invariant`);
* §17.9: the fixed-effects estimator `(ΣXᵢ'MᵢXᵢ)⁻¹ΣXᵢ'MᵢYᵢ` (`pnlFE`) is least squares of `Ẏ` on
  `Ẋ` (`pnl_fe_eq_ols`) and has sampling error `(ΣẊᵢ'Ẋᵢ)⁻¹ΣẊᵢ'εᵢ` whatever the `uᵢ`
  (`eq_17_35`);
* **Theorem 17.1** (`theorem_17_1`): the fixed-effects and dummy-variable estimators of `β` are
  equal, with equal residuals; this is the unbalanced form of Hayashi's Analytical Exercise 1(a)
  (`exercise_5_1_a`), proved with Hayashi Chapter 1's Frisch–Waugh–Lovell theorem (`fwl`);
* (17.51): the least-squares fixed effects are `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe` (`eq_17_51`), and with an
  intercept (§17.16) `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe − α̂_fe` (`eq_17_52`).
-/

namespace Hansen.PanelData

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*}

/-! ### Stacking -/

/-- Hansen, §17.3, p. 603: the `n × k` matrix `X = (X₁', …, X_N')'` stacking the individual
regressor matrices. -/
def pnlStack {l : Type*} (X : ∀ i, Matrix (τ i) l ℝ) : Matrix (Σ i, τ i) l ℝ :=
  Matrix.of fun c a => X c.1 c.2 a

/-- Hansen, §17.3, p. 603: the `n`-vector `Y = (Y₁', …, Y_N')'`. -/
def pnlStackV (y : ∀ i, τ i → ℝ) : (Σ i, τ i) → ℝ := fun c => y c.1 c.2

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- Hansen, §17.2, p. 602: the total number of observations is `n = Σᵢ Tᵢ`. -/
theorem pnl_card : Fintype.card (Σ i, τ i) = ∑ i, Fintype.card (τ i) :=
  Fintype.card_sigma

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- `X'Y = Σᵢ Xᵢ'Yᵢ` for stacked matrices. -/
theorem pnl_stack_gram {l : Type*} (X : ∀ i, Matrix (τ i) k ℝ) (Y : ∀ i, Matrix (τ i) l ℝ) :
    (pnlStack X)ᵀ * pnlStack Y = ∑ i, (X i)ᵀ * Y i := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pnlStack, Matrix.of_apply,
    Fintype.sum_sigma, Matrix.sum_apply]

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- `X'Y = Σᵢ Xᵢ'Yᵢ` for a stacked vector `Y`. -/
theorem pnl_stack_mulVec (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    (pnlStack X)ᵀ *ᵥ pnlStackV y = ∑ i, (X i)ᵀ *ᵥ y i := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pnlStack, pnlStackV,
    Matrix.of_apply, Fintype.sum_sigma, Finset.sum_apply]

omit [∀ i, DecidableEq (τ i)] [∀ i, Fintype (τ i)] [DecidableEq N] [Fintype N] in
/-- `Xb` for a stacked `X` is the stack of the `Xᵢb`. -/
theorem pnl_stack_mulVec_right [Fintype k] (X : ∀ i, Matrix (τ i) k ℝ) (b : k → ℝ) :
    pnlStack X *ᵥ b = pnlStackV (fun i => X i *ᵥ b) := by
  ext c
  rfl

omit [∀ i, DecidableEq (τ i)] in
/-- A block-diagonal matrix acts block by block on a stacked matrix. -/
theorem pnl_blk_mul_stack {l : Type*} (A : ∀ i, Matrix (τ i) (τ i) ℝ)
    (X : ∀ i, Matrix (τ i) l ℝ) :
    blockDiagonal' A * pnlStack X = pnlStack (fun i => A i * X i) := by
  ext ⟨i, t⟩ a
  simp only [Matrix.mul_apply, pnlStack, Matrix.of_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
    rw [blockDiagonal'_apply_ne A t s (Ne.symm hj), zero_mul]) (by simp)]
  simp only [blockDiagonal'_apply_eq]

omit [∀ i, DecidableEq (τ i)] in
/-- A block-diagonal matrix acts block by block on a stacked vector. -/
theorem pnl_blk_mulVec_stack (A : ∀ i, Matrix (τ i) (τ i) ℝ) (y : ∀ i, τ i → ℝ) :
    blockDiagonal' A *ᵥ pnlStackV y = pnlStackV (fun i => A i *ᵥ y i) := by
  ext ⟨i, t⟩
  simp only [Matrix.mulVec, dotProduct, pnlStackV, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
    rw [blockDiagonal'_apply_ne A t s (Ne.symm hj), zero_mul]) (by simp)]
  simp only [blockDiagonal'_apply_eq]

omit [∀ i, DecidableEq (τ i)] in
/-- `X'AY = Σᵢ Xᵢ'AᵢYᵢ` for block-diagonal `A = diag{A₁, …, A_N}`. -/
theorem pnl_stack_gram_blk {l : Type*} (X : ∀ i, Matrix (τ i) k ℝ)
    (A : ∀ i, Matrix (τ i) (τ i) ℝ) (Y : ∀ i, Matrix (τ i) l ℝ) :
    (pnlStack X)ᵀ * blockDiagonal' A * pnlStack Y = ∑ i, (X i)ᵀ * A i * Y i := by
  rw [Matrix.mul_assoc, pnl_blk_mul_stack, pnl_stack_gram]
  simp only [Matrix.mul_assoc]

omit [∀ i, DecidableEq (τ i)] in
/-- `X'Ay = Σᵢ Xᵢ'Aᵢyᵢ` for block-diagonal `A`. -/
theorem pnl_stack_mulVec_blk (X : ∀ i, Matrix (τ i) k ℝ) (A : ∀ i, Matrix (τ i) (τ i) ℝ)
    (y : ∀ i, τ i → ℝ) :
    ((pnlStack X)ᵀ * blockDiagonal' A) *ᵥ pnlStackV y = ∑ i, ((X i)ᵀ * A i) *ᵥ y i := by
  rw [← Matrix.mulVec_mulVec, pnl_blk_mulVec_stack, pnl_stack_mulVec]
  simp only [Matrix.mulVec_mulVec]

/-- The inverse of a block-diagonal matrix with nonsingular blocks is block diagonal. -/
theorem pnl_blk_inv (A : ∀ i, Matrix (τ i) (τ i) ℝ) (hA : ∀ i, (A i).det ≠ 0) :
    (blockDiagonal' A)⁻¹ = blockDiagonal' (fun i => (A i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← blockDiagonal'_mul]
  have : (fun i => (A i)⁻¹ * A i) = fun _ => 1 :=
    funext fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hA i))
  rw [this]
  exact blockDiagonal'_one

/-! ### Pooled regression (§17.4) -/

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- Hansen, §17.4, p. 603: the pooled estimator
`β̂_pool = (ΣᵢΣₜXᵢₜXᵢₜ')⁻¹ΣᵢΣₜXᵢₜYᵢₜ = (ΣᵢXᵢ'Xᵢ)⁻¹ΣᵢXᵢ'Yᵢ = (X'X)⁻¹X'Y`. -/
theorem pnl_pool_eq [Fintype k] [DecidableEq k] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlStack X) (pnlStackV y) = (∑ i, (X i)ᵀ * X i)⁻¹ *ᵥ ∑ i, (X i)ᵀ *ᵥ y i ∧
      (∑ i, (X i)ᵀ * X i) = ∑ i, ∑ t, Matrix.vecMulVec (fun a => X i t a) (fun a => X i t a) ∧
      ∑ i, (X i)ᵀ *ᵥ y i = ∑ i, ∑ t, y i t • (fun a => X i t a) := by
  refine ⟨by rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec], ?_, ?_⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext a
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-! ### The dummy-variable matrix and the within operator (§17.8) -/

/-- Hansen, §17.8, p. 610: the `n × N` dummy matrix `D = diag{1_{T₁}, …, 1_{T_N}}`. -/
def pnlD (N : Type*) (τ : N → Type*) [DecidableEq N] : Matrix (Σ i, τ i) N ℝ :=
  Matrix.of fun c j => if c.1 = j then 1 else 0

omit [∀ i, DecidableEq (τ i)] in
/-- `D'D = diag(T₁, …, T_N)`. -/
theorem pnl_D_gram :
    (pnlD N τ)ᵀ * pnlD N τ = Matrix.diagonal fun i => (Fintype.card (τ i) : ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pnlD, Matrix.of_apply,
    Fintype.sum_sigma, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun t _ => by
      by_cases ha : a = i
      · subst ha; simp [h]
      · simp [ha]]
    simp [h]

omit [∀ i, DecidableEq (τ i)] in
/-- `D'D` is nonsingular when every individual is observed at least once. -/
theorem pnl_D_gram_det [∀ i, Nonempty (τ i)] : ((pnlD N τ)ᵀ * pnlD N τ).det ≠ 0 := by
  rw [pnl_D_gram, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero

omit [∀ i, DecidableEq (τ i)] in
/-- `(D'D)⁻¹ = diag(1/T₁, …, 1/T_N)`. -/
theorem pnl_D_gram_inv [∀ i, Nonempty (τ i)] :
    ((pnlD N τ)ᵀ * pnlD N τ)⁻¹ = Matrix.diagonal fun i => (Fintype.card (τ i) : ℝ)⁻¹ := by
  rw [pnl_D_gram]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [∀ i, DecidableEq (τ i)] in
/-- The entries of `D(D'D)⁻¹D'`: `1/Tᵢ` within individual `i`, `0` across individuals. -/
theorem pnl_projMat_D_apply [∀ i, Nonempty (τ i)] (c c' : Σ i, τ i) :
    projMat (pnlD N τ) c c' = if c.1 = c'.1 then (Fintype.card (τ c.1) : ℝ)⁻¹ else 0 := by
  rw [projMat, pnl_D_gram_inv, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, pnlD, Matrix.of_apply, Matrix.transpose_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single c.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  by_cases h : c.1 = c'.1 <;> simp [h, eq_comm]

/-- Hansen, §17.8, p. 610: `M_D = I_n − D(D'D)⁻¹D' = diag{M₁, …, M_N}` (for a balanced panel this
is Hayashi's `M_D = Iₙ ⊗ Q`, `exercise_5_1_MD`). -/
theorem pnl_annMat_D [∀ i, Nonempty (τ i)] :
    annMat (pnlD N τ) = blockDiagonal' fun i => withinQ (τ i) := by
  ext ⟨i, t⟩ ⟨j, s⟩
  rw [annMat, Matrix.sub_apply, pnl_projMat_D_apply]
  by_cases h : i = j
  · subst h
    rw [blockDiagonal'_apply_eq, within_Q_apply]
    simp only [Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, ↓reduceIte]
  · rw [blockDiagonal'_apply_ne _ t s h, Matrix.one_apply_ne (fun he =>
      h (Sigma.mk.inj_iff.1 he).1)]
    simp [h]

/-- Hansen, **(17.19)**, p. 610: `M_DY = Ẏ = (Ẏ₁', …, Ẏ_N')'` and `M_DX = Ẋ`, with
`Ẏᵢ = MᵢYᵢ`, `Ẋᵢ = MᵢXᵢ`. -/
theorem eq_17_19 [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    annMat (pnlD N τ) *ᵥ pnlStackV y = pnlStackV (fun i => withinQ (τ i) *ᵥ y i) ∧
      annMat (pnlD N τ) * pnlStack X = pnlStack (fun i => withinQ (τ i) * X i) := by
  rw [pnl_annMat_D]
  exact ⟨pnl_blk_mulVec_stack _ _, pnl_blk_mul_stack _ _⟩

omit [DecidableEq N] [Fintype N] in
/-- Hansen, §17.8, p. 609: the individual mean `Ȳᵢ = (1ᵢ'1ᵢ)⁻¹1ᵢ'Yᵢ` and the deviations
`Ẏᵢₜ = Yᵢₜ − Ȳᵢ`, `Ẏᵢ = MᵢYᵢ` (Hayashi's (5.1.11)). -/
theorem pnl_within_apply (i : N) (y : τ i → ℝ) (t : τ i) :
    (withinQ (τ i) *ᵥ y) t = y t - (∑ s, y s) / Fintype.card (τ i) :=
  eq_5_1_11 y t

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] [Fintype N] in
/-- Hansen, **(17.20)**, p. 610: averaging `Yᵢₜ = Xᵢₜ'β + uᵢ + εᵢₜ` over `t ∈ Sᵢ` gives
`Ȳᵢ = X̄ᵢ'β + uᵢ + ε̄ᵢ`. -/
theorem eq_17_20 [Fintype k] (i : N) [Nonempty (τ i)] (X : Matrix (τ i) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : τ i → ℝ) :
    (∑ t, (X *ᵥ β + (fun _ => u) + ε : τ i → ℝ) t) / Fintype.card (τ i) =
      (fun a => (∑ t, X t a) / Fintype.card (τ i)) ⬝ᵥ β + u +
        (∑ t, ε t) / Fintype.card (τ i) := by
  have hc : (Fintype.card (τ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [div_eq_iff hc]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Matrix.mulVec, dotProduct, add_mul, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  field_simp

omit [DecidableEq N] [Fintype N] in
/-- Hansen, **(17.21)–(17.22)**, p. 610: since `Mᵢ1ᵢ = 0`, demeaning
`Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives `Ẏᵢ = Ẋᵢβ + ε̇ᵢ`: the individual effect is eliminated (Hayashi's
(5.2.1)). -/
theorem eq_17_22 [Fintype k] (i : N) [Nonempty (τ i)] (X : Matrix (τ i) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : τ i → ℝ) :
    withinQ (τ i) *ᵥ (X *ᵥ β + (fun _ => u) + ε) =
      (withinQ (τ i) * X) *ᵥ β + withinQ (τ i) *ᵥ ε :=
  eq_5_2_1 X β u ε

omit [DecidableEq N] [Fintype N] in
/-- Hansen, §17.8, p. 610: a regressor that is constant over time for each individual
(`Xᵢₜ = X̄ᵢ`) is annihilated by the within transformation, so its coefficient is not identified. -/
theorem pnl_time_invariant (i : N) [Nonempty (τ i)] (X : Matrix (τ i) k ℝ) (a : k)
    (hX : ∀ t s, X t a = X s a) (t : τ i) : (withinQ (τ i) * X) t a = 0 := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (τ i))
  have h : (fun r => X r a) = fun _ => X s a := funext fun r => hX r s
  have h0 := congrFun ((within_Q_mulVec_eq_zero_iff (fun r => X r a)).2 ⟨X s a, h⟩) t
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0

/-! ### The fixed-effects estimator (§17.9) -/

/-- Hansen, §17.9, p. 611: the fixed-effects (within) estimator
`β̂_fe = (ΣᵢXᵢ'MᵢXᵢ)⁻¹ΣᵢXᵢ'MᵢYᵢ` (`0` if the matrix is singular). -/
noncomputable def pnlFE [Fintype k] [DecidableEq k] (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) : k → ℝ :=
  (∑ i, (X i)ᵀ * withinQ (τ i) * X i)⁻¹ *ᵥ ∑ i, (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i)

omit [DecidableEq N] in
/-- Hansen, §17.9, p. 611: `β̂_fe = (ΣᵢΣₜẊᵢₜẊᵢₜ')⁻¹ΣᵢΣₜẊᵢₜẎᵢₜ = (ΣẊᵢ'Ẋᵢ)⁻¹ΣẊᵢ'Ẏᵢ`: least
squares of `Ẏ` on `Ẋ`. -/
theorem pnl_fe_eq_ols [Fintype k] [DecidableEq k] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    pnlFE X y = olsCoef (pnlStack fun i => withinQ (τ i) * X i)
      (pnlStackV fun i => withinQ (τ i) *ᵥ y i) := by
  have h1 : ∀ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i) =
      (X i)ᵀ * withinQ (τ i) * X i := fun i => (fe_Q_gram (X i) (y i)).1
  have h2 : ∀ i, (withinQ (τ i) * X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) =
      (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) := fun i => (fe_Q_gram (X i) (y i)).2
  rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec, pnlFE]
  simp only [h1, h2]

omit [DecidableEq N] in
/-- Hansen, p. 611 and **(17.35)**, p. 615: if `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` and `ΣXᵢ'MᵢXᵢ` is
nonsingular, `β̂_fe − β = (ΣXᵢ'MᵢXᵢ)⁻¹ΣXᵢ'Mᵢεᵢ`, free of the fixed effects `u`. -/
theorem eq_17_35 [Fintype k] [DecidableEq k] [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ)
    (β : k → ℝ) (u : N → ℝ)
    (ε : ∀ i, τ i → ℝ) (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    pnlFE X (fun i => X i *ᵥ β + (fun _ => u i) + ε i) =
      β + (∑ i, (X i)ᵀ * withinQ (τ i) * X i)⁻¹ *ᵥ ∑ i, (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ ε i) := by
  have h : ∀ i, (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ (X i *ᵥ β + (fun _ => u i) + ε i)) =
      ((X i)ᵀ * withinQ (τ i) * X i) *ᵥ β + (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ ε i) := fun i => by
    rw [eq_5_2_1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  rw [pnlFE, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Matrix.mulVec_add,
    ← Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA),
    Matrix.one_mulVec]

/-! ### Dummy-variable regression (§17.11) -/

/-- Hansen, §17.11, pp. 613–614: least squares of `Y` on the dummies alone gives
`û = (D'D)⁻¹D'Y = (Ȳ₁, …, Ȳ_N)'` with residuals `(I_n − D(D'D)⁻¹D')Y = Ẏ`. -/
theorem pnl_dummy_only [∀ i, Nonempty (τ i)] (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlD N τ) (pnlStackV y) = (fun i => (∑ t, y i t) / Fintype.card (τ i)) ∧
      olsResid (pnlD N τ) (pnlStackV y) = pnlStackV (fun i => withinQ (τ i) *ᵥ y i) := by
  refine ⟨?_, ?_⟩
  · rw [olsCoef, pnl_D_gram_inv]
    ext i
    rw [Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pnlD,
      Matrix.of_apply, Fintype.sum_sigma, pnlStackV, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
      (by simp)]
    simp only [↓reduceIte, div_eq_inv_mul]
  · rw [← (eq_17_19 (fun _ => (0 : Matrix _ Unit ℝ)) y).1, (alg_resid_eq_ann _ _).1]

/-- Hansen, **Theorem 17.1** (p. 614): the fixed-effects estimator of `β` algebraically equals
the dummy-variable estimator (least squares of `Y` on `[D ⋮ X]`), and the two have the same
residuals `ε̂ᵢ = Ẏᵢ − Ẋᵢβ̂_fe` (17.23). Proof by Frisch–Waugh–Lovell (Hayashi Chapter 1, `fwl`)
and `M_D = diag{Mᵢ}`; the balanced case is Hayashi's Analytical Exercise 1(a)
(`exercise_5_1_a`). -/
theorem theorem_17_1 [Fintype k] [DecidableEq k] [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0) :
    (fun j => olsCoef (fromCols (pnlD N τ) (pnlStack X)) (pnlStackV y) (Sum.inr j)) =
      pnlFE X y ∧
    olsResid (fromCols (pnlD N τ) (pnlStack X)) (pnlStackV y) =
      pnlStackV (fun i => withinQ (τ i) *ᵥ y i - (withinQ (τ i) * X i) *ᵥ pnlFE X y) := by
  obtain ⟨h1, h2⟩ := fwl (pnlD N τ) (pnlStack X) pnl_D_gram_det hW (pnlStackV y)
  rw [(eq_17_19 X y).1, (eq_17_19 X y).2, ← pnl_fe_eq_ols] at h1
  rw [(eq_17_19 X y).1, (eq_17_19 X y).2] at h2
  refine ⟨h1, ?_⟩
  rw [← h2, olsResid, ← pnl_fe_eq_ols, pnl_stack_mulVec_right]
  rfl

/-- Hansen, **(17.51)**, p. 620: the least-squares estimates of the fixed effects in the
dummy-variable regression (17.33) are `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe`, the individual-specific means of
`Yᵢₜ − Xᵢₜ'β̂_fe` (the unbalanced form of Hayashi's Analytical Exercise 1(b)). -/
theorem eq_17_51 [Fintype k] [DecidableEq k] [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0)
    (i : N) :
    olsCoef (fromCols (pnlD N τ) (pnlStack X)) (pnlStackV y) (Sum.inl i) =
      (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i) := by
  have hc : (Fintype.card (τ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set W := fromCols (pnlD N τ) (pnlStack X)
  set θ := olsCoef W (pnlStackV y)
  have hne := (eq_1_2_3 W hW (pnlStackV y)).2
  have hb : (fun j => θ (Sum.inr j)) = pnlFE X y := (theorem_17_1 X y hW).1
  have hfit : ∀ t, (W *ᵥ θ) ⟨i, t⟩ = θ (Sum.inl i) + X i t ⬝ᵥ pnlFE X y := fun t => by
    rw [← hb]
    simp [W, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pnlD, pnlStack, Matrix.fromCols]
  have hD : ∀ r : (Σ i, τ i) → ℝ, (Wᵀ *ᵥ r) (Sum.inl i) = ∑ t, r ⟨i, t⟩ := fun r => by
    simp only [W, Matrix.mulVec, dotProduct, Fintype.sum_sigma, pnlD, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => Finset.sum_eq_zero fun m _ => by simp [hb])
      (by simp)]
    simp
  have hi := congrFun hne (Sum.inl i)
  rw [hD] at hi
  have hres : ∀ t, olsResid W (pnlStackV y) ⟨i, t⟩ =
      y i t - (θ (Sum.inl i) + X i t ⬝ᵥ pnlFE X y) := fun t => by
    rw [olsResid, Pi.sub_apply, hfit t]
    rfl
  simp only [hres, Pi.zero_apply] at hi
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, sub_eq_zero] at hi
  rw [Finset.sum_sub_distrib, eq_div_iff hc]
  linarith

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- Hansen, §17.16 and **(17.52)**, pp. 620–621: with the intercept
`α̂_fe = Ȳ − X̄'β̂_fe = n⁻¹ΣᵢΣₜ(Yᵢₜ − Xᵢₜ'β̂_fe)` (full-sample means), the fixed effects
`ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe − α̂_fe` (the (17.51) value minus `α̂_fe`) satisfy `Σᵢ Tᵢûᵢ = 0`. -/
theorem eq_17_52 [Fintype k] [∀ i, Nonempty (τ i)] [Nonempty N] (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) (b : k → ℝ) :
    ∑ i, (Fintype.card (τ i) : ℝ) * ((∑ t, (y i t - X i t ⬝ᵥ b)) / Fintype.card (τ i) -
      (∑ i, ∑ t, (y i t - X i t ⬝ᵥ b)) / Fintype.card (Σ i, τ i)) = 0 := by
  have hn : (Fintype.card (Σ i, τ i) : ℝ) = ∑ i, (Fintype.card (τ i) : ℝ) := by
    rw [pnl_card, Nat.cast_sum]
  have : Nonempty (Σ i, τ i) := ⟨⟨Classical.arbitrary N, Classical.arbitrary _⟩⟩
  have hn0 : (Fintype.card (Σ i, τ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : ∀ i, (Fintype.card (τ i) : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => mul_div_cancel₀ _ (hc i), ← Finset.sum_mul, ← hn,
    mul_div_cancel₀ _ hn0, sub_self]

end Hansen.PanelData
