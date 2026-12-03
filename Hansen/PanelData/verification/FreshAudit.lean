import HAYPanelData.FixedEffects
import Mathlib.Data.Matrix.Block
import HAYPanelData.GMMInterpretation
import Mathlib.Analysis.Matrix.Order
import HANInstrumentalVariables.Estimators
import HAYPanelData.Instance
import HANInstrumentalVariables.Instance
import HAYSingleEquationGMM.Asymptotics
import HAYSingleEquationGMM.Efficiency
import HAYPanelData.Nickell
import EMFAsymptotics.LLN
import EMFAsymptotics.ContinuousMapping
import HAYSingleEquationGMM.Instance
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Random effects: the error covariance, GLS and the partial within transformation

Hansen, *Econometrics* (2022), §§17.4–17.6 and 17.15, pp. 603–607, 618–619; Exercise 17.1.

**Conditioning.** As in Hayashi's Chapter 1 (`HAYFiniteSampleOLS.Moments`), "conditional on `X`"
is formalised with fixed regressor matrices `Xᵢ` and a random error vector
`e : Ω → (Σ i, τ i) → ℝ` on a probability space, with `E e = 0` and a given variance matrix
(`ErrorMoments`). The individual-level matrices are `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r`, `r = σ_u²/σ_ε²`
(`rndOmega`); the full-sample matrix is the block-diagonal `diag{Ω₁, …, Ω_N}`.

Proved:
* Assumption 17.1 implies `E[eᵢeᵢ'] = 1ᵢ1ᵢ'σ_u² + Iᵢσ_ε² = σ_ε²Ωᵢ` (p. 606): for `e = Du + ε`
  with `u`, `ε` uncorrelated, `var u = σ_u²I_N`, `var ε = σ_ε²I_n`, the variance of `e` is
  `diag{σ_ε²Ωᵢ}` (`rnd_cov`), so `e` satisfies the moment conditions of (17.11)–(17.13)
  (`rnd_errorMoments`); `diag{Ωᵢ}` is positive definite (`rnd_blk_posDef`); Gaussian `(u, ε)`
  satisfy Assumption 17.1 (`rnd_cov_instance`) and Gaussian errors with variance
  `σ_ε²·diag{Ωᵢ}` exist (`rnd_instance`);
* equicorrelation and random effects have the same covariance matrices (p. 606,
  `rnd_equicorr`);
* the GLS estimator `(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ΣXᵢ'Ωᵢ⁻¹Yᵢ` is Hayashi's `glsCoef` with
  `V = diag{Ωᵢ}` (`rnd_gls_eq`); it is unbiased with variance (17.11) (`eq_17_11`); the pooled
  estimator is unbiased with variance (17.12) (`eq_17_12`); (17.13) `V_gls ≤ V_pool`
  (`eq_17_13`), with equality when `σ_u² = 0` (`rnd_gls_pool_eq`) — Exercise 17.1;
* §17.15: `Pᵢ = 1ᵢ(1ᵢ'1ᵢ)⁻¹1ᵢ'` (`rndP`), `Ωᵢ = Mᵢ + ρᵢ⁻²Pᵢ` with
  `ρᵢ = σ_ε/√(σ_ε² + Tᵢσ_u²)` (`eq_17_46`); `Ωᵢ⁻¹ = Mᵢ + ρᵢ²Pᵢ` and
  `Ωᵢ^{-1/2} = Mᵢ + ρᵢPᵢ = Iᵢ − (1 − ρᵢ)Pᵢ` is symmetric with square `Ωᵢ⁻¹` (`eq_17_47`); GLS
  is least squares on the partially demeaned data `Ỹᵢ = Yᵢ − (1 − ρᵢ)1ᵢȲᵢ`, `X̃ᵢ` likewise
  (`eq_17_45`); with `ρᵢ = 1` (`σ_u² = 0`) this is pooled least squares (`rnd_trans_one`), with
  `ρᵢ = 0` it is the fixed-effects estimator (`rnd_trans_zero`), p. 619.

Printed errors (`docs/corrections.md`): the sums in (17.11), (17.12) and the last sum in (17.14)
run to `n`; they run over individuals, to `N`. As printed, (17.12) reads
`V_pool = (ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)⁻¹(ΣXᵢ'Xᵢ)⁻¹`: the middle factor must not be inverted and the
factor `σ_ε²` is missing; the correct form is `eq_17_12`, and `eq_17_12_printed_false` is a
counterexample to the printed form.
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The random-effects covariance structure (§17.6) -/

/-- Hansen, §17.6, p. 606: `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r`; with `r = σ_u²/σ_ε²`, `E[eᵢeᵢ'|Xᵢ] = σ_ε²Ωᵢ`. -/
noncomputable def rndOmega (ι : Type*) [DecidableEq ι] (r : ℝ) : Matrix ι ι ℝ :=
  1 + r • onesMat ι

omit [∀ i, DecidableEq (τ i)] [∀ i, Fintype (τ i)] in
/-- Hansen, §17.5, p. 605: `(Du)ᵢₜ = uᵢ`, i.e. `eᵢ = 1ᵢuᵢ + εᵢ` stacks to `e = Du + ε`. -/
theorem rnd_D_mulVec (u : N → ℝ) : pnlD N τ *ᵥ u = fun c => u c.1 := by
  ext c
  simp [pnlD, Matrix.mulVec, dotProduct]

omit [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] in
/-- `DD' = diag{1₁1₁', …, 1_N1_N'}`. -/
theorem rnd_D_mul_transpose :
    pnlD N τ * (pnlD N τ)ᵀ = blockDiagonal' fun i => onesMat (τ i) := by
  ext ⟨i, t⟩ ⟨j, s⟩
  by_cases h : i = j
  · subst h
    simp [pnlD, Matrix.mul_apply, onesMat, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ t s h]
    simp [pnlD, Matrix.mul_apply, h]

omit [Fintype k] [DecidableEq k] [∀ i, Fintype (τ i)] in
/-- Hansen, Assumption 17.1 and p. 606: if `e = Du + ε` (`eᵢ = 1ᵢuᵢ + εᵢ`) with `u` and `ε`
uncorrelated, `var u = σ_u²I_N` ((17.9), across individuals uncorrelated) and
`var ε = σ_ε²I_n` ((17.6)–(17.7)), then `var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²} = σ_ε²·diag{Ωᵢ}`. -/
theorem rnd_cov {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → N → ℝ}
    {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ}
    (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) :
    varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) (τ i) ℝ)) ∧
    (σε2 ≠ 0 → varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      σε2 • blockDiagonal' (fun i => rndOmega (τ i) (σu2 / σε2))) := by
  have h1 : varMat P (fun ω => pnlD N τ *ᵥ u ω + ε ω) =
      blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) (τ i) ℝ)) := by
    have e : ∀ c : Σ i, τ i, (fun ω => (pnlD N τ *ᵥ u ω + ε ω) c) =
        (fun ω => u ω c.1) + fun ω => ε ω c := fun c => by
      funext ω
      simp [rnd_D_mulVec]
    have huu : ∀ i j, cov[fun ω => u ω i, fun ω => u ω j; P] = σu2 * (1 : Matrix N N ℝ) i j :=
      fun i j => by simpa [varMat, crossCov] using congrFun (congrFun hvu i) j
    have hee : ∀ c c', cov[fun ω => ε ω c, fun ω => ε ω c'; P] =
        σε2 * (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) c c' :=
      fun c c' => by simpa [varMat, crossCov] using congrFun (congrFun hvε c) c'
    have hue : ∀ i c, cov[fun ω => u ω i, fun ω => ε ω c; P] = 0 :=
      fun i c => by simpa [crossCov] using congrFun (congrFun huε i) c
    ext ⟨i, t⟩ ⟨j, s⟩
    simp only [varMat, crossCov, of_apply]
    rw [e, e, covariance_add_left (hu i) (hε _) ((hu j).add (hε _)),
      covariance_add_right (hu i) (hu j) (hε _), covariance_add_right (hε _) (hu j) (hε _),
      huu, hee, hue, covariance_comm, hue]
    by_cases h : i = j
    · subst h
      rw [blockDiagonal'_apply_eq]
      by_cases hts : t = s
      · subst hts
        simp [onesMat]
      · have hne : (⟨i, t⟩ : Σ i, τ i) ≠ ⟨i, s⟩ := fun he => hts (by simpa using he)
        simp [onesMat, Matrix.one_apply_ne hne, Matrix.one_apply_ne hts]
    · have hne : (⟨i, t⟩ : Σ i, τ i) ≠ ⟨j, s⟩ := fun he => h (Sigma.mk.inj_iff.1 he).1
      rw [blockDiagonal'_apply_ne _ t s h, Matrix.one_apply_ne h, Matrix.one_apply_ne hne]
      ring
  refine ⟨h1, fun hσ => ?_⟩
  rw [h1, ← blockDiagonal'_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, rndOmega, smul_add, smul_smul, mul_div_cancel₀ _ hσ, add_comm]

/-- `1ᵢ1ᵢ' = 1ᵢ·1ᵢ'` is positive semidefinite. -/
theorem rnd_onesMat_eq (ι : Type*) :
    onesMat ι = onesCol ι * (onesCol ι)ᵀ := by
  ext a b
  simp [onesMat, onesCol, Matrix.mul_apply]

/-- `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'r` is positive definite for `r ≥ 0`. -/
theorem rnd_omega_posDef (ι : Type*) [DecidableEq ι] [Finite ι] {r : ℝ} (hr : 0 ≤ r) :
    (rndOmega ι r).PosDef := by
  have h := (posSemidef_self_mul_conjTranspose (onesCol ι)).smul hr
  rw [conjTranspose_eq_transpose_of_trivial, ← rnd_onesMat_eq] at h
  exact PosDef.one.add_posSemidef h

omit [Fintype N] [∀ i, Fintype (τ i)] in
/-- `diag{Ω₁, …, Ω_N} = I_n + r·DD'` is positive definite for `r ≥ 0`. -/
theorem rnd_blk_posDef [Finite N] [∀ i, Finite (τ i)] {r : ℝ} (hr : 0 ≤ r) :
    (blockDiagonal' fun i => rndOmega (τ i) r).PosDef := by
  have := Fintype.ofFinite N
  have h : (blockDiagonal' fun i => rndOmega (τ i) r) = 1 + r • (pnlD N τ * (pnlD N τ)ᵀ) := by
    rw [rnd_D_mul_transpose, ← blockDiagonal'_one, ← blockDiagonal'_smul,
      ← blockDiagonal'_add]
    rfl
  have h2 := (posSemidef_self_mul_conjTranspose (pnlD N τ)).smul hr
  rw [conjTranspose_eq_transpose_of_trivial] at h2
  rw [h]
  exact PosDef.one.add_posSemidef h2

/-- Non-vacuity (Hansen, §17.6): for `σ_ε² > 0`, `r ≥ 0`, Gaussian errors
`e ~ N(0, σ_ε²·diag{Ωᵢ})` satisfy the moment conditions used for (17.11)–(17.13). -/
theorem rnd_instance {σε2 r : ℝ} (hσ : 0 < σε2) (hr : 0 ≤ r) :
    ErrorMoments (Σ i, τ i)
      (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) r))
      (fun x : EuclideanSpace ℝ (Σ i, τ i) => fun c => x c) σε2
      (blockDiagonal' fun i => rndOmega (τ i) r) :=
  moments_gaussian hσ (rnd_blk_posDef hr)

omit [Fintype k] [DecidableEq k] [∀ i, Fintype (τ i)] in
/-- Hansen, Assumption 17.1, pp. 605–606: if `u` and `ε` have mean zero, are uncorrelated, and
`var u = σ_u²I_N`, `var ε = σ_ε²I_n` (`σ_ε² > 0`, `σ_u² ≥ 0`), then `e = Du + ε` satisfies the
moment conditions of (17.11)–(17.13): `E e = 0`, `var e = σ_ε²·diag{Ωᵢ}`,
`Ωᵢ = Iᵢ + 1ᵢ1ᵢ'σ_u²/σ_ε²`. -/
theorem rnd_errorMoments [∀ i, Finite (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : Ω → N → ℝ} {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0)
    (hε0 : ∀ c, ∫ ω, ε ω c ∂P = 0) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ} (hσu : 0 ≤ σu2)
    (hσε : 0 < σε2) (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) :
    ErrorMoments (Σ i, τ i) P (fun ω => pnlD N τ *ᵥ u ω + ε ω) σε2
      (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)) where
  memLp c := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    exact (hu c.1).add (hε c)
  mean_zero c := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    rw [integral_add ((hu c.1).integrable one_le_two) ((hε c).integrable one_le_two), hu0, hε0,
      add_zero]
  var_eq := (rnd_cov hu hε huε hvu hvε).2 hσε.ne'
  σ2_pos := hσε
  posDef := rnd_blk_posDef (div_nonneg hσu hσε.le)

variable (N τ) in
/-- The Gaussian law of `(u, ε)` on `ℝ^{N ⊕ n}` with `var u = σ_u²I_N`, `var ε = σ_ε²I_n` and
`u`, `ε` uncorrelated. -/
noncomputable abbrev rndLaw (σu2 σε2 : ℝ) : Measure (EuclideanSpace ℝ (N ⊕ Σ i, τ i)) :=
  multivariateGaussian 0 ((1 : ℝ) • diagonal (Sum.elim (fun _ => σu2) fun _ => σε2))

omit [Fintype k] [DecidableEq k] in
/-- Non-vacuity of Assumption 17.1 (`rnd_cov`, `rnd_errorMoments`): for `σ_u², σ_ε² > 0`, under
`rndLaw` the coordinates `u = (x_{inl i})`, `ε = (x_{inr c})` have mean zero, finite second
moments, `cov(u, ε) = 0`, `var u = σ_u²I_N`, `var ε = σ_ε²I_n`. -/
theorem rnd_cov_instance {σu2 σε2 : ℝ} (hu : 0 < σu2) (hε : 0 < σε2) :
    (∀ a, MemLp (fun x : EuclideanSpace ℝ (N ⊕ Σ i, τ i) => x a) 2 (rndLaw N τ σu2 σε2)) ∧
    (∀ a, ∫ x : EuclideanSpace ℝ (N ⊕ Σ i, τ i), x a ∂(rndLaw N τ σu2 σε2) = 0) ∧
    crossCov (rndLaw N τ σu2 σε2) (fun x => fun i : N => x (Sum.inl i))
      (fun x => fun c : Σ i, τ i => x (Sum.inr c)) = 0 ∧
    varMat (rndLaw N τ σu2 σε2) (fun x => fun i : N => x (Sum.inl i)) = σu2 • 1 ∧
    varMat (rndLaw N τ σu2 σε2) (fun x => fun c : Σ i, τ i => x (Sum.inr c)) = σε2 • 1 := by
  have hV : (diagonal (Sum.elim (fun _ : N => σu2) fun _ : (Σ i, τ i) => σε2)).PosDef :=
    PosDef.diagonal fun a => by cases a <;> simp [hu, hε]
  have hE := moments_gaussian one_pos hV
  have hc : ∀ a b, cov[fun x : EuclideanSpace ℝ (N ⊕ Σ i, τ i) => x a, fun x => x b;
      rndLaw N τ σu2 σε2] = diagonal (Sum.elim (fun _ : N => σu2) fun _ => σε2) a b :=
    fun a b => by simpa [varMat, crossCov, rndLaw] using congrFun (congrFun hE.var_eq a) b
  refine ⟨fun a => hE.memLp a, fun a => hE.mean_zero a, ?_, ?_, ?_⟩
  · ext i c
    simp [crossCov, hc]
  · ext i j
    by_cases h : i = j <;> simp [varMat, crossCov, hc, h]
  · ext c c'
    by_cases h : c = c' <;> simp [varMat, crossCov, hc, h]

/-- Hansen, p. 606: the equicorrelation covariance `σ²((1 − ρ)I + ρ11')` (variance `σ²`,
covariances `ρσ²`) is the random-effects covariance `σ_u²11' + σ_ε²I` with `σ_u² = ρσ²`,
`σ_ε² = (1 − ρ)σ²`; conversely `σ_u²11' + σ_ε²I` is equicorrelated with
`σ² = σ_u² + σ_ε²`, `ρ = σ_u²/(σ_u² + σ_ε²)`. -/
theorem rnd_equicorr (ι : Type*) [DecidableEq ι] (σ2 ρ : ℝ) :
    σ2 • ((1 - ρ) • (1 : Matrix ι ι ℝ) + ρ • onesMat ι) =
      (ρ * σ2) • onesMat ι + ((1 - ρ) * σ2) • (1 : Matrix ι ι ℝ) ∧
    (∀ t s : ι, (σ2 • ((1 - ρ) • (1 : Matrix ι ι ℝ) + ρ • onesMat ι)) t s =
      if t = s then σ2 else ρ * σ2) ∧
    ∀ σu2 σε2 : ℝ, σu2 + σε2 ≠ 0 → σu2 • onesMat ι + σε2 • (1 : Matrix ι ι ℝ) =
      (σu2 + σε2) • ((1 - σu2 / (σu2 + σε2)) • (1 : Matrix ι ι ℝ) +
        (σu2 / (σu2 + σε2)) • onesMat ι) := by
  refine ⟨by module, fun t s => ?_, fun σu2 σε2 h => ?_⟩
  · by_cases hts : t = s
    · subst hts
      simp [onesMat]
    · simp [onesMat, Matrix.one_apply_ne hts, hts]
      ring
  · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_sub, mul_one,
      mul_div_cancel₀ _ h]
    module

/-! ### GLS and pooled least squares under random effects (§17.6) -/

/-- Hansen, §17.6, p. 606: the GLS estimator with `V = diag{Ω₁, …, Ω_N}` is
`β̂_gls = (ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ΣXᵢ'Ωᵢ⁻¹Yᵢ`. -/
theorem rnd_gls_eq (X : ∀ i, Matrix (τ i) k ℝ) (Om : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hOm : ∀ i, (Om i).det ≠ 0) (y : ∀ i, τ i → ℝ) :
    glsCoef (pnlStack X) (blockDiagonal' Om) (pnlStackV y) =
      (∑ i, (X i)ᵀ * (Om i)⁻¹ * X i)⁻¹ *ᵥ ∑ i, ((X i)ᵀ * (Om i)⁻¹) *ᵥ y i := by
  rw [glsCoef, pnl_blk_inv Om hOm, pnl_stack_gram_blk, pnl_stack_mulVec_blk]

/-- Hansen, **(17.11)**, p. 606, and Exercise 17.1(a): under Assumption 17.1
(`E e = 0`, `var e = σ_ε²·diag{Ωᵢ}`), `β̂_gls` is unbiased and
`V_gls = σ_ε²(Σᵢ₌₁ᴺ Xᵢ'Ωᵢ⁻¹Xᵢ)⁻¹` (Hayashi's Proposition 1.7(a)–(b)). -/
theorem eq_17_11 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    meanVec P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹ := by
  rw [← pnl_stack_gram] at hX
  have hXV := gls_det_ne_zero _ hX he.posDef
  refine ⟨prop_1_7_a _ hXV β (fun c => (he.memLp c).integrable one_le_two) he.mean_zero, ?_⟩
  rw [prop_1_7_b _ hXV β he, pnl_blk_inv _ fun i => (rnd_omega_posDef (τ i) hr).det_pos.ne',
    pnl_stack_gram_blk]

/-- Hansen, **(17.12)**, pp. 604, 607, and Exercise 17.1(a), corrected: under Assumption 17.1
the pooled estimator is unbiased and
`V_pool = σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹` (sums over `i ≤ N`). The printed display
inverts the middle factor and omits `σ_ε²` (`eq_17_12_printed_false`). -/
theorem eq_17_12 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    meanVec P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) := by
  rw [← pnl_stack_gram] at hX ⊢
  refine ⟨prop_1_1_a _ hX β (fun c => (he.memLp c).integrable one_le_two) he.mean_zero, ?_⟩
  have hG : ((pnlStack X)ᵀ * pnlStack X)⁻¹ᵀ = ((pnlStack X)ᵀ * pnlStack X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine _ hX, moments_varMat_affine he.memLp, he.var_eq, transpose_mul,
    transpose_transpose, hG, Matrix.mul_smul, Matrix.smul_mul, ← pnl_stack_gram_blk]
  simp only [Matrix.mul_assoc]

/-- Hansen, **(17.13)**, p. 607, and Exercise 17.1(b): under Assumption 17.1,
`V_gls ≤ V_pool` in the Loewner order (Hayashi's Proposition 1.7(c) applied to the linear
unbiased estimator `β̂_pool`); explicitly
`σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹ − σ_ε²(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹ ≥ 0`. -/
theorem eq_17_13 {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) -
      varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
        (pnlStack X *ᵥ β + e ω))).PosSemidef ∧
    (σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) -
      σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹).PosSemidef := by
  have hXs : ((pnlStack X)ᵀ * pnlStack X).det ≠ 0 := by rwa [pnl_stack_gram]
  have hC : ∀ b : k → ℝ, (fun ω => (((pnlStack X)ᵀ * pnlStack X)⁻¹ * (pnlStack X)ᵀ) *ᵥ
      (pnlStack X *ᵥ b + e ω)) = fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ b + e ω) :=
    fun b => by
      funext ω
      rw [olsCoef, Matrix.mulVec_mulVec]
  have hint := fun c => (he.memLp c).integrable one_le_two
  have h := prop_1_7_c (pnlStack X) hXs he (((pnlStack X)ᵀ * pnlStack X)⁻¹ * (pnlStack X)ᵀ)
    (fun b => by rw [hC b]; exact prop_1_1_a _ hXs b hint he.mean_zero) β
  rw [hC β] at h
  refine ⟨h, ?_⟩
  rwa [(eq_17_12 X hX β he).2, (eq_17_11 X hX β hr he).2] at h

/-- Hansen, p. 607: with no individual effect (`σ_u² = 0`, so `Ωᵢ = Iᵢ`) GLS is pooled least
squares and `V_gls = V_pool = σ_ε²(X'X)⁻¹`. -/
theorem rnd_gls_pool_eq {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {σε2 : ℝ} {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) 0)) :
    (∀ y, glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) 0) y =
      olsCoef (pnlStack X) y) ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) 0)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * X i)⁻¹ ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • (∑ i, (X i)ᵀ * X i)⁻¹ := by
  have h1 : (blockDiagonal' fun i => rndOmega (τ i) 0) = 1 := by
    simp only [rndOmega, zero_smul, add_zero]
    exact blockDiagonal'_one
  rw [h1] at he ⊢
  rw [← pnl_stack_gram] at hX ⊢
  have hg : ∀ y, glsCoef (pnlStack X) 1 y = olsCoef (pnlStack X) y := fun y => by
    simp [glsCoef, olsCoef]
  refine ⟨hg, ?_, prop_1_1_b _ hX β he⟩
  simp only [hg]
  exact prop_1_1_b _ hX β he

/-- Hansen, (17.12) as printed, p. 607, is false: with one individual observed once, `X = 1`,
`σ_u² = σ_ε² = 1` (so `Ω₁ = 2`) and Gaussian errors, the variance of `β̂_pool` is `2`, while the
printed `(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)⁻¹(ΣXᵢ'Xᵢ)⁻¹` equals `1/2`. -/
theorem eq_17_12_printed_false :
    varMat (multivariateGaussian 0 ((1 : ℝ) • blockDiagonal' fun _ : Unit =>
        rndOmega Unit 1))
      (fun x : EuclideanSpace ℝ (Σ _ : Unit, Unit) =>
        olsCoef (pnlStack fun _ : Unit => (1 : Matrix Unit Unit ℝ))
          (pnlStack (fun _ : Unit => (1 : Matrix Unit Unit ℝ)) *ᵥ 0 + fun c => x c)) () () = 2 ∧
    (((∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * 1)⁻¹ *
      (∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * rndOmega Unit 1 * 1)⁻¹ *
      (∑ _ : Unit, (1 : Matrix Unit Unit ℝ)ᵀ * 1)⁻¹ : Matrix Unit Unit ℝ)) () () = 1 / 2 := by
  have hO : rndOmega Unit 1 = (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    ext a b
    simp [rndOmega, onesMat]
    norm_num
  have hOi : (rndOmega Unit 1)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hO, smul_mul_smul, Matrix.one_mul]
    norm_num
  have hv := (eq_17_12 (fun _ : Unit => (1 : Matrix Unit Unit ℝ)) (by simp) 0
    (rnd_instance (τ := fun _ : Unit => Unit) one_pos zero_le_one)).2
  refine ⟨?_, ?_⟩
  · rw [hv]
    simp [hO]
  · simp [hOi]

/-! ### Feasible GLS: the partial within transformation (§17.15) -/

/-- Hansen, §17.15, p. 618: the individual-mean operator `Pᵢ = 1ᵢ(1ᵢ'1ᵢ)⁻¹1ᵢ'`. -/
noncomputable def rndP (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • onesMat ι

/-- Hansen, p. 618: `Mᵢ = Iᵢ − Pᵢ`. -/
theorem rnd_Q_add_P (ι : Type*) [Fintype ι] [DecidableEq ι] : withinQ ι + rndP ι = 1 := by
  rw [withinQ, rndP, sub_add_cancel]

/-- Hansen, p. 618: `Pᵢ` is idempotent. -/
theorem rnd_P_idem (ι : Type*) [Fintype ι] : rndP ι * rndP ι = rndP ι := by
  classical
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, within_Q_idem]
  abel

/-- Hansen, p. 618: `MᵢPᵢ = 0`. -/
theorem rnd_Q_mul_P (ι : Type*) [Fintype ι] [DecidableEq ι] : withinQ ι * rndP ι = 0 := by
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.mul_sub, Matrix.mul_one, within_Q_idem, sub_self]

/-- Hansen, p. 618: `PᵢMᵢ = 0`. -/
theorem rnd_P_mul_Q (ι : Type*) [Fintype ι] [DecidableEq ι] : rndP ι * withinQ ι = 0 := by
  have h : rndP ι = 1 - withinQ ι := by rw [← rnd_Q_add_P ι, add_sub_cancel_left]
  rw [h, Matrix.sub_mul, Matrix.one_mul, within_Q_idem, sub_self]

/-- `Pᵢ` is symmetric. -/
theorem rnd_P_transpose (ι : Type*) [Fintype ι] : (rndP ι)ᵀ = rndP ι := by
  rw [rndP, transpose_smul]
  rfl

/-- Hansen, p. 618: `PᵢYᵢ = 1ᵢȲᵢ`. -/
theorem rnd_P_mulVec (ι : Type*) [Fintype ι] (y : ι → ℝ) (t : ι) :
    (rndP ι *ᵥ y) t = (∑ s, y s) / Fintype.card ι := by
  simp [rndP, onesMat, Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- Since `Mᵢ`, `Pᵢ` are idempotent and orthogonal, `(Mᵢ + aPᵢ)(Mᵢ + bPᵢ) = Mᵢ + abPᵢ`. -/
theorem rnd_QP_mul (ι : Type*) [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    (withinQ ι + a • rndP ι) * (withinQ ι + b • rndP ι) = withinQ ι + (a * b) • rndP ι := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, within_Q_idem,
    rnd_Q_mul_P, rnd_P_mul_Q, rnd_P_idem, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm]

/-- Hansen, **(17.46)**, p. 618: `ρᵢ = σ_ε/√(σ_ε² + Tᵢσ_u²)`. -/
noncomputable def rndRho (ι : Type*) [Fintype ι] (σu2 σε2 : ℝ) : ℝ :=
  Real.sqrt σε2 / Real.sqrt (σε2 + Fintype.card ι * σu2)

/-- `ρᵢ² = σ_ε²/(σ_ε² + Tᵢσ_u²)`. -/
theorem rnd_rho_sq (ι : Type*) [Fintype ι] {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 ≤ σε2) :
    rndRho ι σu2 σε2 ^ 2 = σε2 / (σε2 + Fintype.card ι * σu2) := by
  rw [rndRho, div_pow, Real.sq_sqrt hε, Real.sq_sqrt (by positivity)]

/-- `ρᵢ > 0` when `σ_ε² > 0`. -/
theorem rnd_rho_pos (ι : Type*) [Fintype ι] {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    0 < rndRho ι σu2 σε2 := by
  rw [rndRho]
  exact div_pos (Real.sqrt_pos.2 hε) (Real.sqrt_pos.2 (by positivity))

/-- Hansen, **(17.46)**, p. 618: `Ωᵢ = Iᵢ + 1ᵢ1ᵢ'σ_u²/σ_ε² = Iᵢ + (Tᵢσ_u²/σ_ε²)Pᵢ =
Mᵢ + ρᵢ⁻²Pᵢ`. -/
theorem eq_17_46 (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {σu2 σε2 : ℝ}
    (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    rndOmega ι (σu2 / σε2) = 1 + (Fintype.card ι * σu2 / σε2) • rndP ι ∧
    rndOmega ι (σu2 / σε2) = withinQ ι + (rndRho ι σu2 σε2 ^ 2)⁻¹ • rndP ι := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hO : onesMat ι = (Fintype.card ι : ℝ) • rndP ι := by
    rw [rndP, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h1 : rndOmega ι (σu2 / σε2) = 1 + (Fintype.card ι * σu2 / σε2) • rndP ι := by
    rw [rndOmega, hO, smul_smul]
    congr 2
    ring
  refine ⟨h1, ?_⟩
  rw [h1, rnd_rho_sq ι hu hε.le, inv_div,
    show (σε2 + Fintype.card ι * σu2) / σε2 = 1 + Fintype.card ι * σu2 / σε2 by
      field_simp,
    add_smul, one_smul, ← add_assoc, rnd_Q_add_P]

/-- Hansen, **(17.47)**, p. 618: `Ωᵢ⁻¹ = Mᵢ + ρᵢ²Pᵢ`; `Ωᵢ^{-1/2} := Mᵢ + ρᵢPᵢ` is symmetric,
squares to `Ωᵢ⁻¹`, and equals `Iᵢ − (1 − ρᵢ)Pᵢ`. -/
theorem eq_17_47 (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {σu2 σε2 : ℝ}
    (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    (rndOmega ι (σu2 / σε2))⁻¹ = withinQ ι + (rndRho ι σu2 σε2 ^ 2) • rndP ι ∧
    (withinQ ι + rndRho ι σu2 σε2 • rndP ι)ᵀ = withinQ ι + rndRho ι σu2 σε2 • rndP ι ∧
    (withinQ ι + rndRho ι σu2 σε2 • rndP ι) * (withinQ ι + rndRho ι σu2 σε2 • rndP ι) =
      (rndOmega ι (σu2 / σε2))⁻¹ ∧
    withinQ ι + rndRho ι σu2 σε2 • rndP ι = 1 - (1 - rndRho ι σu2 σε2) • rndP ι := by
  have hρ := (rnd_rho_pos ι hu hε).ne'
  have hinv : (rndOmega ι (σu2 / σε2))⁻¹ = withinQ ι + (rndRho ι σu2 σε2 ^ 2) • rndP ι := by
    refine Matrix.inv_eq_right_inv ?_
    rw [(eq_17_46 ι hu hε).2, rnd_QP_mul, inv_mul_cancel₀ (pow_ne_zero 2 hρ), one_smul,
      rnd_Q_add_P]
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rw [transpose_add, transpose_smul, within_Q_transpose, rnd_P_transpose]
  · rw [rnd_QP_mul, hinv, sq]
  · rw [← rnd_Q_add_P ι, sub_smul, one_smul]
    abel

/-- Hansen, **(17.45)**, p. 618: under Assumption 17.1 (`σ_ε² > 0`, `σ_u² ≥ 0`) the GLS
estimator is least squares on the partially demeaned data `X̃ᵢ = Ωᵢ^{-1/2}Xᵢ`,
`Ỹᵢ = Ωᵢ^{-1/2}Yᵢ = Yᵢ − (1 − ρᵢ)1ᵢȲᵢ` (Hayashi's (1.6.5) with `C = diag{Mᵢ + ρᵢPᵢ}`). -/
theorem eq_17_45 [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ)
    {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)) (pnlStackV y) =
      olsCoef (pnlStack fun i => (withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) * X i)
        (pnlStackV fun i => (withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) *ᵥ y i) ∧
    ∀ i t, ((withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) *ᵥ y i) t =
      y i t - (1 - rndRho (τ i) σu2 σε2) * ((∑ s, y i s) / Fintype.card (τ i)) := by
  refine ⟨?_, fun i t => ?_⟩
  · have hC : (blockDiagonal' fun i => withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i))ᵀ *
        blockDiagonal' (fun i => withinQ (τ i) + rndRho (τ i) σu2 σε2 • rndP (τ i)) =
        (blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2))⁻¹ := by
      rw [blockDiagonal'_transpose, ← blockDiagonal'_mul,
        pnl_blk_inv _ fun i => (rnd_omega_posDef (τ i) (div_nonneg hu hε.le)).det_pos.ne']
      congr 1
      funext i
      rw [(eq_17_47 (τ i) hu hε).2.1, (eq_17_47 (τ i) hu hε).2.2.1]
    rw [eq_1_6_5 _ hC, pnl_blk_mul_stack, pnl_blk_mulVec_stack]
  · rw [(eq_17_47 (τ i) hu hε).2.2.2, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, rnd_P_mulVec, smul_eq_mul]

omit [DecidableEq N] in
/-- Hansen, p. 619: if `σ̂_u² = 0` then `ρ̂ᵢ = 1`, the data are untransformed and the random
effects estimator is the pooled estimator. -/
theorem rnd_trans_one (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) {σε2 : ℝ} (hε : 0 < σε2) :
    (∀ i, rndRho (τ i) 0 σε2 = 1) ∧
    olsCoef (pnlStack fun i => (withinQ (τ i) + (1 : ℝ) • rndP (τ i)) * X i)
      (pnlStackV fun i => (withinQ (τ i) + (1 : ℝ) • rndP (τ i)) *ᵥ y i) =
      olsCoef (pnlStack X) (pnlStackV y) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [rndRho, mul_zero, add_zero, div_self (Real.sqrt_pos.2 hε).ne']
  · simp only [one_smul, rnd_Q_add_P, Matrix.one_mul, Matrix.one_mulVec]

omit [DecidableEq N] in
/-- Hansen, p. 619: when `ρᵢ = 0` the transformation is the within transformation and the
random effects formula gives the fixed-effects estimator. -/
theorem rnd_trans_zero (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlStack fun i => (withinQ (τ i) + (0 : ℝ) • rndP (τ i)) * X i)
      (pnlStackV fun i => (withinQ (τ i) + (0 : ℝ) • rndP (τ i)) *ᵥ y i) = pnlFE X y := by
  simp only [zero_smul, add_zero]
  exact (pnl_fe_eq_ols X y).symm

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-sample theory of the fixed-effects estimator

Hansen, *Econometrics* (2022), §§17.9, 17.12, 17.22–17.23, pp. 611–616, 626–628; Exercises
17.2–17.5, 17.8, 17.10–17.12.

**Conditioning.** As in Hayashi's Chapter 1 (`HAYFiniteSampleOLS.Moments`), "conditional on `X`"
is formalised with fixed regressor matrices `Xᵢ` and a random idiosyncratic error
`ε : Ω → (Σ i, τ i) → ℝ`; the individual effects `u : Ω → N → ℝ` are arbitrary (no assumption
at all, not even measurability), as in the fixed-effects model (17.15)–(17.18). Expectations of
matrix-valued estimators are taken entry by entry.

Proved:
* §17.9: `β̂_fe = β + (ΣXᵢ'MᵢXᵢ)⁻¹X'M_Dε` whatever `u` (`fxe_affine`), so `β̂_fe` is unbiased
  under (17.18) (`fxe_unbiased`); **(17.24)** `V_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹` when
  `var ε = diag{Σᵢ}` (`eq_17_24`, Exercise 17.4); **(17.27)** (`eq_17_27`); **(17.28)**
  `V⁰_fe ≥ V_pool` when `u = 0` (`eq_17_28`, Exercise 17.5);
* §17.12: **(17.37)** `σ̂_ε² = Σε̂ᵢ'ε̂ᵢ/(n − N − k)` is unbiased (`eq_17_37`, Exercise 17.8): via
  Theorem 17.1 it is `s²` of the dummy-variable regression, and Hayashi's Proposition 1.2
  applies; the cluster estimators (17.38)–(17.40) (`fxeCluster`); with residuals built from the
  true `β`, `Ẋᵢ'ε̂ᵢ = Ẋᵢ'εᵢ` (`fxe_resid_true`) and the idealised cluster estimator is unbiased for
  `V_fe` (`fxe_cluster_unbiased`), p. 616;
* §17.22: **(17.56)** (`eq_17_56`); **(17.57)** (`eq_17_57`, Exercise 17.10); the bias of the
  White-type estimator, p. 627 (`fxe_white_bias`); **(17.59)** (`eq_17_59`) and the
  Stock–Watson estimator **(17.58)** is unbiased (`eq_17_58`, Exercise 17.11);
* §17.23: **(17.61)**, **(17.62)** (`eq_17_61`, `eq_17_62`) and the unbalanced estimator
  **(17.60)** is unbiased, including the `Tᵢ = 2` branch (`eq_17_60`, Exercise 17.12);
* Exercise 17.3: `var(Ẋᵢₜ) ≤ var(Xᵢₜ)` is false for a single `t` (`exercise_17_3_printed_false`)
  but true summed over `t` (`exercise_17_3`);
* Exercise 17.2: `E[εᵢₜ|Xᵢₜ] = 0` does not make `β̂_fe` unbiased (`exercise_17_2`).
* non-vacuity: Gaussian errors satisfy the hypotheses of the cluster and Stock–Watson results
  (`fxe_cluster_instance`, `fxe_sw_instance`); (17.27)–(17.28) and (17.37) use Hayashi's
  `ErrorMoments`, whose Gaussian instance is `moments_gaussian`.

Departures (`docs/corrections.md`): the Stock–Watson bias calculation and (17.58) use the
degree-of-freedom factor `n/(n − N) = T/(T − 1)` ("setting `k = 0`", p. 627); p. 612 refers to
"Exercise 17.28" for (17.28), which does not exist (the chapter has 18 exercises; it is Exercise
17.5); Exercise 17.3 is false as printed.
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Unbiasedness and the variance of the fixed-effects estimator (§17.9) -/

/-- Hansen, **(17.16)**, p. 607: the fixed-effects model `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ`. -/
def fxeModel (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ) (e : (Σ i, τ i) → ℝ) :
    ∀ i, τ i → ℝ :=
  fun i => X i *ᵥ β + (fun _ => u i) + fun t => e ⟨i, t⟩

omit [MeasurableSpace Ω] in
/-- Hansen, p. 611: `β̂_fe = β + (ΣXᵢ'MᵢXᵢ)⁻¹X'M_Dε`, an affine function of `ε` alone. -/
theorem fxe_affine [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ)
    (u : Ω → N → ℝ) (ε : Ω → (Σ i, τ i) → ℝ)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) =
      fun ω => β + ((∑ i, (X i)ᵀ * withinQ (τ i) * X i)⁻¹ *
        ((pnlStack X)ᵀ * blockDiagonal' fun i => withinQ (τ i))) *ᵥ ε ω := by
  funext ω
  have hε : ε ω = pnlStackV (fun i t => ε ω ⟨i, t⟩) := rfl
  refine (eq_17_35 X β (u ω) (fun i t => ε ω ⟨i, t⟩) hA).trans ?_
  rw [← Matrix.mulVec_mulVec, hε, pnl_stack_mulVec_blk]
  simp only [Matrix.mulVec_mulVec]
  rfl

omit [DecidableEq N] in
/-- Hansen, p. 611: under strict mean independence (17.18) (here: fixed `X`, `E ε = 0`) the
fixed-effects estimator is unbiased, whatever the individual effects `u`. -/
theorem fxe_unbiased [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hint : ∀ c, Integrable (fun ω => ε ω c) P) (hmean : ∀ c, ∫ ω, ε ω c ∂P = 0) :
    meanVec P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = β := by
  classical
  rw [fxe_affine X β u ε hA, moments_meanVec_affine hint, show meanVec P ε = 0 from funext hmean,
    Matrix.mulVec_zero, add_zero]

/-- Hansen, **(17.24)**, p. 611: the sandwich
`(ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def fxeVfe (X : ∀ i, Matrix (τ i) k ℝ) (S : ∀ i, Matrix (τ i) (τ i) ℝ) :
    Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, (withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

omit [DecidableEq N] [Fintype k] [DecidableEq k] in
/-- `ΣẊᵢ'Ẋᵢ = ΣXᵢ'MᵢXᵢ`. -/
theorem fxe_gram (X : ∀ i, Matrix (τ i) k ℝ) :
    ∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i) = ∑ i, (X i)ᵀ * withinQ (τ i) * X i :=
  Finset.sum_congr rfl fun i _ => (fe_Q_gram (X i) 0).1

omit [DecidableEq N] in
/-- `ΣXᵢ'MᵢXᵢ` is symmetric, so `(ΣẊᵢ'Ẋᵢ)⁻¹` is symmetric. -/
theorem fxe_ginv_transpose (X : ∀ i, Matrix (τ i) k ℝ) :
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ᵀ =
      (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  rw [transpose_nonsing_inv, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, transpose_transpose]

/-- Hansen, **(17.24)**, p. 611, and Exercise 17.4: if `var ε = diag{Σ₁, …, Σ_N}` then
`V_fe = var β̂_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹`, whatever the individual effects. -/
theorem eq_17_24 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hV : varMat P ε = blockDiagonal' S) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = fxeVfe X S := by
  have hS : ∀ i, (withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i) =
      (X i)ᵀ * (withinQ (τ i) * S i * withinQ (τ i)) * X i := fun i => by
    rw [transpose_mul, within_Q_transpose]
    simp only [Matrix.mul_assoc]
  have hGt := fxe_ginv_transpose X
  rw [fxe_gram] at hGt
  rw [fxe_affine X β u ε hA, moments_varMat_affine hL, hV, fxeVfe, fxe_gram,
    Finset.sum_congr rfl fun i _ => hS i,
    ← pnl_stack_gram_blk X (fun i => withinQ (τ i) * S i * withinQ (τ i)) X,
    blockDiagonal'_mul (fun i => withinQ (τ i) * S i), blockDiagonal'_mul, transpose_mul,
    transpose_mul, hGt, transpose_transpose, blockDiagonal'_transpose]
  simp only [within_Q_transpose, Matrix.mul_assoc]

/-- Hansen, **(17.27)**, p. 612: under (17.25)–(17.26) (`Σᵢ = Iσ_ε²`),
`V⁰_fe = σ_ε²(ΣẊᵢ'Ẋᵢ)⁻¹`. -/
theorem eq_17_27 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) {σ2 : ℝ} (hV : varMat P ε = σ2 • 1) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) =
      σ2 • (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  have hB : (σ2 • 1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) =
      blockDiagonal' fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
    rfl
  rw [hB] at hV
  rw [eq_17_24 X β u hA hL _ hV, fxeVfe]
  have hu : (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i)).det ≠ 0 := by
    rwa [fxe_gram]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu), Matrix.one_mul]

/-- Hansen, **(17.28)**, p. 612, and Exercise 17.5: with no individual effect (`u = 0`) and
(17.25)–(17.26), `V⁰_fe = σ_ε²(ΣẊᵢ'Ẋᵢ)⁻¹ ≥ σ_ε²(ΣXᵢ'Xᵢ)⁻¹ = V_pool`: demeaning reduces the
variation in the regressors, `ΣXᵢ'Xᵢ − ΣXᵢ'MᵢXᵢ = Σ(PᵢXᵢ)'(PᵢXᵢ) ≥ 0`. -/
theorem eq_17_28 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    (∑ i, (X i)ᵀ * X i).det ≠ 0 ∧
    ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ -
      (∑ i, (X i)ᵀ * X i)⁻¹).PosSemidef ∧
    (varMat P (fun ω => pnlFE X (fxeModel X β 0 (ε ω))) -
      varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + ε ω))).PosSemidef := by
  set B := ∑ i, (X i)ᵀ * withinQ (τ i) * X i with hBdef
  set A := ∑ i, (X i)ᵀ * X i with hAdef
  have hBpsd : B.PosSemidef := by
    rw [hBdef, ← fxe_gram]
    refine posSemidef_sum _ fun i _ => ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (withinQ (τ i) * X i)
  have hBpd : B.PosDef := hBpsd.posDef_iff_det_ne_zero.2 hA
  have hR : ∀ i, (X i)ᵀ * X i - (X i)ᵀ * withinQ (τ i) * X i =
      ((1 - withinQ (τ i)) * X i)ᵀ * ((1 - withinQ (τ i)) * X i) := fun i => by
    have h1 : (1 - withinQ (τ i))ᵀ * (1 - withinQ (τ i)) = 1 - withinQ (τ i) := by
      rw [transpose_sub, transpose_one, within_Q_transpose, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, within_Q_idem]
      abel
    have h2 : ((1 - withinQ (τ i)) * X i)ᵀ * ((1 - withinQ (τ i)) * X i) =
        (X i)ᵀ * ((1 - withinQ (τ i)) * X i) := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - withinQ (τ i))ᵀ, h1]
    rw [h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
  have hdiff : (A - B).PosSemidef := by
    rw [hAdef, hBdef, ← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun i _ => ?_
    rw [hR]
    have := posSemidef_conjTranspose_mul_self ((1 - withinQ (τ i)) * X i)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hApd : A.PosDef := by
    rw [show A = B + (A - B) by abel]
    exact hBpd.add_posSemidef hdiff
  have hloew := loewner_inv_antitone hApd hBpd hdiff
  rw [hBdef, ← fxe_gram] at hloew
  refine ⟨hApd.det_pos.ne', hloew, ?_⟩
  have hfe := eq_17_27 X β (fun _ => (0 : N → ℝ)) hA hε.memLp hε.var_eq
  have hXs : ((pnlStack X)ᵀ * pnlStack X).det ≠ 0 := by
    rw [pnl_stack_gram]
    exact hApd.det_pos.ne'
  rw [hfe, prop_1_1_b _ hXs β hε, pnl_stack_gram, ← smul_sub]
  exact hloew.smul hε.σ2_pos.le

/-! ### The classical error-variance estimator (§17.12) -/

/-- Hansen, **(17.37)**, p. 615, and Exercise 17.8: under (17.18), (17.25), (17.26) (here: fixed
`X`, `E ε = 0`, `var ε = σ_ε²I_n`), whatever the individual effects `u`,
`σ̂_ε² = (n − N − k)⁻¹Σᵢε̂ᵢ'ε̂ᵢ` with `ε̂ᵢ = Ẏᵢ − Ẋᵢβ̂_fe` is unbiased: by Theorem 17.1 it is the
`s²` of the dummy-variable regression on `N + k` regressors (Hayashi's Proposition 1.2; the
balanced case is Hayashi's Analytical Exercise 1(c), `exercise_5_1_c_s2`). -/
theorem eq_17_37 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0)
    (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hnk : Fintype.card N + Fintype.card k < Fintype.card (Σ i, τ i)) :
    ∫ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) ∂P = σ2 := by
  set W := fromCols (pnlD N τ) (pnlStack X) with hWdef
  have hpt : ∀ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) =
      olsS2 W (W *ᵥ Sum.elim 0 β + ε ω) := fun ω => by
    have hy : pnlStackV (fxeModel X β (u ω) (ε ω)) = W *ᵥ Sum.elim (u ω) β + ε ω := by
      ext ⟨i, t⟩
      simp [hWdef, fxeModel, pnlStackV, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pnlD,
        pnlStack, Matrix.fromCols]
      ring
    have h1 := (theorem_17_1 X (fxeModel X β (u ω) (ε ω)) hW).2
    have h2 : olsResid W (pnlStackV (fxeModel X β (u ω) (ε ω))) =
        olsResid W (W *ᵥ Sum.elim 0 β + ε ω) := by
      rw [hy, alg_resid_eq_ann_err W hW, alg_resid_eq_ann_err W hW]
    rw [olsS2, ← h2, h1, Fintype.card_sum, Nat.cast_add, ← sub_sub]
    congr 1
    simp only [dotProduct, pnlStackV, Fintype.sum_sigma]
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  exact prop_1_2 W hW _ hε (by rwa [Fintype.card_sum])

/-! ### Second moments of linear forms -/

omit [MeasurableSpace Ω] in
/-- A linear form `a'ε` in a random vector with square-integrable coordinates is square
integrable. -/
theorem fxe_memLp_dot [MeasurableSpace Ω] {n : Type*} [Fintype n] {P : Measure Ω}
    {e : Ω → n → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (a : n → ℝ) :
    MemLp (fun ω => a ⬝ᵥ e ω) 2 P := by
  simp only [dotProduct]
  exact memLp_finsetSum _ fun c _ => (hL c).const_mul (a c)

/-- `E[(a'ε)(b'ε)] = Σ_c Σ_c' a_c b_c' E[ε_c ε_c']`. -/
theorem fxe_E_bilin {n : Type*} [Fintype n] {P : Measure Ω} {e : Ω → n → ℝ}
    (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (a b : n → ℝ) :
    ∫ ω, (a ⬝ᵥ e ω) * (b ⬝ᵥ e ω) ∂P = ∑ c, ∑ c', a c * b c' * ∫ ω, e ω c * e ω c' ∂P := by
  have hint : ∀ c c', Integrable (fun ω => a c * e ω c * (b c' * e ω c')) P := fun c c' => by
    refine (((hL c).integrable_mul (hL c')).const_mul (a c * b c')).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  have h : ∀ ω, (a ⬝ᵥ e ω) * (b ⬝ᵥ e ω) = ∑ c, ∑ c', a c * e ω c * (b c' * e ω c') :=
    fun ω => by
      simp only [dotProduct]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
  simp_rw [h]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun c' _ => hint c c']
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [show (fun ω => a c * e ω c * (b c' * e ω c')) = fun ω => (a c * b c') * (e ω c * e ω c')
    by funext ω; ring, integral_const_mul]

/-- Non-vacuity of (17.26) + (17.55) as used in `fxe_white_bias`, `eq_17_58`, `eq_17_60`: for
`σᵢₜ² > 0`, Gaussian errors `ε ~ N(0, diag(σᵢₜ²))` have mean zero, finite second moments and
`E[εᵢₜεⱼₛ] = σᵢₜ²` if `(i, t) = (j, s)`, `0` otherwise. -/
theorem fxe_sw_instance (σ2 : ∀ i, τ i → ℝ) (hσ : ∀ i t, 0 < σ2 i t) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2))) ∧
    (∀ c, ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c ∂(multivariateGaussian 0
      ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2)) = 0) ∧
    ∀ c c', ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c * x c' ∂(multivariateGaussian 0
      ((1 : ℝ) • diagonal fun c : Σ i, τ i => σ2 c.1 c.2)) =
      if c = c' then σ2 c.1 c.2 else 0 := by
  have hE := moments_gaussian one_pos (PosDef.diagonal fun c : Σ i, τ i => hσ c.1 c.2)
  refine ⟨hE.memLp, hE.mean_zero, fun c c' => ?_⟩
  rw [moments_second hE c c']
  simp [Matrix.diagonal_apply]

/-- Non-vacuity of the hypotheses of `fxe_cluster_unbiased` (and of `eq_17_24` with
`Σᵢ = σ²Iᵢ`): Gaussian errors `ε ~ N(0, σ²I_n)`, `σ² > 0`, have `E[εε'] = diag{σ²Iᵢ}`. -/
theorem fxe_cluster_instance {σ2 : ℝ} (hσ : 0 < σ2) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 (σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ)))) ∧
    ∀ c c', ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c * x c' ∂(multivariateGaussian 0
      (σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ))) =
      blockDiagonal' (fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ)) c c' := by
  have hE := moments_gaussian hσ (PosDef.one (n := Σ i, τ i))
  have hB : (blockDiagonal' fun i => σ2 • (1 : Matrix (τ i) (τ i) ℝ)) =
      σ2 • (1 : Matrix (Σ i, τ i) (Σ i, τ i) ℝ) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_smul]
    rfl
  refine ⟨hE.memLp, fun c c' => ?_⟩
  rw [moments_second hE c c', hB, Matrix.smul_apply, smul_eq_mul]

/-! ### Cluster-robust covariance matrix estimation (§17.12) -/

/-- Hansen, **(17.38)**, p. 615: the cluster-robust estimator
`(Ẋ'Ẋ)⁻¹(ΣẊᵢ'ε̂ᵢε̂ᵢ'Ẋᵢ)(Ẋ'Ẋ)⁻¹`, for given residual vectors `ε̂ᵢ`. -/
noncomputable def fxeCluster (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, vecMulVec ((withinQ (τ i) * X i)ᵀ *ᵥ e i) ((withinQ (τ i) * X i)ᵀ *ᵥ e i)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

/-- Hansen, **(17.39)**, p. 615: C. Hansen's adjustment `(N/(N − 1))·V̂_fe^cluster`. -/
noncomputable def fxeCluster39 (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  ((Fintype.card N : ℝ) / (Fintype.card N - 1)) • fxeCluster X e

/-- Hansen, **(17.40)**, p. 616: the adjustment `((n − 1)/(n − N − k))(N/(N − 1))`. -/
noncomputable def fxeCluster40 (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (((Fintype.card (Σ i, τ i) : ℝ) - 1) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k)) • fxeCluster39 X e

omit [DecidableEq N] [Fintype N] [DecidableEq k] in
/-- Hansen, p. 616: with residuals built from the true `β` (and estimated fixed effects),
`ε̂ᵢ = Ẏᵢ − Ẋᵢβ = ε̇ᵢ = Mᵢεᵢ` and `Ẋᵢ'ε̂ᵢ = Ẋᵢ'εᵢ`. -/
theorem fxe_resid_true (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ)
    (e : (Σ i, τ i) → ℝ) (i : N) [Nonempty (τ i)] :
    withinQ (τ i) *ᵥ fxeModel X β u e i - (withinQ (τ i) * X i) *ᵥ β =
      withinQ (τ i) *ᵥ (fun t => e ⟨i, t⟩) ∧
    (withinQ (τ i) * X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ fun t => e ⟨i, t⟩) =
      (withinQ (τ i) * X i)ᵀ *ᵥ fun t => e ⟨i, t⟩ := by
  refine ⟨by rw [fxeModel, eq_5_2_1, add_sub_cancel_left], ?_⟩
  rw [Matrix.mulVec_mulVec, transpose_mul, within_Q_transpose, Matrix.mul_assoc, within_Q_idem]

/-- Hansen, p. 616: if `E[εᵢεᵢ'] = Σᵢ` and errors are uncorrelated across individuals
(`E[εε'] = diag{Σᵢ}`), the idealised cluster estimator built from `ε̂ᵢ = Mᵢεᵢ` (residuals with
the true `β`) is unbiased for `V_fe`: no degree-of-freedom adjustment is needed. -/
theorem fxe_cluster_unbiased {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    [∀ i, Nonempty (τ i)] {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P)
    (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = blockDiagonal' S c c') (a b : k) :
    ∫ ω, fxeCluster X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X S a b := by
  set G := (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ with hG
  have hLi : ∀ i, ∀ t, MemLp (fun ω => (fun t => ε ω ⟨i, t⟩) t) 2 P := fun i t => hL ⟨i, t⟩
  have hpt : ∀ ω, fxeCluster X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b =
      ∑ i, ((fun t => (G * (withinQ (τ i) * X i)ᵀ) a t) ⬝ᵥ fun t => ε ω ⟨i, t⟩) *
        ((fun t => ((withinQ (τ i) * X i) * G) t b) ⬝ᵥ fun t => ε ω ⟨i, t⟩) := fun ω => by
    rw [fxeCluster, ← hG, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(fxe_resid_true X 0 0 (ε ω) i).2, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      vecMulVec_apply, Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul]
    rw [dotProduct_comm (fun t => ((withinQ (τ i) * X i) * G) t b)]
    rfl
  have hint : ∀ i, Integrable (fun ω =>
      ((fun t => (G * (withinQ (τ i) * X i)ᵀ) a t) ⬝ᵥ fun t => ε ω ⟨i, t⟩) *
        ((fun t => ((withinQ (τ i) * X i) * G) t b) ⬝ᵥ fun t => ε ω ⟨i, t⟩)) P := fun i =>
    (fxe_memLp_dot (hLi i) _).integrable_mul (fxe_memLp_dot (hLi i) _)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum Finset.univ fun i _ => hint i,
    fxeVfe, ← hG, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fxe_E_bilin (hLi i)]
  simp only [hS, blockDiagonal'_apply_eq]
  rw [show G * ((withinQ (τ i) * X i)ᵀ * S i * (withinQ (τ i) * X i)) * G =
    (G * (withinQ (τ i) * X i)ᵀ) * S i * ((withinQ (τ i) * X i) * G) by
      simp only [Matrix.mul_assoc]]
  set L := G * (withinQ (τ i) * X i)ᵀ
  set R := (withinQ (τ i) * X i) * G
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

/-! ### Heteroskedasticity-robust estimation: Stock–Watson (§§17.22–17.23) -/

/-- Hansen, (17.56) and pp. 626–627: the sandwich `(Ẋ'Ẋ)⁻¹(ΣᵢΣₜẊᵢₜẊᵢₜ'wᵢₜ)(Ẋ'Ẋ)⁻¹` with
weights `wᵢₜ` (`wᵢₜ = σᵢₜ²` gives (17.56), `wᵢₜ = ε̂ᵢₜ²` the White-type estimator). -/
noncomputable def fxeSand (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
    (∑ i, ∑ t, w i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t)) *
    (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹

omit [Fintype k] [DecidableEq k] in
/-- `A'diag(s)A = Σₜ sₜ·AₜAₜ'`. -/
theorem fxe_quad_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι k ℝ) (s : ι → ℝ) :
    Aᵀ * diagonal s * A = ∑ t, s t • vecMulVec (A t) (A t) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

omit [Fintype k] [DecidableEq k] in
/-- `A'A = Σₜ AₜAₜ'`. -/
theorem fxe_gram_rows {ι : Type*} [Fintype ι] (A : Matrix ι k ℝ) :
    Aᵀ * A = ∑ t, vecMulVec (A t) (A t) := by
  ext a b
  simp [Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]

omit [DecidableEq N] in
/-- Hansen, **(17.56)**, p. 626: with `Σᵢ = diag(σᵢₜ²)` (serially uncorrelated, heteroskedastic
errors (17.55)), `V_fe = (Ẋ'Ẋ)⁻¹(ΣᵢΣₜẊᵢₜẊᵢₜ'σᵢₜ²)(Ẋ'Ẋ)⁻¹`. -/
theorem eq_17_56 (X : ∀ i, Matrix (τ i) k ℝ) (σ2 : ∀ i, τ i → ℝ) :
    fxeVfe X (fun i => diagonal (σ2 i)) = fxeSand X σ2 := by
  simp only [fxeVfe, fxeSand, fxe_quad_diag]

omit [DecidableEq N] in
/-- Weights constant within individuals: `fxeSand X (cᵢ) = (Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢcᵢ)(Ẋ'Ẋ)⁻¹`, the
form of `B̂_fe` in (17.58). -/
theorem fxe_sand_const (X : ∀ i, Matrix (τ i) k ℝ) (c : N → ℝ) :
    fxeSand X (fun i _ => c i) =
      (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
        (∑ i, c i • ((withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))) *
        (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ := by
  rw [fxeSand]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, fxe_gram_rows]

omit [DecidableEq N] in
/-- The sandwich is linear in the weights: a sum of fixed matrices. -/
theorem fxe_sand_expand (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → ℝ) :
    fxeSand X w = ∑ i, ∑ t, w i t •
      ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ *
        vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t) *
        (∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹) := by
  rw [fxeSand, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq N] in
/-- Linearity of the sandwich in the weights. -/
theorem fxe_sand_lin (X : ∀ i, Matrix (τ i) k ℝ) (c d : ℝ) (w w' : ∀ i, τ i → ℝ) :
    fxeSand X (fun i t => c * w i t + d * w' i t) = c • fxeSand X w + d • fxeSand X w' := by
  simp only [fxe_sand_expand, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

omit [DecidableEq N] in
/-- The sandwich depends on the weights only through `ΣₜwᵢₜẊᵢₜẊᵢₜ'`. -/
theorem fxe_sand_congr (X : ∀ i, Matrix (τ i) k ℝ) (w w' : ∀ i, τ i → ℝ)
    (h : ∀ i, ∑ t, w i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t) =
      ∑ t, w' i t • vecMulVec ((withinQ (τ i) * X i) t) ((withinQ (τ i) * X i) t)) :
    fxeSand X w = fxeSand X w' := by
  simp only [fxeSand]
  rw [Finset.sum_congr rfl fun i _ => h i]

omit [DecidableEq N] in
/-- Expectation of a sandwich with random weights: `E[fxeSand X w] = fxeSand X (E w)`. -/
theorem fxe_sand_expect {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ) (w : ∀ i, τ i → Ω → ℝ)
    (hw : ∀ i t, Integrable (w i t) P) (a b : k) :
    ∫ ω, fxeSand X (fun i t => w i t ω) a b ∂P = fxeSand X (fun i t => ∫ ω, w i t ω ∂P) a b := by
  simp only [fxe_sand_expand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun t _ => (hw i t).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ fun t _ => (hw i t).mul_const _]
  exact Finset.sum_congr rfl fun t _ => integral_mul_const _ _

omit [Fintype N] [∀ i, Fintype (τ i)] [Fintype k] [DecidableEq k] in
/-- Hansen, (17.26) and (17.55): errors uncorrelated across all `(i, t)` with
`E εᵢₜ² = σᵢₜ²` restrict to individual `i`. -/
theorem fxe_restrict {P : Measure Ω} {ε : Ω → (Σ i, τ i) → ℝ} (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (i : N)
    (t s : τ i) : ∫ ω, ε ω ⟨i, t⟩ * ε ω ⟨i, s⟩ ∂P = if t = s then σ2 i t else 0 := by
  rw [hS]
  by_cases h : t = s
  · subst h
    simp
  · simp [h]

/-- Hansen, **(17.61)**, p. 628 (unbalanced; **(17.57)** for a balanced panel): with residuals
built from the true `β`, `ε̂ᵢₜ = εᵢₜ − ε̄ᵢ`, serially uncorrelated errors and
`E εᵢₜ² = σᵢₜ²`, `E ε̂ᵢₜ² = ((Tᵢ − 2)/Tᵢ)σᵢₜ² + σ̄ᵢ²/Tᵢ` with `σ̄ᵢ² = Tᵢ⁻¹Σₜσᵢₜ²`. -/
theorem eq_17_61 (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P =
      ((Fintype.card ι - 2) / Fintype.card ι) * σ2 t +
        (∑ s, σ2 s) / Fintype.card ι / Fintype.card ι := by
  have : Nonempty ι := ⟨t⟩
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : ∀ ω, (withinQ ι *ᵥ e ω) t ^ 2 =
      ((fun s => withinQ ι t s) ⬝ᵥ e ω) * ((fun s => withinQ ι t s) ⬝ᵥ e ω) := fun ω => sq _
  simp_rw [h]
  rw [fxe_E_bilin hL]
  simp only [hS, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    within_Q_apply]
  have key : ∀ c, ((if t = c then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) *
      ((if t = c then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) * σ2 c =
      (if t = c then (1 - 2 * (Fintype.card ι : ℝ)⁻¹) * σ2 c else 0) +
        (Fintype.card ι : ℝ)⁻¹ ^ 2 * σ2 c := fun c => by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum]
  field_simp

/-- Hansen, **(17.57)**, p. 627, and Exercise 17.10: in a balanced panel (`Tᵢ = T`),
`E ε̂ᵢₜ² = ((T − 2)/T)σᵢₜ² + σ̄ᵢ²/T`, `σ̄ᵢ² = T⁻¹Σₜσᵢₜ²`. -/
theorem eq_17_57 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : Fintype.card ι = T)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P = ((T - 2) / T) * σ2 t + ((∑ s, σ2 s) / T) / T := by
  rw [eq_17_61 ι hL σ2 hS t, hT]

/-- Hansen, **(17.62)**, p. 628 (and (17.59) for a balanced panel): for `Tᵢ ≥ 2`,
`σ̂ᵢ² = (Tᵢ − 1)⁻¹Σₜε̂ᵢₜ²` has `E σ̂ᵢ² = σ̄ᵢ²`. -/
theorem eq_17_62 (ι : Type*) [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (Fintype.card ι - 1) ∂P =
      (∑ s, σ2 s) / Fintype.card ι := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hT1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h2
    linarith
  have hint : ∀ t, Integrable (fun ω => (withinQ ι *ᵥ e ω) t ^ 2) P := fun t =>
    (fxe_memLp_dot hL (fun s => withinQ ι t s)).integrable_sq
  rw [integral_div, integral_finsetSum Finset.univ fun t _ => hint t]
  simp only [eq_17_61 ι hL σ2 hS]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, **(17.59)**, p. 627, and Exercise 17.11(a): balanced panel with `T ≥ 2`,
`E σ̂ᵢ² = σ̄ᵢ²` for `σ̂ᵢ² = (T − 1)⁻¹Σₜε̂ᵢₜ²`. -/
theorem eq_17_59 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ} (hT : Fintype.card ι = T)
    (h2 : 2 ≤ T) {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P)
    (σ2 : ι → ℝ) (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (T - 1) ∂P = (∑ s, σ2 s) / T := by
  subst hT
  exact eq_17_62 ι h2 hL σ2 hS

/-- Hansen, p. 626: the White-type estimator `V̂_fe` with the degree-of-freedom factor
`n/(n − N) = T/(T − 1)` (balanced panel, "setting `k = 0`", p. 627). -/
noncomputable def fxeWhite (T : ℕ) (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) :
    Matrix k k ℝ :=
  ((T : ℝ) / (T - 1)) • fxeSand X (fun i t => e i t ^ 2)

/-- Hansen, **(17.58)**, p. 627: the Stock–Watson estimator
`Ṽ_fe = ((T − 1)/(T − 2))(V̂_fe − B̂_fe/(T − 1))`, `B̂_fe = (Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢσ̂ᵢ²)(Ẋ'Ẋ)⁻¹`
(`fxe_sand_const`), `σ̂ᵢ² = (T − 1)⁻¹Σₜε̂ᵢₜ²` (17.59). -/
noncomputable def fxeSW (T : ℕ) (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) :
    Matrix k k ℝ :=
  (((T : ℝ) - 1) / (T - 2)) • (fxeWhite T X e -
    (1 / ((T : ℝ) - 1)) • fxeSand X (fun i _ => (∑ t, e i t ^ 2) / ((T : ℝ) - 1)))

/-- Hansen, p. 627: in a balanced panel with residuals from the true `β`, serially
uncorrelated errors and `E εᵢₜ² = σᵢₜ²`,
`E V̂_fe = ((T − 2)/(T − 1))V_fe + (T − 1)⁻¹(Ẋ'Ẋ)⁻¹(ΣẊᵢ'Ẋᵢσ̄ᵢ²)(Ẋ'Ẋ)⁻¹`: `V̂_fe` is biased
unless the errors are homoskedastic. -/
theorem fxe_white_bias {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h2 : 2 ≤ T) (a b : k) :
    ∫ ω, fxeWhite T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      ((((T : ℝ) - 2) / (T - 1)) • fxeVfe X (fun i => diagonal (σ2 i)) +
        (1 / ((T : ℝ) - 1)) • fxeSand X (fun i _ => (∑ s, σ2 i s) / T)) a b := by
  have hint : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have h2' : (2 : ℝ) ≤ T := by exact_mod_cast h2
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT0 : (T : ℝ) ≠ 0 := by linarith
  simp only [fxeWhite, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul,
    fxe_sand_expect X (fun i t ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) hint, eq_17_56]
  have hw : (fun i t => ∫ ω, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 ∂P) =
      fun i t => ((T - 2) / T) * σ2 i t + (1 / T) * ((∑ s, σ2 i s) / T) := by
    funext i t
    rw [eq_17_57 (τ i) (hT i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i) t]
    ring
  rw [hw, fxe_sand_lin X _ _ σ2 (fun i _ => (∑ s, σ2 i s) / T)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- Hansen, **(17.58)**, p. 627, and Exercise 17.11(b): in a balanced panel with `T ≥ 3`,
residuals from the true `β`, serially uncorrelated errors and `E εᵢₜ² = σᵢₜ²`, the
Stock–Watson estimator is unbiased: `E Ṽ_fe = V_fe` (entrywise). -/
theorem eq_17_58 {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h3 : 3 ≤ T) (a b : k) :
    ∫ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b := by
  have h3' : (3 : ℝ) ≤ T := by exact_mod_cast h3
  have hT1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hsq : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have hsig : ∀ i, Integrable (fun ω =>
      (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1)) P := fun i =>
    (integrable_finsetSum Finset.univ fun t _ => hsq i t).div_const _
  have hpt : ∀ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) =
      fxeSand X (fun i t => ((T : ℝ) / (T - 2)) *
          (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 +
        (-1 / ((T : ℝ) - 2)) *
          ((∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1))) := fun ω => by
    rw [fxe_sand_lin X _ _ (fun i t => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2)
      (fun i _ => (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1)),
      fxeSW, fxeWhite, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    · field_simp
    · field_simp
  have hint : ∀ i t, Integrable (fun ω => ((T : ℝ) / (T - 2)) *
      (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 + (-1 / ((T : ℝ) - 2)) *
      ((∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) / ((T : ℝ) - 1))) P := fun i t =>
    ((hsq i t).const_mul _).add ((hsig i).const_mul _)
  rw [integral_congr_ae (ae_of_all _ fun ω => congrFun (congrFun (hpt ω) a) b),
    fxe_sand_expect X _ hint, eq_17_56]
  congr 1
  funext i t
  rw [integral_add ((hsq i t).const_mul _) ((hsig i).const_mul _), integral_const_mul,
    integral_const_mul, eq_17_57 (τ i) (hT i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i) t,
    eq_17_59 (τ i) (hT i) (by omega) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)]
  field_simp
  ring

/-- Hansen, **(17.60)**, p. 627: the unbalanced Stock–Watson-type estimator
`Ṽ_fe = (Ẋ'Ẋ)⁻¹Ω̃_fe(Ẋ'Ẋ)⁻¹`, `Ω̃_fe = ΣᵢΣₜẊᵢₜẊᵢₜ'[((Tᵢε̂ᵢₜ² − σ̂ᵢ²)/(Tᵢ − 2))1{Tᵢ > 2} +
(Tᵢε̂ᵢₜ²/(Tᵢ − 1))1{Tᵢ = 2}]`, `σ̂ᵢ² = (Tᵢ − 1)⁻¹Σₜε̂ᵢₜ²`. -/
noncomputable def fxeSWu (X : ∀ i, Matrix (τ i) k ℝ) (e : ∀ i, τ i → ℝ) : Matrix k k ℝ :=
  fxeSand X fun i t =>
    ((Fintype.card (τ i) * e i t ^ 2 - (∑ s, e i s ^ 2) / ((Fintype.card (τ i) : ℝ) - 1)) /
      ((Fintype.card (τ i) : ℝ) - 2)) * (if 2 < Fintype.card (τ i) then 1 else 0) +
    (Fintype.card (τ i) * e i t ^ 2 / ((Fintype.card (τ i) : ℝ) - 1)) *
      (if Fintype.card (τ i) = 2 then 1 else 0)

omit [Fintype k] [DecidableEq k] in
/-- `1'Ẋᵢ = 0`: the columns of `MᵢA` sum to zero. -/
theorem fxe_colsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : Matrix ι k ℝ)
    (a : k) : ∑ t, (withinQ ι * A) t a = 0 := by
  have h1 : ∀ s, ∑ t, withinQ ι t s = 0 := fun s => by
    simpa [vecMul, dotProduct] using congrFun (within_vecMul_Q_one (ι := ι)) s
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, h1]

omit [Fintype k] [DecidableEq k] in
/-- With `Tᵢ = 2`, `Ẋᵢ₁ = −Ẋᵢ₂`, so `ẊᵢₜẊᵢₜ'` does not depend on `t` and
`Σₜ σ̄ᵢ²ẊᵢₜẊᵢₜ' = Σₜ σᵢₜ²ẊᵢₜẊᵢₜ'` (the `Tᵢ = 2` branch of (17.60)). -/
theorem fxe_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : Fintype.card ι = 2)
    (A : Matrix ι k ℝ) (σ2 : ι → ℝ) :
    ∑ t, ((∑ s, σ2 s) / 2) • vecMulVec ((withinQ ι * A) t) ((withinQ ι * A) t) =
      ∑ t, σ2 t • vecMulVec ((withinQ ι * A) t) ((withinQ ι * A) t) := by
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset ι).card = 2)
  have : Nonempty ι := ⟨x⟩
  have hcol : ∀ a, (withinQ ι * A) y a = -(withinQ ι * A) x a := fun a => by
    have h := fxe_colsum A a
    rw [hu, Finset.sum_pair hxy] at h
    linarith
  have hvv : vecMulVec ((withinQ ι * A) y) ((withinQ ι * A) y) =
      vecMulVec ((withinQ ι * A) x) ((withinQ ι * A) x) := by
    ext a b
    simp only [vecMulVec_apply, hcol]
    ring
  rw [hu, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy, hvv, ← add_smul,
    ← add_smul]
  congr 1
  ring

/-- `Mᵢ = 0` when `Tᵢ = 1`. -/
theorem fxe_Q_card_one {ι : Type*} [Fintype ι] [DecidableEq ι] (h1 : Fintype.card ι = 1) :
    withinQ ι = 0 := by
  ext t s
  have hts : t = s := Fintype.card_le_one_iff.mp h1.le t s
  rw [within_Q_apply, h1]
  simp [hts]

/-- Hansen, **(17.60)**, p. 628, and Exercise 17.12(c): in an unbalanced panel with residuals
from the true `β`, serially uncorrelated errors and `E εᵢₜ² = σᵢₜ²`, the estimator (17.60) is
unbiased for `V_fe`; the `Tᵢ = 2` branch is unbiased only after summing over `t`
(`fxe_pair`), and individuals with `Tᵢ = 1` contribute nothing (`Ẋᵢ = 0`). -/
theorem eq_17_60 [∀ i, Nonempty (τ i)] {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (a b : k) :
    ∫ ω, fxeSWu X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b := by
  have hsq : ∀ i t, Integrable (fun ω => (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) P :=
    fun i t => (fxe_memLp_dot (fun s => hL ⟨i, s⟩) (fun s => withinQ (τ i) t s)).integrable_sq
  have hsig : ∀ i, Integrable (fun ω => (∑ t, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2) /
      ((Fintype.card (τ i) : ℝ) - 1)) P := fun i =>
    (integrable_finsetSum Finset.univ fun t _ => hsq i t).div_const _
  have hint : ∀ i t, Integrable (fun ω =>
      ((Fintype.card (τ i) * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 -
          (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) /
            ((Fintype.card (τ i) : ℝ) - 1)) / ((Fintype.card (τ i) : ℝ) - 2)) *
        (if 2 < Fintype.card (τ i) then 1 else 0) +
      (Fintype.card (τ i) * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 /
          ((Fintype.card (τ i) : ℝ) - 1)) * (if Fintype.card (τ i) = 2 then 1 else 0)) P :=
    fun i t => (((((hsq i t).const_mul _).sub (hsig i)).div_const _).mul_const _).add
      ((((hsq i t).const_mul _).div_const _).mul_const _)
  simp only [fxeSWu]
  rw [fxe_sand_expect X _ hint, eq_17_56]
  refine congrFun (congrFun (fxe_sand_congr X _ σ2 fun i => ?_) a) b
  have hE1 := eq_17_61 (τ i) (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)
  set Tr : ℝ := (Fintype.card (τ i) : ℝ) with hTr
  set I1 : ℝ := if 2 < Fintype.card (τ i) then 1 else 0 with hI1
  set I2 : ℝ := if Fintype.card (τ i) = 2 then 1 else 0 with hI2
  have hEw : ∀ t, ∫ ω, ((Tr * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 -
          (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) / (Tr - 1)) / (Tr - 2)) * I1 +
      (Tr * (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 / (Tr - 1)) * I2 ∂P =
      (Tr / (Tr - 2) * I1 + Tr / (Tr - 1) * I2) *
          ∫ ω, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) t ^ 2 ∂P +
        (-1 / (Tr - 2) * I1) *
          ∫ ω, (∑ s, (withinQ (τ i) *ᵥ fun s => ε ω ⟨i, s⟩) s ^ 2) / (Tr - 1) ∂P := fun t => by
    have h := integral_add ((hsq i t).const_mul (Tr / (Tr - 2) * I1 + Tr / (Tr - 1) * I2))
      ((hsig i).const_mul (-1 / (Tr - 2) * I1))
    rw [integral_const_mul, integral_const_mul] at h
    rw [← h]
    congr 1
    funext ω
    ring
  simp only [hEw, hE1]
  rcases lt_trichotomy (Fintype.card (τ i)) 2 with hlt | heq | hgt
  · have h1 : Fintype.card (τ i) = 1 := by
      have := Fintype.card_pos (α := τ i)
      omega
    have h0 : ∀ x, (0 : Matrix (τ i) k ℝ) x = 0 := fun x => rfl
    simp [fxe_Q_card_one h1, h0]
  · rw [← fxe_pair heq (X i) (σ2 i)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hI1' : I1 = 0 := by rw [hI1]; simp [heq]
    have hI2' : I2 = 1 := by rw [hI2]; simp [heq]
    have hT' : Tr = 2 := by rw [hTr, heq]; norm_num
    rw [hI1', hI2', hT']
    norm_num
    ring
  · have h2 : ¬ Fintype.card (τ i) = 2 := by omega
    have hE2 := eq_17_62 (τ i) hgt.le (fun s => hL ⟨i, s⟩) (σ2 i) (fxe_restrict σ2 hS i)
    rw [← hTr] at hE2
    rw [hE2]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    have hI1' : I1 = 1 := by rw [hI1]; simp [hgt]
    have hI2' : I2 = 0 := by rw [hI2]; simp [h2]
    have h2' : (2 : ℝ) < Tr := by rw [hTr]; exact_mod_cast hgt
    have hT0 : Tr ≠ 0 := by linarith
    have hT2 : Tr - 2 ≠ 0 := by linarith
    rw [hI1', hI2']
    field_simp
    ring

/-! ### Exercises 17.2 and 17.3 -/

/-- Hansen, Exercise 17.3, p. 651, corrected: summed over the periods, demeaning reduces
variance, `Σₜ var(Ẋᵢₜ) ≤ Σₜ var(Xᵢₜ)`, i.e. `tr(MᵢΣMᵢ) ≤ tr Σ` for `Σ = var(Xᵢ)`; the
difference is `tr(PᵢΣPᵢ) = Σₜ var(X̄ᵢ) ≥ 0`. -/
theorem exercise_17_3 (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : Ω → ι → ℝ} (hx : ∀ t, MemLp (fun ω => x ω t) 2 P) :
    ∑ t, Var[fun ω => (withinQ ι *ᵥ x ω) t; P] ≤ ∑ t, Var[fun ω => x ω t; P] := by
  have hv : ∀ A : Matrix ι ι ℝ,
      ∑ t, Var[fun ω => (A *ᵥ x ω) t; P] = (A * varMat P x * Aᵀ).trace := fun A => by
    rw [← moments_varMat_affine hx 0 A, Matrix.trace]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.diag, varMat, crossCov, Matrix.of_apply, zero_add]
    exact (covariance_self (X := fun ω => (A *ᵥ x ω) t)
      (fxe_memLp_dot hx (fun s => A t s)).aestronglyMeasurable.aemeasurable).symm
  have h1 := hv 1
  simp only [Matrix.one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at h1
  have hR := hv (1 - withinQ ι)
  have hnn : 0 ≤ ((1 - withinQ ι) * varMat P x * (1 - withinQ ι)ᵀ).trace := by
    rw [← hR]
    exact Finset.sum_nonneg fun t _ => variance_nonneg _ _
  have hRt : (1 - withinQ ι)ᵀ = 1 - withinQ ι := by
    rw [transpose_sub, transpose_one, within_Q_transpose]
  have hRR : (1 - withinQ ι) * (1 - withinQ ι) = 1 - withinQ ι := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, within_Q_idem]
    abel
  have e1 : (withinQ ι * varMat P x * (withinQ ι)ᵀ).trace = (varMat P x * withinQ ι).trace := by
    rw [within_Q_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      within_Q_idem]
  have e2 : ((1 - withinQ ι) * varMat P x * (1 - withinQ ι)ᵀ).trace =
      (varMat P x * (1 - withinQ ι)).trace := by
    rw [hRt, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hRR]
  have e3 : (varMat P x * withinQ ι).trace + (varMat P x * (1 - withinQ ι)).trace =
      (varMat P x).trace := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  rw [hv, h1]
  linarith

/-- The `3 × 2` loading matrix of the counterexample to Exercise 17.3:
`X₁ = Z₁`, `X₂ = Z₂`, `X₃ = −Z₂`. -/
def fxeEx3A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, -1]

/-- The law `N(0, I₂)` of `Z = (Z₁, Z₂)` (two independent standard normals). -/
noncomputable def fxeEx3P : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Hansen, Exercise 17.3, p. 651, is false as printed for a single period: with `T = 3`,
`X = AZ`, `Z ~ N(0, I₂)` (so `X₁` is uncorrelated with — for the Gaussian law, independent of —
`(X₂, X₃)`, `X₃ = −X₂`, unit variances), `var(Ẋ₂) = 10/9 > 1 = var(X₂)`. -/
theorem exercise_17_3_printed_false :
    varMat fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => fxeEx3A *ᵥ fun j => z j) =
      !![1, 0, 0; 0, 1, -1; 0, -1, 1] ∧
    (∀ z : EuclideanSpace ℝ (Fin 2), (fxeEx3A *ᵥ fun j => z j) 2 = -(fxeEx3A *ᵥ fun j => z j) 1) ∧
    Var[fun z : EuclideanSpace ℝ (Fin 2) => (fxeEx3A *ᵥ fun j => z j) 1; fxeEx3P] = 1 ∧
    Var[fun z : EuclideanSpace ℝ (Fin 2) =>
      (withinQ (Fin 3) *ᵥ (fxeEx3A *ᵥ fun j => z j)) 1; fxeEx3P] = 10 / 9 := by
  have hE : ErrorMoments (Fin 2) fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => fun i => z i) 1 1 :=
    moments_gaussian one_pos PosDef.one
  have : IsProbabilityMeasure fxeEx3P := by
    rw [fxeEx3P]
    infer_instance
  have hV : ∀ B : Matrix (Fin 3) (Fin 2) ℝ,
      varMat fxeEx3P (fun z : EuclideanSpace ℝ (Fin 2) => B *ᵥ fun j => z j) = B * Bᵀ :=
    fun B => by
      have h := moments_varMat_affine hE.memLp 0 B
      simp only [zero_add] at h
      rw [h, hE.var_eq, one_smul, Matrix.mul_one]
  have hVar : ∀ B : Matrix (Fin 3) (Fin 2) ℝ, ∀ t,
      Var[fun z : EuclideanSpace ℝ (Fin 2) => (B *ᵥ fun j => z j) t; fxeEx3P] = (B * Bᵀ) t t :=
    fun B t => by
      rw [← covariance_self (X := fun z : EuclideanSpace ℝ (Fin 2) => (B *ᵥ fun j => z j) t)
        (fxe_memLp_dot hE.memLp (fun s => B t s)).aestronglyMeasurable.aemeasurable, ← hV B]
      simp [varMat, crossCov]
  refine ⟨?_, fun z => ?_, ?_, ?_⟩
  · rw [hV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fxeEx3A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hVar]
    simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Matrix.mulVec_mulVec]
    rw [hVar]
    simp [fxeEx3A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, within_Q_apply]
    norm_num

/-- The uniform law on `{−1, 1}²`: `(ε₁, ε₂)` independent, each `±1` with probability `1/2`. -/
noncomputable def fxeFour : Measure (ℝ × ℝ) :=
  (4⁻¹ : ENNReal) • (Measure.dirac (1, 1) + Measure.dirac (1, -1) + Measure.dirac (-1, 1) +
    Measure.dirac (-1, -1))

/-- Integrals against `fxeFour` are averages over the four points. -/
theorem fxe_four_integral (f : ℝ × ℝ → ℝ) :
    ∫ ω, f ω ∂fxeFour = (f (1, 1) + f (1, -1) + f (-1, 1) + f (-1, -1)) / 4 := by
  have hd : ∀ a : ℝ × ℝ, Integrable f (Measure.dirac a) := fun a => integrable_dirac enorm_lt_top
  rw [fxeFour, integral_smul_measure,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _), integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The regressor of the counterexample to Exercise 17.2: `X₁ = 0`, `X₂ = ε₁`. -/
def fxeEx2X (ω : ℝ × ℝ) : Matrix (Fin 2) Unit ℝ := Matrix.of fun t _ => if t = 0 then 0 else ω.1

/-- The errors of the counterexample to Exercise 17.2: `(ε₁, ε₂) = ω`. -/
def fxeEx2e (ω : ℝ × ℝ) : Fin 2 → ℝ := fun t => if t = 0 then ω.1 else ω.2

/-- The fixed-effects estimator in the counterexample at a support point:
`β̂_fe = β + ε₁ε₂ − 1`. -/
theorem fxe_ex2_point (β : Unit → ℝ) (a b : ℝ) (ha : a ^ 2 = 1) :
    pnlFE (N := Unit) (τ := fun _ => Fin 2) (fun _ => fxeEx2X (a, b))
      (fun _ => fxeEx2X (a, b) *ᵥ β + fxeEx2e (a, b)) () = β () + a * b - 1 := by
  have hA : (∑ _ : Unit, (fxeEx2X (a, b))ᵀ * withinQ (Fin 2) * fxeEx2X (a, b)) =
      (2⁻¹ : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    ext u v
    simp [fxeEx2X, Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply]
    linear_combination ha / 2
  have hAi : (∑ _ : Unit, (fxeEx2X (a, b))ᵀ * withinQ (Fin 2) * fxeEx2X (a, b))⁻¹ =
      (2 : ℝ) • (1 : Matrix Unit Unit ℝ) := by
    rw [hA]
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, Matrix.one_mul]
    norm_num
  rw [pnlFE, hAi]
  simp [fxeEx2X, fxeEx2e, Matrix.mulVec, dotProduct, Fin.sum_univ_two, within_Q_apply,
    Matrix.mul_apply]
  linear_combination (β () - 1) * ha

/-- Hansen, Exercise 17.2, p. 651: `E[εᵢₜ|Xᵢₜ] = 0` is not sufficient for `β̂_fe` to be unbiased.
With `N = 1`, `T = 2`, `k = 1`, `ε₁, ε₂ = ±1` independent and equally likely, `X₁ = 0`,
`X₂ = ε₁`: `E[g(Xₜ)εₜ] = 0` for every `g` and `t` (so `E[εₜ|Xₜ] = 0`), but
`E[β̂_fe] − β = −1`. Strict exogeneity (17.18) fails: `X₂` depends on `ε₁`. -/
theorem exercise_17_2 (β : Unit → ℝ) :
    fxeFour Set.univ = 1 ∧
    (∀ (g : ℝ → ℝ) (t : Fin 2), ∫ ω, g (fxeEx2X ω t ()) * fxeEx2e ω t ∂fxeFour = 0) ∧
    ∫ ω, (pnlFE (N := Unit) (τ := fun _ => Fin 2) (fun _ => fxeEx2X ω)
      (fun _ => fxeEx2X ω *ᵥ β + fxeEx2e ω) () - β ()) ∂fxeFour = -1 := by
  refine ⟨?_, fun g t => ?_, ?_⟩
  · have h : (4⁻¹ : ENNReal) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
      rw [show (4⁻¹ : ENNReal) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹ by ring,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simpa [fxeFour, Measure.add_apply] using h
  · rw [fxe_four_integral]
    fin_cases t <;> simp [fxeEx2X, fxeEx2e]
  · rw [fxe_four_integral, fxe_ex2_point β 1 1 (by norm_num), fxe_ex2_point β 1 (-1) (by norm_num),
      fxe_ex2_point β (-1) 1 (by norm_num), fxe_ex2_point β (-1) (-1) (by norm_num)]
    ring

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# First differencing and forward orthogonal deviations

Hansen, *Econometrics* (2022), §17.10, pp. 612–613, §17.43, pp. 649–650, and Exercise 17.6.

Individual `i` is observed in the `Tᵢ = nᵢ + 1` periods `Fin (nᵢ + 1)`. The `(Tᵢ − 1) × Tᵢ`
differencing operator `Dᵢ` (`difD`) is the transpose of Hayashi's first-difference matrix
(`firstDiff`, Hayashi Ch 5, Analytical Exercise 2), so Hayashi's facts `Dᵢ1ᵢ = 0`, `DᵢDᵢ'`
nonsingular (`exercise_5_2_a_diff`) and `C(C'C)⁻¹C' = Q` (`exercise_5_2_11`) apply.

Proved:
* `(DᵢYᵢ)ₜ = Yᵢ,ₜ₊₁ − Yᵢₜ` (`dif_D_mulVec`); **(17.29)** differencing eliminates `uᵢ`
  (`eq_17_29`); **(17.30)** the three forms of the differenced estimator `β̂_Δ` (`difEst`,
  `eq_17_30`); **(17.31)** `H = DᵢDᵢ'` is tridiagonal with `2` on and `−1` next to the
  diagonal (`eq_17_31`); with serially uncorrelated homoskedastic errors `var(Δεᵢ) = σ²H`
  (`dif_var`);
* `Mᵢ = Dᵢ'(DᵢDᵢ')⁻¹Dᵢ` is the within operator (`dif_M_eq`), so GLS on the differenced
  equation with `H` is the fixed-effects estimator (`dif_gls_eq_fe`); more generally, for any
  transformation `Cᵢ` (`(Tᵢ − 1) × Tᵢ`, `Cᵢ1ᵢ = 0`, full row rank), GLS after it is the
  fixed-effects estimator (`dif_proj`, `dif_gls_any`, `dif_gls_any_gls`), and under i.i.d.
  errors the fixed-effects estimator is Gauss–Markov efficient relative to least squares after
  any such transformation (`dif_fe_efficient`, Hayashi's Proposition 1.7(c)), in particular
  relative to `β̂_Δ` (`dif_fe_efficient_diff`; non-vacuity `dif_instance`);
* **Exercise 17.6**: for `T = 2`, `β̂_Δ = β̂_fe` (`exercise_17_6`);
* §17.43: the forward orthogonal deviations operator `Aᵢ` (17.111) (`difA`) satisfies
  `Aᵢ1ᵢ = 0`, `AᵢAᵢ' = I`, `Aᵢ'Aᵢ = Mᵢ` (`dif_fod_one`, `dif_fod_orth`, `dif_fod_M`), so
  the transformed errors have variance `σ²I` (`dif_fod_var`, (17.112)).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
  {κ : N → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Transformations that eliminate the individual effect -/

/-- Hansen, §17.10, p. 613: if `C` (rows `κ`, columns `ι`) satisfies `C1 = 0`, has full row
rank and `card κ + 1 = card ι`, then `C'(CC')⁻¹C = M`, the within operator (Hayashi's (11),
`exercise_5_2_11`, applied to `C'`). -/
theorem dif_proj {ι κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ'] [DecidableEq κ']
    (C : Matrix κ' ι ℝ) (h1 : C *ᵥ (fun _ => (1 : ℝ)) = 0) (hC : (C * Cᵀ).det ≠ 0)
    (hcard : Fintype.card κ' + 1 = Fintype.card ι) :
    Cᵀ * (C * Cᵀ)⁻¹ * C = withinQ ι := by
  have h := exercise_5_2_11 Cᵀ (by rwa [transpose_transpose]) (by rwa [transpose_transpose])
    hcard
  rwa [projMat, transpose_transpose] at h

omit [∀ i, DecidableEq (κ i)] [∀ i, DecidableEq (τ i)] [∀ i, Fintype (κ i)] in
/-- A rectangular block-diagonal matrix acts block by block on a stacked vector. -/
theorem dif_blk_mulVec_stack (C : ∀ i, Matrix (κ i) (τ i) ℝ) (y : ∀ i, τ i → ℝ) :
    blockDiagonal' C *ᵥ pnlStackV y = pnlStackV (fun i => C i *ᵥ y i) := by
  ext ⟨i, t⟩
  simp only [Matrix.mulVec, dotProduct, pnlStackV, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun s _ => by
    rw [blockDiagonal'_apply_ne C t s (Ne.symm hj), zero_mul]) (by simp)]
  simp only [blockDiagonal'_apply_eq]

omit [DecidableEq N] in
/-- Hansen, §17.10, p. 613: for transformations `Cᵢ` with `Cᵢ1ᵢ = 0`, full row rank and
`Tᵢ − 1` rows, GLS on the transformed equation `CᵢYᵢ = CᵢXᵢβ + Cᵢεᵢ` with weight
`(CᵢCᵢ')⁻¹`, `(Σ(CᵢXᵢ)'(CᵢCᵢ')⁻¹CᵢXᵢ)⁻¹Σ(CᵢXᵢ)'(CᵢCᵢ')⁻¹CᵢYᵢ`, is the fixed-effects
estimator. -/
theorem dif_gls_any (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) :
    (∑ i, (C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹ * (C i * X i))⁻¹ *ᵥ
        ∑ i, ((C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹) *ᵥ (C i *ᵥ y i) = pnlFE X y := by
  have hM := fun i => dif_proj (C i) (h1 i) (hC i) (hcard i)
  have e1 : ∀ i, (C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹ * (C i * X i) =
      (X i)ᵀ * withinQ (τ i) * X i := fun i => by
    rw [← hM i, transpose_mul]
    simp only [Matrix.mul_assoc]
  have e2 : ∀ i, ((C i * X i)ᵀ * (C i * (C i)ᵀ)⁻¹) *ᵥ (C i *ᵥ y i) =
      (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) := fun i => by
    rw [← hM i, transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  simp only [e1, e2, pnlFE]

/-- Hansen, §17.10, p. 613: the same statement with Hayashi's GLS estimator on the stacked
transformed data, `V = diag{CᵢCᵢ'}`. -/
theorem dif_gls_any_gls (C : ∀ i, Matrix (κ i) (τ i) ℝ)
    (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0) (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (y : ∀ i, τ i → ℝ) :
    glsCoef (pnlStack fun i => C i * X i) (blockDiagonal' fun i => C i * (C i)ᵀ)
      (pnlStackV fun i => C i *ᵥ y i) = pnlFE X y := by
  rw [glsCoef, pnl_blk_inv _ hC, pnl_stack_gram_blk, pnl_stack_mulVec_blk]
  exact dif_gls_any C h1 hC hcard X y

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)] in
/-- The transformed data of the fixed-effects model: `CᵢYᵢ = CᵢXᵢβ + Cᵢεᵢ` stacked, i.e.
`(diag Cᵢ)Y = (CX)β + (diag Cᵢ)ε` when `Cᵢ1ᵢ = 0`. -/
theorem dif_model (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : N → ℝ) (e : (Σ i, τ i) → ℝ) :
    pnlStackV (fun i => C i *ᵥ fxeModel X β u e i) =
      (pnlStack fun i => C i * X i) *ᵥ β + blockDiagonal' C *ᵥ e := by
  have he : e = pnlStackV (fun i t => e ⟨i, t⟩) := rfl
  rw [pnl_stack_mulVec_right, he, dif_blk_mulVec_stack]
  ext ⟨i, t⟩
  have hu : C i *ᵥ (fun _ => u i) = 0 := by
    rw [show (fun _ => u i) = u i • (fun _ : τ i => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, h1 i, smul_zero]
  simp only [pnlStackV, fxeModel, Matrix.mulVec_add, hu, add_zero, Pi.add_apply,
    Matrix.mulVec_mulVec]

/-- The stacked transformed error `(diag Cᵢ)ε` of i.i.d. errors has mean zero and variance
`σ²·diag{CᵢCᵢ'}`, positive definite when every `CᵢCᵢ'` is nonsingular. -/
theorem dif_errorMoments {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ∀ i, Matrix (κ i) (τ i) ℝ) (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ} (hε : ErrorMoments (Σ i, τ i) P ε σ2 1) :
    ErrorMoments (Σ i, κ i) P (fun ω => blockDiagonal' C *ᵥ ε ω) σ2
      (blockDiagonal' fun i => C i * (C i)ᵀ) where
  memLp c := by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun d _ => (hε.memLp d).const_mul _
  mean_zero c := by
    have h := moments_meanVec_affine (fun d => (hε.memLp d).integrable one_le_two) 0
      (blockDiagonal' C)
    rw [show meanVec P ε = 0 from funext hε.mean_zero, Matrix.mulVec_zero, add_zero] at h
    have := congrFun h c
    simpa [meanVec] using this
  var_eq := by
    have h := moments_varMat_affine hε.memLp 0 (blockDiagonal' C)
    simp only [zero_add] at h
    rw [h, hε.var_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      blockDiagonal'_transpose, ← blockDiagonal'_mul]
  σ2_pos := hε.σ2_pos
  posDef := by
    have hps : (blockDiagonal' fun i => C i * (C i)ᵀ).PosSemidef := by
      rw [blockDiagonal'_mul, ← blockDiagonal'_transpose]
      have := posSemidef_self_mul_conjTranspose (blockDiagonal' C)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    refine hps.posDef_iff_det_ne_zero.2 (Matrix.isUnit_det_of_right_inverse
      (B := blockDiagonal' fun i => (C i * (C i)ᵀ)⁻¹) ?_).ne_zero
    rw [← blockDiagonal'_mul]
    have : (fun i => C i * (C i)ᵀ * (C i * (C i)ᵀ)⁻¹) = fun _ => 1 :=
      funext fun i => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hC i))
    rw [this]
    exact blockDiagonal'_one

/-- Hansen, §17.10, p. 613: under i.i.d. errors (`var ε = σ²I_n`) the fixed-effects estimator
is Gauss–Markov efficient in the class of least-squares estimators applied after a
transformation `Cᵢ` that eliminates the fixed effect: `var(β̂_C) − var(β̂_fe) ≥ 0`, where
`β̂_C` is least squares of `CᵢYᵢ` on `CᵢXᵢ`. The proof: GLS after `Cᵢ` is `β̂_fe`
(`dif_gls_any_gls`), and Hayashi's Proposition 1.7(c) (`prop_1_7_c`). -/
theorem dif_fe_efficient {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ∀ i, Matrix (κ i) (τ i) ℝ) (h1 : ∀ i, C i *ᵥ (fun _ => (1 : ℝ)) = 0)
    (hC : ∀ i, (C i * (C i)ᵀ).det ≠ 0)
    (hcard : ∀ i, Fintype.card (κ i) + 1 = Fintype.card (τ i)) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (C i * X i)ᵀ * (C i * X i)).det ≠ 0) (β : k → ℝ) (u : Ω → N → ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ} (hε : ErrorMoments (Σ i, τ i) P ε σ2 1) :
    (varMat P (fun ω => olsCoef (pnlStack fun i => C i * X i)
        (pnlStackV fun i => C i *ᵥ fxeModel X β (u ω) (ε ω) i)) -
      varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω)))).PosSemidef := by
  classical
  set Xs := pnlStack fun i => C i * X i with hXs_def
  have hXs : (Xsᵀ * Xs).det ≠ 0 := by rwa [hXs_def, pnl_stack_gram]
  have hes := dif_errorMoments C hC hε
  have hfe : ∀ ω, pnlFE X (fxeModel X β (u ω) (ε ω)) =
      glsCoef Xs (blockDiagonal' fun i => C i * (C i)ᵀ)
        (Xs *ᵥ β + blockDiagonal' C *ᵥ ε ω) := fun ω => by
    rw [← dif_model C h1 X β (u ω) (ε ω), dif_gls_any_gls C h1 hC hcard]
  have hols : ∀ b : k → ℝ, (fun ω => ((Xsᵀ * Xs)⁻¹ * Xsᵀ) *ᵥ
      (Xs *ᵥ b + blockDiagonal' C *ᵥ ε ω)) =
      fun ω => olsCoef Xs (Xs *ᵥ b + blockDiagonal' C *ᵥ ε ω) := fun b => by
    funext ω
    rw [olsCoef, Matrix.mulVec_mulVec]
  have hint := fun c => (hes.memLp c).integrable one_le_two
  have h := prop_1_7_c Xs hXs hes ((Xsᵀ * Xs)⁻¹ * Xsᵀ)
    (fun b => by rw [hols b]; exact prop_1_1_a _ hXs b hint hes.mean_zero) β
  rw [hols β] at h
  simp only [dif_model C h1, hfe]
  exact h

/-! ### First differences (§17.10) -/

/-- Hansen, §17.10, p. 612: the `(T − 1) × T` differencing operator `D` (here `T = n + 1`), with
rows `(0, …, −1, 1, …, 0)`; it is the transpose of Hayashi's `firstDiff`. -/
def difD (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ := (firstDiff n)ᵀ

/-- Hansen, §17.10, p. 612: `(DY)ₜ = ΔYₜ₊₁ = Yₜ₊₁ − Yₜ`. -/
theorem dif_D_mulVec (n : ℕ) (y : Fin (n + 1) → ℝ) (j : Fin n) :
    (difD n *ᵥ y) j = y j.succ - y j.castSucc := by
  simp [difD, firstDiff, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- `D1 = 0` and `DD'` is nonsingular (Hayashi's Analytical Exercise 2(a),
`exercise_5_2_a_diff`). -/
theorem dif_D_one (n : ℕ) :
    difD n *ᵥ (fun _ => (1 : ℝ)) = 0 ∧ (difD n * (difD n)ᵀ).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := exercise_5_2_a_diff n
  refine ⟨h2, ?_⟩
  rwa [difD, transpose_transpose]

omit [DecidableEq k] in
/-- Hansen, **(17.29)**, p. 612: differencing `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives
`ΔYᵢ = ΔXᵢβ + Δεᵢ`; the individual effect `uᵢ` is eliminated. -/
theorem eq_17_29 (n : ℕ) (X : Matrix (Fin (n + 1)) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : Fin (n + 1) → ℝ) :
    difD n *ᵥ (X *ᵥ β + (fun _ => u) + ε) = (difD n * X) *ᵥ β + difD n *ᵥ ε := by
  have hu : difD n *ᵥ (fun _ => u) = 0 := by
    rw [show (fun _ => u) = u • (fun _ : Fin (n + 1) => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, (dif_D_one n).1, smul_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]

/-- Hansen, **(17.30)**, p. 612: the differenced estimator
`β̂_Δ = (ΣΔXᵢ'ΔXᵢ)⁻¹ΣΔXᵢ'ΔYᵢ`, `ΔXᵢ = DᵢXᵢ`, for individuals observed in `Tᵢ = nᵢ + 1`
periods. -/
noncomputable def difEst (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) : k → ℝ :=
  (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * X i))⁻¹ *ᵥ
    ∑ i, (difD (T i) * X i)ᵀ *ᵥ (difD (T i) *ᵥ y i)

omit [DecidableEq N] in
/-- Hansen, **(17.30)**, p. 612: `β̂_Δ` is least squares of the stacked `ΔY` on the stacked `ΔX`
(sums over `t ≥ 2`), and `β̂_Δ = (ΣXᵢ'Dᵢ'DᵢXᵢ)⁻¹ΣXᵢ'Dᵢ'DᵢYᵢ`. -/
theorem eq_17_30 (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) :
    difEst T X y = olsCoef (pnlStack fun i => difD (T i) * X i)
        (pnlStackV fun i => difD (T i) *ᵥ y i) ∧
      difEst T X y = (∑ i, (X i)ᵀ * (difD (T i))ᵀ * difD (T i) * X i)⁻¹ *ᵥ
        ∑ i, ((X i)ᵀ * (difD (T i))ᵀ * difD (T i)) *ᵥ y i := by
  refine ⟨by rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec, difEst], ?_⟩
  rw [difEst]
  simp only [transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, **(17.31)**, p. 613: `H = DD'` has `2` on the diagonal, `−1` on the first
off-diagonals and `0` elsewhere. -/
theorem eq_17_31 (n : ℕ) (i j : Fin n) :
    (difD n * (difD n)ᵀ) i j =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  simp only [difD, transpose_transpose, Matrix.mul_apply, transpose_apply, firstDiff, of_apply,
    sub_mul, mul_sub, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Hansen, p. 613: if the `εᵢₜ` are serially uncorrelated and homoskedastic
(`var εᵢ = σ²I`), the differenced error `Δεᵢ = Dᵢεᵢ` has variance `σ²H`. -/
theorem dif_var {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {ε : Ω → Fin (n + 1) → ℝ}
    (hε : ∀ t, MemLp (fun ω => ε ω t) 2 P) {σ2 : ℝ} (hv : varMat P ε = σ2 • 1) :
    varMat P (fun ω => difD n *ᵥ ε ω) = σ2 • (difD n * (difD n)ᵀ) := by
  have h := moments_varMat_affine hε 0 (difD n)
  simp only [zero_add] at h
  rw [h, hv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Hansen, p. 613: `Mᵢ = Dᵢ'(DᵢDᵢ')⁻¹Dᵢ` is the within transformation matrix. -/
theorem dif_M_eq (n : ℕ) :
    (difD n)ᵀ * (difD n * (difD n)ᵀ)⁻¹ * difD n = withinQ (Fin (n + 1)) :=
  dif_proj (difD n) (dif_D_one n).1 (dif_D_one n).2 (by simp)

/-- Hansen, p. 613: GLS on the differenced equation with `H = DᵢDᵢ'`,
`β̃_Δ = (ΣΔXᵢ'H⁻¹ΔXᵢ)⁻¹ΣΔXᵢ'H⁻¹ΔYᵢ`, equals the fixed-effects estimator; also in Hayashi's
`glsCoef` form on the stacked differences. -/
theorem dif_gls_eq_fe (T : N → ℕ) (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (y : ∀ i, Fin (T i + 1) → ℝ) :
    (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * (difD (T i))ᵀ)⁻¹ * (difD (T i) * X i))⁻¹ *ᵥ
        ∑ i, ((difD (T i) * X i)ᵀ * (difD (T i) * (difD (T i))ᵀ)⁻¹) *ᵥ
          (difD (T i) *ᵥ y i) = pnlFE X y ∧
      glsCoef (pnlStack fun i => difD (T i) * X i)
        (blockDiagonal' fun i => difD (T i) * (difD (T i))ᵀ)
        (pnlStackV fun i => difD (T i) *ᵥ y i) = pnlFE X y :=
  ⟨dif_gls_any (fun i => difD (T i)) (fun i => (dif_D_one _).1) (fun i => (dif_D_one _).2)
      (fun i => by simp) X y,
    dif_gls_any_gls (fun i => difD (T i)) (fun i => (dif_D_one _).1)
      (fun i => (dif_D_one _).2) (fun i => by simp) X y⟩

/-- Hansen, p. 613: under i.i.d. errors the fixed-effects estimator is more efficient than the
differenced estimator: `var(β̂_Δ) − var(β̂_fe) ≥ 0`. -/
theorem dif_fe_efficient_diff {P : Measure Ω} [IsProbabilityMeasure P] (T : N → ℕ)
    (X : ∀ i, Matrix (Fin (T i + 1)) k ℝ)
    (hX : (∑ i, (difD (T i) * X i)ᵀ * (difD (T i) * X i)).det ≠ 0) (β : k → ℝ)
    (u : Ω → N → ℝ) {ε : Ω → (Σ i, Fin (T i + 1)) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, Fin (T i + 1)) P ε σ2 1) :
    (varMat P (fun ω => difEst T X (fxeModel X β (u ω) (ε ω))) -
      varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω)))).PosSemidef := by
  have h := dif_fe_efficient (fun i => difD (T i)) (fun i => (dif_D_one _).1)
    (fun i => (dif_D_one _).2) (fun i => by simp) X hX β u hε
  simpa only [← (eq_17_30 T X _).1] using h

/-- The regressor `Xₜ = t`, `t = 0, 1`. -/
def difX0 : Matrix (Fin 2) Unit ℝ := Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `dif_fe_efficient_diff`: one individual, `T = 2`, `Xₜ = t` gives
`ΣΔXᵢ'ΔXᵢ = 1`; i.i.d. Gaussian errors satisfy `ErrorMoments` with `V = I`
(`moments_gaussian`). -/
theorem dif_instance :
    (∑ _i : Unit, (difD 1 * difX0)ᵀ * (difD 1 * difX0)).det ≠ 0 ∧
    ErrorMoments (Σ _i : Unit, Fin 2)
      (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Σ _i : Unit, Fin 2) _ ℝ)))
      (fun x : EuclideanSpace ℝ (Σ _i : Unit, Fin 2) => fun c => x c) 1 1 := by
  refine ⟨?_, moments_gaussian one_pos PosDef.one⟩
  simp [Matrix.det_unique, Matrix.mul_apply, difD, firstDiff, difX0, Fin.sum_univ_two]

/-- `D'D = 2M` when `T = 2`. -/
theorem dif_two : (difD 1)ᵀ * difD 1 = (2 : ℝ) • withinQ (Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [difD, firstDiff, within_Q_apply, Matrix.mul_apply] <;> norm_num

omit [DecidableEq N] in
/-- Hansen, **Exercise 17.6** (p. 651) and p. 613: when `T = 2` the differenced estimator
equals the fixed-effects estimator (for every sample, singular or not). -/
theorem exercise_17_6 (X : N → Matrix (Fin 2) k ℝ) (y : N → Fin 2 → ℝ) :
    difEst (fun _ => 1) X y = pnlFE X y := by
  have e1 : ∀ i, (difD 1 * X i)ᵀ * (difD 1 * X i) =
      (2 : ℝ) • ((X i)ᵀ * withinQ (Fin 2) * X i) := fun i => by
    rw [transpose_mul, show (X i)ᵀ * (difD 1)ᵀ * (difD 1 * X i) =
      (X i)ᵀ * ((difD 1)ᵀ * difD 1) * X i by simp only [Matrix.mul_assoc], dif_two]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have e2 : ∀ i, (difD 1 * X i)ᵀ *ᵥ (difD 1 *ᵥ y i) =
      (2 : ℝ) • ((X i)ᵀ *ᵥ (withinQ (Fin 2) *ᵥ y i)) := fun i => by
    rw [Matrix.mulVec_mulVec, transpose_mul, Matrix.mul_assoc, dif_two, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have h := gm_inv_smul_mulVec (c := (2 : ℝ)⁻¹) (inv_ne_zero two_ne_zero)
    (∑ i, (X i)ᵀ * withinQ (Fin 2) * X i) (∑ i, (X i)ᵀ *ᵥ (withinQ (Fin 2) *ᵥ y i))
  rw [inv_inv] at h
  rw [difEst, pnlFE]
  simp only [e1, e2, ← Finset.smul_sum]
  exact h

/-! ### Forward orthogonal deviations (§17.43) -/

/-- Hansen, §17.43, p. 649: the scale `cₜ = √((T − t)/(T − t + 1))` of (17.111), for the
`t`-th of the first `T − 1 = n` periods (counted from `0`, so `T − t` becomes `n − t`). -/
noncomputable def difC (n : ℕ) (t : Fin n) : ℝ :=
  Real.sqrt (((n : ℝ) - t) / ((n : ℝ) - t + 1))

/-- Hansen, **(17.111)**, p. 649: the `(T − 1) × T` forward orthogonal deviations operator
`A`, row `t`: `cₜ` times `(0, …, 0, 1, −1/(T − t), …, −1/(T − t))`. -/
noncomputable def difA (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun t s => difC n t *
    (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0)

/-- `Σₛ rₛf(s) = f(a) + bΣ_{s > a}f(s)` for the row pattern `rₛ = 1` at `a`, `b` after `a`. -/
theorem dif_row_sum (n : ℕ) (a : Fin (n + 1)) (b : ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ s, (if s = a then 1 else if a < s then b else 0) * f s =
      f a + b * ∑ s ∈ Finset.Ioi a, f s := by
  have e : ∀ s : Fin (n + 1), (if s = a then 1 else if a < s then b else 0) * f s =
      (if s = a then f s else 0) + (if a < s then b * f s else 0) := fun s => by
    by_cases h : s = a
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ← Finset.sum_filter, Finset.filter_lt_eq_Ioi, ← Finset.mul_sum]
  simp

/-- The number of periods after `t` is `n − t`: `#{s : t < s} = n − t`. -/
theorem dif_card_Ioi (n : ℕ) (t : Fin n) :
    ((Finset.Ioi t.castSucc).card : ℝ) = (n : ℝ) - t := by
  rw [Fin.card_Ioi, Fin.val_castSucc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- `n − t > 0` for `t < n`. -/
theorem dif_pos (n : ℕ) (t : Fin n) : (0 : ℝ) < (n : ℝ) - t := by
  have : (t : ℝ) + 1 ≤ n := by exact_mod_cast t.isLt
  linarith

/-- `cₜ² = (T − t)/(T − t + 1)`. -/
theorem dif_C_sq (n : ℕ) (t : Fin n) :
    difC n t * difC n t = ((n : ℝ) - t) / ((n : ℝ) - t + 1) := by
  have h := dif_pos n t
  exact Real.mul_self_sqrt (div_nonneg h.le (by linarith))

/-- Hansen, **(17.111)**, p. 649: `Y*ₜ = cₜ(Yₜ − (Yₜ₊₁ + ⋯ + Y_T)/(T − t))`. -/
theorem eq_17_111 (n : ℕ) (y : Fin (n + 1) → ℝ) (t : Fin n) :
    (difA n *ᵥ y) t =
      difC n t * (y t.castSucc - (∑ s ∈ Finset.Ioi t.castSucc, y s) / ((n : ℝ) - t)) := by
  have h := dif_row_sum n t.castSucc (-((n : ℝ) - t)⁻¹) y
  simp only [Matrix.mulVec, dotProduct, difA, of_apply, mul_assoc]
  rw [← Finset.mul_sum, h]
  ring

/-- The row sums of the pattern vanish: `1 + (n − t)·(−1/(n − t)) = 0`. -/
theorem dif_row_one (n : ℕ) (t : Fin n) :
    ∑ s, (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (1 : ℝ) = 0 := by
  rw [dif_row_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [dif_card_Ioi, neg_mul, inv_mul_cancel₀ (dif_pos n t).ne']
  ring

/-- Hansen, §17.43, p. 649: `A1 = 0`, so the transformation eliminates the individual
effect. -/
theorem dif_fod_one (n : ℕ) : difA n *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext t
  have h := dif_row_one n t
  simp only [Matrix.mulVec, dotProduct, difA, of_apply, Pi.zero_apply, mul_assoc]
  rw [← Finset.mul_sum, h, mul_zero]

/-- Rows of the pattern at `t < t'` are orthogonal. -/
theorem dif_row_orth (n : ℕ) (t t' : Fin n) (h : t < t') :
    ∑ s, (if s = t.castSucc then 1 else if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (if s = t'.castSucc then 1 else if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) =
      0 := by
  have hlt : t.castSucc < t'.castSucc := Fin.castSucc_lt_castSucc_iff.2 h
  rw [dif_row_sum]
  have h0 : (if t.castSucc = t'.castSucc then (1 : ℝ) else
      if t'.castSucc < t.castSucc then -((n : ℝ) - t')⁻¹ else 0) = 0 := by
    simp only [hlt.ne, not_lt.2 hlt.le, ↓reduceIte]
  have hsub : ∑ s ∈ Finset.Ioi t.castSucc, (if s = t'.castSucc then (1 : ℝ) else
      if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) =
      ∑ s, (if s = t'.castSucc then (1 : ℝ) else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0) * 1 := by
    simp only [mul_one]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have hs' : s ≤ t.castSucc := not_lt.1 (by simpa using hs)
    simp only [ne_of_lt (lt_of_le_of_lt hs' hlt), not_lt.2 (le_trans hs' hlt.le),
      ↓reduceIte]
  rw [h0, hsub, dif_row_one, mul_zero, add_zero]

/-- Hansen, §17.43, p. 649: `AA' = I_{T−1}` (the rows of `A` are orthonormal). -/
theorem dif_fod_orth (n : ℕ) : difA n * (difA n)ᵀ = 1 := by
  ext t t'
  simp only [Matrix.mul_apply, transpose_apply, difA, of_apply]
  have e : ∀ s : Fin (n + 1),
      difC n t * (if s = t.castSucc then 1 else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (difC n t' * (if s = t'.castSucc then 1 else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0)) =
      difC n t * difC n t' * ((if s = t.castSucc then 1 else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) *
      (if s = t'.castSucc then 1 else
        if t'.castSucc < s then -((n : ℝ) - t')⁻¹ else 0)) := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum]
  rcases lt_trichotomy t t' with h | h | h
  · rw [dif_row_orth n t t' h, mul_zero, Matrix.one_apply_ne h.ne]
  · subst h
    rw [Matrix.one_apply_eq, dif_row_sum]
    simp only [↓reduceIte]
    have hI : ∑ s ∈ Finset.Ioi t.castSucc, (if s = t.castSucc then (1 : ℝ) else
        if t.castSucc < s then -((n : ℝ) - t)⁻¹ else 0) =
        ((Finset.Ioi t.castSucc).card : ℝ) * -((n : ℝ) - t)⁻¹ := by
      rw [Finset.cast_card, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : t.castSucc < s := by simpa using hs
      simp only [ne_of_gt hs', hs', ↓reduceIte, one_mul]
    rw [hI, dif_card_Ioi, dif_C_sq]
    have hp := dif_pos n t
    field_simp
  · rw [Finset.sum_congr rfl fun s _ => mul_comm _ _, dif_row_orth n t' t h, mul_zero,
      Matrix.one_apply_ne h.ne']

/-- Hansen, §17.43, p. 649: `A'A = M`, the within operator (Hayashi's (11), `exercise_5_2_11`,
since `A'` satisfies Hayashi's condition (8)). -/
theorem dif_fod_M (n : ℕ) : (difA n)ᵀ * difA n = withinQ (Fin (n + 1)) := by
  have h := dif_proj (difA n) (dif_fod_one n) (by rw [dif_fod_orth]; simp) (by simp)
  rwa [dif_fod_orth, inv_one, Matrix.mul_one] at h

/-- Hansen, p. 649 and (17.112): if the `εᵢₜ` are serially uncorrelated and homoskedastic
(`var εᵢ = σ²I`), the transformed errors `ε*ᵢ = Aεᵢ` have variance `σ²AA' = σ²I`, the same
covariance structure as `εᵢ`. -/
theorem dif_fod_var {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ)
    {ε : Ω → Fin (n + 1) → ℝ} (hε : ∀ t, MemLp (fun ω => ε ω t) 2 P) {σ2 : ℝ}
    (hv : varMat P ε = σ2 • 1) :
    varMat P (fun ω => difA n *ᵥ ε ω) = σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h := moments_varMat_affine hε 0 (difA n)
  simp only [zero_add] at h
  rw [h, hv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, dif_fod_orth]

omit [DecidableEq k] in
/-- Hansen, §17.43, p. 649: applying `A` to `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives
`Y*ᵢ = X*ᵢβ + ε*ᵢ`, free of `uᵢ`. -/
theorem dif_fod_model (n : ℕ) (X : Matrix (Fin (n + 1)) k ℝ) (β : k → ℝ) (u : ℝ)
    (ε : Fin (n + 1) → ℝ) :
    difA n *ᵥ (X *ᵥ β + (fun _ => u) + ε) = (difA n * X) *ᵥ β + difA n *ᵥ ε := by
  have hu : difA n *ᵥ (fun _ => u) = 0 := by
    rw [show (fun _ => u) = u • (fun _ : Fin (n + 1) => (1 : ℝ)) by funext; simp,
      Matrix.mulVec_smul, dif_fod_one, smul_zero]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The between estimator

Hansen, *Econometrics* (2022), §17.14, pp. 617–618.

Individual means `X̄ᵢ = Tᵢ⁻¹Σₜ Xᵢₜ`, `Ȳᵢ` (`btwXbar`, `btwYbar`) satisfy the individual-mean
equation (17.41) `Ȳᵢ = X̄ᵢ'β + uᵢ + ε̄ᵢ` (`eq_17_41`; Basics' `eq_17_20`). Conditioning on `X`
is as in `HANPanelData.RandomEffects`: fixed regressors, a random error `e` with
`var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}` (Assumption 17.1, `rnd_cov`).

Proved:
* `β̂_be = (ΣX̄ᵢX̄ᵢ')⁻¹ΣX̄ᵢȲᵢ` is least squares on the `N` individual means (`btwBE`,
  `btw_be_eq`); `β̃_be = (ΣTᵢX̄ᵢX̄ᵢ')⁻¹ΣTᵢX̄ᵢȲᵢ` (`btwBEw`) is least squares at the level of
  observations (`btw_obs`) and weighted least squares on the individual means with weights `Tᵢ`
  (`btw_wls`); in balanced panels `β̃_be = β̂_be` (`btw_balanced`);
* under random effects the individual-mean errors `ūᵢ + ε̄ᵢ` are uncorrelated with variances
  `σᵢ² = σ_u² + σ_ε²/Tᵢ` (`btw_var_ebar`), so `β̂_be` is unbiased with
  `V_be = (ΣX̄ᵢX̄ᵢ')⁻¹(ΣX̄ᵢX̄ᵢ'σᵢ²)(ΣX̄ᵢX̄ᵢ')⁻¹` (`btw_var`), which in a balanced panel is
  `(ΣX̄ᵢX̄ᵢ')⁻¹(σ_u² + σ_ε²/T)` (`btw_var_balanced`);
* `σ_b² = N⁻¹Σσᵢ² = σ_u² + σ_ε²/T̄` with `T̄ = N/ΣTᵢ⁻¹` the harmonic mean (`btw_sigma_b`), and
  `T̄ = T` in a balanced panel (`btw_Tbar_balanced`);
* (17.42)–(17.44): `σ̂_b²` (`btwS2b`, `eq_17_42`), `σ̂_u² = σ̂_b² − σ̂_ε²/T̄` (`btwS2u`) and the
  truncated `max(0, ·)` (`btwS2uPos`, `eq_17_44`: nonnegative, equal to (17.43) when that is
  nonnegative); in a balanced panel `σ̂_b²` is unbiased for `σ_b²` (`btw_s2b_unbiased`,
  Hayashi's Proposition 1.2).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §17.14, p. 617: the `N × k` matrix of individual means, row `i` is
`X̄ᵢ = Tᵢ⁻¹Σ_{t ∈ Sᵢ} Xᵢₜ`. -/
noncomputable def btwXbar (X : ∀ i, Matrix (τ i) k ℝ) : Matrix N k ℝ :=
  Matrix.of fun i a => (∑ t, X i t a) / Fintype.card (τ i)

/-- Hansen, §17.14, p. 617: the vector of individual means `Ȳᵢ = Tᵢ⁻¹Σ_{t ∈ Sᵢ} Yᵢₜ`. -/
noncomputable def btwYbar (y : ∀ i, τ i → ℝ) : N → ℝ :=
  fun i => (∑ t, y i t) / Fintype.card (τ i)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] [Fintype N] [DecidableEq k] in
/-- Hansen, **(17.41)**, p. 617: if `Yᵢₜ = Xᵢₜ'β + eᵢₜ`, then `Ȳᵢ = X̄ᵢ'β + ēᵢ` (with
`eᵢₜ = uᵢ + εᵢₜ`, `ēᵢ = uᵢ + ε̄ᵢ`; Basics' `eq_17_20`). -/
theorem eq_17_41 (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (e : (Σ i, τ i) → ℝ) :
    btwYbar (fun i t => X i t ⬝ᵥ β + e ⟨i, t⟩) =
      btwXbar X *ᵥ β + btwYbar (fun i t => e ⟨i, t⟩) := by
  ext i
  simp only [btwYbar, btwXbar, Pi.add_apply, Matrix.mulVec, dotProduct, of_apply,
    Finset.sum_add_distrib, add_div, Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'diag(w)X̄ = Σᵢ wᵢX̄ᵢX̄ᵢ'`. -/
theorem btw_gram (X : ∀ i, Matrix (τ i) k ℝ) (w : N → ℝ) :
    (btwXbar X)ᵀ * diagonal w * btwXbar X =
      ∑ i, w i • vecMulVec (btwXbar X i) (btwXbar X i) := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'X̄ = ΣᵢX̄ᵢX̄ᵢ'`. -/
theorem btw_gram_one (X : ∀ i, Matrix (τ i) k ℝ) :
    (btwXbar X)ᵀ * btwXbar X = ∑ i, vecMulVec (btwXbar X i) (btwXbar X i) := by
  classical
  have h := btw_gram X fun _ => 1
  rwa [diagonal_one, Matrix.mul_one, Finset.sum_congr rfl fun i _ => one_smul ℝ _] at h

omit [∀ i, DecidableEq (τ i)] [DecidableEq k] [Fintype k] in
/-- `X̄'diag(w)Ȳ = ΣᵢwᵢX̄ᵢȲᵢ`. -/
theorem btw_cross (X : ∀ i, Matrix (τ i) k ℝ) (w : N → ℝ) (v : N → ℝ) :
    ((btwXbar X)ᵀ * diagonal w) *ᵥ v = ∑ i, (w i * v i) • btwXbar X i := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, transpose_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, §17.14, p. 617: the between estimator, least squares on the `N` individual means. -/
noncomputable def btwBE (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : k → ℝ :=
  olsCoef (btwXbar X) (btwYbar y)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 617: `β̂_be = (ΣX̄ᵢX̄ᵢ')⁻¹ΣX̄ᵢȲᵢ`. -/
theorem btw_be_eq (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    btwBE X y = (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *ᵥ
      ∑ i, btwYbar y i • btwXbar X i := by
  classical
  have h := btw_cross X (fun _ => 1) (btwYbar y)
  rw [diagonal_one, Matrix.mul_one] at h
  rw [btwBE, olsCoef, btw_gram_one, h]
  simp only [one_mul]

/-- Hansen, §17.14, p. 617: the observation-level between estimator
`β̃_be = (ΣTᵢX̄ᵢX̄ᵢ')⁻¹ΣTᵢX̄ᵢȲᵢ`. -/
noncomputable def btwBEw (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : k → ℝ :=
  (∑ i, (Fintype.card (τ i) : ℝ) • vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *ᵥ
    ∑ i, ((Fintype.card (τ i) : ℝ) * btwYbar y i) • btwXbar X i

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 617: least squares of `Ȳᵢ` on `X̄ᵢ` at the level of observations (each
individual mean repeated `Tᵢ` times, `ΣᵢΣ_{t ∈ Sᵢ}X̄ᵢX̄ᵢ'`) is `β̃_be`. -/
theorem btw_obs (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    olsCoef (pnlStack fun i => (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a :
      Matrix (τ i) k ℝ))
      (pnlStackV fun i _ => btwYbar y i) = btwBEw X y := by
  have e1 : ∀ i, (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ)ᵀ *
      (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ) =
      (Fintype.card (τ i) : ℝ) • vecMulVec (btwXbar X i) (btwXbar X i) := fun i => by
    ext a b
    simp [Matrix.mul_apply, vecMulVec_apply]
  have e2 : ∀ i, (Matrix.of fun (_ : τ i) (a : k) => btwXbar X i a : Matrix (τ i) k ℝ)ᵀ *ᵥ
      (fun _ => btwYbar y i) = ((Fintype.card (τ i) : ℝ) * btwYbar y i) • btwXbar X i :=
    fun i => by
      ext a
      simp only [Matrix.mulVec, dotProduct, transpose_apply, of_apply, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
      ring
  rw [olsCoef, pnl_stack_gram, pnl_stack_mulVec, btwBEw]
  simp only [e1, e2]

omit [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 618: `β̃_be` is weighted least squares on the individual means with
weights `Tᵢ` (Hayashi's GLS with `V = diag(Tᵢ⁻¹)`). -/
theorem btw_wls [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    glsCoef (btwXbar X) (diagonal fun i => (Fintype.card (τ i) : ℝ)⁻¹) (btwYbar y) =
      btwBEw X y := by
  have hinv : (diagonal fun i => (Fintype.card (τ i) : ℝ)⁻¹)⁻¹ =
      diagonal fun i => (Fintype.card (τ i) : ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [glsCoef, hinv, btw_gram, btw_cross, btwBEw]

omit [∀ i, DecidableEq (τ i)] [DecidableEq N] in
/-- Hansen, §17.14, p. 618: in a balanced panel (`Tᵢ = T` for all `i`), `β̃_be = β̂_be`. -/
theorem btw_balanced {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (hT0 : T ≠ 0)
    (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : btwBEw X y = btwBE X y := by
  have h := gm_inv_smul_mulVec (c := (T : ℝ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.2 hT0))
    (∑ i, vecMulVec (btwXbar X i) (btwXbar X i)) (∑ i, btwYbar y i • btwXbar X i)
  rw [inv_inv, Finset.smul_sum, Finset.smul_sum] at h
  rw [btw_be_eq, ← h, btwBEw]
  simp only [hT, smul_smul]

/-! ### Variance under random effects -/

/-- The `N × n` averaging matrix `(D'D)⁻¹D'`: `(D̄e)ᵢ = Tᵢ⁻¹Σₜeᵢₜ = ēᵢ`. -/
noncomputable def btwDbar (N : Type*) (τ : N → Type*) [DecidableEq N] [∀ i, Fintype (τ i)] :
    Matrix N (Σ i, τ i) ℝ :=
  Matrix.of fun i c => if c.1 = i then (Fintype.card (τ i) : ℝ)⁻¹ else 0

omit [∀ i, DecidableEq (τ i)] in
/-- `D̄e` is the vector of individual means `ēᵢ`. -/
theorem btw_Dbar_mulVec (e : (Σ i, τ i) → ℝ) :
    btwDbar N τ *ᵥ e = btwYbar (fun i t => e ⟨i, t⟩) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, btwDbar, of_apply, Fintype.sum_sigma, ite_mul,
    zero_mul, btwYbar]
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
    (by simp)]
  simp only [↓reduceIte, ← Finset.mul_sum, div_eq_inv_mul]

/-- `D̄ diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²} D̄' = diag(σ_u² + σ_ε²/Tᵢ)`. -/
theorem btw_Dbar_cov [∀ i, Nonempty (τ i)] (σu2 σε2 : ℝ) :
    btwDbar N τ * blockDiagonal' (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) _ ℝ)) *
      (btwDbar N τ)ᵀ =
      diagonal fun i => σu2 + σε2 / Fintype.card (τ i) := by
  have hrow : ∀ (i : N) (c : Σ i, τ i), (btwDbar N τ * blockDiagonal'
      (fun i => σu2 • onesMat (τ i) + σε2 • (1 : Matrix (τ i) _ ℝ)) :
        Matrix N (Σ i, τ i) ℝ) i c =
      if c.1 = i then (Fintype.card (τ i) : ℝ)⁻¹ * (σu2 * Fintype.card (τ i) + σε2) else 0 := by
    intro i ⟨j, s⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [btwDbar, of_apply, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun j' _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
      (by simp)]
    simp only [↓reduceIte, ← Finset.mul_sum]
    by_cases h : j = i
    · subst h
      simp only [blockDiagonal'_apply_eq, Matrix.add_apply, Matrix.smul_apply, onesMat,
        of_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    · rw [Finset.sum_eq_zero fun t _ => blockDiagonal'_apply_ne _ t s (Ne.symm h)]
      simp [h]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  simp only [hrow]
  simp only [transpose_apply, btwDbar, of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun j' _ hj => Finset.sum_eq_zero fun t _ => by simp [hj])
    (by simp)]
  have hc : (Fintype.card (τ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, diagonal_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · simp [h]

omit [Fintype N] in
/-- Hansen, §17.14, p. 618: under Assumption 17.1 (`var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}`, as
`rnd_cov` derives from uncorrelated `u`, `ε`), the individual-mean errors `ēᵢ = uᵢ + ε̄ᵢ` are
uncorrelated with variances `σᵢ² = σ_u² + σ_ε²/Tᵢ`. -/
theorem btw_var_ebar [Finite N] [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    varMat P (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩)) =
      diagonal fun i => σu2 + σε2 / Fintype.card (τ i) := by
  have := Fintype.ofFinite N
  have h := moments_varMat_affine hL 0 (btwDbar N τ)
  simp only [zero_add, btw_Dbar_mulVec] at h
  rw [h, hV, btw_Dbar_cov]

omit [Fintype N] [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- The individual-mean errors have finite second moments and mean zero. -/
theorem btw_ebar_moments [Finite N] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) :
    (∀ i, MemLp (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩) i) 2 P) ∧
      ∀ i, ∫ ω, btwYbar (fun i t => e ω ⟨i, t⟩) i ∂P = 0 := by
  classical
  have := Fintype.ofFinite N
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [← btw_Dbar_mulVec, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun d _ => (hL d).const_mul _
  · have h := moments_meanVec_affine (fun d => (hL d).integrable one_le_two) 0 (btwDbar N τ)
    rw [show meanVec P e = 0 from funext h0, Matrix.mulVec_zero, add_zero] at h
    have := congrFun h i
    simpa [meanVec, btw_Dbar_mulVec] using this

/-- Hansen, §17.14, p. 618: under random effects the between estimator is unbiased and
`V_be = var(β̂_be|X) = (ΣX̄ᵢX̄ᵢ')⁻¹(ΣX̄ᵢX̄ᵢ'σᵢ²)(ΣX̄ᵢX̄ᵢ')⁻¹`, `σᵢ² = σ_u² + σ_ε²/Tᵢ`. -/
theorem btw_var [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (β : k → ℝ)
    {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    meanVec P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) = β ∧
    varMat P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) =
      (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ *
        (∑ i, (σu2 + σε2 / Fintype.card (τ i)) • vecMulVec (btwXbar X i) (btwXbar X i)) *
        (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ := by
  obtain ⟨hLb, h0b⟩ := btw_ebar_moments hL h0
  have hm : ∀ ω, btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) =
      olsCoef (btwXbar X) (btwXbar X *ᵥ β + btwYbar (fun i t => e ω ⟨i, t⟩)) := fun ω => by
    rw [btwBE, eq_17_41]
  simp only [hm]
  refine ⟨prop_1_1_a _ hX β (fun i => (hLb i).integrable one_le_two) h0b, ?_⟩
  have hG : ((btwXbar X)ᵀ * btwXbar X)⁻¹ᵀ = ((btwXbar X)ᵀ * btwXbar X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine _ hX, moments_varMat_affine hLb, btw_var_ebar hL hV, transpose_mul,
    transpose_transpose, hG, ← btw_gram, ← btw_gram_one]
  simp only [Matrix.mul_assoc]

/-- Hansen, §17.14, p. 618: in a balanced panel (`Tᵢ = T`),
`V_be = (ΣX̄ᵢX̄ᵢ')⁻¹(σ_u² + σ_ε²/T)`. -/
theorem btw_var_balanced [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (β : k → ℝ) {e : Ω → (Σ i, τ i) → ℝ}
    (hL : ∀ c, MemLp (fun ω => e ω c) 2 P) (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ}
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    varMat P (fun ω => btwBE X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩)) =
      (σu2 + σε2 / T) • (∑ i, vecMulVec (btwXbar X i) (btwXbar X i))⁻¹ := by
  rw [(btw_var X hX β hL h0 hV).2]
  simp only [hT, ← Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [← btw_gram_one, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul]

/-- Hansen, §17.14, p. 618: the harmonic mean `T̄ = N/ΣᵢTᵢ⁻¹` of the `Tᵢ`. -/
noncomputable def btwTbar (N : Type*) [Fintype N] (τ : N → Type*) [∀ i, Fintype (τ i)] : ℝ :=
  Fintype.card N / ∑ i, (Fintype.card (τ i) : ℝ)⁻¹

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, §17.14, p. 618: `σ_b² = N⁻¹Σᵢσᵢ² = σ_u² + σ_ε²/T̄`. -/
theorem btw_sigma_b [Nonempty N] (σu2 σε2 : ℝ) :
    (∑ i, (σu2 + σε2 / Fintype.card (τ i))) / Fintype.card N = σu2 + σε2 / btwTbar N τ := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [btwTbar, div_div_eq_mul_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hN]
  simp only [div_eq_mul_inv, ← Finset.mul_sum]

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, p. 618: in a balanced panel the harmonic mean is `T̄ = T`. -/
theorem btw_Tbar_balanced [Nonempty N] {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T)
    (hT0 : T ≠ 0) : btwTbar N τ = T := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT' : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT0
  simp only [btwTbar, hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Hansen, **(17.42)**, p. 618: `σ̂_b² = (N − k)⁻¹Σᵢêᵢ²`, `êᵢ = Ȳᵢ − X̄ᵢ'β̂_be`, Hayashi's `s²`
of the between regression. -/
noncomputable def btwS2b (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) : ℝ :=
  olsS2 (btwXbar X) (btwYbar y)

omit [DecidableEq N] [∀ i, DecidableEq (τ i)] in
/-- Hansen, **(17.42)**, p. 618: `σ̂_b² = Σᵢ(Ȳᵢ − X̄ᵢ'β̂_be)²/(N − k)`. -/
theorem eq_17_42 (X : ∀ i, Matrix (τ i) k ℝ) (y : ∀ i, τ i → ℝ) :
    btwS2b X y = (∑ i, (btwYbar y i - btwXbar X i ⬝ᵥ btwBE X y) ^ 2) /
      ((Fintype.card N : ℝ) - Fintype.card k) := by
  simp only [btwS2b, olsS2, olsResid, dotProduct, Pi.sub_apply, sq, btwBE]
  rfl

/-- Hansen, **(17.43)**, p. 618: `σ̂_u² = σ̂_b² − σ̂_ε²/T̄`. -/
noncomputable def btwS2u (s2b s2ε Tbar : ℝ) : ℝ := s2b - s2ε / Tbar

/-- Hansen, **(17.44)**, p. 618: the constrained estimator `σ̂_u² = max[0, σ̂_b² − σ̂_ε²/T̄]`. -/
noncomputable def btwS2uPos (s2b s2ε Tbar : ℝ) : ℝ := max 0 (s2b - s2ε / Tbar)

/-- Hansen, **(17.44)**, p. 618: the constrained estimator is nonnegative, equals (17.43) when
(17.43) is nonnegative and `0` otherwise. -/
theorem eq_17_44 (s2b s2ε Tbar : ℝ) :
    0 ≤ btwS2uPos s2b s2ε Tbar ∧
      (0 ≤ btwS2u s2b s2ε Tbar → btwS2uPos s2b s2ε Tbar = btwS2u s2b s2ε Tbar) ∧
      (btwS2u s2b s2ε Tbar < 0 → btwS2uPos s2b s2ε Tbar = 0) :=
  ⟨le_max_left _ _, fun h => max_eq_right h, fun h => max_eq_left h.le⟩

/-- Hansen, §17.14, p. 618: in a balanced panel under random effects (`σ_ε² > 0`,
`σ_u² ≥ 0`) and `N > k`, `σ̂_b²` (17.42) is unbiased for `σ_b² = σ_u² + σ_ε²/T` (Hayashi's
Proposition 1.2 applied to the between regression). -/
theorem btw_s2b_unbiased [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (hT : ∀ i, Fintype.card (τ i) = T) (hT0 : T ≠ 0) (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : ((btwXbar X)ᵀ * btwXbar X).det ≠ 0) (hNk : Fintype.card k < Fintype.card N)
    (β : k → ℝ) {e : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => e ω c) 2 P)
    (h0 : ∀ c, ∫ ω, e ω c ∂P = 0) {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2)
    (hV : varMat P e = blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1) :
    ∫ ω, btwS2b X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) ∂P = σu2 + σε2 / T := by
  obtain ⟨hLb, h0b⟩ := btw_ebar_moments hL h0
  have hpos : 0 < σu2 + σε2 / T :=
    add_pos_of_nonneg_of_pos hu (div_pos hε (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT0)))
  have hEM : ErrorMoments N P (fun ω => btwYbar (fun i t => e ω ⟨i, t⟩)) (σu2 + σε2 / T) 1 :=
    { memLp := hLb
      mean_zero := h0b
      var_eq := by
        rw [btw_var_ebar hL hV]
        simp only [hT]
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      σ2_pos := hpos
      posDef := PosDef.one }
  have hm : ∀ ω, btwS2b X (fun i t => X i t ⬝ᵥ β + e ω ⟨i, t⟩) =
      olsS2 (btwXbar X) (btwXbar X *ᵥ β + btwYbar (fun i t => e ω ⟨i, t⟩)) := fun ω => by
    rw [btwS2b, eq_17_41]
  simp only [hm]
  exact prop_1_2 _ hX β hEM hNk

omit [Fintype k] [DecidableEq k] in
/-- Non-vacuity of `btw_var`, `btw_var_balanced`, `btw_s2b_unbiased`: for `σ_u² ≥ 0`,
`σ_ε² > 0` the Gaussian error `e ~ N(0, σ_ε²·diag{Ωᵢ})` (`rnd_instance`) has finite second
moments, mean zero and `var e = diag{1ᵢ1ᵢ'σ_u² + Iᵢσ_ε²}`. -/
theorem btw_instance {σu2 σε2 : ℝ} (hu : 0 ≤ σu2) (hε : 0 < σε2) :
    (∀ c, MemLp (fun x : EuclideanSpace ℝ (Σ i, τ i) => x c) 2
      (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)))) ∧
    (∀ c, ∫ x : EuclideanSpace ℝ (Σ i, τ i), x c ∂(multivariateGaussian 0
      (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2))) = 0) ∧
    varMat (multivariateGaussian 0 (σε2 • blockDiagonal' fun i => rndOmega (τ i) (σu2 / σε2)))
      (fun x : EuclideanSpace ℝ (Σ i, τ i) => fun c => x c) =
      blockDiagonal' fun i => σu2 • onesMat (τ i) + σε2 • 1 := by
  have h := rnd_instance (τ := τ) hε (div_nonneg hu hε.le)
  refine ⟨h.memLp, h.mean_zero, ?_⟩
  rw [h.var_eq, ← blockDiagonal'_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, rndOmega, smul_add, smul_smul, mul_div_cancel₀ _ hε.ne', add_comm]

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# GMM view of fixed effects, two-way effects, time-invariant regressors

Hansen, *Econometrics* (2022), §17.18, pp. 621–622, §17.27, pp. 629–631, §§17.32–17.33,
pp. 635–637, and Exercise 17.14.

Proved:
* §17.18: in a balanced panel with the block instrument matrix `𝒳ᵢ = diag(Ẋᵢ₁', …, Ẋᵢ_T')`
  (17.53) (`tivZ`), `Ẋ = 𝒳S` for a selector `S` (`tiv_Z_mul_S`), so `Ẋ` lies in the column
  space of the instruments and 2SLS of `Ẏ` on `Ẋ` with instruments `𝒳` is least squares
  (`tiv_tsls_col`, via Hayashi's `tsls_predetermined` and Hansen's `est_fitted_eq`), i.e. the
  fixed-effects estimator (`eq_17_53`); `𝒳'𝒳` is block diagonal with blocks `ΣᵢẊᵢₜẊᵢₜ'`
  (`tiv_ZZ`); non-vacuity (`tiv_instance`);
* §17.27: the two-way within transformation `Ÿᵢₜ = Yᵢₜ − Ȳᵢ − Ỹₜ + Ȳ` (17.65) (`tivTW`)
  eliminates `vₜ` and `uᵢ` (`eq_17_65`) and gives (17.66) `Ÿᵢₜ = Ẍᵢₜ'β + ε̈ᵢₜ` (`eq_17_66`);
* §17.32: for time-invariant `Zᵢ = 1ᵢZᵢ'` (`Z = DZ₀`), `Ẋ'Z = 0` (`tiv_Xdot_Z`), and the IV
  estimator of `Y = Xβ + Zγ + u + ε` with instruments `(Ẋ, G)` (`G = DG₀` time-invariant) is
  `(β̂_fe, γ̂)` with `γ̂` the IV estimator of the stacked fixed effects `û` (17.51) on `Z` with
  instrument `G` (`tiv_iv`, Hansen's (17.78)–(17.79) argument); with `G = Z` this is the
  two-step estimator `γ̂ = (Z'Z)⁻¹Z'û` (`tiv_two_step`, Hausman–Taylor 1981; non-vacuity
  `tiv_two_step_instance`);
* §17.33 and **Exercise 17.14**: in the just-identified Hausman–Taylor model (`k₁ = ℓ₂`) the
  2SLS estimator with instruments `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` gives `(β̂₁, β̂₂) = β̂_fe` and `(γ̂₁, γ̂₂)`
  the IV = 2SLS estimator of `û` on `(Z₁, Z₂)` with instruments `(Z₁, X̄₁)` (`exercise_17_14`;
  the hypotheses are nonsingularity of `ΣXᵢ'MᵢXᵢ`, `G'Z` and `G'G`, `G = (Z₁, X̄₁)`);
* §17.33, p. 637: with `Ωᵢ^{-1/2} = Mᵢ + ρᵢPᵢ` (17.47), `Z̃ᵢ = ρᵢZᵢ`, `(Ẋᵢ)~ = Ẋᵢ` and
  `X̃ᵢ = Xᵢ − (1 − ρᵢ)PᵢXᵢ` (`tiv_ht_trans`).

The instruments of Exercise 17.14 are listed as `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` rather than Hansen's
`(Ẋ₁, Ẋ₂, X̄₁, Z₁)`; the IV estimator does not depend on the order of the instruments. The
regression of `û` is at the level of observations (each `ûᵢ` repeated `Tᵢ` times, as in
(17.79)); in a balanced panel this is the individual-level regression.
-/

namespace Hansen.PanelData

open Matrix Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS Hayashi.PanelData
  Hayashi.SingleEquationGMM Hansen.InstrumentalVariables

variable {N : Type*} [Fintype N] [DecidableEq N] {k : Type*} [Fintype k] [DecidableEq k]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### GMM interpretation of fixed effects (§17.18) -/

/-- Hansen, **(17.53)**, p. 621: the stacked instrument matrix with rows
`𝒳ᵢₜ = (0, …, Ẋᵢₜ', …, 0)` (the `t`-th block of `T` blocks of length `k`). -/
def tivZ (Xd : Matrix (Σ _ : N, ι) k ℝ) : Matrix (Σ _ : N, ι) (ι × k) ℝ :=
  Matrix.of fun c p => if c.2 = p.1 then Xd c p.2 else 0

/-- The selector `S` (`kT × k`) summing the `T` blocks. -/
def tivS (ι k : Type*) [DecidableEq k] : Matrix (ι × k) k ℝ :=
  Matrix.of fun p b => if p.2 = b then 1 else 0

omit [Fintype N] [DecidableEq N] in
/-- `Ẋ = 𝒳S`: the regressors lie in the column space of the instruments. -/
theorem tiv_Z_mul_S (Xd : Matrix (Σ _ : N, ι) k ℝ) : tivZ Xd * tivS ι k = Xd := by
  ext c b
  simp only [Matrix.mul_apply, tivZ, tivS, of_apply, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single c.2 (fun s _ hs => Finset.sum_eq_zero fun a _ => by
    simp [Ne.symm hs]) (by simp)]
  simp

omit [DecidableEq N] [Fintype k] [DecidableEq k] in
/-- Hansen, p. 621: `𝒳'𝒳` is block diagonal with blocks `ΣᵢẊᵢₜẊᵢₜ'`. -/
theorem tiv_ZZ (Xd : Matrix (Σ _ : N, ι) k ℝ) (p q : ι × k) :
    ((tivZ Xd)ᵀ * tivZ Xd) p q =
      if p.1 = q.1 then ∑ i, Xd ⟨i, p.1⟩ p.2 * Xd ⟨i, p.1⟩ q.2 else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, tivZ, of_apply, Fintype.sum_sigma, ite_mul,
    zero_mul, mul_ite, mul_zero]
  by_cases h : p.1 = q.1
  · simp only [h, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single q.1 (fun s _ hs => by simp [hs]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s = p.1
    · subst h1
      simp [h]
    · simp [h1]

omit [Fintype k] [DecidableEq k] in
/-- If `X = ZS` (the regressors are in the column space of the instruments) and `Z'Z` is
nonsingular, 2SLS is least squares: `P_ZX = X` (Hayashi's `tsls_predetermined`) and
`β̂_2sls = (X̂'X̂)⁻¹X̂'Y` (Hansen's `est_fitted_eq`). -/
theorem tiv_tsls_col {m l : Type*} [Fintype m] [Fintype l] [DecidableEq l] [Fintype k]
    [DecidableEq k] (Z : Matrix m l ℝ) (S : Matrix l k ℝ) (hZ : (Zᵀ * Z).det ≠ 0)
    (y : m → ℝ) : tslsData Z (Z * S) y = olsCoef (Z * S) y := by
  rw [← (est_fitted_eq Z (Z * S) y hZ).2.2, tsls_predetermined Z hZ S]

omit [DecidableEq N] in
/-- Hansen, §17.18, pp. 621–622: in a balanced panel, 2SLS of `Ẏ` on `Ẋ` with the block
instruments (17.53) (one moment equation per period) equals the fixed-effects estimator; the
`kT` moment conditions add nothing. -/
theorem eq_17_53 [Nonempty ι] (X : N → Matrix ι k ℝ) (y : N → ι → ℝ)
    (hZ : ((tivZ (pnlStack fun i => withinQ ι * X i))ᵀ *
      tivZ (pnlStack fun i => withinQ ι * X i)).det ≠ 0) :
    tslsData (tivZ (pnlStack fun i => withinQ ι * X i)) (pnlStack fun i => withinQ ι * X i)
      (pnlStackV fun i => withinQ ι *ᵥ y i) = pnlFE X y := by
  have h := tiv_tsls_col _ (tivS ι k) hZ (pnlStackV fun i => withinQ ι *ᵥ y i)
  rw [tiv_Z_mul_S] at h
  rw [h, pnl_fe_eq_ols (τ := fun _ => ι)]

/-- The instance regressor `Xₜ = t`, `t = 0, 1`. -/
def tivX0 : Unit → Matrix (Fin 2) Unit ℝ := fun _ => Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `eq_17_53`: one individual, `T = 2`, `Xₜ = t`: `Ẋ = (−1/2, 1/2)` and
`𝒳'𝒳 = diag(1/4, 1/4)` is nonsingular. -/
theorem tiv_instance :
    ((tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i))ᵀ *
      tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i)).det ≠ 0 := by
  have hX : ∀ (i : Unit) (t : Fin 2) (a : Unit), (withinQ (Fin 2) * tivX0 i) t a =
      (t : ℕ) - 1 / 2 := fun i t a => by
    fin_cases t <;> simp [tivX0, Matrix.mul_apply, within_Q_apply, Fin.sum_univ_two]
  have hD : (tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i))ᵀ *
      tivZ (pnlStack fun i => withinQ (Fin 2) * tivX0 i) =
      diagonal fun _ => (1 / 4 : ℝ) := by
    ext p q
    rw [tiv_ZZ]
    obtain ⟨s, a⟩ := p
    obtain ⟨s', b⟩ := q
    by_cases h : s = s'
    · subst h
      simp only [↓reduceIte, pnlStack, of_apply, hX, diagonal_apply_eq]
      fin_cases s <;> norm_num
    · simp [h]
  rw [hD, det_diagonal]
  norm_num

/-! ### Two-way error components (§17.27) -/

/-- Hansen, **(17.65)**, p. 630: the balanced two-way within transformation
`Ÿᵢₜ = Yᵢₜ − Ȳᵢ − Ỹₜ + Ȳ`. -/
noncomputable def tivTW (Y : N → ι → ℝ) : N → ι → ℝ := fun i t =>
  Y i t - (∑ s, Y i s) / Fintype.card ι - (∑ j, Y j t) / Fintype.card N +
    (∑ j, ∑ s, Y j s) / (Fintype.card N * Fintype.card ι)

omit [DecidableEq N] [Fintype k] [DecidableEq k] [DecidableEq ι] in
/-- The two-way within transformation is additive. -/
theorem tiv_TW_add (Y Y' : N → ι → ℝ) :
    tivTW (fun i t => Y i t + Y' i t) = fun i t => tivTW Y i t + tivTW Y' i t := by
  funext i t
  simp only [tivTW, Finset.sum_add_distrib]
  ring

omit [DecidableEq N] [Fintype k] [DecidableEq k] [DecidableEq ι] in
/-- Hansen, **(17.65)**, p. 630: if `Yᵢₜ = vₜ + uᵢ + εᵢₜ` then `Ÿᵢₜ = ε̈ᵢₜ`: the two-way
transformation eliminates both the time effects `vₜ` and the individual effects `uᵢ`. -/
theorem eq_17_65 [Nonempty N] [Nonempty ι] (v : ι → ℝ) (u : N → ℝ) (ε : N → ι → ℝ) :
    tivTW (fun i t => v t + u i + ε i t) = tivTW ε := by
  have hN : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  funext i t
  simp only [tivTW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  rw [← Finset.mul_sum]
  ring

omit [DecidableEq N] [DecidableEq k] [DecidableEq ι] in
/-- Hansen, **(17.66)**, p. 630: applied to the two-way model (17.63)
`Yᵢₜ = Xᵢₜ'β + vₜ + uᵢ + εᵢₜ`, the transformation gives `Ÿᵢₜ = Ẍᵢₜ'β + ε̈ᵢₜ`, invariant to
`vₜ` and `uᵢ`. -/
theorem eq_17_66 [Nonempty N] [Nonempty ι] (X : N → ι → k → ℝ) (β : k → ℝ) (v : ι → ℝ)
    (u : N → ℝ) (ε : N → ι → ℝ) :
    tivTW (fun i t => X i t ⬝ᵥ β + v t + u i + ε i t) =
      fun i t => (fun a => tivTW (fun j s => X j s a) i t) ⬝ᵥ β + tivTW ε i t := by
  have e : (fun i t => X i t ⬝ᵥ β + v t + u i + ε i t) =
      fun i t => X i t ⬝ᵥ β + (v t + u i + ε i t) := by
    funext i t; ring
  rw [e, tiv_TW_add, eq_17_65]
  funext i t
  congr 1
  simp only [tivTW, dotProduct, Finset.sum_div, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  · congr 1
    · congr 1
      exact Finset.sum_comm
    · exact Finset.sum_comm
  · refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
    exact Finset.sum_comm

/-! ### Time-invariant regressors (§17.32) -/

variable {τ : N → Type*} [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)]
  {l : Type*} [Fintype l] [DecidableEq l]

omit [DecidableEq k] [DecidableEq ι] [Fintype k] [Fintype l] [DecidableEq l] in
/-- Hansen, p. 636: `Ẋᵢ'1ᵢ = 0`, so `Ẋ'D = 0` and `Ẋ'Z = 0` for every time-invariant
`Z = DZ₀` (`Zᵢ = 1ᵢZᵢ'`). -/
theorem tiv_Xdot_Z [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 : Matrix N l ℝ) :
    (pnlStack fun i => withinQ (τ i) * X i)ᵀ * (pnlD N τ * Z0) = 0 := by
  have hD : (pnlStack fun i => withinQ (τ i) * X i)ᵀ * pnlD N τ = 0 := by
    ext a j
    simp only [Matrix.mul_apply, transpose_apply, pnlStack, pnlD, of_apply, Fintype.sum_sigma,
      mul_ite, mul_one, mul_zero, Matrix.zero_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun t _ => by simp [hi])
      (by simp)]
    simp only [↓reduceIte]
    have h0 : ∀ t, ((fun _ => (1 : ℝ)) ᵥ* withinQ (τ j)) t = 0 := fun t =>
      congrFun (within_vecMul_Q_one (ι := τ j)) t
    calc ∑ x, ∑ y, withinQ (τ j) x y * X j y a = ∑ y, ∑ x, withinQ (τ j) x y * X j y a :=
          Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun r _ => by
          rw [← Finset.sum_mul]
          have := h0 r
          simp only [Matrix.vecMul, dotProduct, one_mul] at this
          rw [this, zero_mul]
  rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]

omit [DecidableEq k] [DecidableEq ι] [DecidableEq N] [Fintype k] in
/-- `Ẋ'X = ΣᵢXᵢ'MᵢXᵢ`. -/
theorem tiv_Xdot_X (X : ∀ i, Matrix (τ i) k ℝ) :
    (pnlStack fun i => withinQ (τ i) * X i)ᵀ * pnlStack X = ∑ i, (X i)ᵀ * withinQ (τ i) * X i := by
  rw [pnl_stack_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_mul, within_Q_transpose]

omit [DecidableEq k] [DecidableEq ι] [Fintype k] [Fintype l] [DecidableEq l]
  [∀ i, DecidableEq (τ i)] in
/-- `D'(stacked v) = (Σₜvᵢₜ)ᵢ`. -/
theorem tiv_Dt_mulVec (v : ∀ i, τ i → ℝ) :
    (pnlD N τ)ᵀ *ᵥ pnlStackV v = fun j => ∑ t, v j t := by
  ext j
  simp only [Matrix.mulVec, dotProduct, transpose_apply, pnlD, of_apply, Fintype.sum_sigma,
    ite_mul, one_mul, zero_mul, pnlStackV]
  rw [Finset.sum_eq_single j (fun i _ hi => Finset.sum_eq_zero fun t _ => by simp [hi])
    (by simp)]
  simp

omit [DecidableEq ι] in
/-- Hansen, §17.32, pp. 635–636, and (17.78)–(17.79): in `Y = Xβ + Zγ + u + ε` with
time-invariant regressors `Z = DZ₀` and time-invariant instruments `G = DG₀`, the IV
estimator with instruments `(Ẋ, G)` is `(β̂_fe, γ̂)`, where `γ̂ = (G'Z)⁻¹G'û` is the IV
estimator of the stacked estimated fixed effects `ûᵢ = Ȳᵢ − X̄ᵢ'β̂_fe` (17.51) on `Z` with
instrument `G`. (17.78) reduces to `Ẋ'(Y − Xβ) = 0` because `Ẋ'Z = 0`, and in (17.79)
`G'(Y − Xβ̂_fe) = G'û`. -/
theorem tiv_iv [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 G0 : Matrix N l ℝ)
    (y : ∀ i, τ i → ℝ) (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hGZ : ((pnlD N τ * G0)ᵀ * (pnlD N τ * Z0)).det ≠ 0) :
    ivData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * G0))
      (fromCols (pnlStack X) (pnlD N τ * Z0)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (ivData (pnlD N τ * G0) (pnlD N τ * Z0)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) := by
  set Xd := pnlStack fun i => withinQ (τ i) * X i with hXd
  set Gm := pnlD N τ * G0
  set Zm := pnlD N τ * Z0
  set b := pnlFE X y with hb
  set uh := pnlStackV fun i (_ : τ i) => (∑ t, (y i t - X i t ⬝ᵥ b)) / Fintype.card (τ i)
  set g := ivData Gm Zm uh with hg
  set W := fromCols Xd Gm
  set R := fromCols (pnlStack X) Zm
  have hXZ : Xdᵀ * Zm = 0 := tiv_Xdot_Z X Z0
  have hWR : Wᵀ * R = fromBlocks (∑ i, (X i)ᵀ * withinQ (τ i) * X i) 0 (Gmᵀ * pnlStack X)
      (Gmᵀ * Zm) := by
    rw [transpose_fromCols, fromRows_mul_fromCols, hXZ, tiv_Xdot_X]
  have hdet : (Wᵀ * R).det ≠ 0 := by
    rw [hWR, det_fromBlocks_zero₁₂]
    exact mul_ne_zero hA hGZ
  -- the normal equations `W'(Y − Rθ) = 0`
  have hDu : (pnlD N τ)ᵀ *ᵥ (pnlStackV y - pnlStack X *ᵥ b) = (pnlD N τ)ᵀ *ᵥ uh := by
    have e : pnlStackV y - pnlStack X *ᵥ b = pnlStackV fun i t => y i t - X i t ⬝ᵥ b := by
      ext c
      rfl
    rw [e, tiv_Dt_mulVec, tiv_Dt_mulVec]
    funext j
    have hc : (Fintype.card (τ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hc]
  have hn1 : Xdᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    rw [fromCols_mulVec_sumElim, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hXZ, Matrix.zero_mulVec, add_zero, tiv_Xdot_X, hXd,
      pnl_stack_mulVec, hb, pnlFE, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
    have : ∀ i, (withinQ (τ i) * X i)ᵀ *ᵥ y i = (X i)ᵀ *ᵥ (withinQ (τ i) *ᵥ y i) := fun i => by
      rw [transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec]
    simp only [this, sub_self]
  have hn2 : Gmᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    have hGt : Gmᵀ = G0ᵀ * (pnlD N τ)ᵀ := transpose_mul _ _
    have e1 : Gmᵀ *ᵥ (pnlStackV y - pnlStack X *ᵥ b) = Gmᵀ *ᵥ uh := by
      rw [hGt, ← Matrix.mulVec_mulVec, hDu, Matrix.mulVec_mulVec]
    rw [fromCols_mulVec_sumElim, ← sub_sub, Matrix.mulVec_sub, e1, Matrix.mulVec_mulVec g, hg,
      ivData, Matrix.mulVec_mulVec (Gmᵀ *ᵥ uh),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hGZ), Matrix.one_mulVec, sub_self]
  have hres : Wᵀ *ᵥ (pnlStackV y - R *ᵥ Sum.elim b g) = 0 := by
    rw [transpose_fromCols, fromRows_mulVec, hn1, hn2]
    ext (a | a) <;> rfl
  have hWy : Wᵀ *ᵥ pnlStackV y = (Wᵀ * R) *ᵥ Sum.elim b g := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hres
    rw [hres, Matrix.mulVec_mulVec]
  rw [ivData, hWy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec]

omit [DecidableEq ι] in
/-- Hansen, §17.32, p. 636 (Hausman and Taylor, 1981): with exogenous time-invariant
regressors (`G = Z`), the IV estimator with instruments `(Ẋ, Z)` is the two-step estimator:
`β̂ = β̂_fe` and `γ̂ = (Z'Z)⁻¹Z'û`, least squares of the estimated fixed effects on `Z`. -/
theorem tiv_two_step [∀ i, Nonempty (τ i)] (X : ∀ i, Matrix (τ i) k ℝ) (Z0 : Matrix N l ℝ)
    (y : ∀ i, τ i → ℝ) (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hZ : ((pnlD N τ * Z0)ᵀ * (pnlD N τ * Z0)).det ≠ 0) :
    ivData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * Z0))
      (fromCols (pnlStack X) (pnlD N τ * Z0)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (olsCoef (pnlD N τ * Z0)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) :=
  tiv_iv X Z0 Z0 y hA hZ

/-- The instance regressor `Xₜ = t`, `t = 0, 1`, for one individual. -/
def tivX1 : Unit → Matrix (Fin 2) Unit ℝ := fun _ => Matrix.of fun t _ => ((t : ℕ) : ℝ)

/-- Non-vacuity of `tiv_two_step` (and `tiv_iv` with `G = Z`): one individual, `T = 2`,
`Xₜ = t`, `Z = 1`: `ΣXᵢ'MᵢXᵢ = 1/2` and `Z'Z = 2`. -/
theorem tiv_two_step_instance :
    (∑ i, (tivX1 i)ᵀ * withinQ (Fin 2) * tivX1 i).det ≠ 0 ∧
      ((pnlD Unit (fun _ => Fin 2) * (1 : Matrix Unit Unit ℝ))ᵀ *
        (pnlD Unit (fun _ => Fin 2) * (1 : Matrix Unit Unit ℝ))).det ≠ 0 := by
  constructor
  · simp [Matrix.det_unique, Matrix.mul_apply, within_Q_apply, tivX1, Fin.sum_univ_two]
    norm_num
  · rw [Matrix.mul_one, pnl_D_gram]
    simp

/-! ### Hausman–Taylor (§17.33) -/

omit [DecidableEq ι] in
/-- Hansen, **Exercise 17.14** (p. 652) and §17.33, p. 637: in the just-identified
Hausman–Taylor model `Y = X₁β₁ + X₂β₂ + Z₁γ₁ + Z₂γ₂ + u + ε` (`k₁ = ℓ₂`: `X₁` and `Z₂` share
the index type `k₁`), 2SLS with instruments `(Ẋ₁, Ẋ₂, Z₁, X̄₁)` gives `(β̂₁, β̂₂) = β̂_fe` and
`(γ̂₁, γ̂₂)` equal to the 2SLS (= IV) estimator from regressing `û` on `(Z₁, Z₂)` using `X̄₁`
as an instrument for `Z₂`. Here `X̄₁ = D(X̄₁ᵢ)` stacks the individual means of `X₁`. -/
theorem exercise_17_14 [∀ i, Nonempty (τ i)] {k₁ k₂ : Type*} [Fintype k₁] [DecidableEq k₁]
    [Fintype k₂] [DecidableEq k₂] (X : ∀ i, Matrix (τ i) (k₁ ⊕ k₂) ℝ)
    (Z1 : Matrix N l ℝ) (Z2 : Matrix N k₁ ℝ) (y : ∀ i, τ i → ℝ)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hGZ : ((pnlD N τ * fromCols Z1 (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) /
        Fintype.card (τ i)))ᵀ * (pnlD N τ * fromCols Z1 Z2)).det ≠ 0)
    (hGG : ((pnlD N τ * fromCols Z1 (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) /
        Fintype.card (τ i)))ᵀ * (pnlD N τ * fromCols Z1 (Matrix.of fun i a =>
          (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))).det ≠ 0) :
    tslsData (fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))
      (fromCols (pnlStack X) (pnlD N τ * fromCols Z1 Z2)) (pnlStackV y) =
      Sum.elim (pnlFE X y) (tslsData (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))
        (pnlD N τ * fromCols Z1 Z2)
        (pnlStackV fun i _ => (∑ t, (y i t - X i t ⬝ᵥ pnlFE X y)) / Fintype.card (τ i))) := by
  have hWR : ((fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
      (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))ᵀ *
      fromCols (pnlStack X) (pnlD N τ * fromCols Z1 Z2)).det ≠ 0 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, tiv_Xdot_Z, tiv_Xdot_X,
      det_fromBlocks_zero₁₂]
    exact mul_ne_zero hA hGZ
  have hWW : ((fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
      (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i))))ᵀ *
      fromCols (pnlStack fun i => withinQ (τ i) * X i) (pnlD N τ * fromCols Z1
        (Matrix.of fun i a => (∑ t, X i t (Sum.inl a)) / Fintype.card (τ i)))).det ≠ 0 := by
    rw [transpose_fromCols, fromRows_mul_fromCols, tiv_Xdot_Z, det_fromBlocks_zero₁₂,
      pnl_stack_gram, Finset.sum_congr rfl fun i _ => (fe_Q_gram (X i) 0).1]
    exact mul_ne_zero hA hGG
  rw [est_tsls_just _ _ _ hWW hWR, tiv_iv X _ _ y hA hGZ, est_tsls_just _ _ _ hGG hGZ]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §17.33, p. 637: with `Ωᵢ^{-1/2} = Mᵢ + ρPᵢ` (17.47), the GLS-transformed
time-invariant regressors are `Z̃ᵢ = ρZᵢ`, the within-transformed regressors are unchanged,
`(Ẋᵢ)~ = Ẋᵢ`, and `X̃ᵢ = Xᵢ − (1 − ρ)PᵢXᵢ`. -/
theorem tiv_ht_trans [Nonempty ι] (ρ : ℝ) (X : Matrix ι k ℝ) (z : k → ℝ) :
    (withinQ ι + ρ • rndP ι) * (Matrix.of fun (_ : ι) (b : k) => z b) =
        ρ • (Matrix.of fun (_ : ι) (b : k) => z b) ∧
      (withinQ ι + ρ • rndP ι) * (withinQ ι * X) = withinQ ι * X ∧
      (withinQ ι + ρ • rndP ι) * X = X - (1 - ρ) • (rndP ι * X) := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · have hQ : withinQ ι * (Matrix.of fun (_ : ι) (b : k) => z b) = 0 := by
      ext t b
      have h := congrFun (within_Q_mulVec_one (ι := ι)) t
      simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at h
      simp [Matrix.mul_apply, ← Finset.sum_mul, h]
    have hP : rndP ι * (Matrix.of fun (_ : ι) (b : k) => z b) =
        Matrix.of fun (_ : ι) (b : k) => z b := by
      ext t b
      simp only [rndP, onesMat, Matrix.mul_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    rw [Matrix.add_mul, hQ, Matrix.smul_mul, hP, zero_add]
  · rw [← Matrix.mul_assoc, Matrix.add_mul, within_Q_idem, Matrix.smul_mul, rnd_P_mul_Q,
      smul_zero, add_zero]
  · have h := rnd_Q_add_P ι
    rw [show withinQ ι = 1 - rndP ι from eq_sub_of_add_eq h]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_smul,
      one_smul]
    abel

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 17

Hansen, *Econometrics* (2022), §17.44, pp. 651–652: the analytic parts of the exercises.

Each exercise restates the module theorem that proves it:
* Exercise 17.1(a): (17.11)–(17.12) (`eq_17_11`, `eq_17_12`) — `exercise_17_1_a`;
  17.1(b): (17.13) (`eq_17_13`) — `exercise_17_1_b`;
* Exercise 17.2: `exercise_17_2` (`HANPanelData.FixedEffects`);
* Exercise 17.3: `exercise_17_3`, `exercise_17_3_printed_false` (`HANPanelData.FixedEffects`);
* Exercise 17.4: (17.24) (`eq_17_24`) — `exercise_17_4`;
* Exercise 17.5: (17.28) (`eq_17_28`) — `exercise_17_5`;
* Exercise 17.6: `exercise_17_6` (`HANPanelData.Differencing`);
* Exercise 17.7: the levels error `eᵢₜ = uᵢ + εᵢₜ` has `E[eᵢₜ²] = σ_u² + σ_ε²`, which justifies
  `σ̂_u² = σ̂_e² − σ̂_ε²` (`exercise_17_7`, from `rnd_cov`);
* Exercise 17.8: (17.37) (`eq_17_37`) — `exercise_17_8`;
* Exercise 17.9: `exercise_17_9` (`HANPanelData.Asymptotics`);
* Exercise 17.10: (17.57) (`eq_17_57`) — `exercise_17_10`;
* Exercise 17.11(a): (17.59) (`eq_17_59`) — `exercise_17_11_a`; 17.11(b): (17.58)
  (`eq_17_58`) — `exercise_17_11_b`;
* Exercise 17.12(a)–(c): (17.61), (17.62), (17.60) (`eq_17_61`, `eq_17_62`, `eq_17_60`) —
  `exercise_17_12_a`, `exercise_17_12_b`, `exercise_17_12_c`;
* Exercise 17.13: regressing `Ẏ` on `(Ẋ, (Ẋ)²)` is wrong, since `(X²)˙ ≠ (Ẋ)²`; with `N = 1`,
  `T = 3`, `X = (0, 1, 2)`, `Y = X²` (`β = (0, 1)`, no error) it gives `(2, 1/3)`, while the
  fixed-effects estimator, least squares of `Ẏ` on `(Ẋ, (X²)˙)`, gives `(0, 1)`
  (`exercise_17_13`);
* Exercise 17.14: `exercise_17_14` (`HANPanelData.TimeInvariant`);
* Exercises 17.15–17.18 are empirical (not formalised).
-/

namespace Hansen.PanelData

open Matrix MeasureTheory ProbabilityTheory Econometrics.MatrixAlgebra Hayashi.FiniteSampleOLS
  Hayashi.PanelData

variable {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} [∀ i, Fintype (τ i)]
  [∀ i, DecidableEq (τ i)] {k : Type*} [Fintype k] [DecidableEq k]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, **Exercise 17.1(a)** (p. 651): show (17.11) and (17.12): under Assumption 17.1 the
GLS and pooled estimators are unbiased with variances `σ_ε²(ΣXᵢ'Ωᵢ⁻¹Xᵢ)⁻¹` and
`σ_ε²(ΣXᵢ'Xᵢ)⁻¹(ΣXᵢ'ΩᵢXᵢ)(ΣXᵢ'Xᵢ)⁻¹` (`eq_17_11`, `eq_17_12`). -/
theorem exercise_17_1_a {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (meanVec P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => glsCoef (pnlStack X) (blockDiagonal' fun i => rndOmega (τ i) r)
      (pnlStack X *ᵥ β + e ω)) = σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹) ∧
    (meanVec P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) = β ∧
    varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + e ω)) =
      σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹)) :=
  ⟨eq_17_11 X hX β hr he, eq_17_12 X hX β he⟩

/-- Hansen, **Exercise 17.1(b)** (p. 651): show (17.13), `V_gls ≤ V_pool` (`eq_17_13`). -/
theorem exercise_17_1_b {P : Measure Ω} [IsProbabilityMeasure P] (X : ∀ i, Matrix (τ i) k ℝ)
    (hX : (∑ i, (X i)ᵀ * X i).det ≠ 0) (β : k → ℝ) {r σε2 : ℝ} (hr : 0 ≤ r)
    {e : Ω → (Σ i, τ i) → ℝ}
    (he : ErrorMoments (Σ i, τ i) P e σε2 (blockDiagonal' fun i => rndOmega (τ i) r)) :
    (σε2 • ((∑ i, (X i)ᵀ * X i)⁻¹ * (∑ i, (X i)ᵀ * rndOmega (τ i) r * X i) *
        (∑ i, (X i)ᵀ * X i)⁻¹) -
      σε2 • (∑ i, (X i)ᵀ * (rndOmega (τ i) r)⁻¹ * X i)⁻¹).PosSemidef :=
  (eq_17_13 X hX β hr he).2

/-- Hansen, **Exercise 17.4** (p. 651): show (17.24), `V_fe = (ΣẊᵢ'Ẋᵢ)⁻¹(ΣẊᵢ'ΣᵢẊᵢ)(ΣẊᵢ'Ẋᵢ)⁻¹`
(`eq_17_24`). -/
theorem exercise_17_4 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ}
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0)
    (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (S : ∀ i, Matrix (τ i) (τ i) ℝ)
    (hV : varMat P ε = blockDiagonal' S) :
    varMat P (fun ω => pnlFE X (fxeModel X β (u ω) (ε ω))) = fxeVfe X S :=
  eq_17_24 X β u hA hL S hV

/-- Hansen, **Exercise 17.5** (p. 651): show (17.28): with no individual effect and i.i.d.
errors, `V⁰_fe ≥ V_pool` (`eq_17_28`). -/
theorem exercise_17_5 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hA : (∑ i, (X i)ᵀ * withinQ (τ i) * X i).det ≠ 0) :
    ((∑ i, (withinQ (τ i) * X i)ᵀ * (withinQ (τ i) * X i))⁻¹ -
      (∑ i, (X i)ᵀ * X i)⁻¹).PosSemidef ∧
    (varMat P (fun ω => pnlFE X (fxeModel X β 0 (ε ω))) -
      varMat P (fun ω => olsCoef (pnlStack X) (pnlStack X *ᵥ β + ε ω))).PosSemidef :=
  (eq_17_28 X β hε hA).2

omit [∀ i, Fintype (τ i)] in
/-- Hansen, **Exercise 17.7** (p. 651), analytic part: under Assumption 17.1 the levels error
`eᵢₜ = uᵢ + εᵢₜ` has `E[eᵢₜ²] = σ_u² + σ_ε²`, so `σ_u² = E[eᵢₜ²] − σ_ε²`; this justifies
estimating `σ_u²` by `σ̂_e² − σ̂_ε²`, with `σ̂_e² = n⁻¹ΣᵢΣₜêᵢₜ²` from the levels residuals and
`σ̂_ε²` the fixed-effects error variance (17.37) (from `rnd_cov`). -/
theorem exercise_17_7 {P : Measure Ω} [IsProbabilityMeasure P] {u : Ω → N → ℝ}
    {ε : Ω → (Σ i, τ i) → ℝ} (hu : ∀ i, MemLp (fun ω => u ω i) 2 P)
    (hε : ∀ c, MemLp (fun ω => ε ω c) 2 P) (hu0 : ∀ i, ∫ ω, u ω i ∂P = 0)
    (hε0 : ∀ c, ∫ ω, ε ω c ∂P = 0) (huε : crossCov P u ε = 0) {σu2 σε2 : ℝ}
    (hvu : varMat P u = σu2 • 1) (hvε : varMat P ε = σε2 • 1) (c : Σ i, τ i) :
    ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P = σu2 + σε2 ∧
      σu2 = ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P - σε2 := by
  have hv := congrFun (congrFun (rnd_cov hu hε huε hvu hvε).1 c) c
  have hm : ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ∂P = 0 := by
    simp only [rnd_D_mulVec, Pi.add_apply]
    rw [integral_add ((hu c.1).integrable one_le_two) ((hε c).integrable one_le_two), hu0, hε0,
      add_zero]
  have h1 : ∫ ω, (pnlD N τ *ᵥ u ω + ε ω) c ^ 2 ∂P = σu2 + σε2 := by
    obtain ⟨i, t⟩ := c
    simp only [varMat, crossCov, of_apply, covariance, hm, sub_zero] at hv
    rw [blockDiagonal'_apply_eq] at hv
    simp only [Matrix.add_apply, Matrix.smul_apply, onesMat, of_apply, smul_eq_mul, mul_one,
      Matrix.one_apply_eq] at hv
    simpa [sq] using hv
  exact ⟨h1, by rw [h1]; ring⟩

/-- Hansen, **Exercise 17.8** (p. 651): `σ̂_ε²` of (17.37) is unbiased under (17.18), (17.25),
(17.26) (`eq_17_37`). -/
theorem exercise_17_8 [∀ i, Nonempty (τ i)] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ∀ i, Matrix (τ i) k ℝ)
    (hW : ((fromCols (pnlD N τ) (pnlStack X))ᵀ * fromCols (pnlD N τ) (pnlStack X)).det ≠ 0)
    (β : k → ℝ) (u : Ω → N → ℝ) {ε : Ω → (Σ i, τ i) → ℝ} {σ2 : ℝ}
    (hε : ErrorMoments (Σ i, τ i) P ε σ2 1)
    (hnk : Fintype.card N + Fintype.card k < Fintype.card (Σ i, τ i)) :
    ∫ ω, (∑ i, (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω))) ⬝ᵥ
      (withinQ (τ i) *ᵥ fxeModel X β (u ω) (ε ω) i -
        (withinQ (τ i) * X i) *ᵥ pnlFE X (fxeModel X β (u ω) (ε ω)))) /
      ((Fintype.card (Σ i, τ i) : ℝ) - Fintype.card N - Fintype.card k) ∂P = σ2 :=
  eq_17_37 X hW β u hε hnk

/-- Hansen, **Exercise 17.10** (p. 652): show (17.57),
`E[ε̇ᵢₜ²] = ((T − 2)/T)σᵢₜ² + T⁻²Σₛσᵢₛ²` (`eq_17_57`). -/
theorem exercise_17_10 (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ}
    (hT : Fintype.card ι = T) {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P = ((T - 2) / T) * σ2 t + ((∑ s, σ2 s) / T) / T :=
  eq_17_57 ι hT hL σ2 hS t

/-- Hansen, **Exercise 17.11(a)** (p. 652): `σ̂ᵢ²` of (17.59) is unbiased for
`σᵢ² = T⁻¹Σₜσᵢₜ²` (`eq_17_59`). -/
theorem exercise_17_11_a (ι : Type*) [Fintype ι] [DecidableEq ι] {T : ℕ}
    (hT : Fintype.card ι = T) (h2 : 2 ≤ T) {P : Measure Ω} {e : Ω → ι → ℝ}
    (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (T - 1) ∂P = (∑ s, σ2 s) / T :=
  eq_17_59 ι hT h2 hL σ2 hS

/-- Hansen, **Exercise 17.11(b)** (p. 652): the Stock–Watson estimator `Ṽ_fe` (17.58) is
unbiased for `V_fe` (`eq_17_58`). -/
theorem exercise_17_11_b {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) {T : ℕ}
    (hT : ∀ i, Fintype.card (τ i) = T) (h3 : 3 ≤ T) (a b : k) :
    ∫ ω, fxeSW T X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b :=
  eq_17_58 X hL σ2 hS hT h3 a b

/-- Hansen, **Exercise 17.12(a)** (p. 652): show (17.61) (`eq_17_61`). -/
theorem exercise_17_12_a (ι : Type*) [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) (t : ι) :
    ∫ ω, (withinQ ι *ᵥ e ω) t ^ 2 ∂P =
      ((Fintype.card ι - 2) / Fintype.card ι) * σ2 t +
        (∑ s, σ2 s) / Fintype.card ι / Fintype.card ι :=
  eq_17_61 ι hL σ2 hS t

/-- Hansen, **Exercise 17.12(b)** (p. 652): show (17.62) (`eq_17_62`). -/
theorem exercise_17_12_b (ι : Type*) [Fintype ι] [DecidableEq ι] (h2 : 2 ≤ Fintype.card ι)
    {P : Measure Ω} {e : Ω → ι → ℝ} (hL : ∀ t, MemLp (fun ω => e ω t) 2 P) (σ2 : ι → ℝ)
    (hS : ∀ t s, ∫ ω, e ω t * e ω s ∂P = if t = s then σ2 t else 0) :
    ∫ ω, (∑ t, (withinQ ι *ᵥ e ω) t ^ 2) / (Fintype.card ι - 1) ∂P =
      (∑ s, σ2 s) / Fintype.card ι :=
  eq_17_62 ι h2 hL σ2 hS

/-- Hansen, **Exercise 17.12(c)** (p. 652): the unbalanced estimator `Ṽ_fe` (17.60) is
unbiased for `V_fe` (`eq_17_60`). -/
theorem exercise_17_12_c [∀ i, Nonempty (τ i)] {P : Measure Ω} (X : ∀ i, Matrix (τ i) k ℝ)
    {ε : Ω → (Σ i, τ i) → ℝ} (hL : ∀ c, MemLp (fun ω => ε ω c) 2 P) (σ2 : ∀ i, τ i → ℝ)
    (hS : ∀ c c', ∫ ω, ε ω c * ε ω c' ∂P = if c = c' then σ2 c.1 c.2 else 0) (a b : k) :
    ∫ ω, fxeSWu X (fun i => withinQ (τ i) *ᵥ fun t => ε ω ⟨i, t⟩) a b ∂P =
      fxeVfe X (fun i => diagonal (σ2 i)) a b :=
  eq_17_60 X hL σ2 hS a b

/-! ### Exercise 17.13 -/

/-- The regressor `X = (0, 1, 2)` of the Exercise 17.13 counterexample. -/
def exercise_17_13_x : Fin 3 → ℝ := ![0, 1, 2]

/-- The correct regressor matrix `(Xᵢₜ, Xᵢₜ²)`. -/
def exercise_17_13_X : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun t j => if j = 0 then exercise_17_13_x t else exercise_17_13_x t ^ 2

/-- The researcher's regressor matrix `(Ẋᵢₜ, Ẋᵢₜ²)`. -/
noncomputable def exercise_17_13_W : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun t j => if j = 0 then (withinQ (Fin 3) *ᵥ exercise_17_13_x) t
    else (withinQ (Fin 3) *ᵥ exercise_17_13_x) t ^ 2

/-- Hansen, **Exercise 17.13** (p. 652): in `Yᵢₜ = Xᵢₜβ₁ + Xᵢₜ²β₂ + uᵢ + εᵢₜ`, regressing `Ẏᵢₜ`
on `(Ẋᵢₜ, Ẋᵢₜ²)` is not the fixed-effects estimator, because the within transform of `X²` is
not the square of `Ẋ`. With `N = 1`, `T = 3`, `X = (0, 1, 2)`, `Y = X²` (`β = (0, 1)`, no
error), `(X²)˙ = (−5/3, −2/3, 7/3) ≠ (Ẋ)² = (1, 0, 1)`, the researcher's regression gives
`(2, 1/3)`, while the correct fixed-effects estimator (least squares of `Ẏ` on
`(Ẋ, (X²)˙)`, `pnlFE` with regressors `(X, X²)`) recovers `(0, 1)`. -/
theorem exercise_17_13 :
    withinQ (Fin 3) *ᵥ (fun t => exercise_17_13_x t ^ 2) ≠
        (fun t => (withinQ (Fin 3) *ᵥ exercise_17_13_x) t ^ 2) ∧
      olsCoef exercise_17_13_W (withinQ (Fin 3) *ᵥ fun t => exercise_17_13_x t ^ 2) =
        ![2, 1 / 3] ∧
      pnlFE (fun _ : Unit => exercise_17_13_X)
        (fun _ : Unit => fun t => exercise_17_13_x t ^ 2) = ![0, 1] := by
  have hx : withinQ (Fin 3) *ᵥ exercise_17_13_x = ![-1, 0, 1] := by
    funext t
    rw [eq_5_1_11]
    fin_cases t <;> simp [exercise_17_13_x, Fin.sum_univ_three] <;> norm_num
  have hy : withinQ (Fin 3) *ᵥ (fun t => exercise_17_13_x t ^ 2) = ![-5 / 3, -2 / 3, 7 / 3] := by
    funext t
    rw [eq_5_1_11]
    fin_cases t <;> simp [exercise_17_13_x, Fin.sum_univ_three] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, hy]
    intro h
    have := congrFun h 1
    norm_num at this
  · have hW : exercise_17_13_W = !![-1, 1; 0, 0; 1, 1] := by
      ext t j
      fin_cases t <;> fin_cases j <;> simp [exercise_17_13_W, hx]
    rw [hW, hy]
    have hdet : ((!![-1, 1; 0, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ *
        (!![-1, 1; 0, 0; 1, 1] : Matrix (Fin 3) (Fin 2) ℝ)).det ≠ 0 := by
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
    refine (alg_normal_eq_unique' _ hdet _ ?_).symm
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · have hmod : (fun _ : Unit => fun t => exercise_17_13_x t ^ 2) =
        fun i => exercise_17_13_X *ᵥ ![0, 1] + (fun _ => (0 : Unit → ℝ) i) + 0 := by
      funext i t
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, exercise_17_13_X, of_apply]
      simp
    have hA : (∑ _i : Unit, exercise_17_13_Xᵀ * withinQ (Fin 3) * exercise_17_13_X).det ≠ 0 := by
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_three, within_Q_apply,
        exercise_17_13_X, exercise_17_13_x]
      norm_num
    rw [hmod, eq_17_35 (fun _ => exercise_17_13_X) ![0, 1] 0 (fun _ => 0) hA]
    simp

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic distribution of the fixed-effects estimator

Hansen, *Econometrics* (2022), §§17.19–17.21, pp. 622–626, and Exercise 17.9, p. 652.

Individuals are i.i.d. draws of an observation `oᵢ` in a measurable space `O` (F4's
`RandomSample`); the `T × k` regressor matrix `Xᵢ` and the error vector `εᵢ` are measurable
functions of `oᵢ`, and `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` with arbitrary individual effects `uᵢ` (any random
sequence; no assumption is made on them). Periods form a finite type `ι` (`T = card ι`). The
within operator `M = I − 1(1'1)⁻¹1'` is Hayashi's `withinQ ι`, `Ẋᵢ = MXᵢ`, `Ẏᵢ = MYᵢ`, and the
estimator `β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ` is Hayashi's `feEstT` on within-transformed data
(`asyFE`); for `N > 0` it is Hansen's `(ΣẊᵢ'Ẋᵢ)⁻¹ΣẊᵢ'Ẏᵢ` (`asy_fe_eq_pnlFE`).

Proved:
* (17.54): a regressor without time variation makes `Q_T = E[Ẋᵢ'Ẋᵢ]` singular (`eq_17_54`);
* **Assumption 17.2** (`Assumption172`) and **Theorem 17.2** (`theorem_17_2`):
  `√N(β̂_fe − β) →d N(0, Q_T⁻¹Ω_TQ_T⁻¹)`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, with consistency
  (`asy_consistent`), as corollaries of Hayashi's generic engine `feasy_normal`,
  `feasy_consistent`; the mean-zero step `E[Ẋᵢ'εᵢ] = 0` of the proof is `asy_orth`;
* **Assumption 17.3** (`Assumption173`) and **Theorem 17.3** (`theorem_17_3`): unbalanced
  panels with random selection `sᵢ ∈ {0,1}^T` and `E[εᵢₜ | Xᵢ, sᵢ] = 0`, with Hansen's
  `Mᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'` (`asyM`, `asy_M_eq`, symmetric and idempotent), as a corollary of
  Hayashi's Proposition 5.4 (`prop_5_4_a`): the zero-filled data `SᵢXᵢ`, `Sᵢεᵢ` satisfy
  Hayashi's no-selectivity-bias condition (5.3.7) by the tower property (`asy_no_select`);
* **Exercise 17.9** (`exercise_17_9`): the same asymptotic normality for the first-difference
  estimator under the weaker orthogonality `E[(ΔXᵢ)'Δεᵢ] = 0`, which strict exogeneity implies
  (`asy_fd_orth_of_strict`) but which does not imply it (`asy_fd_weaker`);
* non-vacuity: Gaussian panels satisfying Assumptions 17.2 and 17.3
  (`asy_assumption172_instance`, `asy_assumption173_instance`).

Departures: `E‖Xᵢₜ‖⁴ < ∞` is stated coordinatewise (equivalent); in Assumption 17.3 the
condition `Tᵢ ≥ 2` of 17.3.1 is dropped (an individual observed once has `Ẋᵢ = 0` and does not
matter once `Q_T > 0`), which strengthens Theorem 17.3.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory Hayashi.PanelData
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [MeasurableSpace O]

/-! ### Objects -/

/-- Hansen, (17.54), p. 622, and Assumption 17.2.4, p. 623: `Q_T = E[Ẋᵢ'Ẋᵢ]`, `Ẋᵢ = MXᵢ`. -/
noncomputable def asyQT (P : Measure Ω) (xO : O → Matrix ι k ℝ) (X : ℕ → Ω → O) :
    Matrix k k ℝ :=
  feA P (fun o => withinQ ι * xO o) X

/-- Hansen, Theorem 17.2, p. 623: `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`. -/
noncomputable def asyOmegaT (P : Measure Ω) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feS P (fun o => withinQ ι * xO o) eO X

/-- Hansen, Assumption 17.2.1, p. 623: `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ`, with arbitrary effects `uᵢ`. -/
def asyY (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k)
    (u : ℕ → Ω → ℝ) : ℕ → Ω → ι → ℝ :=
  fun i ω => xO (X i ω) *ᵥ β.ofLp + (fun _ => u i ω) + eO (X i ω)

/-- Hansen, §17.20, p. 623: the fixed-effects estimator from the first `N` individuals,
`β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ` (Hayashi's `feEstT` on within-transformed data). -/
noncomputable def asyFE (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (y : ℕ → Ω → ι → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => withinQ ι * xO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω)

/-! ### Algebra -/

omit [Fintype k] [DecidableEq k] in
/-- `Ẋ'(Mε) = Ẋ'ε`, since `M` is symmetric and idempotent. -/
theorem asy_Fv_within (F : Matrix ι k ℝ) (e : ι → ℝ) :
    feFv (withinQ ι * F) (withinQ ι *ᵥ e) = feFv (withinQ ι * F) e := by
  simp only [feFv, Matrix.transpose_mul, within_Q_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, within_Q_idem]

omit mΩ [MeasurableSpace O] in
/-- Hansen, (17.22) and p. 624: `Ẏᵢ = Ẋᵢβ + Mεᵢ`, so the estimator built from
`Ẏᵢ = M(Xᵢβ + 1uᵢ + εᵢ)` is Hayashi's estimator with transformed regressor `Ẋᵢ` and error `εᵢ`,
whatever the fixed effects `uᵢ`. -/
theorem asy_fe_eq [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    asyFE X xO (asyY X xO eO β u) = feEstT (fun i ω => withinQ ι * xO (X i ω))
      (fun i ω => (withinQ ι * xO (X i ω)) *ᵥ β.ofLp + eO (X i ω)) := by
  have h : ∀ i ω, feFv (withinQ ι * xO (X i ω)) (withinQ ι *ᵥ asyY X xO eO β u i ω) =
      feFv (withinQ ι * xO (X i ω)) ((withinQ ι * xO (X i ω)) *ᵥ β.ofLp + eO (X i ω)) :=
    fun i ω => by
      rw [asyY, eq_5_2_1]
      have h2 : (withinQ ι * xO (X i ω))ᵀ *ᵥ (withinQ ι *ᵥ eO (X i ω)) =
          (withinQ ι * xO (X i ω))ᵀ *ᵥ eO (X i ω) :=
        congrArg WithLp.ofLp (asy_Fv_within (xO (X i ω)) (eO (X i ω)))
      simp only [feFv, Matrix.mulVec_add, h2]
  funext n ω
  simp only [asyFE, feEstT, feSFy, h]

omit [Fintype ι] [DecidableEq ι] [Fintype k] [MeasurableSpace O] in
/-- `(cA)⁻¹(cb) = A⁻¹b` for `c ≠ 0`, whether or not `A` is singular. -/
theorem asy_inv_smul_mulVec {p : Type*} [Fintype p] [DecidableEq p] (A : Matrix p p ℝ)
    (b : p → ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ *ᵥ (c • b) = A⁻¹ *ᵥ b := by
  by_cases hA : IsUnit A.det
  · have h := Matrix.inv_smul' (A := A) (Units.mk0 c hc) hA
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    rw [h, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · have h1 : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff, not_and_or]
      exact Or.inr (by simpa [isUnit_iff_ne_zero] using hA)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h1, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.zero_mulVec, Matrix.zero_mulVec]

omit mΩ [MeasurableSpace O] in
/-- Hansen, §17.9, p. 611, and §17.20: for `N > 0` the estimator `asyFE` is Hansen's
`β̂_fe = (Σᵢ Xᵢ'MᵢXᵢ)⁻¹Σᵢ Xᵢ'MᵢYᵢ` (`pnlFE`) on the first `N` individuals. -/
theorem asy_fe_eq_pnlFE (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (y : ℕ → Ω → ι → ℝ) {n : ℕ}
    (hn : n ≠ 0) (ω : Ω) :
    (asyFE X xO y n ω).ofLp = pnlFE (N := Fin n) (τ := fun _ => ι)
      (fun i => xO (X i ω)) (fun i => y i ω) := by
  have hc : ((n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have hA : feSFF (fun i ω => withinQ ι * xO (X i ω)) n ω =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (xO (X i ω))ᵀ * withinQ ι * xO (X i ω) := by
    rw [feSFF, sampleMeanMat, Finset.sum_range]
    simp only [(fe_Q_gram _ (0 : ι → ℝ)).1]
  have hb : (feSFy (fun i ω => withinQ ι * xO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω) n ω).ofLp
      = (n : ℝ)⁻¹ • ∑ i : Fin n, (xO (X i ω))ᵀ *ᵥ (withinQ ι *ᵥ y i ω) := by
    rw [feSFy, sampleMean, Finset.sum_range]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, feFv, (fe_Q_gram _ _).2]
  simp only [asyFE, feEstT, mulVecE, hA, hb, pnlFE]
  exact asy_inv_smul_mulVec _ _ hc

/-! ### Moments -/

omit [DecidableEq ι] [Fintype k] [DecidableEq k] [MeasurableSpace O] in
/-- Entries of `A·F` are in `Lᵖ` when the entries of `F` are (for a constant matrix `A`). -/
theorem asy_memLp_mul {κ : Type*} {p : ℝ≥0∞} {P : Measure Ω} (A : Matrix κ ι ℝ)
    {F : Ω → Matrix ι k ℝ} (hF : ∀ t a, MemLp (fun ω => F ω t a) p P) (m : κ) (a : k) :
    MemLp (fun ω => (A * F ω) m a) p P := by
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum _ fun t _ => (hF t a).const_mul (A m t)

omit [DecidableEq ι] [MeasurableSpace O] in
/-- Entries of `A·e` are in `Lᵖ` when those of `e` are. -/
theorem asy_memLp_mulVec {κ : Type*} {p : ℝ≥0∞} {P : Measure Ω} (A : Matrix κ ι ℝ)
    {e : Ω → ι → ℝ} (he : ∀ t, MemLp (fun ω => e ω t) p P) (m : κ) :
    MemLp (fun ω => (A *ᵥ e ω) m) p P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun t _ => (he t).const_mul (A m t)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Hansen, p. 624: if the entries of `F` and of `e` have four moments, `F'e` has two
(Cauchy–Schwarz/Hölder). -/
theorem asy_memLp_Fv {P : Measure Ω} {F : Ω → Matrix ι k ℝ} {e : Ω → ι → ℝ}
    (hF : ∀ t a, MemLp (fun ω => F ω t a) 4 P) (he : ∀ t, MemLp (fun ω => e ω t) 4 P) :
    MemLp (fun ω => feFv (F ω) (e ω)) 2 P := by
  have := Hansen.AsymptoticLeastSquares.setup_holder_four
  refine memLp_piLp_iff.2 fun a => ?_
  simp only [feasy_feFv_apply]
  exact memLp_finsetSum _ fun t _ => (hF t a).mul (he t)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] in
/-- Products of two `L⁴` (hence `L²`) variables are integrable. -/
theorem asy_integrable_mul {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) : Integrable (fun ω => f ω * g ω) P :=
  (hf.mono_exponent (p := 2) (by norm_num)).integrable_mul
    (hg.mono_exponent (p := 2) (by norm_num))

/-! ### Identification (§17.19) -/

omit [DecidableEq k] [Fintype k] [MeasurableSpace O] in
/-- Hansen, **(17.54)**, p. 622: the identification condition `E[Ẋᵢ'Ẋᵢ] > 0` excludes regressors
without time variation at the individual level: if regressor `a` is constant over time for every
individual, `Q_T` is not positive definite. -/
theorem eq_17_54 [Nonempty ι] (P : Measure Ω) (xO : O → Matrix ι k ℝ) (X : ℕ → Ω → O) (a : k)
    (hX : ∀ o t s, xO o t a = xO o s a) : ¬ (asyQT P xO X).PosDef := by
  intro hPD
  have h0 : ∀ o m, (withinQ ι * xO o) m a = 0 := fun o m =>
    pnl_time_invariant (τ := fun _ : Unit => ι) () (xO o) a (hX o) m
  have hpos := hPD.diag_pos (i := a)
  have hzero : asyQT P xO X a a = 0 := by
    have h1 : ∀ ω, ((withinQ ι * xO (X 0 ω))ᵀ * (withinQ ι * xO (X 0 ω))) a a = 0 := fun ω => by
      rw [Matrix.mul_apply]
      simp [h0]
    simp only [asyQT, feA, Matrix.of_apply, h1, integral_zero]
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-! ### Assumption 17.2 and Theorem 17.2 -/

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.2** (p. 623), for the balanced panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ`
(17.2.1, built into `asyY`; the effects `uᵢ` are arbitrary): the observations `oᵢ`, of which
`(εᵢ, Xᵢ)` are measurable functions, are i.i.d. (17.2.2); `E[Xᵢₛεᵢₜ] = 0` for all `s, t`
(17.2.3); `Q_T = E[Ẋᵢ'Ẋᵢ] > 0` (17.2.4); `E εᵢₜ⁴ < ∞` (17.2.5); `E‖Xᵢₜ‖⁴ < ∞` (17.2.6, stated
coordinatewise). -/
structure Assumption172 : Prop where
  /-- 17.2.1: `T ≥ 2`. -/
  two_le : 2 ≤ Fintype.card ι
  /-- 17.2.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is a measurable function of the observation. -/
  meas_x : Measurable xO
  /-- `εᵢ` is a measurable function of the observation. -/
  meas_e : Measurable eO
  /-- 17.2.3, strict exogeneity: `E[Xᵢₛεᵢₜ] = 0` for all `s, t`. -/
  orth : ∀ s t a, ∫ ω, xO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0
  /-- 17.2.4: `Q_T = E[Ẋᵢ'Ẋᵢ] > 0`. -/
  posDef : (asyQT P xO X).PosDef
  /-- 17.2.5: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.2.6: `E‖Xᵢₜ‖⁴ < ∞`. -/
  x_four : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P

variable {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → Matrix ι k ℝ} {eO : O → ι → ℝ}

omit [DecidableEq k] [DecidableEq ι] [Fintype k] in
/-- `Ẋᵢ = MXᵢ` is a measurable function of the observation. -/
theorem asy_measurable_within {κ : Type*} (A : Matrix κ ι ℝ) (hx : Measurable xO) :
    Measurable fun o => A * xO o :=
  setup_measurable_matMul measurable_const hx

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 624: under Assumption 17.2.3, `E[Ẋᵢ'εᵢ] = Σₜ E[Ẋᵢₜεᵢₜ] = 0`. -/
theorem asy_orth [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) (a : k) :
    ∫ ω, feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0 := by
  have hint : ∀ t m, Integrable (fun ω => xO (X 0 ω) t a * eO (X 0 ω) m) P := fun t m =>
    asy_integrable_mul (h.x_four t a) (h.e_four m)
  have hexp : ∀ ω, feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω)) a =
      ∑ m, ∑ t, withinQ ι m t * (xO (X 0 ω) t a * eO (X 0 ω) m) := fun ω => by
    rw [feasy_feFv_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => by ring
  have hint2 : ∀ m t, Integrable (fun ω => withinQ ι m t * (xO (X 0 ω) t a *
      eO (X 0 ω) m)) P := fun m t => (hint t m).const_mul (withinQ ι m t)
  simp only [hexp]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun t _ => hint2 m t]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [integral_finsetSum _ fun t _ => hint2 m t]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [integral_const_mul, h.orth t m a, mul_zero]

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 624: the entries of `Ẋᵢ'Ẋᵢ` are integrable. -/
theorem asy_integrable_FF [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) (m : ι)
    (a b : k) : Integrable (fun ω => (withinQ ι * xO (X 0 ω)) m a *
      (withinQ ι * xO (X 0 ω)) m b) P :=
  asy_integrable_mul (asy_memLp_mul _ h.x_four m a) (asy_memLp_mul _ h.x_four m b)

omit [DecidableEq k] in
/-- Hansen, p. 624: Assumptions 17.2.5–17.2.6 give `E‖Ẋᵢ'εᵢ‖² < ∞`, so `Ω_T` is finite. -/
theorem asy_memLp_score (h : Assumption172 P X xO eO) :
    MemLp (fun ω => feFv (withinQ ι * xO (X 0 ω)) (eO (X 0 ω))) 2 P :=
  asy_memLp_Fv (asy_memLp_mul _ h.x_four) h.e_four

/-- Hansen, §17.20, p. 624: under Assumption 17.2, `β̂_fe →p β` (Hayashi's
`feasy_consistent`). -/
theorem asy_consistent [IsProbabilityMeasure P] (h : Assumption172 P X xO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFE X xO (asyY X xO eO β u)) atTop (fun _ => β) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  rw [asy_fe_eq]
  exact feasy_consistent h.iid (asy_measurable_within _ h.meas_x) h.meas_e
    (asy_integrable_FF h) (fun m a => asy_integrable_mul (asy_memLp_mul _ h.x_four m a)
      (h.e_four m)) (asy_orth h) h.posDef.det_pos.ne' β

/-- Hansen, **Theorem 17.2** (p. 623): under Assumption 17.2, as `N → ∞` with `T` fixed,
`√N(β̂_fe − β) →d N(0, V_β)`, `V_β = Q_T⁻¹Ω_TQ_T⁻¹`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, whatever the fixed
effects `uᵢ`. Proof as in the book: the WLLN, `E[Ẋᵢ'εᵢ] = 0` (`asy_orth`) and the CLT, through
Hayashi's `feasy_normal`. -/
theorem theorem_17_2 [IsProbabilityMeasure P] (h : Assumption172 P X xO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyFE X xO (asyY X xO eO β u) n ω - β))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((asyQT P xO X)⁻¹ * asyOmegaT P xO eO X * (asyQT P xO X)⁻¹)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  rw [asy_fe_eq]
  exact feasy_normal h.iid (asy_measurable_within _ h.meas_x) h.meas_e (asy_integrable_FF h)
    (asy_orth h) (asy_memLp_score h) h.posDef.det_pos.ne' β

/-! ### Unbalanced panels (§17.21) -/

/-- Hansen, §17.21, p. 624: the within operator of an individual with selection vector `sᵢ`,
`Mᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'` with `Sᵢ = diag(sᵢ)` (`asy_M_eq`), written as Hayashi's annihilator
of `sᵢ` (5.3.5) applied to the zero-filled data: `Mᵢ = annihD(sᵢ)·Sᵢ`. -/
noncomputable def asyM (s : ι → ℝ) : Matrix ι ι ℝ := annihD s * diagonal s

/-- Hansen, §17.21, p. 624: for `sᵢ ∈ {0,1}^T`, `annihD(sᵢ)Sᵢ = Sᵢ − sᵢ(sᵢ'sᵢ)⁻¹sᵢ'`. -/
theorem asy_M_eq (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) :
    asyM s = diagonal s - (s ⬝ᵥ s)⁻¹ • vecMulVec s s := by
  ext m h
  rw [asyM, Matrix.mul_diagonal, unb_annihD_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hmh : m = h
  · subst hmh
    rcases hs m with h0 | h1 <;> simp [*]
  · rcases hs h with h0 | h1 <;> simp [*]

/-- `Sᵢ` times its annihilator times `Sᵢ` is `Mᵢ`. -/
theorem asy_S_annihD_S (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) :
    diagonal s * annihD s * diagonal s = asyM s := by
  rw [asy_M_eq s hs]
  ext m h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, unb_annihD_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hmh : m = h
  · subst hmh
    rcases hs m with h0 | h1 <;> simp [*]
  · rcases hs m with h0 | h1 <;> rcases hs h with h0' | h1' <;> simp [*]

/-- Hansen, §17.21, p. 624: `Mᵢ` is symmetric. -/
theorem asy_M_transpose (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) : (asyM s)ᵀ = asyM s := by
  rw [asy_M_eq s hs, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.diagonal_transpose,
    transpose_vecMulVec]

/-- Hansen, §17.21, p. 624: `Mᵢ` is idempotent. -/
theorem asy_M_idem (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) : asyM s * asyM s = asyM s := by
  calc asyM s * asyM s = annihD s * (diagonal s * annihD s * diagonal s) := by
        simp only [asyM, Matrix.mul_assoc]
    _ = asyM s := by
        rw [asy_S_annihD_S s hs, asyM, ← Matrix.mul_assoc, unb_annihD_idem]

omit [Fintype k] [DecidableEq k] in
/-- `Ẋᵢ'(Mᵢεᵢ) = Ẋᵢ'εᵢ` for `Ẋᵢ = MᵢXᵢ`. -/
theorem asy_Fv_M (s : ι → ℝ) (hs : ∀ t, s t = 0 ∨ s t = 1) (F : Matrix ι k ℝ) (e : ι → ℝ) :
    feFv (asyM s * F) (asyM s *ᵥ e) = feFv (asyM s * F) e := by
  simp only [feFv, Matrix.transpose_mul, asy_M_transpose s hs, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, asy_M_idem s hs]

/-- Hansen, Assumption 17.3.4, p. 625: `Q_T = E[Ẋᵢ'Ẋᵢ]` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def asyQTu (P : Measure Ω) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feA P (fun o => asyM (sO o) * xO o) X

/-- Hansen, Theorem 17.3, p. 625: `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]` with `Ẋᵢ = MᵢXᵢ`. -/
noncomputable def asyOmegaTu (P : Measure Ω) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (eO : O → ι → ℝ) (X : ℕ → Ω → O) : Matrix k k ℝ :=
  feS P (fun o => asyM (sO o) * xO o) eO X

/-- Hansen, §17.21, p. 624: the fixed-effects estimator of the observed (unbalanced) sample,
`β̂_fe = ((1/N)ΣẊᵢ'Ẋᵢ)⁻¹(1/N)ΣẊᵢ'Ẏᵢ`, `Ẋᵢ = MᵢXᵢ`, `Ẏᵢ = MᵢYᵢ` (`Yᵢ`, `Xᵢ` the latent full
panel; the rows of missing periods are annihilated by `Mᵢ`). -/
noncomputable def asyFEu (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (sO : O → ι → ℝ)
    (y : ℕ → Ω → ι → ℝ) : ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => asyM (sO (X i ω)) * xO (X i ω)) (fun i ω => asyM (sO (X i ω)) *ᵥ y i ω)

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (eO : O → ι → ℝ)
  (sO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.3** (p. 625): the latent panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ` (17.3.1, built
into `asyY`) is observed in the periods with `sᵢₜ = 1`; `(εᵢ, Xᵢ, sᵢ)` are measurable functions of
i.i.d. observations (17.3.2); `E[εᵢₜ | Xᵢ, sᵢ] = 0` (17.3.3); `Q_T = E[Ẋᵢ'Ẋᵢ] > 0` (17.3.4);
`E εᵢₜ⁴ < ∞` (17.3.5); `E‖Xᵢₜ‖⁴ < ∞` (17.3.6). The condition `Tᵢ ≥ 2` of 17.3.1 is not needed. -/
structure Assumption173 : Prop where
  /-- 17.3.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `εᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- `sᵢ` is measurable. -/
  meas_s : Measurable sO
  /-- `sᵢₜ ∈ {0, 1}`. -/
  s01 : ∀ o t, sO o t = 0 ∨ sO o t = 1
  /-- 17.3.3: `E[εᵢₜ | Xᵢ, sᵢ] = 0`. -/
  mean_indep : ∀ t, P[fun ω => eO (X 0 ω) t |
    MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance] =ᵐ[P] 0
  /-- 17.3.4: `Q_T = E[Ẋᵢ'Ẋᵢ] > 0`. -/
  posDef : (asyQTu P xO sO X).PosDef
  /-- 17.3.5: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.3.6: `E‖Xᵢₜ‖⁴ < ∞`. -/
  x_four : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P

variable {sO : O → ι → ℝ}

omit [DecidableEq ι] [MeasurableSpace O] in
/-- Zero-filling a `Lᵖ` variable keeps it in `Lᵖ`. -/
theorem asy_memLp_sel {p : ℝ≥0∞} {P : Measure Ω} {s f : Ω → ℝ} (hs : Measurable s)
    (h01 : ∀ ω, s ω = 0 ∨ s ω = 1) (hf : MemLp f p P) : MemLp (fun ω => s ω * f ω) p P :=
  hf.of_le (hs.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => by
    rcases h01 ω with h | h <;> simp [h])

omit [DecidableEq k] [Fintype k] in
/-- The zero-filled regressors `SᵢXᵢ` are measurable. -/
theorem asy_measurable_SX {sO : O → ι → ℝ} (hs : Measurable sO) (hx : Measurable xO) :
    Measurable fun o => diagonal (sO o) * xO o := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  simp only [Matrix.diagonal_mul]
  exact ((measurable_pi_apply m).comp hs).mul hx.eval_matrix

omit [DecidableEq k] [Fintype k] in
/-- Hansen, p. 626, by the law of iterated expectations: Assumption 17.3.3 gives Hayashi's
no-selectivity-bias condition (5.3.7) for the zero-filled data,
`E[(SᵢXᵢ)ₘₐ(Sᵢεᵢ)ₕ | sᵢ] = 0`. -/
theorem asy_no_select [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO) (m t : ι)
    (a : k) :
    P[fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a * (diagonal (sO (X 0 ω)) *ᵥ
      eO (X 0 ω)) t | MeasurableSpace.comap (fun ω => sO (X 0 ω)) inferInstance] =ᵐ[P] 0 := by
  have hpair : Measurable fun ω => (xO (X 0 ω), sO (X 0 ω)) :=
    (h.meas_x.comp (h.iid.measurable 0)).prodMk (h.meas_s.comp (h.iid.measurable 0))
  have hG : MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance ≤ mΩ :=
    hpair.comap_le
  have hsG : MeasurableSpace.comap (fun ω => sO (X 0 ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance := by
    have e : (fun ω => sO (X 0 ω)) = Prod.snd ∘ fun ω => (xO (X 0 ω), sO (X 0 ω)) := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  set f : Ω → ℝ := fun ω => sO (X 0 ω) m * xO (X 0 ω) m a * sO (X 0 ω) t
  have hfm : StronglyMeasurable[MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω)))
      inferInstance] f := by
    have h1 : Measurable[MeasurableSpace.comap (fun ω => (xO (X 0 ω), sO (X 0 ω)))
        inferInstance] fun ω => (xO (X 0 ω), sO (X 0 ω)) := comap_measurable _
    have hq1 : Measurable fun q : Matrix ι k ℝ × (ι → ℝ) => q.1 m a :=
      measurable_fst.eval_matrix
    have hq2 : ∀ r, Measurable fun q : Matrix ι k ℝ × (ι → ℝ) => q.2 r := fun r =>
      (measurable_pi_apply r).comp measurable_snd
    exact ((((hq2 m).mul hq1).mul (hq2 t)).comp h1).stronglyMeasurable
  have hsm : ∀ r, Measurable fun ω => sO (X 0 ω) r := fun r =>
    (measurable_pi_apply r).comp (h.meas_s.comp (h.iid.measurable 0))
  have hint : Integrable (fun ω => eO (X 0 ω) t) P :=
    (h.e_four t).integrable (by norm_num)
  have hfint : Integrable (f * fun ω => eO (X 0 ω) t) P := by
    have h1 : MemLp (fun ω => sO (X 0 ω) m * xO (X 0 ω) m a) 4 P :=
      asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.x_four m a)
    have h2 : MemLp (fun ω => sO (X 0 ω) t * eO (X 0 ω) t) 4 P :=
      asy_memLp_sel (hsm t) (fun ω => h.s01 _ t) (h.e_four t)
    refine (asy_integrable_mul h1 h2).congr (ae_of_all _ fun ω => ?_)
    simp only [f, Pi.mul_apply]
    ring
  have hpull := condExp_mul_of_stronglyMeasurable_left hfm hfint hint
  have hzero : P[f * fun ω => eO (X 0 ω) t | MeasurableSpace.comap
      (fun ω => (xO (X 0 ω), sO (X 0 ω))) inferInstance] =ᵐ[P] 0 := by
    filter_upwards [hpull, h.mean_indep t] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  have e : (fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a *
      (diagonal (sO (X 0 ω)) *ᵥ eO (X 0 ω)) t) = f * fun ω => eO (X 0 ω) t := by
    funext ω
    simp only [Matrix.diagonal_mul, Matrix.mulVec_diagonal, f, Pi.mul_apply]
    ring
  rw [e]
  refine (condExp_condExp_of_le hsG hG).symm.trans ?_
  refine (condExp_congr_ae hzero).trans ?_
  rw [condExp_zero]

/-- Multiplying by the annihilator of a measurable `dᵢ` (entries bounded by `2`) keeps `Lᵖ`. -/
theorem asy_memLp_annihD {p : ℝ≥0∞} {P : Measure Ω} {D : Ω → ι → ℝ} (hD : Measurable D)
    {v : Ω → ι → ℝ} (hv : ∀ t, MemLp (fun ω => v ω t) p P) (m : ι) :
    MemLp (fun ω => (annihD (D ω) *ᵥ v ω) m) p P := by
  have e : ∀ ω, (annihD (D ω) *ᵥ v ω) m = ∑ t, annihD (D ω) m t * v ω t := fun ω => rfl
  simp only [e]
  exact memLp_finsetSum _ fun t _ => (memLp_top_of_bound
    ((unb_measurable_annihD_apply m t).comp hD).aestronglyMeasurable 2
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using unb_annihD_abs_le (D ω) m t)).fun_mul
    (hv t)

omit [Fintype ι] in
/-- `Sᵢ = diag(sᵢ)` is a measurable function of the observation. -/
theorem asy_measurable_diag {sO : O → ι → ℝ} (hs : Measurable sO) :
    Measurable fun o => diagonal (sO o) := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  by_cases hma : m = a
  · subst hma
    simp only [Matrix.diagonal_apply_eq]
    exact (measurable_pi_apply m).comp hs
  · simp [hma]

/-- Hansen, p. 626: under Assumption 17.3, the zero-filled panel `(SᵢXᵢ, Sᵢεᵢ, sᵢ)` satisfies the
hypotheses of Hayashi's Proposition 5.4 (`UnbModel`), with `Yᵢ = SᵢXᵢβ + Sᵢεᵢ` (the effects
`uᵢsᵢ` are annihilated, see `theorem_17_3`). -/
theorem asy_unbModel [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO)
    (β : EuclideanSpace ℝ k) :
    UnbModel P X sO (fun o => diagonal (sO o) * xO o) (fun o => diagonal (sO o) *ᵥ eO o)
      (fun _ => 0) (fun o => (diagonal (sO o) * xO o) *ᵥ β.ofLp + diagonal (sO o) *ᵥ eO o)
      β := by
  have hsX : Measurable fun ω => sO (X 0 ω) := h.meas_s.comp (h.iid.measurable 0)
  have hsm : ∀ r, Measurable fun ω => sO (X 0 ω) r := fun r => (measurable_pi_apply r).comp hsX
  have hSX : ∀ m a, MemLp (fun ω => (diagonal (sO (X 0 ω)) * xO (X 0 ω)) m a) 4 P :=
    fun m a => by
      simp only [Matrix.diagonal_mul]
      exact asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.x_four m a)
  have hSe : ∀ m, MemLp (fun ω => (diagonal (sO (X 0 ω)) *ᵥ eO (X 0 ω)) m) 4 P := fun m => by
    simp only [Matrix.mulVec_diagonal]
    exact asy_memLp_sel (hsm m) (fun ω => h.s01 _ m) (h.e_four m)
  have hFA : (fun o => annihD (sO o) * (diagonal (sO o) * xO o)) =
      fun o => asyM (sO o) * xO o := by
    funext o
    rw [asyM, Matrix.mul_assoc]
  refine ⟨h.iid, h.meas_s, asy_measurable_SX h.meas_s h.meas_x,
    feasy_measurable_mulVec (asy_measurable_diag h.meas_s) h.meas_e, h.s01,
    fun o m a h0 => by simp [Matrix.diagonal_mul, h0],
    fun o m h0 => by simp [Matrix.mulVec_diagonal, h0], fun o => by simp,
    fun m a => (hSX m a).mono_exponent (p := 2) (by norm_num),
    fun m => (hSe m).mono_exponent (p := 2) (by norm_num), fun m t a => asy_no_select h m t a,
    asy_memLp_Fv hSX (asy_memLp_annihD hsX hSe), ?_⟩
  rw [hFA]
  exact h.posDef.det_pos.ne'

/-- Hansen, **Theorem 17.3** (p. 625): under Assumption 17.3, the fixed-effects estimator of an
unbalanced panel with random selection is consistent and `√N(β̂_fe − β) →d N(0, V_β)`,
`V_β = Q_T⁻¹Ω_TQ_T⁻¹`, `Ω_T = E[Ẋᵢ'εᵢεᵢ'Ẋᵢ]`, `Ẋᵢ = MᵢXᵢ`, whatever the fixed effects `uᵢ`.
Corollary of Hayashi's Proposition 5.4 (`prop_5_4_a`) applied to the zero-filled data
(`asy_unbModel`), since `MᵢYᵢ = annihD(sᵢ)(SᵢXᵢβ + Sᵢεᵢ)`. -/
theorem theorem_17_3 [IsProbabilityMeasure P] (h : Assumption173 P X xO eO sO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFEu X xO sO (asyY X xO eO β u)) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      (asyFEu X xO sO (asyY X xO eO β u) n ω - β)) atTop id (fun _ => P)
      (multivariateGaussian 0 ((asyQTu P xO sO X)⁻¹ * asyOmegaTu P xO sO eO X *
        (asyQTu P xO sO X)⁻¹)) := by
  have hp := prop_5_4_a (asy_unbModel h β)
  have h1 : ∀ o, asyM (sO o) * xO o = annihD (sO o) * (diagonal (sO o) * xO o) := fun o => by
    rw [asyM, Matrix.mul_assoc]
  have h2 : ∀ i ω, asyM (sO (X i ω)) *ᵥ asyY X xO eO β u i ω =
      annihD (sO (X i ω)) *ᵥ ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp +
        diagonal (sO (X i ω)) *ᵥ eO (X i ω)) := fun i ω => by
    have hS : diagonal (sO (X i ω)) *ᵥ asyY X xO eO β u i ω =
        ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp + diagonal (sO (X i ω)) *ᵥ
          eO (X i ω)) + u i ω • sO (X i ω) := by
      ext t
      simp only [asyY, Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ← Matrix.mulVec_mulVec]
      ring
    rw [asyM, ← Matrix.mulVec_mulVec, hS, Matrix.mulVec_add, Matrix.mulVec_smul,
      unb_annihD_mulVec_self, smul_zero, add_zero]
  have hest : asyFEu X xO sO (asyY X xO eO β u) = feEstT
      (fun i ω => annihD (sO (X i ω)) * (diagonal (sO (X i ω)) * xO (X i ω)))
      (fun i ω => annihD (sO (X i ω)) *ᵥ ((diagonal (sO (X i ω)) * xO (X i ω)) *ᵥ β.ofLp +
        diagonal (sO (X i ω)) *ᵥ eO (X i ω))) := by
    simp only [asyFEu, h1, h2]
  have hA : feA P (fun o => annihD (sO o) * (diagonal (sO o) * xO o)) X = asyQTu P xO sO X := by
    simp only [asyQTu, h1]
  have hv : ∀ o, feFv (annihD (sO o) * (diagonal (sO o) * xO o))
      (annihD (sO o) *ᵥ (diagonal (sO o) *ᵥ eO o)) = feFv (asyM (sO o) * xO o) (eO o) :=
    fun o => by
      rw [← h1, Matrix.mulVec_mulVec, ← asyM, asy_Fv_M _ (h.s01 o)]
  have hS : feS P (fun o => annihD (sO o) * (diagonal (sO o) * xO o))
      (fun o => annihD (sO o) *ᵥ (diagonal (sO o) *ᵥ eO o)) X = asyOmegaTu P xO sO eO X := by
    simp only [asyOmegaTu, feS, hv]
  rw [hest, ← hA, ← hS]
  exact hp

/-! ### Gaussian panels satisfying Assumptions 17.2 and 17.3 -/

/-- The instance regressor (`T = 2`, `k = 1`): `Xᵢ = (ξᵢ, −ξᵢ)'`, on Hayashi's Gaussian sample
space with observation `oᵢ = (εᵢ, ξᵢ, ζᵢ)`. -/
def asyInstX : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => !![o.2.1; -o.2.1]

/-- The instance error `εᵢ = (εᵢ, −εᵢ)'` (serially correlated, as Theorem 17.2 allows). -/
def asyInstE : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.1, -o.1]

/-- `Xᵢ = (ξᵢ, −ξᵢ)'` is already in deviations from its time mean: `MXᵢ = Xᵢ`. -/
theorem asy_inst_within (o : ℝ × ℝ × ℝ) : withinQ (Fin 2) * asyInstX o = asyInstX o := by
  ext m a
  fin_cases m <;> fin_cases a <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply, asyInstX] <;> ring

open Hayashi.SingleEquationGMM in
/-- For the instance, `Q_T = E[Ẋᵢ'Ẋᵢ] = E[2ξᵢ²] = 2`. -/
theorem asy_inst_QT : asyQT ginstP asyInstX (fun t ω => ω t) = (2 : ℝ) • 1 := by
  have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, ((asyInstX (ω 0))ᵀ * asyInstX (ω 0)) 0 0 =
      2 * ginstMono 0 2 0 0 ω := fun ω => by
    simp [Matrix.mul_apply, Fin.sum_univ_two, asyInstX, ginstMono]
    ring
  ext a b
  fin_cases a
  fin_cases b
  simp only [asyQT, feA, Matrix.of_apply, asy_inst_within]
  simp only [Fin.zero_eta, Fin.isValue, e]
  rw [integral_const_mul, ginst_E]
  simp [ginst_m2]

open Hayashi.SingleEquationGMM in
/-- `E[Xᵢₛεᵢₜ] = ±E[ξᵢεᵢ] = 0` for the instance. -/
theorem asy_inst_orth (s t : Fin 2) (a : Fin 1) :
    ∫ ω, asyInstX ((fun t ω => ω t : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) 0 ω) s a *
      asyInstE ((fun t ω => ω t : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ) 0 ω) t ∂ginstP = 0 := by
  have e : (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstX (ω 0) s a * asyInstE (ω 0) t) =
      fun ω => ((![1, -1] : Fin 2 → ℝ) s * (![1, -1] : Fin 2 → ℝ) t) * ginstMono 1 1 0 0 ω := by
    funext ω
    fin_cases s <;> fin_cases t <;> fin_cases a <;> simp [asyInstX, asyInstE, ginstMono] <;> ring
  change ∫ ω, asyInstX (ω 0) s a * asyInstE (ω 0) t ∂ginstP = 0
  rw [e, integral_const_mul, ginst_E]
  simp

open Hayashi.SingleEquationGMM in
/-- The instance has every moment: `E εᵢₜ⁴ < ∞`. -/
theorem asy_inst_e_four (t : Fin 2) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t) 4 ginstP := by
  fin_cases t
  · exact InstrumentalVariables.inst_memLp_e 4 (by simp)
  · exact (InstrumentalVariables.inst_memLp_e 4 (by simp)).neg

open Hayashi.SingleEquationGMM in
/-- The instance has every moment: `E Xᵢₜ⁴ < ∞`. -/
theorem asy_inst_x_four (t : Fin 2) (a : Fin 1) :
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstX (ω 0) t a) 4 ginstP := by
  fin_cases t <;> fin_cases a
  · exact InstrumentalVariables.inst_memLp_xi 4 (by simp)
  · exact (InstrumentalVariables.inst_memLp_xi 4 (by simp)).neg

/-- The instance regressor is measurable. -/
theorem asy_inst_meas_x : Measurable asyInstX := by
  refine Measurable.of_eval_matrix _ fun m a => ?_
  fin_cases m <;> fin_cases a <;> simp only [asyInstX] <;> fun_prop

/-- The instance error is measurable. -/
theorem asy_inst_meas_e : Measurable asyInstE := by
  refine measurable_pi_iff.2 fun t => ?_
  fin_cases t <;> simp only [asyInstE] <;> fun_prop

open Hayashi.SingleEquationGMM in
/-- **Non-vacuity of Assumption 17.2** (Hansen, p. 623): the i.i.d. Gaussian panel with `T = 2`,
`k = 1`, `Xᵢ = (ξᵢ, −ξᵢ)'`, `εᵢ = (εᵢ, −εᵢ)'` (`εᵢ`, `ξᵢ` independent `N(0, 1)`) satisfies
Assumption 17.2, with `Q_T = 2`; hence Theorem 17.2 applies to it. -/
theorem asy_assumption172_instance :
    Assumption172 ginstP (fun t ω => ω t) asyInstX asyInstE := by
  refine ⟨by simp, ginst_sample.1, asy_inst_meas_x, asy_inst_meas_e, asy_inst_orth, ?_,
    asy_inst_e_four, asy_inst_x_four⟩
  rw [asy_inst_QT]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- With full selection `sᵢ = 1`, Hansen's `Mᵢ` is the balanced within operator. -/
theorem asy_M_one : asyM (fun _ : ι => (1 : ℝ)) = withinQ ι := by
  rw [asyM, unb_annihD_one, Matrix.diagonal_one, Matrix.mul_one]

open Hayashi.SingleEquationGMM Hayashi.MultipleEquationGMM in
/-- **Non-vacuity of Assumption 17.3** (Hansen, p. 625): the Gaussian panel of
`asy_assumption172_instance`, every period observed (`sᵢ = (1, 1)`), satisfies Assumption 17.3:
`εᵢ` is independent of `(ξᵢ, ζᵢ)`, so `E[εᵢₜ | Xᵢ, sᵢ] = 0`. -/
theorem asy_assumption173_instance :
    Assumption173 ginstP (fun t ω => ω t) asyInstX asyInstE (fun _ _ => 1) := by
  have := ginst_isProb
  have h172 := asy_assumption172_instance
  refine ⟨h172.iid, h172.meas_x, h172.meas_e, measurable_const, fun _ _ => Or.inr rfl,
    fun t => ?_, ?_, h172.e_four, h172.x_four⟩
  · have hm : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2 :=
      (measurable_pi_apply 0).snd
    have hg : Measurable fun r : ℝ => (![r, -r] : Fin 2 → ℝ) t := by
      fin_cases t
      · exact measurable_id
      · exact measurable_neg
    have hind : IndepFun (fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t)
        (fun ω => (ω 0).2) ginstP :=
      (ginst_indep 0).comp hg measurable_id
    have hf : Measurable fun ω : ℕ → ℝ × ℝ × ℝ => asyInstE (ω 0) t :=
      hg.comp (measurable_pi_apply 0).fst
    have hG : MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ =>
        (asyInstX (ω 0), fun _ : Fin 2 => (1 : ℝ))) inferInstance ≤
        MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).2) inferInstance := by
      have hφ : Measurable fun q : ℝ × ℝ =>
          ((!![q.1; -q.1] : Matrix (Fin 2) (Fin 1) ℝ), fun _ : Fin 2 => (1 : ℝ)) := by
        refine Measurable.prodMk (Measurable.of_eval_matrix _ fun m a => ?_) measurable_const
        fin_cases m <;> fin_cases a
        · exact measurable_fst
        · exact measurable_fst.neg
      have e : (fun ω : ℕ → ℝ × ℝ × ℝ =>
          (asyInstX (ω 0), fun _ : Fin 2 => (1 : ℝ))) =
          (fun q : ℝ × ℝ => ((!![q.1; -q.1] : Matrix (Fin 2) (Fin 1) ℝ),
            fun _ : Fin 2 => (1 : ℝ))) ∘ fun ω => (ω 0).2 := rfl
      rw [e, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ.comap_le
    refine (minst_condExp_const hf hm hind hG).trans (Eventually.of_forall fun ω => ?_)
    have h0 : ∫ ω, asyInstE (ω 0) t ∂ginstP = 0 := by
      have e1 : ∫ ω, ginstMono 1 0 0 0 ω ∂ginstP = 0 := by
        rw [ginst_E]
        simp
      fin_cases t
      · simpa [asyInstE, ginstMono] using e1
      · simp only [asyInstE]
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [integral_neg]
        simpa [ginstMono] using e1
    simp [h0]
  · have h : asyQTu ginstP asyInstX (fun _ _ => 1) (fun t ω => ω t) =
        asyQT ginstP asyInstX (fun t ω => ω t) := by
      simp only [asyQTu, asyQT, asy_M_one]
    rw [h]
    exact h172.posDef

/-! ### Exercise 17.9: the differenced estimator -/

/-- Hansen, **(17.30)**, p. 612: the differenced estimator from the first `N` individuals,
`β̂_Δ = ((1/N)ΣΔXᵢ'ΔXᵢ)⁻¹(1/N)ΣΔXᵢ'ΔYᵢ`, `ΔXᵢ = DᵢXᵢ`, with `Dᵢ = C'` the transpose of Hayashi's
first-difference matrix `C = firstDiff m` (`T = m + 1`). -/
noncomputable def asyFD {m : ℕ} (X : ℕ → Ω → O) (xO : O → Matrix (Fin (m + 1)) k ℝ)
    (y : ℕ → Ω → Fin (m + 1) → ℝ) : ℕ → Ω → EuclideanSpace ℝ k :=
  feEstT (fun i ω => (firstDiff m)ᵀ * xO (X i ω)) (fun i ω => (firstDiff m)ᵀ *ᵥ y i ω)

omit [DecidableEq ι] [DecidableEq k] [MeasurableSpace O] [Fintype k] in
/-- `E[(AXᵢ)'(Bεᵢ)] = 0` for constant matrices `A`, `B` when `E[Xᵢₛεᵢₜ] = 0` for all `s, t`. -/
theorem asy_orth_lin {κ : Type*} [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Matrix ι k ℝ} {e : Ω → ι → ℝ} (hx : ∀ t a, MemLp (fun ω => x ω t a) 4 P)
    (he : ∀ t, MemLp (fun ω => e ω t) 4 P) (horth : ∀ s t a, ∫ ω, x ω s a * e ω t ∂P = 0)
    (A B : Matrix κ ι ℝ) (a : k) : ∫ ω, feFv (A * x ω) (B *ᵥ e ω) a ∂P = 0 := by
  have hint : ∀ r q c d, Integrable (fun ω => c * (d * (x ω r a * e ω q))) P := fun r q c d =>
    ((asy_integrable_mul (hx r a) (he q)).const_mul d).const_mul c
  have hexp : ∀ ω, feFv (A * x ω) (B *ᵥ e ω) a =
      ∑ j, ∑ r, ∑ q, A j q * (B j r * (x ω q a * e ω r)) := fun ω => by
    rw [feasy_feFv_apply]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun q _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun r _ =>
    integrable_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [integral_finsetSum _ fun q _ => hint q r _ _]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_const_mul, integral_const_mul, horth q r a, mul_zero, mul_zero]

omit mΩ [MeasurableSpace O] in
/-- Hansen, (17.29), p. 612: `ΔYᵢ = ΔXᵢβ + Δεᵢ` (differencing removes `uᵢ`), so the differenced
estimator is Hayashi's estimator with regressor `ΔXᵢ` and error `Δεᵢ`. -/
theorem asy_fd_eq {m : ℕ} (X : ℕ → Ω → O) (xO : O → Matrix (Fin (m + 1)) k ℝ)
    (eO : O → Fin (m + 1) → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    asyFD X xO (asyY X xO eO β u) = feEstT (fun i ω => (firstDiff m)ᵀ * xO (X i ω))
      (fun i ω => ((firstDiff m)ᵀ * xO (X i ω)) *ᵥ β.ofLp + (firstDiff m)ᵀ *ᵥ eO (X i ω)) := by
  have hu : ∀ c : ℝ, (firstDiff m)ᵀ *ᵥ (fun _ => c) = 0 := fun c => by
    have e : (fun _ : Fin (m + 1) => c) = c • fun _ => (1 : ℝ) := by
      funext t
      simp
    rw [e, Matrix.mulVec_smul, (exercise_5_2_a_diff m).2, smul_zero]
  have h : ∀ i ω, (firstDiff m)ᵀ *ᵥ asyY X xO eO β u i ω =
      ((firstDiff m)ᵀ * xO (X i ω)) *ᵥ β.ofLp + (firstDiff m)ᵀ *ᵥ eO (X i ω) := fun i ω => by
    rw [asyY, Matrix.mulVec_add, Matrix.mulVec_add, hu, add_zero, Matrix.mulVec_mulVec]
  funext n ω
  simp only [asyFD, h]

/-- Hansen, **Exercise 17.9** (p. 652): a version of Theorem 17.2 for the differenced estimator
(17.30). Strict exogeneity (17.2.3) can be weakened to the orthogonality of the differenced
regressors and errors, `E[ΔXᵢ'Δεᵢ] = Σₜ E[ΔXᵢₜΔεᵢₜ] = 0` (implied by 17.2.3,
`asy_fd_orth_of_strict`, but strictly weaker, `asy_fd_weaker`). Under it, with i.i.d.
individuals, `Q_Δ = E[ΔXᵢ'ΔXᵢ] > 0` and fourth moments, `β̂_Δ →p β` and
`√N(β̂_Δ − β) →d N(0, Q_Δ⁻¹Ω_ΔQ_Δ⁻¹)`, `Ω_Δ = E[ΔXᵢ'ΔεᵢΔεᵢ'ΔXᵢ]`, whatever the effects `uᵢ`. -/
theorem exercise_17_9 {m : ℕ} [IsProbabilityMeasure P] {xO : O → Matrix (Fin (m + 1)) k ℝ}
    {eO : O → Fin (m + 1) → ℝ} (hX : RandomSample P X) (hx : Measurable xO)
    (he : Measurable eO)
    (horth : ∀ a, ∫ ω, feFv ((firstDiff m)ᵀ * xO (X 0 ω)) ((firstDiff m)ᵀ *ᵥ eO (X 0 ω)) a ∂P
      = 0)
    (hQ : (feA P (fun o => (firstDiff m)ᵀ * xO o) X).PosDef)
    (he4 : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P)
    (hx4 : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P) (β : EuclideanSpace ℝ k)
    (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (asyFD X xO (asyY X xO eO β u)) atTop (fun _ => β) ∧
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (asyFD X xO (asyY X xO eO β u) n ω - β))
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((feA P (fun o => (firstDiff m)ᵀ * xO o) X)⁻¹ *
        feS P (fun o => (firstDiff m)ᵀ * xO o) (fun o => (firstDiff m)ᵀ *ᵥ eO o) X *
        (feA P (fun o => (firstDiff m)ᵀ * xO o) X)⁻¹)) := by
  have hF := asy_measurable_within (firstDiff m)ᵀ hx
  have hE : Measurable fun o => (firstDiff m)ᵀ *ᵥ eO o :=
    feasy_measurable_mulVec measurable_const he
  have hF4 := asy_memLp_mul (firstDiff m)ᵀ hx4
  have hE4 := asy_memLp_mulVec (firstDiff m)ᵀ he4
  have hFF : ∀ j a b, Integrable (fun ω => ((firstDiff m)ᵀ * xO (X 0 ω)) j a *
      ((firstDiff m)ᵀ * xO (X 0 ω)) j b) P := fun j a b =>
    asy_integrable_mul (hF4 j a) (hF4 j b)
  rw [asy_fd_eq]
  exact ⟨feasy_consistent hX hF hE hFF (fun j a => asy_integrable_mul (hF4 j a) (hE4 j)) horth
    hQ.det_pos.ne' β,
    feasy_normal hX hF hE hFF horth (asy_memLp_Fv hF4 hE4) hQ.det_pos.ne' β⟩

omit [DecidableEq k] [Fintype k] [MeasurableSpace O] in
/-- Hansen, Exercise 17.9: strict exogeneity (Assumption 17.2.3) implies the orthogonality
`E[ΔXᵢ'Δεᵢ] = 0` used by `exercise_17_9`. -/
theorem asy_fd_orth_of_strict {m : ℕ} [IsProbabilityMeasure P]
    {xO : O → Matrix (Fin (m + 1)) k ℝ} {eO : O → Fin (m + 1) → ℝ}
    (he4 : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P)
    (hx4 : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 4 P)
    (horth : ∀ s t a, ∫ ω, xO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0) (a : k) :
    ∫ ω, feFv ((firstDiff m)ᵀ * xO (X 0 ω)) ((firstDiff m)ᵀ *ᵥ eO (X 0 ω)) a ∂P = 0 :=
  asy_orth_lin hx4 he4 horth _ _ a

/-- The panel of `asy_fd_weaker` (`T = 2`, `k = 1`): `Xᵢ = (0, ξᵢ)'`. -/
def asyFdX : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun o => !![0; o.2.1]

/-- The panel of `asy_fd_weaker`: `εᵢ = (ξᵢ + εᵢ, ξᵢ + 2εᵢ)'`. -/
def asyFdE : ℝ × ℝ × ℝ → Fin 2 → ℝ := fun o => ![o.2.1 + o.1, o.2.1 + 2 * o.1]

/-- `ΔXᵢ = ξᵢ`. -/
theorem asy_fd_DX (o : ℝ × ℝ × ℝ) : (firstDiff 1)ᵀ * asyFdX o = !![o.2.1] := by
  ext j a
  fin_cases j
  fin_cases a
  simp [firstDiff, Matrix.mul_apply, Fin.sum_univ_two, asyFdX]

/-- `Δεᵢ = εᵢ`. -/
theorem asy_fd_De (o : ℝ × ℝ × ℝ) : (firstDiff 1)ᵀ *ᵥ asyFdE o = ![o.1] := by
  ext j
  fin_cases j
  simp [firstDiff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, asyFdE]
  ring

open Hayashi.SingleEquationGMM in
/-- Hansen, Exercise 17.9: the orthogonality `E[ΔXᵢ'Δεᵢ] = 0` is strictly weaker than strict
exogeneity. For the Gaussian panel `Xᵢ = (0, ξᵢ)'`, `εᵢ = (ξᵢ + εᵢ, ξᵢ + 2εᵢ)'`, all the
hypotheses of `exercise_17_9` hold (`ΔXᵢ = ξᵢ`, `Δεᵢ = εᵢ`, `Q_Δ = 1`), but
`E[Xᵢ₂εᵢ₁] = E[ξᵢ²] = 1 ≠ 0`, so Assumption 17.2.3 fails. -/
theorem asy_fd_weaker :
    RandomSample ginstP (fun t ω => ω t) ∧ Measurable asyFdX ∧ Measurable asyFdE ∧
    (∀ a, ∫ ω, feFv ((firstDiff 1)ᵀ * asyFdX (ω 0)) ((firstDiff 1)ᵀ *ᵥ asyFdE (ω 0)) a
      ∂ginstP = 0) ∧
    (feA ginstP (fun o => (firstDiff 1)ᵀ * asyFdX o) (fun t ω => ω t)).PosDef ∧
    (∀ t, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdE (ω 0) t) 4 ginstP) ∧
    (∀ t a, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdX (ω 0) t a) 4 ginstP) ∧
    ∫ ω, asyFdX (ω 0) 1 0 * asyFdE (ω 0) 0 ∂ginstP ≠ 0 := by
  have := ginst_isProb
  have hxi := InstrumentalVariables.inst_memLp_xi 4 (by simp)
  have heps := InstrumentalVariables.inst_memLp_e 4 (by simp)
  refine ⟨ginst_sample.1, ?_, ?_, fun a => ?_, ?_, fun t => ?_, fun t a => ?_, ?_⟩
  · refine Measurable.of_eval_matrix _ fun m a => ?_
    fin_cases m <;> fin_cases a
    · exact measurable_const
    · exact measurable_fst.comp measurable_snd
  · refine measurable_pi_iff.2 fun t => ?_
    fin_cases t
    · exact (measurable_fst.comp measurable_snd).add measurable_fst
    · exact (measurable_fst.comp measurable_snd).add (measurable_fst.const_mul 2)
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => feFv ((firstDiff 1)ᵀ * asyFdX (ω 0))
        ((firstDiff 1)ᵀ *ᵥ asyFdE (ω 0)) a) = ginstMono 1 1 0 0 := by
      funext ω
      fin_cases a
      simp [asy_fd_DX, asy_fd_De, feasy_feFv_apply, ginstMono, mul_comm]
    rw [e, ginst_E]
    simp
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (((firstDiff 1)ᵀ * asyFdX (ω 0))ᵀ *
        ((firstDiff 1)ᵀ * asyFdX (ω 0))) 0 0 = ginstMono 0 2 0 0 ω := fun ω => by
      simp [asy_fd_DX, Matrix.mul_apply, ginstMono, sq]
    have hA : feA ginstP (fun o => (firstDiff 1)ᵀ * asyFdX o) (fun t ω => ω t) = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      simp only [feA, Matrix.of_apply]
      simp only [Fin.zero_eta, Fin.isValue, e]
      rw [ginst_E]
      simp [ginst_m2]
    rw [hA]
    exact Matrix.PosDef.one
  · fin_cases t
    · exact hxi.add heps
    · exact hxi.add (heps.const_mul 2)
  · fin_cases t <;> fin_cases a
    · exact memLp_const 0
    · exact hxi
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => asyFdX (ω 0) 1 0 * asyFdE (ω 0) 0) =
        fun ω => ginstMono 0 2 0 0 ω + ginstMono 1 1 0 0 ω := by
      funext ω
      simp [asyFdX, asyFdE, ginstMono]
      ring
    rw [e, integral_add (ginst_int_mono _ _ _ _) (ginst_int_mono _ _ _ _), ginst_E, ginst_E]
    simp [ginst_m2]

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Fixed-effects instrumental variables

Hansen, *Econometrics* (2022), §§17.28–17.31, pp. 631–634.

Proved:
* (17.69): the stacked model `Y = Xβ + Du + ε` (`eq_17_69`);
* §17.28, p. 632: 2SLS of `Y` on `(D, X)` with instruments `(D, Z)` gives, for `β`, the 2SLS
  estimator on the within-transformed data, `β̂_2sls = (Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)`
  (`fiv_within`), a corollary of Hansen's (12.32) (`eq_12_32`) with `M_D = diag{Mᵢ}`
  (`pnl_annMat_D`); the dummies are listed first, Hansen's `(X, D)` order being a relabelling;
* §17.31, p. 634: `Ż'Du = 0` (`fiv_Zdot_D`), the population moments
  `E[Żᵢ'(Ẏᵢ − Ẋᵢβ)] = 0` at the true `β` (`fiv_moment`), and the just-identified 2SLS solves
  `Ż'(Ẏ − Ẋβ̂) = 0` (`fiv_just_solves`);
* **Assumption 17.4** (`Assumption174`) and **Theorem 17.4** (`theorem_17_4`):
  `√N(β̂_2sls − β) →d N(0, V_β)`,
  `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹(Q_ZX'Q_ZZ⁻¹Ω_ZεQ_ZZ⁻¹Q_ZX)(Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹`, following
  Hayashi's proof of Proposition 3.1(b) (`prop_3_1_b`) with `Â = (1/N)ΣŻᵢ'Ẋᵢ`,
  `Ŵ = ((1/N)ΣŻᵢ'Żᵢ)⁻¹`, `ḡ = (1/N)ΣŻᵢ'εᵢ`; consistency (`fiv_consistent`); the homoskedastic
  form `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹σ²` when `Ω_Zε = σ²Q_ZZ` (`fiv_homoskedastic`);
* non-vacuity: Assumption 17.2 with `Zᵢ = Xᵢ` gives Assumption 17.4 (`fiv_assumption174_of_172`),
  so the Gaussian panel of `asy_assumption172_instance` satisfies it
  (`fiv_assumption174_instance`).

Correction: the printed `V_β` of Theorem 17.4 writes `Ω_ZZ`, which is not defined; it is
`Q_ZZ = E[Żᵢ'Żᵢ]` of Assumption 17.4.4.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.MatrixAlgebra Hayashi.LargeSampleTheory
open Hayashi.PanelData Hayashi.SingleEquationGMM

/-! ### §17.28: the within form of fixed-effects 2SLS -/

/-- Hansen, **(17.69)**, p. 631: stacking `Yᵢ = Xᵢβ + 1ᵢuᵢ + εᵢ` gives `Y = Xβ + Du + ε`. -/
theorem eq_17_69 {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*} {k : Type*}
    [Fintype k] (X : ∀ i, Matrix (τ i) k ℝ) (β : k → ℝ)
    (u : N → ℝ) (ε : ∀ i, τ i → ℝ) :
    pnlStackV (fun i => X i *ᵥ β + (fun _ => u i) + ε i) =
      pnlStack X *ᵥ β + pnlD N τ *ᵥ u + pnlStackV ε := by
  ext ⟨i, t⟩
  simp only [pnlStackV, pnlStack, pnlD, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- 2SLS with instruments `MZ` for a symmetric idempotent `M`: `X'P_{MZ}X = (MX)'P_{MZ}(MX)` and
`X'P_{MZ}Y = (MX)'P_{MZ}(MY)`, so the coefficient is 2SLS on the transformed data. -/
theorem fiv_tsls_annih {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] (M : Matrix m m ℝ) (hMt : Mᵀ = M) (hMM : M * M = M) (Z : Matrix m l ℝ)
    (X : Matrix m k ℝ) (y : m → ℝ) :
    (Xᵀ * projMat (M * Z) * X)⁻¹ *ᵥ ((Xᵀ * projMat (M * Z)) *ᵥ y) =
      Hansen.InstrumentalVariables.tslsData (M * Z) (M * X) (M *ᵥ y) := by
  have hMMZ : M * (M * Z) = M * Z := by rw [← Matrix.mul_assoc, hMM]
  have hPM : projMat (M * Z) * M = projMat (M * Z) := by
    simp only [projMat, Matrix.transpose_mul, hMt, Matrix.mul_assoc, hMMZ, hMM]
  have hMP : M * projMat (M * Z) = projMat (M * Z) := by
    calc M * projMat (M * Z) = (projMat (M * Z) * M)ᵀ := by
          rw [Matrix.transpose_mul, idem_projMat_transpose, hMt]
      _ = projMat (M * Z) := by rw [hPM, idem_projMat_transpose]
  have h1 : (M * X)ᵀ * projMat (M * Z) * (M * X) = Xᵀ * projMat (M * Z) * X := by
    calc (M * X)ᵀ * projMat (M * Z) * (M * X) = Xᵀ * (M * projMat (M * Z) * M) * X := by
          rw [Matrix.transpose_mul, hMt]
          simp only [Matrix.mul_assoc]
      _ = Xᵀ * projMat (M * Z) * X := by rw [hMP, hPM]
  have h2 : ((M * X)ᵀ * projMat (M * Z)) *ᵥ (M *ᵥ y) = (Xᵀ * projMat (M * Z)) *ᵥ y := by
    calc ((M * X)ᵀ * projMat (M * Z)) *ᵥ (M *ᵥ y) = (Xᵀ * (M * projMat (M * Z) * M)) *ᵥ y := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, hMt]
          simp only [Matrix.mul_assoc]
      _ = (Xᵀ * projMat (M * Z)) *ᵥ y := by rw [hMP, hPM]
  rw [Hansen.InstrumentalVariables.tslsData, h1, h2]

/-- Hansen, §17.28, p. 632: the 2SLS estimator of the fixed-effects model, 2SLS of `Y` on
`(D, X)` with instruments `(D, Z)`, gives for `β` the 2SLS estimator on the within-transformed
data, `β̂_2sls = (Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)` (Hansen's (12.32), `eq_12_32`, with
`M_D = diag{Mᵢ}`, `M_DY = Ẏ`, `M_DX = Ẋ`, `M_DZ = Ż`). -/
theorem fiv_within {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] [∀ i, Nonempty (τ i)] {k l : Type*}
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] (X : ∀ i, Matrix (τ i) k ℝ)
    (Z : ∀ i, Matrix (τ i) l ℝ) (y : ∀ i, τ i → ℝ)
    (h2 : ((pnlStack fun i => withinQ (τ i) * Z i)ᵀ *
      (pnlStack fun i => withinQ (τ i) * Z i)).det ≠ 0)
    (hZ : ((fromCols (pnlD N τ) (pnlStack Z))ᵀ * fromCols (pnlD N τ) (pnlStack Z)).det ≠ 0)
    (hX : ((fromCols (pnlD N τ) (projMat (fromCols (pnlD N τ) (pnlStack Z)) * pnlStack X))ᵀ *
      fromCols (pnlD N τ) (projMat (fromCols (pnlD N τ) (pnlStack Z)) * pnlStack X)).det ≠ 0) :
    (fun j => Hansen.InstrumentalVariables.tslsData (fromCols (pnlD N τ) (pnlStack Z))
        (fromCols (pnlD N τ) (pnlStack X)) (pnlStackV y) (Sum.inr j)) =
      Hansen.InstrumentalVariables.tslsData (pnlStack fun i => withinQ (τ i) * Z i)
        (pnlStack fun i => withinQ (τ i) * X i) (pnlStackV fun i => withinQ (τ i) *ᵥ y i) := by
  have hD := pnl_D_gram_det (N := N) (τ := τ)
  have hZw := (eq_17_19 Z y).2
  have hXw := (eq_17_19 X y).2
  have hYw := (eq_17_19 X y).1
  rw [← hZw] at h2
  rw [Hansen.InstrumentalVariables.eq_12_32 (pnlD N τ) (pnlStack Z) hD h2 hZ (pnlStack X)
    (pnlStackV y) hX, fiv_tsls_annih _ (idem_annMat_transpose _)
    (idem_annMat_idempotent _ hD), hZw, hXw, hYw]

/-- Hansen, §17.28, p. 632, in the printed form: the within 2SLS estimator is
`(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)` (Hansen's (12.29), `eq_12_29`). -/
theorem fiv_within_eq {m k l : Type*} [Fintype m] [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] (Zd : Matrix m l ℝ) (Xd : Matrix m k ℝ) (yd : m → ℝ)
    (hZ : (Zdᵀ * Zd).det ≠ 0) :
    Hansen.InstrumentalVariables.tslsData Zd Xd yd =
      (Xdᵀ * Zd * (Zdᵀ * Zd)⁻¹ * (Zdᵀ * Xd))⁻¹ *ᵥ ((Xdᵀ * Zd * (Zdᵀ * Zd)⁻¹ * Zdᵀ) *ᵥ yd) :=
  (Hansen.InstrumentalVariables.eq_12_29 Zd Xd yd hZ).2.symm

/-! ### §17.31: moment conditions -/

/-- Hansen, §17.31, p. 634: `Ż'Du = Z'M_DDu = 0`, since `u` enters through the column space of
`D`. -/
theorem fiv_Zdot_D {N : Type*} [Fintype N] [DecidableEq N] {τ : N → Type*}
    [∀ i, Fintype (τ i)] [∀ i, DecidableEq (τ i)] [∀ i, Nonempty (τ i)] {l : Type*}
    (Z : ∀ i, Matrix (τ i) l ℝ) (u : N → ℝ) :
    (pnlStack fun i => withinQ (τ i) * Z i)ᵀ *ᵥ (pnlD N τ *ᵥ u) = 0 := by
  rw [← (eq_17_19 Z (fun i _ => (0 : ℝ))).2, Matrix.transpose_mul, idem_annMat_transpose,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, idem_annMat_mul_self _ pnl_D_gram_det,
    Matrix.mul_zero, Matrix.zero_mulVec]

/-- Hansen, §17.31, p. 634: the just-identified 2SLS estimator solves the sample moment equations
`Ż'(Ẏ − Ẋβ̂) = 0` (`ℓ = k`, `Ż'Ẋ` and `Ż'Ż` nonsingular; `β̂_2sls = (Ż'Ẋ)⁻¹Ż'Ẏ` by Hansen's
`est_tsls_just`). -/
theorem fiv_just_solves {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (Zd Xd : Matrix m k ℝ) (yd : m → ℝ) (hZ : (Zdᵀ * Zd).det ≠ 0) (hZX : (Zdᵀ * Xd).det ≠ 0) :
    Zdᵀ *ᵥ (yd - Xd *ᵥ Hansen.InstrumentalVariables.tslsData Zd Xd yd) = 0 := by
  classical
  rw [Hansen.InstrumentalVariables.est_tsls_just Zd Xd yd hZ hZX,
    Hansen.InstrumentalVariables.ivData,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hZX), Matrix.one_mulVec, sub_self]

/-! ### Assumption 17.4 and Theorem 17.4 -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ι k l O : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [MeasurableSpace O]

/-- Hansen, (17.70) and Assumption 17.4.4, p. 633: `Q_ZZ = E[Żᵢ'Żᵢ]`, `Żᵢ = MZᵢ`. -/
noncomputable def fivQZZ (P : Measure Ω) (zO : O → Matrix ι l ℝ) (X : ℕ → Ω → O) :
    Matrix l l ℝ :=
  feA P (fun o => withinQ ι * zO o) X

/-- Hansen, (17.71) and Assumption 17.4.5, p. 633: `Q_ZX = E[Żᵢ'Ẋᵢ]` (`ℓ × k`). -/
noncomputable def fivQZX (P : Measure Ω) (zO : O → Matrix ι l ℝ) (xO : O → Matrix ι k ℝ)
    (X : ℕ → Ω → O) : Matrix l k ℝ :=
  Matrix.of fun a b => ∫ ω, ((withinQ ι * zO (X 0 ω))ᵀ * (withinQ ι * xO (X 0 ω))) a b ∂P

/-- Hansen, Theorem 17.4, p. 633: `Ω_Zε = E[Żᵢ'εᵢεᵢ'Żᵢ]`. -/
noncomputable def fivOmega (P : Measure Ω) (zO : O → Matrix ι l ℝ) (eO : O → ι → ℝ)
    (X : ℕ → Ω → O) : Matrix l l ℝ :=
  feS P (fun o => withinQ ι * zO o) eO X

/-- `Q̂_ZX = (1/N)ΣŻᵢ'Ẋᵢ`. -/
noncomputable def fivSZX (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (xO : O → Matrix ι k ℝ)
    (n : ℕ) (ω : Ω) : Matrix l k ℝ :=
  sampleMeanMat (fun i ω => (withinQ ι * zO (X i ω))ᵀ * (withinQ ι * xO (X i ω))) n ω

/-- `Q̂_ZZ = (1/N)ΣŻᵢ'Żᵢ`. -/
noncomputable def fivSZZ (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (n : ℕ) (ω : Ω) :
    Matrix l l ℝ :=
  feSFF (fun i ω => withinQ ι * zO (X i ω)) n ω

/-- `Q̂_ZY = (1/N)ΣŻᵢ'Ẏᵢ`. -/
noncomputable def fivSZY (X : ℕ → Ω → O) (zO : O → Matrix ι l ℝ) (y : ℕ → Ω → ι → ℝ) (n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ l :=
  feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => withinQ ι *ᵥ y i ω) n ω

/-- Hansen, §17.28, p. 632: the fixed-effects 2SLS estimator from the first `N` individuals,
`β̂_2sls = (Q̂_ZX'Q̂_ZZ⁻¹Q̂_ZX)⁻¹Q̂_ZX'Q̂_ZZ⁻¹Q̂_ZY` (Hayashi's `gmmCoef` with `Â = Q̂_ZX`,
`Ŵ = Q̂_ZZ⁻¹`), the sample-moment form of `(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẋ)⁻¹(Ẋ'Ż(Ż'Ż)⁻¹Ż'Ẏ)`. -/
noncomputable def fivEst (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
    (y : ℕ → Ω → ι → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  gmmCoef (fivSZX X zO xO n ω) (fivSZZ X zO n ω)⁻¹ (fivSZY X zO y n ω)

variable (P : Measure Ω) (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
  (eO : O → ι → ℝ) in
/-- Hansen, **Assumption 17.4** (p. 633), for the balanced panel `Yᵢ = Xᵢβ + 1uᵢ + εᵢ` (17.4.1,
built into `asyY`): `(εᵢ, Xᵢ, Zᵢ)` are measurable functions of i.i.d. observations (17.4.2);
`E[Zᵢₛεᵢₜ] = 0` for all `s, t` (17.4.3); `Q_ZZ = E[Żᵢ'Żᵢ] > 0` (17.4.4);
`rank Q_ZX = k` (17.4.5); `E εᵢₜ⁴ < ∞` (17.4.6); `E‖Xᵢₜ‖² < ∞` (17.4.7); `E‖Zᵢₜ‖⁴ < ∞` (17.4.8);
moments coordinatewise. -/
structure Assumption174 : Prop where
  /-- 17.4.1: `T ≥ 2`. -/
  two_le : 2 ≤ Fintype.card ι
  /-- 17.4.2: the individuals are i.i.d. -/
  iid : RandomSample P X
  /-- `Xᵢ` is measurable. -/
  meas_x : Measurable xO
  /-- `Zᵢ` is measurable. -/
  meas_z : Measurable zO
  /-- `εᵢ` is measurable. -/
  meas_e : Measurable eO
  /-- 17.4.3: `E[Zᵢₛεᵢₜ] = 0` for all `s, t`. -/
  orth : ∀ s t a, ∫ ω, zO (X 0 ω) s a * eO (X 0 ω) t ∂P = 0
  /-- 17.4.4: `Q_ZZ > 0`. -/
  posDef : (fivQZZ P zO X).PosDef
  /-- 17.4.5: `rank Q_ZX = k`. -/
  rank : (fivQZX P zO xO X).rank = Fintype.card k
  /-- 17.4.6: `E εᵢₜ⁴ < ∞`. -/
  e_four : ∀ t, MemLp (fun ω => eO (X 0 ω) t) 4 P
  /-- 17.4.7: `E‖Xᵢₜ‖² < ∞`. -/
  x_two : ∀ t a, MemLp (fun ω => xO (X 0 ω) t a) 2 P
  /-- 17.4.8: `E‖Zᵢₜ‖⁴ < ∞`. -/
  z_four : ∀ t a, MemLp (fun ω => zO (X 0 ω) t a) 4 P

variable {P : Measure Ω} {X : ℕ → Ω → O} {xO : O → Matrix ι k ℝ} {zO : O → Matrix ι l ℝ}
  {eO : O → ι → ℝ}

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, p. 634: Assumption 17.4.3 gives `E[Żᵢ'εᵢ] = 0`. -/
theorem fiv_orth [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) (a : l) :
    ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) a ∂P = 0 := by
  simpa using asy_orth_lin h.z_four h.e_four h.orth (withinQ ι) 1 a

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, §17.31, p. 634: the population moment conditions `E[Żᵢ'(Ẏᵢ − Ẋᵢβ)] = 0` hold at the
true `β`, whatever the effects `uᵢ` (`Ẏᵢ − Ẋᵢβ = Mεᵢ`, `Żᵢ'Mεᵢ = Żᵢ'εᵢ`). -/
theorem fiv_moment [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (a : l) :
    ∫ ω, feFv (withinQ ι * zO (X 0 ω))
      (withinQ ι *ᵥ asyY X xO eO β u 0 ω - (withinQ ι * xO (X 0 ω)) *ᵥ β.ofLp) a ∂P = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have e : ∀ ω, withinQ ι *ᵥ asyY X xO eO β u 0 ω - (withinQ ι * xO (X 0 ω)) *ᵥ β.ofLp =
      withinQ ι *ᵥ eO (X 0 ω) := fun ω => by
    rw [asyY, eq_5_2_1, add_sub_cancel_left]
  simp only [e, asy_Fv_within]
  exact fiv_orth h a

omit mΩ [DecidableEq k] [DecidableEq l] [MeasurableSpace O] in
/-- The sample moments: `Q̂_ZY = Q̂_ZXβ + ḡ`, `ḡ = (1/N)ΣŻᵢ'εᵢ`, whatever the effects `uᵢ`. -/
theorem fiv_SZY [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ) (zO : O → Matrix ι l ℝ)
    (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    fivSZY X zO (asyY X xO eO β u) n ω = mulVecE (fivSZX X zO xO n ω) β +
      feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω := by
  have h : ∀ i ω, feFv (withinQ ι * zO (X i ω)) (withinQ ι *ᵥ asyY X xO eO β u i ω) =
      mulVecE ((withinQ ι * zO (X i ω))ᵀ * (withinQ ι * xO (X i ω))) β +
        feFv (withinQ ι * zO (X i ω)) (eO (X i ω)) := fun i ω => by
    rw [asyY, eq_5_2_1, ← asy_Fv_within (zO (X i ω)) (eO (X i ω))]
    ext a
    simp [feFv, mulVecE, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp only [fivSZY, feSFy, h, feasy_sampleMean_add, feasy_sampleMean_mulVecE]
  rfl

omit mΩ [MeasurableSpace O] in
/-- Hansen, p. 634 (as in Hayashi's (3.4.11)): `β̂_2sls − β = M̂ḡ + (M̂Q̂_ZX − I)β` with
`M̂ = (Q̂_ZX'ŴQ̂_ZX)⁻¹Q̂_ZX'Ŵ`, valid on every sample (the second term vanishes when
`Q̂_ZX'ŴQ̂_ZX` is nonsingular). -/
theorem fiv_decomp [Nonempty ι] (X : ℕ → Ω → O) (xO : O → Matrix ι k ℝ)
    (zO : O → Matrix ι l ℝ) (eO : O → ι → ℝ) (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    fivEst X xO zO (asyY X xO eO β u) n ω - β =
      mulVecE (((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ *
        (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹)
        (feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) +
      mulVecE (((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ *
        (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω - 1) β := by
  rw [fivEst, fiv_SZY, galg_coef_sub]

omit [DecidableEq k] [DecidableEq l] [Fintype k] [Fintype l] in
/-- `Ẋᵢ'`-type products are measurable. -/
theorem fiv_measurable_ZX (hz : Measurable zO) (hx : Measurable xO) :
    Measurable fun o => (withinQ ι * zO o)ᵀ * (withinQ ι * xO o) :=
  setup_measurable_matMul (Measurable.of_eval_matrix _ fun _ _ =>
    (asy_measurable_within (withinQ ι) hz).eval_matrix) (asy_measurable_within (withinQ ι) hx)

omit [DecidableEq k] [DecidableEq l] [Fintype l] in
/-- Hansen, p. 634 (WLLN): `Q̂_ZX →p Q_ZX`. -/
theorem fiv_plim_SZX [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) :
    PlimMat P (fivSZX X zO xO) (fivQZX P zO xO X) := fun a b =>
  (lln_matrix h.iid (M := fun o => (withinQ ι * zO o)ᵀ * (withinQ ι * xO o))
    (fun _ _ => (fiv_measurable_ZX h.meas_z h.meas_x).eval_matrix) (fun a b => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact integrable_finsetSum _ fun m _ =>
        ((asy_memLp_mul _ h.z_four m a).mono_exponent (p := 2) (by norm_num)).integrable_mul
          (asy_memLp_mul _ h.x_two m b)) a b).2

omit [DecidableEq k] in
/-- Hansen, p. 634 (WLLN): `Q̂_ZZ →p Q_ZZ`, hence `Ŵ = Q̂_ZZ⁻¹ →p Q_ZZ⁻¹`. -/
theorem fiv_plim_W [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO) :
    PlimMat P (fun n ω => (fivSZZ X zO n ω)⁻¹) (fivQZZ P zO X)⁻¹ := by
  have h1 : PlimMat P (feSFF (fun i ω => withinQ ι * zO (X i ω)))
      (feA P (fun o => withinQ ι * zO o) X) :=
    feasy_plim_SFF (FO := fun o => withinQ ι * zO o) h.iid
      (asy_measurable_within _ h.meas_z) fun m a b =>
        asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (asy_memLp_mul _ h.z_four m b)
  exact cmt_plimMat_inv h1 h.posDef.det_pos.ne'

/-- Hansen, (17.70)–(17.71): `Q_ZX'Q_ZZ⁻¹Q_ZX` is positive definite (Hayashi's
`gasy_QW_posDef`), hence nonsingular. -/
theorem fiv_Q_det (h : Assumption174 P X xO zO eO) :
    ((fivQZX P zO xO X)ᵀ * (fivQZZ P zO X)⁻¹ * fivQZX P zO xO X).det ≠ 0 :=
  (gasy_QW_posDef h.posDef.inv h.rank).det_pos.ne'

/-- Hansen, §17.30: under Assumption 17.4, `β̂_2sls →p β` (as Hayashi's Proposition 3.1(a)). -/
theorem fiv_consistent [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInMeasure P (fivEst X xO zO (asyY X xO eO β u)) atTop (fun _ => β) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have hFz := asy_measurable_within (withinQ ι) h.meas_z
  have hg := feasy_plim_gbar h.iid hFz h.meas_e fun m a =>
    asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (h.e_four m)
  have hm0 : ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 :=
    feasy_mean_zero (FO := fun o => withinQ ι * zO o) (eO := eO) (fun m a =>
      asy_integrable_mul (asy_memLp_mul _ h.z_four m a) (h.e_four m)) (fiv_orth h)
  rw [hm0] at hg
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (gasy_plim_M (fiv_plim_SZX h) (fiv_plim_W h) (fiv_Q_det h)) hg
  have h2 := gasy_plim_remainder (fiv_plim_SZX h) (fiv_plim_W h) (fiv_Q_det h) (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, fiv_decomp]
  · ext a
    simp [mulVecE]

omit [DecidableEq k] [DecidableEq l] [Fintype k] [Fintype l] in
/-- `Q̂_ZX` is measurable. -/
theorem fiv_measurable_SZX (hX : ∀ i, Measurable (X i)) (hz : Measurable zO)
    (hx : Measurable xO) (n : ℕ) : Measurable (fivSZX X zO xO n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [fivSZX, lln_sampleMeanMat_apply]
  exact randomSample_measurable_sampleMean
    (fun i => ((fiv_measurable_ZX hz hx).eval_matrix).comp (hX i)) n

/-- Hansen, **Theorem 17.4** (p. 633): under Assumption 17.4, as `N → ∞`,
`√N(β̂_2sls − β) →d N(0, V_β)` with
`V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹(Q_ZX'Q_ZZ⁻¹Ω_ZεQ_ZZ⁻¹Q_ZX)(Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹` (Hayashi's
`sandwich`; the printed `Ω_ZZ` is `Q_ZZ`), `Ω_Zε = E[Żᵢ'εᵢεᵢ'Żᵢ]`, whatever the effects `uᵢ`.
The book omits the proof ("similar to Theorem 17.2"); it follows Hayashi's Proposition 3.1(b):
`√N(β̂ − β) = M̂·√Nḡ + √N(M̂Q̂_ZX − I)β`, `M̂ →p M`, `√Nḡ →d N(0, Ω_Zε)` by the CLT. -/
theorem theorem_17_4 [IsProbabilityMeasure P] (h : Assumption174 P X xO zO eO)
    (β : EuclideanSpace ℝ k) (u : ℕ → Ω → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (fivEst X xO zO (asyY X xO eO β u) n ω -
      β)) atTop id (fun _ => P)
      (multivariateGaussian 0 (sandwich (fivQZX P zO xO X) (fivQZZ P zO X)⁻¹
        (fivOmega P zO eO X))) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by have := h.two_le; omega)
  have hFz := asy_measurable_within (withinQ ι) h.meas_z
  have horth := fiv_orth h
  have hcov := feasy_covMat_eq (FO := fun o => withinQ ι * zO o) (X := X) (eO := eO) horth
  have hL : MemLp (fun ω => feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω))) 2 P :=
    asy_memLp_Fv (asy_memLp_mul _ h.z_four) h.e_four
  have hY : RandomSample P (fun i ω => feFv (withinQ ι * zO (X i ω)) (eO (X i ω))) :=
    h.iid.comp (feasy_measurable_Fv hFz h.meas_e)
  have hmean : ∫ ω, feFv (withinQ ι * zO (X 0 ω)) (eO (X 0 ω)) ∂P = 0 := by
    ext a
    have hint := hL.integrable one_le_two
    rw [clt_integral_euclidean_apply hint a, horth a]
    rfl
  have hclt : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
      feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (fivOmega P zO eO X)) := by
    have h6 := theorem_6_3 hY hL
    beta_reduce at h6
    rw [hmean, hcov] at h6
    simp only [sub_zero] at h6
    unfold feSFy
    exact h6
  have hS : (fivOmega P zO eO X).PosSemidef := by
    rw [fivOmega, ← hcov]
    exact clt_covMat_posSemidef hL
  have hA := fiv_plim_SZX h
  have hW := fiv_plim_W h
  have hQ := fiv_Q_det h
  have hWt : ((fivQZZ P zO X)⁻¹)ᵀ = (fivQZZ P zO X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, fivQZZ, feasy_feA_transpose]
  have hAm := fiv_measurable_SZX h.iid.measurable h.meas_z h.meas_x
  have hWm : ∀ n, Measurable fun ω => (fivSZZ X zO n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (feasy_measurable_SFF h.iid.measurable hFz n)
  have hgm : ∀ n, Measurable
      (feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n) :=
    fun n => randomSample_measurable_sampleMean hY.measurable n
  have hMm : ∀ n, Measurable fun ω => ((fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ *
      fivSZX X zO xO n ω)⁻¹ * (fivSZX X zO xO n ω)ᵀ * (fivSZZ X zO n ω)⁻¹ := fun n => by
    have hAt : Measurable fun ω => (fivSZX X zO xO n ω)ᵀ :=
      Measurable.of_eval_matrix _ fun i j => (hAm n).eval_matrix
    exact setup_measurable_matMul (setup_measurable_matMul (setup_measurable_inv.comp
      (setup_measurable_matMul (setup_measurable_matMul hAt (hWm n)) (hAm n))) hAt) (hWm n)
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (((fivSZX X zO xO n ω)ᵀ *
      (fivSZZ X zO n ω)⁻¹ * fivSZX X zO xO n ω)⁻¹ * (fivSZX X zO xO n ω)ᵀ *
      (fivSZZ X zO n ω)⁻¹) (√(n : ℝ) • feSFy (fun i ω => withinQ ι * zO (X i ω))
        (fun i ω => eO (X i ω)) n ω)) P := fun n => by
    have h2 : Measurable fun ω => √(n : ℝ) • feSFy (fun i ω => withinQ ι * zO (X i ω))
        (fun i ω => eO (X i ω)) n ω := (hgm n).fun_const_smul _
    exact (setup_measurable_mulVecE.comp ((hMm n).prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt (gasy_plim_M hA hW hQ) hmeas
  rw [gasy_MSM _ hWt] at h1
  have h2 := gasy_plim_remainder hA hW hQ (fun n => √(n : ℝ)) β
  have hest : ∀ n ω, fivEst X xO zO (asyY X xO eO β u) n ω =
      gmmCoef (fivSZX X zO xO n ω) (fivSZZ X zO n ω)⁻¹ (mulVecE (fivSZX X zO xO n ω) β +
        feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω) :=
    fun n ω => by rw [fivEst, fiv_SZY]
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) •
      (fivEst X xO zO (asyY X xO eO β u) n ω - β)) P := fun n => by
    simp only [hest, gmmCoef]
    have hb : Measurable fun ω => mulVecE (fivSZX X zO xO n ω) β +
        feSFy (fun i ω => withinQ ι * zO (X i ω)) (fun i ω => eO (X i ω)) n ω :=
      (setup_measurable_mulVecE.comp ((hAm n).prodMk measurable_const)).add (hgm n)
    exact (((setup_measurable_mulVecE.comp ((hMm n).prodMk hb)).sub
      measurable_const).fun_const_smul _).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hYm
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, fiv_decomp, smul_add, feasy_mulVecE_smul]
  abel

/-- Hansen, p. 634: if `Ω_Zε = σ²Q_ZZ` (homoskedastic, serially uncorrelated errors), the
asymptotic variance of Theorem 17.4 simplifies to `V_β = (Q_ZX'Q_ZZ⁻¹Q_ZX)⁻¹σ²` (Hayashi's
`gEff_sandwich_inv`). -/
theorem fiv_homoskedastic (h : Assumption174 P X xO zO eO) {σ2 : ℝ}
    (hΩ : fivOmega P zO eO X = σ2 • fivQZZ P zO X) :
    sandwich (fivQZX P zO xO X) (fivQZZ P zO X)⁻¹ (fivOmega P zO eO X) =
      σ2 • ((fivQZX P zO xO X)ᵀ * (fivQZZ P zO X)⁻¹ * fivQZX P zO xO X)⁻¹ := by
  rw [hΩ, ← gEff_sandwich_inv _ h.posDef.det_pos.ne' (fiv_Q_det h)]
  simp only [sandwich, Matrix.mul_smul, Matrix.smul_mul]

/-! ### Non-vacuity -/

omit [DecidableEq k] in
/-- With `Zᵢ = Xᵢ` (the regressors as their own instruments), Assumption 17.2 implies
Assumption 17.4. -/
theorem fiv_assumption174_of_172 [IsProbabilityMeasure P] (h : Assumption172 P X xO eO) :
    Assumption174 P X xO xO eO := by
  classical
  have hQ : fivQZZ P xO X = asyQT P xO X := rfl
  have hQZX : fivQZX P xO xO X = asyQT P xO X := by
    ext a b
    simp only [fivQZX, asyQT, feA, Matrix.of_apply]
  refine ⟨h.two_le, h.iid, h.meas_x, h.meas_x, h.meas_e, h.orth, hQ ▸ h.posDef, ?_, h.e_four,
    fun t a => (h.x_four t a).mono_exponent (p := 2) (by norm_num), h.x_four⟩
  rw [hQZX]
  exact Matrix.rank_of_isUnit _
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'))

/-- **Non-vacuity of Assumption 17.4** (Hansen, p. 633): the Gaussian panel of
`asy_assumption172_instance` (`T = 2`, `k = ℓ = 1`, `Xᵢ = (ξᵢ, −ξᵢ)'`, `εᵢ = (εᵢ, −εᵢ)'`) with
instrument `Zᵢ = Xᵢ` satisfies Assumption 17.4. -/
theorem fiv_assumption174_instance :
    Assumption174 Hayashi.SingleEquationGMM.ginstP (fun t ω => ω t) asyInstX asyInstX
      asyInstE := by
  have := Hayashi.SingleEquationGMM.ginst_isProb
  exact fiv_assumption174_of_172 asy_assumption172_instance

end Hansen.PanelData

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Dynamic panels: Nickell bias, Anderson–Hsiao, Arellano–Bond, Blundell–Bond

Hansen, *Econometrics* (2022), §§17.36–17.42, pp. 639–647.

The AR(1) panel `Yᵢₜ = αYᵢ,ₜ₋₁ + uᵢ + εᵢₜ` (17.82) is Hayashi's dynamic model of Analytical
Exercise 5.4 (`nickY`): Hansen's `α, uᵢ, Yᵢ₁, εᵢₜ` are Hayashi's `ρ, αᵢ, yᵢ₀, ηᵢ,ₜ₋₁`, so Hansen's
`Yₜ` is `nickY (t − 1)`, and `T` periods give Hayashi's `M = T − 1` regression equations. The
stationary initial condition is `Y₁ = u/(1 − α) + w` with `E[w²] = σ²/(1 − α²)`.

Proved:
* (17.83): the path is `u/(1 − α) + αᵐw + Σⱼ<ₘ αʲεₘ₋ⱼ` (`eq_17_83`); under stationarity the
  deviations have variance `σ²/(1 − α²)` and autocovariances `αᵏσ²/(1 − α²)` (`dyn_var`,
  `dyn_autocov`, `dyn_cov`);
* (17.84)–(17.85), T = 3: `ΔY₃ = αΔY₂ + Δε₃` (`eq_17_84`), `E[ΔY₂Δε₃] = −σ²` (`dyn_t3_cross`),
  `E[(ΔY₂)²] = 2σ²/(1 + α)` (`dyn_t3_var`), and in an i.i.d. sample the fixed-effects estimator
  converges to `α − (1 + α)/2` (`eq_17_85`, via Hayashi's `nickell_plim_bias`; the general
  "plim = α + E(F'Qη)/E(F'QF)" is `dyn_fe_plim`);
* (17.86) **is misprinted**: the corrected statement for any `T ≥ 3` is `eq_17_86_corrected`:
  `E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²` (Hayashi's `exercise_5_4_c_bias`),
  `E(F'QF) = (σ²/(1 − α²))(M − S/M)` with `S = Σₘ,ₕ<M α^{|m−h|}`
  `= M(1 + α)/(1 − α) − 2α(1 − α^M)/(1 − α)²` (`dyn_feA_stat`, `dyn_S_closed`), and the plim is
  Nickell's (1981) formula `dynNickell` (`dyn_nickell_eq`), equal to `−(1 + α)/2` at `M = 2`
  (`dyn_nickell_two`). The printed formula gives `−9/4` at `T = 3`, `α = 1/2`, where the true
  value is `−3/4` (`eq_17_86_printed_false`);
* §17.38: `E[ΔYₜ₋₁Δεₜ] = −σ²` (`dyn_dY_dε`), `E[ΔYₜ₋ₛΔεₜ] = 0` for `s > 1` (`dyn_dY_lag_dε`),
  (17.88) (`eq_17_88`), and consistency of the Anderson–Hsiao estimator (`dyn_ah_consistent`,
  WLLN `theorem_6_2` and the continuous mapping theorem `cmt_plim_div`);
* §17.39: the Arellano–Bond moments `E[Yₜ₋ⱼΔεₜ] = 0`, `j ≥ 2` (`eq_17_90_moments`);
* §17.40, (17.97): `E[Yₜ₋₂u] = σᵤ²/(1 − α)`, `E[Yₜ₋₂²] = σᵤ²/(1 − α)² + σ²/(1 − α²)`
  (`eq_17_97_Yu`, `eq_17_97_Ysq`), the reduced-form decomposition (`dyn_gamma_num`) and
  `γ = (α − 1)k/(k + σᵤ²/σ²)` (`eq_17_97`); `γ = 0` at `α = 1` and `γ → 0` as `σᵤ²/σ² → ∞`
  (`eq_17_97_unit_root`, `eq_17_97_large_effect`);
* Definition 17.2, (17.98): `E[ΔXₜΔεₜ] = −E[Xₜεₜ₋₁]` and `E[Xₜ₋ₛΔεₜ] = 0`, `s ≥ 1`
  (`def_17_2_dX_dε`, `def_17_2_lag`); under strict exogeneity `E[ΔXₜΔεₜ] = 0`
  (`def_17_2_strict`), but not under (17.98) alone (`def_17_2_example`);
* §17.42: `ΔYₜ₋₁ = αᵗ⁻³ΔY₂ + Σⱼ αʲΔεₜ₋₁₋ⱼ` (`eq_17_100_path`), `ΔY₂ = (α − 1)(Y₁ − u/(1 − α)) +
  ε₂` (`dyn_dY2`), `E[ΔYₜ₋₁u] = αᵗ⁻³(α − 1)E[(Y₁ − u/(1 − α))u]` (`dyn_dYu`), hence
  (17.101) ⇒ (17.100) (`eq_17_100`); stationarity ⇒ (17.101) (`eq_17_101_of_stationary`);
  (17.102) (`eq_17_102`).

Non-vacuity (`dyn_instance`): on Hayashi's Gaussian space `ginstP` with `u = ξζ`,
`w = ε/√(1 − α²)`, `ε₂ = ξ`, `ε₃ = ζ`, the hypotheses of `eq_17_85` and `dyn_ah_consistent` hold
jointly for every `|α| < 1`. The general-`T` theorems use Hayashi's hypotheses for all `t`, which
need infinitely many uncorrelated errors per individual; `ginstP` supplies only three coordinates
per observation, so no general-`T` instance is given here.
-/

namespace Hansen.PanelData

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Hayashi.PanelData Hayashi.SingleEquationGMM
open scoped Matrix

/-! ### (17.83): the stationary AR(1) with an individual effect -/

/-- Hansen, (17.83), p. 640: started from `Y₁ = u/(1 − α) + w`, the AR(1) path with individual
effect `u` is `u/(1 − α)` plus the path started from `w` without effect. -/
theorem dyn_path_shift (u w a : ℝ) (ε : ℕ → ℝ) (ha : a ≠ 1) (m : ℕ) :
    nickY (u / (1 - a) + w) u a ε m = u / (1 - a) + nickY w 0 a ε m := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [nickY, ih]
    field_simp
    ring

/-- Hansen, **(17.83)**, p. 640: with the initial condition `Y₁ = u/(1 − α) + w`,
`Yₘ = u/(1 − α) + αᵐw + Σⱼ<ₘ αʲεₘ₋ⱼ` (Hayashi's indexing: `nickY` at `m` is Hansen's `Y_{m+1}`;
Hansen's infinite sum is the case `w = Σⱼ αʲε₋ⱼ`). -/
theorem eq_17_83 (u w a : ℝ) (ε : ℕ → ℝ) (ha : a ≠ 1) (m : ℕ) :
    nickY (u / (1 - a) + w) u a ε m =
      u / (1 - a) + a ^ m * w + ∑ j ∈ Finset.range m, a ^ j * ε (m - j) := by
  rw [dyn_path_shift u w a ε ha, exercise_5_4_hint]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A product of square-integrable functions is integrable (in pointwise form). -/
theorem dyn_int_mul {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P :=
  hf.integrable_mul hg

/-- Linearity of the integral, two terms. -/
theorem dyn_int2 {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c : ℝ) :
    ∫ ω, (c * f ω + g ω) ∂P = c * ∫ ω, f ω ∂P + ∫ ω, g ω ∂P := by
  rw [integral_add (hf.const_mul c) hg, integral_const_mul]

/-- Linearity of the integral, three terms. -/
theorem dyn_int3 {f g k : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) (c d : ℝ) :
    ∫ ω, (c * f ω + d * g ω + k ω) ∂P = c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P + ∫ ω, k ω ∂P := by
  have h1 : Integrable (fun ω => c * f ω + d * g ω) P := (hf.const_mul c).add (hg.const_mul d)
  rw [integral_add h1 hk, integral_add (hf.const_mul c) (hg.const_mul d), integral_const_mul,
    integral_const_mul]

/-- Linearity of the integral, two terms with coefficients. -/
theorem dyn_int2c {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (c d : ℝ) :
    ∫ ω, (c * f ω + d * g ω) ∂P = c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P := by
  rw [integral_add (hf.const_mul c) (hg.const_mul d), integral_const_mul, integral_const_mul]

/-- `E[f(g₁ − g₂)] = E[fg₁] − E[fg₂]`. -/
theorem dyn_int_mul_sub {f g1 g2 : Ω → ℝ} (hf : MemLp f 2 P) (hg1 : MemLp g1 2 P)
    (hg2 : MemLp g2 2 P) :
    ∫ ω, f ω * (g1 ω - g2 ω) ∂P = ∫ ω, f ω * g1 ω ∂P - ∫ ω, f ω * g2 ω ∂P := by
  simp_rw [mul_sub]
  exact integral_sub (dyn_int_mul hf hg1) (dyn_int_mul hf hg2)

/-- `1 − α² ≠ 0` for `|α| < 1`. -/
theorem dyn_one_sub_sq_ne {a : ℝ} (ha : |a| < 1) : (1 : ℝ) - a ^ 2 ≠ 0 := by
  have : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha
  linarith

/-- Hansen, (17.83), p. 640: the deviation `Dₘ = Yₘ − u/(1 − α)` from the conditional mean has the
stationary variance: if `E[w²] = σ²/(1 − α²)`, `E[wεₕ] = 0` and `E[εₘεₕ] = σ²δₘₕ` then
`E[Dₘ²] = σ²/(1 − α²)` for every `m`. -/
theorem dyn_var {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) m ∂P =
      σ2 / (1 - a ^ 2) := by
  have ha2 := dyn_one_sub_sq_ne ha
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => ε j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hε a
  induction m with
  | zero => simpa [nickY] using hww
  | succ m ih =>
    have hb : ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + 1) ω ∂P = 0 :=
      exercise_5_4_b (α := fun _ => 0) hw MemLp.zero' hε (fun _ _ => by simp) hwε hεε
        (Nat.lt_succ_self m)
    have hee : ∫ ω, ε (m + 1) ω * ε (m + 1) ω ∂P = σ2 := by
      rw [hεε _ _ (by omega) (by omega)]
      simp
    have e : ∀ ω, nickY (w ω) 0 a (fun j => ε j ω) (m + 1) *
        nickY (w ω) 0 a (fun j => ε j ω) (m + 1) =
        a ^ 2 * (nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) m) +
          2 * a * (nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + 1) ω) +
            ε (m + 1) ω * ε (m + 1) ω := fun ω => by
      simp only [nickY]
      ring
    simp_rw [e]
    rw [dyn_int3 (dyn_int_mul (hD m) (hD m)) (dyn_int_mul (hD m) (hε _))
      (dyn_int_mul (hε _) (hε _)), ih, hb, hee]
    field_simp
    ring

/-- Hansen, (17.83), p. 640: "the `k`th autocorrelation is `αᵏ`": under the hypotheses of
`dyn_var`, `E[DₘDₘ₊ₖ] = αᵏσ²/(1 − α²)`. -/
theorem dyn_autocov {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m k : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) (m + k) ∂P =
      a ^ k * (σ2 / (1 - a ^ 2)) := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => ε j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hε a
  induction k with
  | zero => simpa using dyn_var hw hε hwε hεε hww ha m
  | succ k ih =>
    have hb : ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + k + 1) ω ∂P = 0 :=
      exercise_5_4_b (α := fun _ => 0) hw MemLp.zero' hε (fun _ _ => by simp) hwε hεε
        (by omega)
    have e : ∀ ω, nickY (w ω) 0 a (fun j => ε j ω) m *
        nickY (w ω) 0 a (fun j => ε j ω) (m + (k + 1)) =
        a * (nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) (m + k)) +
          nickY (w ω) 0 a (fun j => ε j ω) m * ε (m + k + 1) ω := fun ω => by
      rw [← add_assoc, nickY]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul (hD m) (hD (m + k))) (dyn_int_mul (hD m) (hε _)), ih, hb]
    ring

/-- Hansen, (17.83), p. 640: the autocovariance in symmetric form,
`E[DₘDₕ] = α^{|m−h|}σ²/(1 − α²)` (with `|m − h| = (m − h) + (h − m)` in truncated subtraction). -/
theorem dyn_cov {w : Ω → ℝ} {ε : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hwε : ∀ h, 1 ≤ h → ∫ ω, w ω * ε h ω ∂P = 0)
    (hεε : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, ε m ω * ε h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (m h : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => ε j ω) m * nickY (w ω) 0 a (fun j => ε j ω) h ∂P =
      a ^ (m - h + (h - m)) * (σ2 / (1 - a ^ 2)) := by
  rcases le_total m h with hmh | hmh
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmh
    rw [dyn_autocov hw hε hwε hεε hww ha m k]
    congr 2
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmh
    simp_rw [mul_comm (nickY (w _) 0 a (fun j => ε j _) (h + k))]
    rw [dyn_autocov hw hε hwε hεε hww ha h k]
    congr 2
    omega

/-! ### (17.84)–(17.85): the bias of fixed effects when `T = 3` -/

/-- Hansen, (17.87) with `p = 1`, no regressors: differencing the AR(1) (17.82) eliminates the
individual effect, `ΔYₜ = αΔYₜ₋₁ + Δεₜ` (Hayashi's indexing, `Yₜ = nickY (t − 1)`). -/
theorem dyn_diff_rec (y0 u a : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 u a η (m + 2) - nickY y0 u a η (m + 1) =
      a * (nickY y0 u a η (m + 1) - nickY y0 u a η m) + (η (m + 2) - η (m + 1)) := by
  simp only [nickY]
  ring

/-- Hansen, **(17.84)**, p. 640: for `T = 3`, `ΔY₃ = αΔY₂ + Δε₃`. -/
theorem eq_17_84 (y0 u a : ℝ) (η : ℕ → ℝ) :
    nickY y0 u a η 2 - nickY y0 u a η 1 =
      a * (nickY y0 u a η 1 - nickY y0 u a η 0) + (η 2 - η 1) :=
  dyn_diff_rec y0 u a η 0

/-- Hansen, p. 646: `ΔY₂ = (α − 1)Y₁ + u + ε₂ = (α − 1)(Y₁ − u/(1 − α)) + ε₂`. -/
theorem dyn_dY2 (y0 u a : ℝ) (η : ℕ → ℝ) (ha : a ≠ 1) :
    nickY y0 u a η 1 - nickY y0 u a η 0 = (a - 1) * (y0 - u / (1 - a)) + η 1 := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [nickY]
  field_simp
  ring

/-- Under the stationary initial condition `Y₁ = u/(1 − α) + w`, `ΔY₂ = (α − 1)w + ε₂`. -/
theorem dyn_dY2_stat (u w a : ℝ) (η : ℕ → ℝ) (ha : a ≠ 1) :
    nickY (u / (1 - a) + w) u a η 1 - nickY (u / (1 - a) + w) u a η 0 = (a - 1) * w + η 1 := by
  rw [dyn_dY2 _ u a η ha]
  ring

/-- Hansen, p. 641 (T = 3): `E[ΔY₂Δε₃] = E[Y₂ε₃] − E[Y₁ε₃] − E[Y₂ε₂] + E[Y₁ε₂] = −σ²`, under
`E[Y₁εₜ] = E[uεₜ] = 0`, `E[ε₂²] = σ²`, `E[ε₂ε₃] = 0` (Hansen's `Y₁, ε₂, ε₃` are Hayashi's
`y₀, η₁, η₂`). No stationarity is needed. -/
theorem dyn_t3_cross {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη1 : MemLp (η 1) 2 P) (hη2 : MemLp (η 2) 2 P)
    (hY0η1 : ∫ ω, Y0 ω * η 1 ω ∂P = 0) (hY0η2 : ∫ ω, Y0 ω * η 2 ω ∂P = 0)
    (huη1 : ∫ ω, u ω * η 1 ω ∂P = 0) (huη2 : ∫ ω, u ω * η 2 ω ∂P = 0)
    (hη11 : ∫ ω, η 1 ω * η 1 ω ∂P = σ2) (hη12 : ∫ ω, η 1 ω * η 2 ω ∂P = 0) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) 1 - nickY (Y0 ω) (u ω) a (fun j => η j ω) 0) *
      (η 2 ω - η 1 ω) ∂P = -σ2 := by
  have e : ∀ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) 1 -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) 0 = 1 * u ω + (a - 1) * Y0 ω + η 1 ω := fun ω => by
    simp only [nickY]
    ring
  simp_rw [e]
  have hf : MemLp (fun ω => 1 * u ω + (a - 1) * Y0 ω + η 1 ω) 2 P :=
    ((hu.const_mul 1).add (hY0.const_mul (a - 1))).add hη1
  rw [dyn_int_mul_sub hf hη2 hη1]
  have k : ∀ g : Ω → ℝ, MemLp g 2 P → ∫ ω, (1 * u ω + (a - 1) * Y0 ω + η 1 ω) * g ω ∂P =
      1 * ∫ ω, u ω * g ω ∂P + (a - 1) * ∫ ω, Y0 ω * g ω ∂P + ∫ ω, η 1 ω * g ω ∂P :=
    fun g hg => by
      simp_rw [add_mul, mul_assoc]
      exact dyn_int3 (dyn_int_mul hu hg) (dyn_int_mul hY0 hg) (dyn_int_mul hη1 hg) _ _
  rw [k _ hη2, k _ hη1, hY0η1, hY0η2, huη1, huη2, hη11, hη12]
  ring

/-- `|α| < 1` gives `0 < 1 − α` and `0 < 1 + α`. -/
theorem dyn_abs_lt {a : ℝ} (ha : |a| < 1) : 0 < 1 - a ∧ 0 < 1 + a := by
  have := abs_lt.1 ha
  constructor <;> linarith [this.1, this.2]

/-- Hansen, p. 641 (T = 3): under stationarity (`Y₁ = u/(1 − α) + w`, `E[w²] = σ²/(1 − α²)`,
`E[wε₂] = 0`, `E[ε₂²] = σ²`), `E[(ΔY₂)²] = 2σ²/(1 + α)`. -/
theorem dyn_t3_var {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hw : MemLp w 2 P)
    (hη1 : MemLp (η 1) 2 P) (hwη1 : ∫ ω, w ω * η 1 ω ∂P = 0)
    (hη11 : ∫ ω, η 1 ω * η 1 ω ∂P = σ2) (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2))
    (ha : |a| < 1) :
    ∫ ω, (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 1 -
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 0) *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 1 -
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) 0) ∂P = 2 * σ2 / (1 + a) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  simp_rw [dyn_dY2_stat _ _ a _ ha1]
  have e : ∀ ω, ((a - 1) * w ω + η 1 ω) * ((a - 1) * w ω + η 1 ω) =
      (a - 1) ^ 2 * (w ω * w ω) + 2 * (a - 1) * (w ω * η 1 ω) + η 1 ω * η 1 ω := fun ω => by
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul hw hw) (dyn_int_mul hw hη1) (dyn_int_mul hη1 hη1), hww, hwη1, hη11,
    show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  field_simp
  ring

/-- `(1/n)Σ(Q·Fᵢ)'(Q·Fᵢ)` and `(1/n)ΣFᵢ'Qηᵢ` for `M = 2`: `F'QF = (F₂ − F₁)²/2` and
`F'Qv = (F₂ − F₁)(v₂ − v₁)/2` (so the within estimator is the first-difference estimator). -/
theorem dyn_Q2 (F : Matrix (Fin 2) Unit ℝ) (v : Fin 2 → ℝ) :
    ((withinQ (Fin 2) * F)ᵀ * (withinQ (Fin 2) * F)) () () = (F 1 () - F 0 ()) ^ 2 / 2 ∧
      feFv (withinQ (Fin 2) * F) (withinQ (Fin 2) *ᵥ v) () =
        (F 1 () - F 0 ()) * (v 1 - v 0) / 2 := by
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, within_Q_apply]
    ring
  · simp [feFv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, within_Q_apply]
    ring

/-- Hansen, §17.37, pp. 640–641 (first equality of (17.85), any `T`): in an i.i.d. sample of the
AR(1) panel (17.82), the fixed-effects (within) estimator of `α` converges in probability to
`α + E(F'Qη)/E(F'QF)`, with `Fᵢ = (Yᵢ₁, …, Yᵢ,T₋₁)'`, `ηᵢ = (εᵢ₂, …, εᵢT)'` and `Q` the within
operator, provided `E(F'QF) ≠ 0` (Hayashi's `nickell_plim_bias` with one regressor). -/
theorem dyn_fe_plim {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O uO : O → ℝ} {ηO : O → ℕ → ℝ} {a : ℝ} {M : ℕ}
    (hY0m : Measurable Y0O) (hum : Measurable uO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hu : MemLp (fun ω => uO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P) (hM : 1 ≤ M)
    (hA : feA P (fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o) X () () ≠ 0) :
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) * nickF M Y0O uO ηO a (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1))) atTop
      (fun _ => (WithLp.toLp 2 fun _ => a +
        (∫ ω, feFv (withinQ (Fin M) * nickF M Y0O uO ηO a (X 0 ω))
          (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P) /
        feA P (fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o) X () () :
          EuclideanSpace ℝ Unit)) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  set FO : O → Matrix (Fin M) Unit ℝ := fun o => withinQ (Fin M) * nickF M Y0O uO ηO a o
  set eO : O → Fin M → ℝ := fun o => withinQ (Fin M) *ᵥ fun h : Fin M => ηO o ((h : ℕ) + 1)
  have hym : ∀ m, Measurable fun o => nickY (Y0O o) (uO o) a (ηO o) m :=
    nickell_measurable hY0m hum hηm a
  have hF : Measurable FO := by
    refine Measurable.of_eval_matrix _ fun m b => ?_
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hym h)
  have he : Measurable eO := by
    refine measurable_pi_iff.2 fun m => ?_
    simp only [eO, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun h _ => measurable_const.mul (hηm _)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hu hη a
  have hFL : ∀ m b, MemLp (fun ω => FO (X 0 ω) m b) 2 P := fun m b => by
    simp only [FO, nickF, Matrix.mul_apply, Matrix.of_apply]
    exact memLp_finsetSum _ fun h _ => (hyL h).const_mul _
  have heL : ∀ m, MemLp (fun ω => eO (X 0 ω) m) 2 P := fun m => by
    simp only [eO, Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun h _ => (hη _).const_mul _
  have hFF : ∀ m b c, Integrable (fun ω => FO (X 0 ω) m b * FO (X 0 ω) m c) P :=
    fun m b c => (hFL m b).integrable_mul (hFL m c)
  have hFe : ∀ m b, Integrable (fun ω => FO (X 0 ω) m b * eO (X 0 ω) m) P :=
    fun m b => (hFL m b).integrable_mul (heL m)
  have hdet : (feA P FO X).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hA
  have hβ : (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
      nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)) =
      fun i ω => FO (X i ω) *ᵥ (WithLp.toLp 2 fun _ => a : EuclideanSpace ℝ Unit).ofLp +
        eO (X i ω) := by
    funext i ω
    rw [exercise_5_4_a]
    exact eq_5_2_1 _ _ _ _
  rw [hβ]
  have hint := Integrable.of_eval_piLp (μ := P) fun b => feasy_integrable_Fv hFe b
  refine TendstoInMeasure.congr' (Eventually.of_forall fun _ => EventuallyEq.rfl)
    (ae_of_all _ fun _ => ?_) (nickell_plim_bias hX hF he hFF hFe hdet _)
  ext i
  rw [← clt_integral_euclidean_apply hint ()]
  simp [mulVecE, Matrix.mulVec, dotProduct, Matrix.inv_subsingleton, div_eq_inv_mul]

/-- Hansen, **(17.85)**, p. 641: with `T = 3` (Hayashi's `M = 2`) and a stationary initial
condition `Y₁ = u/(1 − α) + w` (`E[w²] = σ²/(1 − α²)`, `E[wεₜ] = 0`, `E[ε₂²] = σ² > 0`,
`E[ε₂ε₃] = 0`, `|α| < 1`), in an i.i.d. sample the fixed-effects estimator satisfies
`plim(α̂_fe − α) = E[ΔY₂Δε₃]/E[(ΔY₂)²] = −σ²/(2σ²/(1 + α)) = −(1 + α)/2`. The estimator is
Hayashi's within estimator (5.2.4) of `Yₜ = αYₜ₋₁ + u + εₜ`, `t = 2, 3`. -/
theorem eq_17_85 {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {uO wO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 a : ℝ}
    (hum : Measurable uO) (hwm : Measurable wO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hu : MemLp (fun ω => uO (X 0 ω)) 2 P) (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη1 : ∫ ω, wO (X 0 ω) * ηO (X 0 ω) 1 ∂P = 0)
    (hwη2 : ∫ ω, wO (X 0 ω) * ηO (X 0 ω) 2 ∂P = 0)
    (hη11 : ∫ ω, ηO (X 0 ω) 1 * ηO (X 0 ω) 1 ∂P = σ2)
    (hη12 : ∫ ω, ηO (X 0 ω) 1 * ηO (X 0 ω) 2 ∂P = 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hσ : 0 < σ2) :
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin 2) *
        nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X i ω))
      (fun i ω => withinQ (Fin 2) *ᵥ fun m : Fin 2 =>
        nickY (uO (X i ω) / (1 - a) + wO (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + -((1 + a) / 2) : EuclideanSpace ℝ Unit)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hY0m : Measurable fun o => uO o / (1 - a) + wO o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω => uO (X 0 ω) / (1 - a) + wO (X 0 ω)) 2 P :=
    by
      have h := (hu.mul_const (1 - a)⁻¹).add hw
      simp only [div_eq_mul_inv]
      exact h
  have hAval : feA P (fun o => withinQ (Fin 2) *
      nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () = σ2 / (1 + a) := by
    simp only [feA, Matrix.of_apply]
    have e : ∀ ω, ((withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))ᵀ *
        (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))) () () =
        1 / 2 * ((nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 1 - nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 0) * (nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 1 - nickY (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) (uO (X 0 ω)) a
          (fun j => ηO (X 0 ω) j) 0)) := fun ω => by
      rw [(dyn_Q2 _ (fun _ => 0)).1]
      simp [nickF]
      ring
    simp_rw [e]
    rw [integral_const_mul, dyn_t3_var (u := fun ω => uO (X 0 ω)) (η := fun j ω => ηO (X 0 ω) j)
      hw (hη 1) hwη1 hη11 hww ha]
    field_simp
  have hgval : ∫ ω, feFv (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a
      (X 0 ω)) (withinQ (Fin 2) *ᵥ fun h : Fin 2 => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -σ2 / 2 := by
    have e : ∀ ω, feFv (withinQ (Fin 2) * nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a
        (X 0 ω)) (withinQ (Fin 2) *ᵥ fun h : Fin 2 => ηO (X 0 ω) ((h : ℕ) + 1)) () =
        1 / 2 * (((a - 1) * wO (X 0 ω) + 1 * ηO (X 0 ω) 1) *
          (ηO (X 0 ω) 2 - ηO (X 0 ω) 1)) := fun ω => by
      rw [(dyn_Q2 _ _).2]
      simp only [nickF, Matrix.of_apply, Fin.val_one, Fin.val_zero, Fin.isValue]
      rw [dyn_dY2_stat _ _ a _ ha1]
      norm_num
      ring
    simp_rw [e]
    have hf : MemLp (fun ω => (a - 1) * wO (X 0 ω) + 1 * ηO (X 0 ω) 1) 2 P :=
      (hw.const_mul _).add ((hη 1).const_mul _)
    rw [integral_const_mul, dyn_int_mul_sub hf (hη 2) (hη 1)]
    simp_rw [add_mul, mul_assoc]
    rw [dyn_int2c (dyn_int_mul hw (hη 2)) (dyn_int_mul (hη 1) (hη 2)),
      dyn_int2c (dyn_int_mul hw (hη 1)) (dyn_int_mul (hη 1) (hη 1)), hwη1, hwη2, hη11, hη12]
    ring
  have hA : feA P (fun o => withinQ (Fin 2) *
      nickF 2 (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () ≠ 0 := by
    rw [hAval]
    positivity
  refine (dyn_fe_plim hX hY0m hum hηm hY0 hu hη (by norm_num) hA).congr_right
    (ae_of_all _ fun _ => ?_)
  rw [hgval, hAval]
  congr 2
  funext
  field_simp

/-! ### (17.86): the bias of fixed effects for general `T` -/

/-- Hansen, (17.86), p. 641 (corrected): `S = Σₘ,ₕ<M α^{|m−h|}`, the sum of the entries of the
`M × M` autocorrelation matrix of a stationary AR(1). -/
def dynS (a : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, ∑ h ∈ Finset.range M, a ^ (m - h + (h - m))

/-- `Σₘ<M α^{M−m} = αΣⱼ<M αʲ`. -/
theorem dyn_sum_pow_reflect (a : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, a ^ (M - m) = a * ∑ j ∈ Finset.range M, a ^ j := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun m => a ^ (M - m)) M]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← pow_succ']
  congr 1
  omega

/-- `S = M + 2αΣₘ<M Σⱼ<ₘ αʲ`. -/
theorem dyn_S_eq (a : ℝ) (M : ℕ) :
    dynS a M = M + 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j := by
  induction M with
  | zero => simp [dynS]
  | succ M ih =>
    have h1 : ∑ m ∈ Finset.range M, a ^ (m - M + (M - m)) = a * ∑ j ∈ Finset.range M, a ^ j := by
      rw [← dyn_sum_pow_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      congr 1
      omega
    have h2 : ∑ h ∈ Finset.range M, a ^ (M - h + (h - M)) = a * ∑ j ∈ Finset.range M, a ^ j := by
      rw [← dyn_sum_pow_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      congr 1
      omega
    simp only [dynS] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_succ (fun h => a ^ (_ - h + (h - _)))]
    rw [Finset.sum_add_distrib, ih, h1, h2, Finset.sum_range_succ]
    simp
    ring

/-- Hansen, (17.86), p. 641 (corrected): the closed form
`S = M(1 + α)/(1 − α) − 2α(1 − α^M)/(1 − α)²` for `α ≠ 1`. -/
theorem dyn_S_closed {a : ℝ} (ha : a ≠ 1) (M : ℕ) :
    dynS a M = M * (1 + a) / (1 - a) - 2 * a * (1 - a ^ M) / (1 - a) ^ 2 := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  rw [dyn_S_eq, nickell_double_sum a ha M]
  field_simp
  ring

/-- `Σₘ<M m = M(M − 1)/2`, in the form `2Σₘ<M m = M(M − 1)`. -/
theorem dyn_sum_id (M : ℕ) : 2 * ∑ m ∈ Finset.range M, (m : ℝ) = M * (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- `2αΣₘ<M Σⱼ<ₘ αʲ < M(M − 1)` for `|α| < 1`, `M ≥ 2`: the denominator `M − S/M` of the
corrected (17.86) is positive. -/
theorem dyn_bound {a : ℝ} (ha : |a| < 1) {M : ℕ} (hM : 2 ≤ M) :
    2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j < M * (M - 1) := by
  have hb : |a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j| ≤
      |a| * ∑ m ∈ Finset.range M, (m : ℝ) := by
    rw [Finset.mul_sum]
    calc |∑ m ∈ Finset.range M, a * ∑ j ∈ Finset.range m, a ^ j|
        ≤ ∑ m ∈ Finset.range M, |a * ∑ j ∈ Finset.range m, a ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, |a| := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg a) (pow_le_one₀ (abs_nonneg a) ha.le)
      _ = |a| * ∑ m ∈ Finset.range M, (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [mul_comm]
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < M * (M - 1) := by nlinarith
  have hs := dyn_sum_id M
  have h1 := le_abs_self (a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j)
  have h2 : |a| * (M * (M - 1)) < M * (M - 1) := by
    have := mul_lt_mul_of_pos_right ha hpos
    linarith
  nlinarith [abs_nonneg a]

/-- `F'QF = Σₘ Dₘ² − (1/M)Σₘ,ₕ DₘDₕ` when `Fₘ = c + Dₘ`: the within operator removes the
common level `c = u/(1 − α)`. -/
theorem dyn_Q_quad {M : ℕ} (hM : M ≠ 0) (G : Matrix (Fin M) Unit ℝ) (c : ℝ) (D : Fin M → ℝ)
    (hG : ∀ m, G m () = c + D m) :
    ((withinQ (Fin M) * G)ᵀ * (withinQ (Fin M) * G)) () () =
      ∑ m, D m * D m - (M : ℝ)⁻¹ * ∑ m, ∑ h, D m * D h := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hQG : ∀ m, (withinQ (Fin M) * G) m () = D m - (M : ℝ)⁻¹ * ∑ h, D h := fun m => by
    simp only [Matrix.mul_apply, within_Q_apply, hG, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [Matrix.mul_apply (M := (withinQ (Fin M) * G)ᵀ), Matrix.transpose_apply, hQG]
  rw [← Finset.sum_mul_sum]
  have e : ∀ m, (D m - (M : ℝ)⁻¹ * ∑ h, D h) * (D m - (M : ℝ)⁻¹ * ∑ h, D h) =
      D m * D m - 2 * ((M : ℝ)⁻¹ * ∑ h, D h) * D m +
        ((M : ℝ)⁻¹ * ∑ h, D h) * ((M : ℝ)⁻¹ * ∑ h, D h) := fun m => by ring
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, (17.86), p. 641 (corrected): the denominator `E(F'QF)` under stationarity. With
`Y₁ = u/(1 − α) + w`, `E[w²] = σ²/(1 − α²)`, `E[wεₕ] = 0` and `E[εₘεₕ] = σ²δₘₕ`, the regressor
`Fᵢ = (Yᵢ₁, …, Yᵢ,T₋₁)'` (`M = T − 1`) satisfies `E(F'QF) = (σ²/(1 − α²))(M − S/M)`. The effect
`u` drops out (no moment condition on `u` is needed). -/
theorem dyn_feA_stat {O : Type*} [MeasurableSpace O] {X : ℕ → Ω → O} {uO wO : O → ℝ}
    {ηO : O → ℕ → ℝ} {σ2 a : ℝ} {M : ℕ} (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, wO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hM : M ≠ 0) :
    feA P (fun o => withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X
      () () = σ2 / (1 - a ^ 2) * (M - dynS a M / M) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hD : ∀ n, MemLp (fun ω => nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) n) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) (α := fun _ => 0) hw MemLp.zero' hη a
  have hcov := dyn_cov (w := fun ω => wO (X 0 ω)) (ε := fun j ω => ηO (X 0 ω) j) hw hη hwη hηη
    hww ha
  simp only [feA, Matrix.of_apply]
  have e : ∀ ω, ((withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))ᵀ *
      (withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))) () () =
      ∑ m : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m -
      (M : ℝ)⁻¹ * ∑ m : Fin M, ∑ h : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h := fun ω =>
    dyn_Q_quad hM _ (uO (X 0 ω) / (1 - a))
      (fun m : Fin M => nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m) fun m => by
        simp only [nickF, Matrix.of_apply]
        exact dyn_path_shift _ _ a _ ha1 m
  simp_rw [e]
  have i1 : Integrable (fun ω => ∑ m : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m) P :=
    integrable_finsetSum _ fun m _ => dyn_int_mul (hD m) (hD m)
  have i2 : ∀ m : Fin M, Integrable (fun ω => ∑ h : Fin M,
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h) P :=
    fun m => integrable_finsetSum _ fun h _ => dyn_int_mul (hD m) (hD h)
  rw [integral_sub i1 ((integrable_finsetSum _ fun m _ => i2 m).const_mul _),
    integral_const_mul, integral_finsetSum _ fun (m : Fin M) _ => dyn_int_mul (hD m) (hD m),
    integral_finsetSum _ fun m _ => i2 m]
  have hS : ∑ m : Fin M, ∫ ω, ∑ h : Fin M, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P = dynS a M * (σ2 / (1 - a ^ 2)) := by
    rw [dynS, Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m => ∫ ω, ∑ h : Fin M,
      nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun (h : Fin M) _ => dyn_int_mul (hD m) (hD h), Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun h => ∫ ω, nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) m *
        nickY (wO (X 0 ω)) 0 a (fun j => ηO (X 0 ω) j) h ∂P)]
    exact Finset.sum_congr rfl fun h _ => hcov m h
  rw [hS]
  simp only [hcov, Nat.sub_self, add_zero, pow_zero, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  field_simp

/-- Hansen, (17.86), p. 641 (corrected), with `A = 1 − (1 − α^M)/(M(1 − α))`. -/
noncomputable def dynA (a : ℝ) (M : ℕ) : ℝ := 1 - (1 - a ^ M) / (M * (1 - a))

/-- Hansen, (17.86), p. 641 (corrected): Nickell's (1981) closed form of the probability limit of
`α̂_fe − α` with `M = T − 1` regression periods,
`−((1 + α)/(M − 1))·A/(1 − 2αA/((1 − α)(M − 1)))`, `A = 1 − (1 − α^M)/(M(1 − α))`. -/
noncomputable def dynNickell (a : ℝ) (M : ℕ) : ℝ :=
  -((1 + a) / (M - 1)) * dynA a M / (1 - 2 * a * dynA a M / ((1 - a) * (M - 1)))

/-- Hansen, (17.86), p. 641 (corrected): the ratio of the exact numerator
`E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²` (Hayashi's `exercise_5_4_c_bias`) to the
denominator `E(F'QF) = (σ²/(1 − α²))(M − S/M)` (`dyn_feA_stat`) is Nickell's closed form. -/
theorem dyn_nickell_eq {a σ2 : ℝ} (ha : |a| < 1) (hσ : σ2 ≠ 0) {M : ℕ} (hM : 2 ≤ M) :
    -(σ2 / M) * ((((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2) /
      (σ2 / (1 - a ^ 2) * (M - dynS a M / M)) = dynNickell a M := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have h1' : (1 : ℝ) - a ≠ 0 := h1.ne'
  have h2' : (1 : ℝ) + a ≠ 0 := h2.ne'
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1 : (M : ℝ) - 1 ≠ 0 := by linarith
  set G := ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j with hGdef
  have hG : (((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2 = G := (nickell_double_sum a ha1 M).symm
  have hK : (M : ℝ) * (M - 1) - 2 * a * G ≠ 0 := by
    have := dyn_bound ha hM
    linarith
  rw [hG, dyn_S_eq]
  have hden : (M : ℝ) - (M + 2 * a * G) / M = (M * (M - 1) - 2 * a * G) / M := by
    field_simp
    ring
  have hA : dynA a M = G * (1 - a) / M := by
    rw [dynA, ← hG]
    field_simp
    ring
  have hden2 : 1 - 2 * a * (G * (1 - a) / M) / ((1 - a) * (M - 1)) =
      (M * (M - 1) - 2 * a * G) / (M * (M - 1)) := by
    field_simp
  rw [hden, dynNickell, hA, hden2, show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  field_simp

/-- Hansen, (17.86), p. 641 (corrected): Nickell's formula with `M = 2` (`T = 3`) is (17.85),
`−(1 + α)/2`. -/
theorem dyn_nickell_two {a : ℝ} (ha : a ≠ 1) : dynNickell a 2 = -((1 + a) / 2) := by
  have h1 : (1 : ℝ) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  have hA : dynA a 2 = (1 - a) / 2 := by
    rw [dynA]
    field_simp
    ring
  rw [dynNickell, hA]
  norm_num
  field_simp
  ring

/-- Hansen, **(17.86)**, p. 641, corrected: for `T ≥ 3` (`M = T − 1 ≥ 2` regression periods),
`|α| < 1` and a stationary initial condition `Y₁ = u/(1 − α) + w` (`E[w²] = σ²/(1 − α²)`,
`E[wεₜ] = E[uεₜ] = 0`, `E[εₛεₜ] = σ²δₛₜ`, `σ² > 0`), in an i.i.d. sample
`E(F'Qη) = −(σ²/M)[(M − 1) − Mα + α^M]/(1 − α)²`, `E(F'QF) = (σ²/(1 − α²))(M − S/M)`, and the
fixed-effects estimator converges in probability to `α + E(F'Qη)/E(F'QF) = α + dynNickell α M`,
Nickell's (1981) formula. The formula printed as (17.86) is false (`eq_17_86_printed_false`). -/
theorem eq_17_86_corrected {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {uO wO : O → ℝ} {ηO : O → ℕ → ℝ} {σ2 a : ℝ}
    {M : ℕ} (hum : Measurable uO) (hwm : Measurable wO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hu : MemLp (fun ω => uO (X 0 ω)) 2 P) (hw : MemLp (fun ω => wO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, wO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (huη : ∀ h, 1 ≤ h → ∫ ω, uO (X 0 ω) * ηO (X 0 ω) h ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h →
      ∫ ω, ηO (X 0 ω) m * ηO (X 0 ω) h ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, wO (X 0 ω) * wO (X 0 ω) ∂P = σ2 / (1 - a ^ 2)) (ha : |a| < 1) (hσ : 0 < σ2)
    (hM : 2 ≤ M) :
    ∫ ω, feFv (withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X 0 ω))
        (withinQ (Fin M) *ᵥ fun h : Fin M => ηO (X 0 ω) ((h : ℕ) + 1)) () ∂P =
      -(σ2 / M) * ((((M : ℝ) - 1) - M * a + a ^ M) / (1 - a) ^ 2) ∧
    feA P (fun o => withinQ (Fin M) * nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X
      () () = σ2 / (1 - a ^ 2) * (M - dynS a M / M) ∧
    TendstoInMeasure P (feEstT (fun i ω => withinQ (Fin M) *
        nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a (X i ω))
      (fun i ω => withinQ (Fin M) *ᵥ fun m : Fin M =>
        nickY (uO (X i ω) / (1 - a) + wO (X i ω)) (uO (X i ω)) a (ηO (X i ω)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + dynNickell a M : EuclideanSpace ℝ Unit)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have hY0m : Measurable fun o => uO o / (1 - a) + wO o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω => uO (X 0 ω) / (1 - a) + wO (X 0 ω)) 2 P := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hden := dyn_feA_stat (uO := uO) (M := M) hw hη hwη hηη hww ha (by omega)
  have hpos : 0 < feA P (fun o => withinQ (Fin M) *
      nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X () () := by
    rw [hden, dyn_S_eq]
    have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hb := dyn_bound ha hM
    have hsq : 0 < (1 : ℝ) - a ^ 2 := by nlinarith
    refine mul_pos (div_pos hσ hsq) ?_
    rw [show (M : ℝ) - (M + 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j) / M =
      (M * (M - 1) - 2 * a * ∑ m ∈ Finset.range M, ∑ j ∈ Finset.range m, a ^ j) / M by
        field_simp
        ring]
    exact div_pos (by linarith) (by linarith)
  have hdet : (feA P (fun o => withinQ (Fin M) *
      nickF M (fun o => uO o / (1 - a) + wO o) uO ηO a o) X).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hpos.ne'
  have hY0η : ∀ h, 1 ≤ h →
      ∫ ω, (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) * ηO (X 0 ω) h ∂P = 0 := fun h hh => by
    have e : ∀ ω, (uO (X 0 ω) / (1 - a) + wO (X 0 ω)) * ηO (X 0 ω) h =
        (1 - a)⁻¹ * (uO (X 0 ω) * ηO (X 0 ω) h) + 1 * (wO (X 0 ω) * ηO (X 0 ω) h) := fun ω => by
      ring
    simp_rw [e]
    rw [dyn_int2c (dyn_int_mul hu (hη h)) (dyn_int_mul hw (hη h)), huη h hh, hwη h hh]
    ring
  have hnum := (exercise_5_4_d hX hY0m hum hηm hY0 hu hη huη hY0η hηη hM ha hσ.ne' hdet).1
  refine ⟨hnum, hden, ?_⟩
  refine (dyn_fe_plim hX hY0m hum hηm hY0 hu hη (by omega) hpos.ne').congr_right
    (ae_of_all _ fun _ => ?_)
  rw [hnum, hden, dyn_nickell_eq ha hσ.ne' hM]

/-- The right-hand side of (17.86) as printed (Hansen, p. 641):
`(1 + α)/(2α/(1 − α) − (T − 1)/(1 − α^{T−1}))`. -/
noncomputable def dynPrinted (a : ℝ) (T : ℕ) : ℝ :=
  (1 + a) / (2 * a / (1 - a) - (T - 1) / (1 - a ^ (T - 1)))

/-- Hansen, (17.86), p. 641, is false as printed: at `T = 3`, `α = 1/2` the printed formula gives
`−9/4`, while the probability limit of `α̂_fe − α` is `−(1 + α)/2 = −3/4` ((17.85), and the
corrected formula `eq_17_86_corrected` with `M = 2`). -/
theorem eq_17_86_printed_false :
    dynPrinted (1 / 2) 3 = -9 / 4 ∧ dynNickell (1 / 2) 2 = -3 / 4 ∧
      dynPrinted (1 / 2) 3 ≠ dynNickell (1 / 2) 2 := by
  have h1 : dynPrinted (1 / 2) 3 = -9 / 4 := by norm_num [dynPrinted]
  have h2 : dynNickell (1 / 2) 2 = -3 / 4 := by
    rw [dyn_nickell_two (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### §§17.38–17.39: Anderson–Hsiao and Arellano–Bond moments -/

/-- `E[(f₁ − f₂)(g₁ − g₂)] = (E[f₁g₁] − E[f₁g₂]) − (E[f₂g₁] − E[f₂g₂])`. -/
theorem dyn_int_sub_mul_sub {f1 f2 g1 g2 : Ω → ℝ} (hf1 : MemLp f1 2 P) (hf2 : MemLp f2 2 P)
    (hg1 : MemLp g1 2 P) (hg2 : MemLp g2 2 P) :
    ∫ ω, (f1 ω - f2 ω) * (g1 ω - g2 ω) ∂P =
      (∫ ω, f1 ω * g1 ω ∂P - ∫ ω, f1 ω * g2 ω ∂P) -
        (∫ ω, f2 ω * g1 ω ∂P - ∫ ω, f2 ω * g2 ω ∂P) := by
  simp_rw [sub_mul]
  rw [integral_sub ((dyn_int_mul hf1 (hg1.sub hg2)).congr (ae_of_all _ fun ω => by simp))
      ((dyn_int_mul hf2 (hg1.sub hg2)).congr (ae_of_all _ fun ω => by simp)),
    ← dyn_int_mul_sub hf1 hg1 hg2, ← dyn_int_mul_sub hf2 hg1 hg2]

/-- Hansen, §17.38, p. 641: first differencing induces correlation between the lagged
differenced regressor and the differenced error, `E[ΔYₜ₋₁Δεₜ] = −σ²`, for every `t ≥ 3`
(Hayashi's assumptions of Analytical Exercise 4: `E[Y₁εₜ] = E[uεₜ] = 0`, `E[εₛεₜ] = σ²δₛₜ`). -/
theorem dyn_dY_dε {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * (η (m + 2) ω - η (m + 1) ω) ∂P = -σ2 := by
  have hy := nickell_memLp hY0 hu hη a
  rw [dyn_int_sub_mul_sub (hy _) (hy _) (hη _) (hη _)]
  have bc := fun m h hh => exercise_5_4_bc (ρ := a) hY0 hu hη huη hY0η hηη m h hh
  rw [bc _ _ (by omega), bc _ _ (by omega), bc _ _ (by omega), bc _ _ (by omega)]
  simp

/-- Hansen, §17.38, p. 641: `E[ΔYₜ₋ₛΔεₜ] = 0` for `s > 1`. -/
theorem dyn_dY_lag_dε {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m + 1 < h) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * (η (h + 1) ω - η h ω) ∂P = 0 := by
  have hy := nickell_memLp hY0 hu hη a
  rw [dyn_int_sub_mul_sub (hy _) (hy _) (hη _) (hη _)]
  have b := fun m h (hmh : m < h) => exercise_5_4_b (ρ := a) hY0 hu hη huη hY0η hηη hmh
  rw [b _ _ (by omega), b _ _ (by omega), b _ _ (by omega), b _ _ (by omega)]
  simp

/-- Hansen, §17.39, **(17.90)** (the Arellano–Bond moments, AR(1), no regressors), p. 642: every
lag `Yₜ₋ⱼ`, `j ≥ 2`, is a valid instrument, `E[Yₜ₋ⱼΔεₜ] = 0` (Hayashi's indexing: `Yₜ₋ⱼ` is
`nickY m` and `Δεₜ = ηₕ₊₁ − ηₕ` with `m < h`). This is Hayashi's `exercise_5_4_b`. -/
theorem eq_17_90_moments {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    {m h : ℕ} (hmh : m < h) :
    ∫ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) m * (η (h + 1) ω - η h ω) ∂P = 0 := by
  rw [dyn_int_mul_sub (nickell_memLp hY0 hu hη a m) (hη _) (hη _),
    exercise_5_4_b hY0 hu hη huη hY0η hηη (show m < h + 1 by omega),
    exercise_5_4_b hY0 hu hη huη hY0η hηη hmh, sub_zero]

/-- Hansen, **(17.88)**, p. 641: `E[Yₜ₋₂Δεₜ] = E[Yₜ₋₂εₜ] − E[Yₜ₋₂εₜ₋₁] = 0`, the Anderson–Hsiao
instrument is valid. -/
theorem eq_17_88 {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hY0η : ∀ h, 1 ≤ h → ∫ ω, Y0 ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0) (m : ℕ) :
    ∫ ω, nickY (Y0 ω) (u ω) a (fun j => η j ω) m * (η (m + 2) ω - η (m + 1) ω) ∂P = 0 :=
  eq_17_90_moments hY0 hu hη huη hY0η hηη (Nat.lt_succ_self m)

/-- Hansen, §17.38, p. 642: the Anderson–Hsiao IV estimator for `T = 3`, `p = 1`, no regressors,
`α̂_iv = (Σᵢ Yᵢ₁ΔYᵢ₂)⁻¹(Σᵢ Yᵢ₁ΔYᵢ₃)`. -/
noncomputable def dynAH (Y1 Y2 Y3 : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Y1 i ω * (Y3 i ω - Y2 i ω)) /
    ∑ i ∈ Finset.range n, Y1 i ω * (Y2 i ω - Y1 i ω)

/-- Hansen, §17.38, p. 642: the Anderson–Hsiao estimator is consistent. In an i.i.d. sample of the
AR(1) panel with `T = 3`, `E[Y₁ε₂] = E[Y₁ε₃] = 0` (so `E[Y₁Δε₃] = 0` by (17.88)) and
`E[Y₁ΔY₂] ≠ 0`, `α̂_iv →p α − E[Y₁Δε₃]/E[Y₁ΔY₂] = α`. Neither stationarity nor any condition on the
effect `u` is needed. -/
theorem dyn_ah_consistent {O : Type*} [MeasurableSpace O] [IsProbabilityMeasure P]
    {X : ℕ → Ω → O} (hX : RandomSample P X) {Y0O uO : O → ℝ} {ηO : O → ℕ → ℝ} {a : ℝ}
    (hY0m : Measurable Y0O) (hum : Measurable uO) (hηm : ∀ j, Measurable fun o => ηO o j)
    (hY0 : MemLp (fun ω => Y0O (X 0 ω)) 2 P) (hu : MemLp (fun ω => uO (X 0 ω)) 2 P)
    (hη : ∀ j, MemLp (fun ω => ηO (X 0 ω) j) 2 P)
    (hY0η1 : ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) 1 ∂P = 0)
    (hY0η2 : ∫ ω, Y0O (X 0 ω) * ηO (X 0 ω) 2 ∂P = 0)
    (hrel : ∫ ω, Y0O (X 0 ω) *
      (nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) 1 - Y0O (X 0 ω)) ∂P ≠ 0) :
    TendstoInMeasure P (dynAH (fun i ω => Y0O (X i ω))
      (fun i ω => nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) 1)
      (fun i ω => nickY (Y0O (X i ω)) (uO (X i ω)) a (ηO (X i ω)) 2)) atTop (fun _ => a) := by
  set g1 : O → ℝ := fun o => Y0O o * (nickY (Y0O o) (uO o) a (ηO o) 2 -
    nickY (Y0O o) (uO o) a (ηO o) 1) with hg1
  set g2 : O → ℝ := fun o => Y0O o * (nickY (Y0O o) (uO o) a (ηO o) 1 - Y0O o) with hg2
  have hym := nickell_measurable hY0m hum hηm a
  have hg1m : Measurable g1 := hY0m.mul ((hym 2).sub (hym 1))
  have hg2m : Measurable g2 := hY0m.mul ((hym 1).sub hY0m)
  have hyL : ∀ m, MemLp (fun ω => nickY (Y0O (X 0 ω)) (uO (X 0 ω)) a (ηO (X 0 ω)) m) 2 P :=
    nickell_memLp (η := fun j ω => ηO (X 0 ω) j) hY0 hu hη a
  have hi1 : Integrable (fun ω => g1 (X 0 ω)) P := dyn_int_mul hY0 ((hyL 2).sub (hyL 1))
  have hi2 : Integrable (fun ω => g2 (X 0 ω)) P := dyn_int_mul hY0 ((hyL 1).sub hY0)
  have h1 := (theorem_6_2 hX hg1m hi1).1
  have h2 := (theorem_6_2 hX hg2m hi2).1
  have hE : ∫ ω, g1 (X 0 ω) ∂P = a * ∫ ω, g2 (X 0 ω) ∂P := by
    have e : ∀ ω, g1 (X 0 ω) = a * g2 (X 0 ω) +
        Y0O (X 0 ω) * (ηO (X 0 ω) 2 - ηO (X 0 ω) 1) := fun ω => by
      simp only [hg1, hg2, eq_17_84]
      simp only [nickY]
      ring
    simp_rw [e]
    have hd : MemLp (fun ω => ηO (X 0 ω) 2 - ηO (X 0 ω) 1) 2 P := (hη 2).sub (hη 1)
    rw [dyn_int2 hi2 (dyn_int_mul hY0 hd),
      dyn_int_mul_sub hY0 (hη 2) (hη 1), hY0η1, hY0η2]
    ring
  have hlim := cmt_plim_div h1 h2 hrel
  rw [hE, mul_div_assoc, div_self hrel, mul_one] at hlim
  refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    EventuallyEq.rfl hlim
  simp only [sampleMean, smul_eq_mul, dynAH]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rw [mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))]

/-! ### §17.40: weak instruments, (17.97) -/

/-- Hansen, p. 644: under stationarity the deviation `Dₘ = Yₘ − u/(1 − α)` is uncorrelated with
the effect: `E[Dₘu] = 0` if `E[wu] = 0` and `E[uεₜ] = 0`. -/
theorem dyn_Du {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hu : MemLp u 2 P) (hw : MemLp w 2 P)
    (hη : ∀ j, MemLp (η j) 2 P) (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hwu : ∫ ω, w ω * u ω ∂P = 0) (m : ℕ) :
    ∫ ω, nickY (w ω) 0 a (fun j => η j ω) m * u ω ∂P = 0 := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  induction m with
  | zero => simpa [nickY] using hwu
  | succ m ih =>
    have e : ∀ ω, nickY (w ω) 0 a (fun j => η j ω) (m + 1) * u ω =
        a * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) + u ω * η (m + 1) ω := fun ω => by
      simp only [nickY]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul (hD m) hu) (dyn_int_mul hu (hη _)), ih, huη _ (by omega)]
    ring

/-- Hansen, p. 644: under stationarity, `E[Yₜ₋₂u] = σᵤ²/(1 − α)`. -/
theorem eq_17_97_Yu {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (huu : ∫ ω, u ω * u ω ∂P = σu2) (ha : a ≠ 1) (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω ∂P = σu2 / (1 - a) := by
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω =
      (1 - a)⁻¹ * (u ω * u ω) + 1 * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) := fun ω => by
    rw [dyn_path_shift _ _ a _ ha]
    ring
  simp_rw [e]
  rw [dyn_int2c (dyn_int_mul hu hu) (dyn_int_mul (hD m) hu), huu,
    dyn_Du hu hw hη huη hwu m]
  ring

/-- Hansen, p. 644: under stationarity, `E[Yₜ₋₂²] = σᵤ²/(1 − α)² + σ²/(1 − α²)`. -/
theorem eq_17_97_Ysq {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (huu : ∫ ω, u ω * u ω ∂P = σu2)
    (ha : |a| < 1) (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P =
        σu2 / (1 - a) ^ 2 + σ2 / (1 - a ^ 2) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hD : ∀ n, MemLp (fun ω => nickY (w ω) 0 a (fun j => η j ω) n) 2 P :=
    nickell_memLp (α := fun _ => 0) hw MemLp.zero' hη a
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m =
      ((1 - a) ^ 2)⁻¹ * (u ω * u ω) + 2 * (1 - a)⁻¹ * (nickY (w ω) 0 a (fun j => η j ω) m * u ω) +
        nickY (w ω) 0 a (fun j => η j ω) m * nickY (w ω) 0 a (fun j => η j ω) m := fun ω => by
    rw [dyn_path_shift _ _ a _ ha1]
    field_simp
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul hu hu) (dyn_int_mul (hD m) hu) (dyn_int_mul (hD m) (hD m)), huu,
    dyn_Du hu hw hη huη hwu m, dyn_var hw hη hwη hηη hww ha m]
  ring

/-- Hansen, p. 644: the reduced form of `ΔYₜ₋₁ = (α − 1)Yₜ₋₂ + u + εₜ₋₁` on `Yₜ₋₂`, using
`E[Yₜ₋₂εₜ₋₁] = 0`: `E[Yₜ₋₂ΔYₜ₋₁] = (α − 1)E[Yₜ₋₂²] + E[Yₜ₋₂u]`. -/
theorem dyn_gamma_num {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (m : ℕ) :
    ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) ∂P =
      (a - 1) * ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P +
      ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω ∂P := by
  have hY0 : MemLp (fun ω => u ω / (1 - a) + w ω) 2 P := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hY0η : ∀ h, 1 ≤ h → ∫ ω, (u ω / (1 - a) + w ω) * η h ω ∂P = 0 := fun h hh => by
    have e : ∀ ω, (u ω / (1 - a) + w ω) * η h ω =
        (1 - a)⁻¹ * (u ω * η h ω) + 1 * (w ω * η h ω) := fun ω => by ring
    simp_rw [e]
    rw [dyn_int2c (dyn_int_mul hu (hη h)) (dyn_int_mul hw (hη h)), huη h hh, hwη h hh]
    ring
  have hy := nickell_memLp hY0 hu hη a
  have hb : ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * η (m + 1) ω ∂P = 0 :=
    exercise_5_4_b hY0 hu hη huη hY0η hηη (Nat.lt_succ_self m)
  have e : ∀ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) =
      (a - 1) * (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) +
      1 * (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * u ω) +
      nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m * η (m + 1) ω := fun ω => by
    rw [nickY]
    ring
  simp_rw [e]
  rw [dyn_int3 (dyn_int_mul (hy m) (hy m)) (dyn_int_mul (hy m) hu) (dyn_int_mul (hy m) (hη _)),
    hb]
  ring

/-- Hansen, **(17.97)**, p. 644 (Blundell and Bond 1998): under stationarity
(`Yₜ = u/(1 − α) + Dₜ`, `E[wu] = E[uεₜ] = E[wεₜ] = 0`, `E[w²] = σ²/(1 − α²)`, `E[u²] = σᵤ²`,
`σ² > 0`, `|α| < 1`), the reduced-form coefficient of the Anderson–Hsiao first stage is
`γ = E[Yₜ₋₂ΔYₜ₋₁]/E[Yₜ₋₂²] = (α − 1)k/(k + σᵤ²/σ²)`, `k = (1 − α)/(1 + α)`. -/
theorem eq_17_97 {u w : Ω → ℝ} {η : ℕ → Ω → ℝ} {σu2 σ2 a : ℝ} (hu : MemLp u 2 P)
    (hw : MemLp w 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hwη : ∀ h, 1 ≤ h → ∫ ω, w ω * η h ω ∂P = 0)
    (hηη : ∀ m h, 1 ≤ m → 1 ≤ h → ∫ ω, η m ω * η h ω ∂P = if m = h then σ2 else 0)
    (hww : ∫ ω, w ω * w ω ∂P = σ2 / (1 - a ^ 2)) (huu : ∫ ω, u ω * u ω ∂P = σu2)
    (ha : |a| < 1) (hσ : 0 < σ2) (hσu : 0 ≤ σu2) (m : ℕ) :
    (∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
      (nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m) ∂P) /
      ∫ ω, nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m *
        nickY (u ω / (1 - a) + w ω) (u ω) a (fun j => η j ω) m ∂P =
      (a - 1) * ((1 - a) / (1 + a) / ((1 - a) / (1 + a) + σu2 / σ2)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  rw [dyn_gamma_num hu hw hη huη hwη hηη m, eq_17_97_Ysq hu hw hη huη hwu hwη hηη hww huu ha m,
    eq_17_97_Yu hu hw hη huη hwu huu ha1 m, show (1 : ℝ) - a ^ 2 = (1 - a) * (1 + a) by ring]
  have hD : 0 < σu2 * (1 + a) + σ2 * (1 - a) := by positivity
  have hY : σu2 / (1 - a) ^ 2 + σ2 / ((1 - a) * (1 + a)) =
      (σu2 * (1 + a) + σ2 * (1 - a)) / ((1 - a) ^ 2 * (1 + a)) := by
    field_simp
  have hk : (1 - a) / (1 + a) + σu2 / σ2 = (σu2 * (1 + a) + σ2 * (1 - a)) / ((1 + a) * σ2) := by
    field_simp
    ring
  rw [hY, hk]
  field_simp
  ring

/-- Hansen, p. 645: by (17.97), `γ = 0` at a unit root `α = 1`. -/
theorem eq_17_97_unit_root (r : ℝ) : ((1 : ℝ) - 1) * ((1 - 1) / (1 + 1) / ((1 - 1) / (1 + 1) + r)) =
    0 := by
  simp

/-- Hansen, p. 645: by (17.97), `γ → 0` as `σᵤ²/σ² → ∞` (the individual effect dominates). -/
theorem eq_17_97_large_effect (a : ℝ) :
    Tendsto (fun r : ℝ => (a - 1) * ((1 - a) / (1 + a) / ((1 - a) / (1 + a) + r))) atTop
      (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (1 - a) / (1 + a) / ((1 - a) / (1 + a) + r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  simpa using h.const_mul (a - 1)

/-! ### §17.41: predetermined regressors, Definition 17.2 -/

/-- Hansen, **Definition 17.2** and p. 645: if `Xₜ` is predetermined, `E[Xₜ₋ₛεₜ] = 0` for all
`s ≥ 0` (17.98), then the differenced regressor and error are correlated,
`E[ΔXₜΔεₜ] = −E[Xₜεₜ₋₁]` (scalar regressor; apply coordinatewise for vectors). -/
theorem def_17_2_dX_dε {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hpre : ∀ r t, r ≤ t → ∫ ω, X r ω * ε t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * (ε (t + 1) ω - ε t ω) ∂P = -∫ ω, X (t + 1) ω * ε t ω ∂P := by
  rw [dyn_int_sub_mul_sub (hX _) (hX _) (hε _) (hε _), hpre _ _ le_rfl, hpre _ _ le_rfl,
    hpre _ _ (Nat.le_succ t)]
  ring

/-- Hansen, **Definition 17.2**, p. 645: under (17.98), `Xₜ₋ₛ` is a valid instrument for the
differenced equation, `E[Xₜ₋ₛΔεₜ] = E[Xₜ₋ₛεₜ] − E[Xₜ₋ₛεₜ₋₁] = 0` for every `s ≥ 1`. -/
theorem def_17_2_lag {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hpre : ∀ r t, r ≤ t → ∫ ω, X r ω * ε t ω ∂P = 0) {r t : ℕ}
    (hrt : r ≤ t) : ∫ ω, X r ω * (ε (t + 1) ω - ε t ω) ∂P = 0 := by
  rw [dyn_int_mul_sub (hX r) (hε _) (hε _), hpre _ _ (by omega), hpre _ _ hrt, sub_zero]

/-- Hansen, (17.17) vs Definition 17.2, p. 645: under strict exogeneity (`E[Xᵣεₜ] = 0` for all
`r, t`) the differenced regressor is exogenous, `E[ΔXₜΔεₜ] = 0`. -/
theorem def_17_2_strict {X ε : ℕ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hε : ∀ t, MemLp (ε t) 2 P) (hstr : ∀ r t, ∫ ω, X r ω * ε t ω ∂P = 0) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * (ε (t + 1) ω - ε t ω) ∂P = 0 := by
  rw [def_17_2_dX_dε hX hε (fun r t _ => hstr r t) t, hstr, neg_zero]

/-! ### §17.42: the Blundell–Bond conditions (17.100)–(17.102) -/

/-- Hansen, p. 646: by recursion on (17.87),
`ΔYₜ₋₁ = αᵗ⁻³ΔY₂ + Σⱼ≤ₜ₋₄ αʲΔεₜ₋₁₋ⱼ` (Hayashi's indexing, `m = t − 3`). -/
theorem eq_17_100_path (y0 u a : ℝ) (η : ℕ → ℝ) (m : ℕ) :
    nickY y0 u a η (m + 1) - nickY y0 u a η m =
      a ^ m * (nickY y0 u a η 1 - nickY y0 u a η 0) +
        ∑ j ∈ Finset.range m, a ^ j * (η (m + 1 - j) - η (m - j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dyn_diff_rec y0 u a η m, ih, Finset.sum_range_succ']
    have e : ∀ j ∈ Finset.range m, a ^ (j + 1) * (η (m + 1 + 1 - (j + 1)) - η (m + 1 - (j + 1))) =
        a * (a ^ j * (η (m + 1 - j) - η (m - j))) := fun j _ => by
      rw [show m + 1 + 1 - (j + 1) = m + 1 - j by omega, show m + 1 - (j + 1) = m - j by omega,
        pow_succ]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, pow_succ]
    ring

/-- Hansen, p. 646: `E[ΔYₜ₋₁u] = αᵗ⁻³(α − 1)E[(Y₁ − u/(1 − α))u]` when `E[uεₜ] = 0`
(no condition on the initial observation `Y₁` beyond square integrability). -/
theorem dyn_dYu {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (ha : a ≠ 1) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω ∂P =
        a ^ m * (a - 1) * ∫ ω, (Y0 ω - u ω / (1 - a)) * u ω ∂P := by
  have hy := nickell_memLp hY0 hu hη a
  have hc : MemLp (fun ω => Y0 ω - u ω / (1 - a)) 2 P := by
    have h := hY0.sub (hu.mul_const (1 - a)⁻¹)
    simp only [div_eq_mul_inv]
    exact h
  induction m with
  | zero =>
    have e : ∀ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (0 + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) 0) * u ω =
        (a - 1) * ((Y0 ω - u ω / (1 - a)) * u ω) + u ω * η 1 ω := fun ω => by
      rw [zero_add, dyn_dY2 _ _ a _ ha]
      ring
    simp_rw [e]
    rw [dyn_int2 (dyn_int_mul hc hu) (dyn_int_mul hu (hη 1)), huη 1 le_rfl]
    ring
  | succ m ih =>
    have hd : MemLp (fun ω => nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) m) 2 P := (hy _).sub (hy _)
    have e : ∀ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1 + 1) -
        nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1)) * u ω =
        a * ((nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
          nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω) +
        u ω * (η (m + 2) ω - η (m + 1) ω) := fun ω => by
      rw [dyn_diff_rec]
      ring
    simp_rw [e]
    have hd2 : MemLp (fun ω => η (m + 2) ω - η (m + 1) ω) 2 P := (hη _).sub (hη _)
    rw [dyn_int2 (dyn_int_mul hd hu) (dyn_int_mul hu hd2), ih,
      dyn_int_mul_sub hu (hη _) (hη _), huη _ (by omega), huη _ (by omega)]
    ring

/-- Hansen, **(17.100)**–(17.101), pp. 646–647: if the initial deviation from the conditional mean
is uncorrelated with the effect, `E[(Y₁ − u/(1 − α))u] = 0` (17.101), then the Blundell–Bond
instrument is valid, `E[ΔYₜ₋₁u] = 0` (17.100), for every `t`. -/
theorem eq_17_100 {Y0 u : Ω → ℝ} {η : ℕ → Ω → ℝ} {a : ℝ} (hY0 : MemLp Y0 2 P)
    (hu : MemLp u 2 P) (hη : ∀ j, MemLp (η j) 2 P)
    (huη : ∀ h, 1 ≤ h → ∫ ω, u ω * η h ω ∂P = 0) (ha : a ≠ 1)
    (h101 : ∫ ω, (Y0 ω - u ω / (1 - a)) * u ω ∂P = 0) (m : ℕ) :
    ∫ ω, (nickY (Y0 ω) (u ω) a (fun j => η j ω) (m + 1) -
      nickY (Y0 ω) (u ω) a (fun j => η j ω) m) * u ω ∂P = 0 := by
  rw [dyn_dYu hY0 hu hη huη ha m, h101, mul_zero]

/-- Hansen, p. 647: (17.101) is implied by stationarity: with `Y₁ = u/(1 − α) + w` and
`E[wu] = 0`, `E[(Y₁ − u/(1 − α))u] = 0`. -/
theorem eq_17_101_of_stationary {u w : Ω → ℝ} {a : ℝ} (hwu : ∫ ω, w ω * u ω ∂P = 0) :
    ∫ ω, (u ω / (1 - a) + w ω - u ω / (1 - a)) * u ω ∂P = 0 := by
  simp_rw [add_sub_cancel_left]
  exact hwu

/-- Hansen, **(17.102)**, p. 647: constant correlation with the effect, `E[Xₜu] = E[Xₛu]` for all
`s, t`, implies `E[ΔXₜu] = 0`. -/
theorem eq_17_102 {X : ℕ → Ω → ℝ} {u : Ω → ℝ} (hX : ∀ t, Integrable (fun ω => X t ω * u ω) P)
    (hc : ∀ s t, ∫ ω, X t ω * u ω ∂P = ∫ ω, X s ω * u ω ∂P) (t : ℕ) :
    ∫ ω, (X (t + 1) ω - X t ω) * u ω ∂P = 0 := by
  simp_rw [sub_mul]
  rw [integral_sub (hX _) (hX _), hc t (t + 1), sub_self]

/-! ### A Gaussian instance (`T = 3`) -/

/-- Linearity of the integral, four terms with coefficients. -/
theorem dyn_int4c {f g k l : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) (hl : Integrable l P) (c d e r : ℝ) :
    ∫ ω, (c * f ω + d * g ω + e * k ω + r * l ω) ∂P =
      c * ∫ ω, f ω ∂P + d * ∫ ω, g ω ∂P + e * ∫ ω, k ω ∂P + r * ∫ ω, l ω ∂P := by
  have h1 : Integrable (fun ω => c * f ω + d * g ω) P := (hf.const_mul c).add (hg.const_mul d)
  have h2 : Integrable (fun ω => c * f ω + d * g ω + e * k ω) P := h1.add (hk.const_mul e)
  rw [integral_add h2 (hl.const_mul r), integral_add h1 (hk.const_mul e), dyn_int2c hf hg,
    integral_const_mul, integral_const_mul]

/-- The instance's initial deviation `w = ε/√(1 − α²)` (so `E[w²] = 1/(1 − α²)`), from the first
coordinate of Hayashi's Gaussian observation `(ε, ξ, ζ)`. -/
noncomputable def dynInstW (a : ℝ) (o : ℝ × ℝ × ℝ) : ℝ := o.1 / Real.sqrt (1 - a ^ 2)

/-- The instance's individual effect `u = ξζ` (`E[u²] = 1`, uncorrelated with `ε, ξ, ζ`). -/
def dynInstU (o : ℝ × ℝ × ℝ) : ℝ := o.2.1 * o.2.2

/-- The instance's errors: Hansen's `ε₂ = ξ` (Hayashi's `η₁`) and `ε₃ = ζ` (`η₂`). -/
def dynInstEta (o : ℝ × ℝ × ℝ) (j : ℕ) : ℝ := if j = 1 then o.2.1 else o.2.2

/-- `E[c·εᵃξᵇζᶜ]` for the first observation. -/
theorem dyn_inst_E (i j k : ℕ) (c : ℝ) :
    ∫ ω, c * ginstMono i j k 0 ω ∂ginstP = c * ((∫ x, x ^ i ∂gaussianReal 0 1) *
      ((∫ x, x ^ j ∂gaussianReal 0 1) * (∫ x, x ^ k ∂gaussianReal 0 1))) := by
  rw [integral_const_mul, ginst_integral_mono]

/-- A moment of the first observation equal to `c·εᵃξᵇζᶜ` pointwise. -/
theorem dyn_inst_mom {f : (ℕ → ℝ × ℝ × ℝ) → ℝ} {i j k : ℕ} {c : ℝ}
    (hf : ∀ ω, f ω = c * ginstMono i j k 0 ω) :
    ∫ ω, f ω ∂ginstP = c * ((∫ x, x ^ i ∂gaussianReal 0 1) *
      ((∫ x, x ^ j ∂gaussianReal 0 1) * (∫ x, x ^ k ∂gaussianReal 0 1))) := by
  simp_rw [hf]
  exact dyn_inst_E i j k c

/-- `w = ε/√(1 − α²)`. -/
theorem dyn_inst_W (a : ℝ) (o : ℝ × ℝ × ℝ) : dynInstW a o = (Real.sqrt (1 - a ^ 2))⁻¹ * o.1 := by
  rw [dynInstW, div_eq_inv_mul]

/-- `E[w²] = 1/(1 − α²)`. -/
theorem dyn_inst_ww {a : ℝ} (ha : |a| < 1) :
    ∫ ω, dynInstW a (ω 0) * dynInstW a (ω 0) ∂ginstP = 1 / (1 - a ^ 2) := by
  have hsq : 0 < 1 - a ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one a).2 ha
    linarith
  rw [dyn_inst_mom (i := 2) (j := 0) (k := 0) (c := (Real.sqrt (1 - a ^ 2))⁻¹ ^ 2) fun ω => by
    simp only [dyn_inst_W, ginstMono]
    ring]
  simp only [ginst_m0, ginst_m2]
  rw [inv_pow, Real.sq_sqrt hsq.le]
  ring

/-- `E[wεₜ] = 0` for both errors. -/
theorem dyn_inst_wη (a : ℝ) (h : ℕ) :
    ∫ ω, dynInstW a (ω 0) * dynInstEta (ω 0) h ∂ginstP = 0 := by
  by_cases hh : h = 1
  · rw [dyn_inst_mom (i := 1) (j := 1) (k := 0) (c := (Real.sqrt (1 - a ^ 2))⁻¹) fun ω => by
      simp only [dyn_inst_W, dynInstEta, hh, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring
  · rw [dyn_inst_mom (i := 1) (j := 0) (k := 1) (c := (Real.sqrt (1 - a ^ 2))⁻¹) fun ω => by
      simp only [dyn_inst_W, dynInstEta, hh, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring

/-- `E[ε₂²] = 1`, `E[ε₂ε₃] = 0`, `E[u²] = 1`. -/
theorem dyn_inst_ηη_uu : ∫ ω, dynInstEta (ω 0) 1 * dynInstEta (ω 0) 1 ∂ginstP = 1 ∧
    ∫ ω, dynInstEta (ω 0) 1 * dynInstEta (ω 0) 2 ∂ginstP = 0 ∧
    ∫ ω, dynInstU (ω 0) * dynInstU (ω 0) ∂ginstP = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dyn_inst_mom (i := 0) (j := 2) (k := 0) (c := 1) fun ω => by
      simp only [dynInstEta, ginstMono, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring
  · rw [dyn_inst_mom (i := 0) (j := 1) (k := 1) (c := 1) fun ω => by
      simp only [dynInstEta, ginstMono, ↓reduceIte, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      ring]
    simp only [ginst_m0, ginst_m1]
    ring
  · rw [dyn_inst_mom (i := 0) (j := 2) (k := 2) (c := 1) fun ω => by
      simp only [dynInstU, ginstMono]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring

/-- The instance's variables are measurable and square integrable. -/
theorem dyn_inst_meas (a : ℝ) : Measurable dynInstU ∧ Measurable (dynInstW a) ∧
    (∀ j, Measurable fun o => dynInstEta o j) ∧
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0)) 2 ginstP ∧
    MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstW a (ω 0)) 2 ginstP ∧
    ∀ j, MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) 2 ginstP := by
  refine ⟨by unfold dynInstU; fun_prop, by unfold dynInstW; fun_prop,
    fun j => by unfold dynInstEta; split_ifs <;> fun_prop, ?_, ?_, fun j => ?_⟩
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0)) = ginstMono 0 1 1 0 := by
      funext ω
      simp [dynInstU, ginstMono]
    rw [e]
    exact ginst_memLp_mono 0 1 1 0
  · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstW a (ω 0)) =
        fun ω => (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 0 0 0 ω := by
      funext ω
      simp [dyn_inst_W, ginstMono]
    rw [e]
    exact (ginst_memLp_mono 1 0 0 0).const_mul _
  · by_cases hj : j = 1
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) = ginstMono 0 1 0 0 := by
        funext ω
        simp [dynInstEta, hj, ginstMono]
      rw [e]
      exact ginst_memLp_mono 0 1 0 0
    · have e : (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstEta (ω 0) j) = ginstMono 0 0 1 0 := by
        funext ω
        simp [dynInstEta, hj, ginstMono]
      rw [e]
      exact ginst_memLp_mono 0 0 1 0

/-- `E[Y₁εₜ] = 0` for both errors. -/
theorem dyn_inst_Y0η (a : ℝ) (h : ℕ) :
    ∫ ω, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) * dynInstEta (ω 0) h ∂ginstP = 0 := by
  by_cases hh : h = 1
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
        dynInstEta (ω 0) h = (1 - a)⁻¹ * ginstMono 0 2 1 0 ω +
          (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 1 0 0 ω := fun ω => by
      simp only [dynInstU, dyn_inst_W, dynInstEta, hh, ↓reduceIte, ginstMono]
      ring
    simp_rw [e]
    rw [dyn_int2c (ginst_int_mono 0 2 1 0) (ginst_int_mono 1 1 0 0), ginst_integral_mono,
      ginst_integral_mono]
    simp only [ginst_m0, ginst_m1, ginst_m2]
    ring
  · have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
        dynInstEta (ω 0) h = (1 - a)⁻¹ * ginstMono 0 1 2 0 ω +
          (Real.sqrt (1 - a ^ 2))⁻¹ * ginstMono 1 0 1 0 ω := fun ω => by
      simp only [dynInstU, dyn_inst_W, dynInstEta, hh, ↓reduceIte, ginstMono]
      ring
    simp_rw [e]
    rw [dyn_int2c (ginst_int_mono 0 1 2 0) (ginst_int_mono 1 0 1 0), ginst_integral_mono,
      ginst_integral_mono]
    simp only [ginst_m0, ginst_m1, ginst_m2]
    ring

/-- The Anderson–Hsiao relevance condition holds: `E[Y₁ΔY₂] = (α − 1)/(1 − α²) = −1/(1 + α)`. -/
theorem dyn_inst_rel {a : ℝ} (ha : |a| < 1) :
    ∫ ω, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
      (nickY (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) (dynInstU (ω 0)) a
        (dynInstEta (ω 0)) 1 - (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0))) ∂ginstP =
      (a - 1) * (1 / (1 - a ^ 2)) := by
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hsq : 0 < 1 - a ^ 2 := by nlinarith
  set s : ℝ := (Real.sqrt (1 - a ^ 2))⁻¹ with hs
  have hs2 : s ^ 2 = 1 / (1 - a ^ 2) := by
    rw [hs, inv_pow, Real.sq_sqrt hsq.le, one_div]
  have e : ∀ ω : ℕ → ℝ × ℝ × ℝ, (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) *
      (nickY (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) (dynInstU (ω 0)) a
        (dynInstEta (ω 0)) 1 - (dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0))) =
      ((1 - a)⁻¹ * (a - 1) * s) * ginstMono 1 1 1 0 ω + (1 - a)⁻¹ * ginstMono 0 2 1 0 ω +
        ((a - 1) * s ^ 2) * ginstMono 2 0 0 0 ω + s * ginstMono 1 1 0 0 ω := fun ω => by
    have h := dyn_dY2_stat (dynInstU (ω 0)) (dynInstW a (ω 0)) a (dynInstEta (ω 0)) ha1
    simp only [nickY] at h ⊢
    rw [h]
    simp only [dynInstU, dyn_inst_W, dynInstEta, ↓reduceIte, ginstMono, ← hs]
    ring
  simp_rw [e]
  rw [dyn_int4c (ginst_int_mono 1 1 1 0) (ginst_int_mono 0 2 1 0) (ginst_int_mono 2 0 0 0)
    (ginst_int_mono 1 1 0 0), ginst_integral_mono, ginst_integral_mono, ginst_integral_mono,
    ginst_integral_mono]
  simp only [ginst_m0, ginst_m1, ginst_m2]
  rw [hs2]
  ring

/-- Non-vacuity of (17.85) and of the Anderson–Hsiao consistency theorem: on Hayashi's Gaussian
sample space (`ginstP`, observation `i` is `(εᵢ, ξᵢ, ζᵢ)`, three independent `N(0, 1)`), take any
`|α| < 1`, `u = ξζ` (so `E[u²] = 1`, a genuine individual effect), `Y₁ = u/(1 − α) + ε/√(1 − α²)`,
`ε₂ = ξ`, `ε₃ = ζ` (`σ² = 1`). All hypotheses of `eq_17_85` and `dyn_ah_consistent` hold
(`E[Y₁ΔY₂] = −1/(1 + α) ≠ 0`), so the fixed-effects estimator converges to `α − (1 + α)/2` and the
Anderson–Hsiao estimator to `α`. -/
theorem dyn_instance {a : ℝ} (ha : |a| < 1) :
    TendstoInMeasure ginstP (feEstT (fun i ω => withinQ (Fin 2) *
        nickF 2 (fun o => dynInstU o / (1 - a) + dynInstW a o) dynInstU dynInstEta a (ω i))
      (fun i ω => withinQ (Fin 2) *ᵥ fun m : Fin 2 =>
        nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
          (dynInstEta (ω i)) ((m : ℕ) + 1)))
      atTop (fun _ => (WithLp.toLp 2 fun _ => a + -((1 + a) / 2) : EuclideanSpace ℝ Unit)) ∧
    TendstoInMeasure ginstP (dynAH (fun i ω => dynInstU (ω i) / (1 - a) + dynInstW a (ω i))
      (fun i ω => nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
        (dynInstEta (ω i)) 1)
      (fun i ω => nickY (dynInstU (ω i) / (1 - a) + dynInstW a (ω i)) (dynInstU (ω i)) a
        (dynInstEta (ω i)) 2)) atTop (fun _ => a) ∧
    ∫ ω, dynInstU (ω 0) * dynInstU (ω 0) ∂ginstP = 1 := by
  have := ginst_isProb
  obtain ⟨h1, h2⟩ := dyn_abs_lt ha
  have ha1 : a ≠ 1 := by linarith
  have hsq : 0 < 1 - a ^ 2 := by nlinarith
  obtain ⟨hum, hwm, hηm, hu, hw, hη⟩ := dyn_inst_meas a
  obtain ⟨hη11, hη12, huu⟩ := dyn_inst_ηη_uu
  have hY0m : Measurable fun o => dynInstU o / (1 - a) + dynInstW a o := (hum.div_const _).add hwm
  have hY0 : MemLp (fun ω : ℕ → ℝ × ℝ × ℝ => dynInstU (ω 0) / (1 - a) + dynInstW a (ω 0)) 2
      ginstP := by
    have h := (hu.mul_const (1 - a)⁻¹).add hw
    simp only [div_eq_mul_inv]
    exact h
  have hrel := dyn_inst_rel ha
  have hne : (a - 1) * (1 / (1 - a ^ 2)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 ha1) (one_div_ne_zero hsq.ne')
  rw [← hrel] at hne
  have hS := ginst_sample.1
  have A := eq_17_85 hS hum hwm hηm hu hw hη (dyn_inst_wη a 1) (dyn_inst_wη a 2) hη11
    hη12 (dyn_inst_ww ha) ha one_pos
  have B := dyn_ah_consistent hS hY0m hum hηm hY0 hu hη (dyn_inst_Y0η a 1) (dyn_inst_Y0η a 2) hne
  exact ⟨A, B, huu⟩

/-- An example process for Definition 17.2: `X₁ = Z`, all other `Xₜ` zero. -/
def dynExX (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ := if t = 1 then (ω 0).1 else 0

/-- An example process for Definition 17.2: `ε₀ = Z`, all other `εₜ` zero. -/
def dynExE (t : ℕ) (ω : ℕ → ℝ × ℝ × ℝ) : ℝ := if t = 0 then (ω 0).1 else 0

/-- Hansen, p. 645: predetermined (17.98) does not imply exogeneity of `ΔXₜ`. On Hayashi's
Gaussian space take `ε₀ = Z`, `X₁ = Z` (`Z ~ N(0, 1)`) and all other `Xₜ, εₜ` zero: (17.98)
holds, the errors have mean zero, yet `E[ΔX₁Δε₁] = −E[X₁ε₀] = −1`. -/
theorem def_17_2_example : (∀ t, MemLp (dynExX t) 2 ginstP) ∧ (∀ t, MemLp (dynExE t) 2 ginstP) ∧
    (∀ r t, r ≤ t → ∫ ω, dynExX r ω * dynExE t ω ∂ginstP = 0) ∧
    (∀ t, ∫ ω, dynExE t ω ∂ginstP = 0) ∧
    ∫ ω, (dynExX 1 ω - dynExX 0 ω) * (dynExE 1 ω - dynExE 0 ω) ∂ginstP = -1 := by
  have hZ : (fun ω : ℕ → ℝ × ℝ × ℝ => (ω 0).1) = ginstMono 1 0 0 0 := by
    funext ω
    simp [ginstMono]
  refine ⟨fun t => ?_, fun t => ?_, fun r t hrt => ?_, fun t => ?_, ?_⟩
  · by_cases ht : t = 1
    · have e : dynExX t = ginstMono 1 0 0 0 := by
        rw [← hZ]
        funext ω
        simp [dynExX, ht]
      rw [e]
      exact ginst_memLp_mono 1 0 0 0
    · have e : dynExX t = fun _ => 0 := by
        funext ω
        simp [dynExX, ht]
      rw [e]
      exact MemLp.zero'
  · by_cases ht : t = 0
    · have e : dynExE t = ginstMono 1 0 0 0 := by
        rw [← hZ]
        funext ω
        simp [dynExE, ht]
      rw [e]
      exact ginst_memLp_mono 1 0 0 0
    · have e : dynExE t = fun _ => 0 := by
        funext ω
        simp [dynExE, ht]
      rw [e]
      exact MemLp.zero'
  · have e : ∀ ω, dynExX r ω * dynExE t ω = 0 := fun ω => by
      unfold dynExX dynExE
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    simp_rw [e, integral_zero]
  · by_cases ht : t = 0
    · rw [dyn_inst_mom (i := 1) (j := 0) (k := 0) (c := 1) fun ω => by
        simp [dynExE, ht, ginstMono]]
      simp only [ginst_m0, ginst_m1]
      ring
    · simp [dynExE, ht]
  · rw [dyn_inst_mom (i := 2) (j := 0) (k := 0) (c := -1) fun ω => by
      simp [dynExX, dynExE, ginstMono]
      ring]
    simp only [ginst_m0, ginst_m2]
    ring

end Hansen.PanelData

set_option linter.style.longLine false
#print axioms Hansen.PanelData.pnlStack
#print axioms Hansen.PanelData.pnlStackV
#print axioms Hansen.PanelData.pnl_card
#print axioms Hansen.PanelData.pnl_stack_gram
#print axioms Hansen.PanelData.pnl_stack_mulVec
#print axioms Hansen.PanelData.pnl_stack_mulVec_right
#print axioms Hansen.PanelData.pnl_blk_mul_stack
#print axioms Hansen.PanelData.pnl_blk_mulVec_stack
#print axioms Hansen.PanelData.pnl_stack_gram_blk
#print axioms Hansen.PanelData.pnl_stack_mulVec_blk
#print axioms Hansen.PanelData.pnl_blk_inv
#print axioms Hansen.PanelData.pnl_pool_eq
#print axioms Hansen.PanelData.pnlD
#print axioms Hansen.PanelData.pnl_D_gram
#print axioms Hansen.PanelData.pnl_D_gram_det
#print axioms Hansen.PanelData.pnl_D_gram_inv
#print axioms Hansen.PanelData.pnl_projMat_D_apply
#print axioms Hansen.PanelData.pnl_annMat_D
#print axioms Hansen.PanelData.eq_17_19
#print axioms Hansen.PanelData.pnl_within_apply
#print axioms Hansen.PanelData.eq_17_20
#print axioms Hansen.PanelData.eq_17_22
#print axioms Hansen.PanelData.pnl_time_invariant
#print axioms Hansen.PanelData.pnlFE
#print axioms Hansen.PanelData.pnl_fe_eq_ols
#print axioms Hansen.PanelData.eq_17_35
#print axioms Hansen.PanelData.pnl_dummy_only
#print axioms Hansen.PanelData.theorem_17_1
#print axioms Hansen.PanelData.eq_17_51
#print axioms Hansen.PanelData.eq_17_52
#print axioms Hansen.PanelData.rndOmega
#print axioms Hansen.PanelData.rnd_D_mulVec
#print axioms Hansen.PanelData.rnd_D_mul_transpose
#print axioms Hansen.PanelData.rnd_cov
#print axioms Hansen.PanelData.rnd_onesMat_eq
#print axioms Hansen.PanelData.rnd_omega_posDef
#print axioms Hansen.PanelData.rnd_blk_posDef
#print axioms Hansen.PanelData.rnd_instance
#print axioms Hansen.PanelData.rnd_errorMoments
#print axioms Hansen.PanelData.rndLaw
#print axioms Hansen.PanelData.rnd_cov_instance
#print axioms Hansen.PanelData.rnd_equicorr
#print axioms Hansen.PanelData.rnd_gls_eq
#print axioms Hansen.PanelData.eq_17_11
#print axioms Hansen.PanelData.eq_17_12
#print axioms Hansen.PanelData.eq_17_13
#print axioms Hansen.PanelData.rnd_gls_pool_eq
#print axioms Hansen.PanelData.eq_17_12_printed_false
#print axioms Hansen.PanelData.rndP
#print axioms Hansen.PanelData.rnd_Q_add_P
#print axioms Hansen.PanelData.rnd_P_idem
#print axioms Hansen.PanelData.rnd_Q_mul_P
#print axioms Hansen.PanelData.rnd_P_mul_Q
#print axioms Hansen.PanelData.rnd_P_transpose
#print axioms Hansen.PanelData.rnd_P_mulVec
#print axioms Hansen.PanelData.rnd_QP_mul
#print axioms Hansen.PanelData.rndRho
#print axioms Hansen.PanelData.rnd_rho_sq
#print axioms Hansen.PanelData.rnd_rho_pos
#print axioms Hansen.PanelData.eq_17_46
#print axioms Hansen.PanelData.eq_17_47
#print axioms Hansen.PanelData.eq_17_45
#print axioms Hansen.PanelData.rnd_trans_one
#print axioms Hansen.PanelData.rnd_trans_zero
#print axioms Hansen.PanelData.fxeModel
#print axioms Hansen.PanelData.fxe_affine
#print axioms Hansen.PanelData.fxe_unbiased
#print axioms Hansen.PanelData.fxeVfe
#print axioms Hansen.PanelData.fxe_gram
#print axioms Hansen.PanelData.fxe_ginv_transpose
#print axioms Hansen.PanelData.eq_17_24
#print axioms Hansen.PanelData.eq_17_27
#print axioms Hansen.PanelData.eq_17_28
#print axioms Hansen.PanelData.eq_17_37
#print axioms Hansen.PanelData.fxe_memLp_dot
#print axioms Hansen.PanelData.fxe_E_bilin
#print axioms Hansen.PanelData.fxe_sw_instance
#print axioms Hansen.PanelData.fxe_cluster_instance
#print axioms Hansen.PanelData.fxeCluster
#print axioms Hansen.PanelData.fxeCluster39
#print axioms Hansen.PanelData.fxeCluster40
#print axioms Hansen.PanelData.fxe_resid_true
#print axioms Hansen.PanelData.fxe_cluster_unbiased
#print axioms Hansen.PanelData.fxeSand
#print axioms Hansen.PanelData.fxe_quad_diag
#print axioms Hansen.PanelData.fxe_gram_rows
#print axioms Hansen.PanelData.eq_17_56
#print axioms Hansen.PanelData.fxe_sand_const
#print axioms Hansen.PanelData.fxe_sand_expand
#print axioms Hansen.PanelData.fxe_sand_lin
#print axioms Hansen.PanelData.fxe_sand_congr
#print axioms Hansen.PanelData.fxe_sand_expect
#print axioms Hansen.PanelData.fxe_restrict
#print axioms Hansen.PanelData.eq_17_61
#print axioms Hansen.PanelData.eq_17_57
#print axioms Hansen.PanelData.eq_17_62
#print axioms Hansen.PanelData.eq_17_59
#print axioms Hansen.PanelData.fxeWhite
#print axioms Hansen.PanelData.fxeSW
#print axioms Hansen.PanelData.fxe_white_bias
#print axioms Hansen.PanelData.eq_17_58
#print axioms Hansen.PanelData.fxeSWu
#print axioms Hansen.PanelData.fxe_colsum
#print axioms Hansen.PanelData.fxe_pair
#print axioms Hansen.PanelData.fxe_Q_card_one
#print axioms Hansen.PanelData.eq_17_60
#print axioms Hansen.PanelData.exercise_17_3
#print axioms Hansen.PanelData.fxeEx3A
#print axioms Hansen.PanelData.fxeEx3P
#print axioms Hansen.PanelData.exercise_17_3_printed_false
#print axioms Hansen.PanelData.fxeFour
#print axioms Hansen.PanelData.fxe_four_integral
#print axioms Hansen.PanelData.fxeEx2X
#print axioms Hansen.PanelData.fxeEx2e
#print axioms Hansen.PanelData.fxe_ex2_point
#print axioms Hansen.PanelData.exercise_17_2
#print axioms Hansen.PanelData.dif_proj
#print axioms Hansen.PanelData.dif_blk_mulVec_stack
#print axioms Hansen.PanelData.dif_gls_any
#print axioms Hansen.PanelData.dif_gls_any_gls
#print axioms Hansen.PanelData.dif_model
#print axioms Hansen.PanelData.dif_errorMoments
#print axioms Hansen.PanelData.dif_fe_efficient
#print axioms Hansen.PanelData.difD
#print axioms Hansen.PanelData.dif_D_mulVec
#print axioms Hansen.PanelData.dif_D_one
#print axioms Hansen.PanelData.eq_17_29
#print axioms Hansen.PanelData.difEst
#print axioms Hansen.PanelData.eq_17_30
#print axioms Hansen.PanelData.eq_17_31
#print axioms Hansen.PanelData.dif_var
#print axioms Hansen.PanelData.dif_M_eq
#print axioms Hansen.PanelData.dif_gls_eq_fe
#print axioms Hansen.PanelData.dif_fe_efficient_diff
#print axioms Hansen.PanelData.difX0
#print axioms Hansen.PanelData.dif_instance
#print axioms Hansen.PanelData.dif_two
#print axioms Hansen.PanelData.exercise_17_6
#print axioms Hansen.PanelData.difC
#print axioms Hansen.PanelData.difA
#print axioms Hansen.PanelData.dif_row_sum
#print axioms Hansen.PanelData.dif_card_Ioi
#print axioms Hansen.PanelData.dif_pos
#print axioms Hansen.PanelData.dif_C_sq
#print axioms Hansen.PanelData.eq_17_111
#print axioms Hansen.PanelData.dif_row_one
#print axioms Hansen.PanelData.dif_fod_one
#print axioms Hansen.PanelData.dif_row_orth
#print axioms Hansen.PanelData.dif_fod_orth
#print axioms Hansen.PanelData.dif_fod_M
#print axioms Hansen.PanelData.dif_fod_var
#print axioms Hansen.PanelData.dif_fod_model
#print axioms Hansen.PanelData.btwXbar
#print axioms Hansen.PanelData.btwYbar
#print axioms Hansen.PanelData.eq_17_41
#print axioms Hansen.PanelData.btw_gram
#print axioms Hansen.PanelData.btw_gram_one
#print axioms Hansen.PanelData.btw_cross
#print axioms Hansen.PanelData.btwBE
#print axioms Hansen.PanelData.btw_be_eq
#print axioms Hansen.PanelData.btwBEw
#print axioms Hansen.PanelData.btw_obs
#print axioms Hansen.PanelData.btw_wls
#print axioms Hansen.PanelData.btw_balanced
#print axioms Hansen.PanelData.btwDbar
#print axioms Hansen.PanelData.btw_Dbar_mulVec
#print axioms Hansen.PanelData.btw_Dbar_cov
#print axioms Hansen.PanelData.btw_var_ebar
#print axioms Hansen.PanelData.btw_ebar_moments
#print axioms Hansen.PanelData.btw_var
#print axioms Hansen.PanelData.btw_var_balanced
#print axioms Hansen.PanelData.btwTbar
#print axioms Hansen.PanelData.btw_sigma_b
#print axioms Hansen.PanelData.btw_Tbar_balanced
#print axioms Hansen.PanelData.btwS2b
#print axioms Hansen.PanelData.eq_17_42
#print axioms Hansen.PanelData.btwS2u
#print axioms Hansen.PanelData.btwS2uPos
#print axioms Hansen.PanelData.eq_17_44
#print axioms Hansen.PanelData.btw_s2b_unbiased
#print axioms Hansen.PanelData.btw_instance
#print axioms Hansen.PanelData.tivZ
#print axioms Hansen.PanelData.tivS
#print axioms Hansen.PanelData.tiv_Z_mul_S
#print axioms Hansen.PanelData.tiv_ZZ
#print axioms Hansen.PanelData.tiv_tsls_col
#print axioms Hansen.PanelData.eq_17_53
#print axioms Hansen.PanelData.tivX0
#print axioms Hansen.PanelData.tiv_instance
#print axioms Hansen.PanelData.tivTW
#print axioms Hansen.PanelData.tiv_TW_add
#print axioms Hansen.PanelData.eq_17_65
#print axioms Hansen.PanelData.eq_17_66
#print axioms Hansen.PanelData.tiv_Xdot_Z
#print axioms Hansen.PanelData.tiv_Xdot_X
#print axioms Hansen.PanelData.tiv_Dt_mulVec
#print axioms Hansen.PanelData.tiv_iv
#print axioms Hansen.PanelData.tiv_two_step
#print axioms Hansen.PanelData.tivX1
#print axioms Hansen.PanelData.tiv_two_step_instance
#print axioms Hansen.PanelData.exercise_17_14
#print axioms Hansen.PanelData.tiv_ht_trans
#print axioms Hansen.PanelData.exercise_17_1_a
#print axioms Hansen.PanelData.exercise_17_1_b
#print axioms Hansen.PanelData.exercise_17_4
#print axioms Hansen.PanelData.exercise_17_5
#print axioms Hansen.PanelData.exercise_17_7
#print axioms Hansen.PanelData.exercise_17_8
#print axioms Hansen.PanelData.exercise_17_10
#print axioms Hansen.PanelData.exercise_17_11_a
#print axioms Hansen.PanelData.exercise_17_11_b
#print axioms Hansen.PanelData.exercise_17_12_a
#print axioms Hansen.PanelData.exercise_17_12_b
#print axioms Hansen.PanelData.exercise_17_12_c
#print axioms Hansen.PanelData.exercise_17_13_x
#print axioms Hansen.PanelData.exercise_17_13_X
#print axioms Hansen.PanelData.exercise_17_13_W
#print axioms Hansen.PanelData.exercise_17_13
#print axioms Hansen.PanelData.asyQT
#print axioms Hansen.PanelData.asyOmegaT
#print axioms Hansen.PanelData.asyY
#print axioms Hansen.PanelData.asyFE
#print axioms Hansen.PanelData.asy_Fv_within
#print axioms Hansen.PanelData.asy_fe_eq
#print axioms Hansen.PanelData.asy_inv_smul_mulVec
#print axioms Hansen.PanelData.asy_fe_eq_pnlFE
#print axioms Hansen.PanelData.asy_memLp_mul
#print axioms Hansen.PanelData.asy_memLp_mulVec
#print axioms Hansen.PanelData.asy_memLp_Fv
#print axioms Hansen.PanelData.asy_integrable_mul
#print axioms Hansen.PanelData.eq_17_54
#print axioms Hansen.PanelData.Assumption172
#print axioms Hansen.PanelData.Assumption172.mk
#print axioms Hansen.PanelData.Assumption172.two_le
#print axioms Hansen.PanelData.Assumption172.iid
#print axioms Hansen.PanelData.Assumption172.meas_x
#print axioms Hansen.PanelData.Assumption172.meas_e
#print axioms Hansen.PanelData.Assumption172.orth
#print axioms Hansen.PanelData.Assumption172.posDef
#print axioms Hansen.PanelData.Assumption172.e_four
#print axioms Hansen.PanelData.Assumption172.x_four
#print axioms Hansen.PanelData.asy_measurable_within
#print axioms Hansen.PanelData.asy_orth
#print axioms Hansen.PanelData.asy_integrable_FF
#print axioms Hansen.PanelData.asy_memLp_score
#print axioms Hansen.PanelData.asy_consistent
#print axioms Hansen.PanelData.theorem_17_2
#print axioms Hansen.PanelData.asyM
#print axioms Hansen.PanelData.asy_M_eq
#print axioms Hansen.PanelData.asy_S_annihD_S
#print axioms Hansen.PanelData.asy_M_transpose
#print axioms Hansen.PanelData.asy_M_idem
#print axioms Hansen.PanelData.asy_Fv_M
#print axioms Hansen.PanelData.asyQTu
#print axioms Hansen.PanelData.asyOmegaTu
#print axioms Hansen.PanelData.asyFEu
#print axioms Hansen.PanelData.Assumption173
#print axioms Hansen.PanelData.Assumption173.mk
#print axioms Hansen.PanelData.Assumption173.iid
#print axioms Hansen.PanelData.Assumption173.meas_x
#print axioms Hansen.PanelData.Assumption173.meas_e
#print axioms Hansen.PanelData.Assumption173.meas_s
#print axioms Hansen.PanelData.Assumption173.s01
#print axioms Hansen.PanelData.Assumption173.mean_indep
#print axioms Hansen.PanelData.Assumption173.posDef
#print axioms Hansen.PanelData.Assumption173.e_four
#print axioms Hansen.PanelData.Assumption173.x_four
#print axioms Hansen.PanelData.asy_memLp_sel
#print axioms Hansen.PanelData.asy_measurable_SX
#print axioms Hansen.PanelData.asy_no_select
#print axioms Hansen.PanelData.asy_memLp_annihD
#print axioms Hansen.PanelData.asy_measurable_diag
#print axioms Hansen.PanelData.asy_unbModel
#print axioms Hansen.PanelData.theorem_17_3
#print axioms Hansen.PanelData.asyInstX
#print axioms Hansen.PanelData.asyInstE
#print axioms Hansen.PanelData.asy_inst_within
#print axioms Hansen.PanelData.asy_inst_QT
#print axioms Hansen.PanelData.asy_inst_orth
#print axioms Hansen.PanelData.asy_inst_e_four
#print axioms Hansen.PanelData.asy_inst_x_four
#print axioms Hansen.PanelData.asy_inst_meas_x
#print axioms Hansen.PanelData.asy_inst_meas_e
#print axioms Hansen.PanelData.asy_assumption172_instance
#print axioms Hansen.PanelData.asy_M_one
#print axioms Hansen.PanelData.asy_assumption173_instance
#print axioms Hansen.PanelData.asyFD
#print axioms Hansen.PanelData.asy_orth_lin
#print axioms Hansen.PanelData.asy_fd_eq
#print axioms Hansen.PanelData.exercise_17_9
#print axioms Hansen.PanelData.asy_fd_orth_of_strict
#print axioms Hansen.PanelData.asyFdX
#print axioms Hansen.PanelData.asyFdE
#print axioms Hansen.PanelData.asy_fd_DX
#print axioms Hansen.PanelData.asy_fd_De
#print axioms Hansen.PanelData.asy_fd_weaker
#print axioms Hansen.PanelData.eq_17_69
#print axioms Hansen.PanelData.fiv_tsls_annih
#print axioms Hansen.PanelData.fiv_within
#print axioms Hansen.PanelData.fiv_within_eq
#print axioms Hansen.PanelData.fiv_Zdot_D
#print axioms Hansen.PanelData.fiv_just_solves
#print axioms Hansen.PanelData.fivQZZ
#print axioms Hansen.PanelData.fivQZX
#print axioms Hansen.PanelData.fivOmega
#print axioms Hansen.PanelData.fivSZX
#print axioms Hansen.PanelData.fivSZZ
#print axioms Hansen.PanelData.fivSZY
#print axioms Hansen.PanelData.fivEst
#print axioms Hansen.PanelData.Assumption174
#print axioms Hansen.PanelData.Assumption174.mk
#print axioms Hansen.PanelData.Assumption174.two_le
#print axioms Hansen.PanelData.Assumption174.iid
#print axioms Hansen.PanelData.Assumption174.meas_x
#print axioms Hansen.PanelData.Assumption174.meas_z
#print axioms Hansen.PanelData.Assumption174.meas_e
#print axioms Hansen.PanelData.Assumption174.orth
#print axioms Hansen.PanelData.Assumption174.posDef
#print axioms Hansen.PanelData.Assumption174.rank
#print axioms Hansen.PanelData.Assumption174.e_four
#print axioms Hansen.PanelData.Assumption174.x_two
#print axioms Hansen.PanelData.Assumption174.z_four
#print axioms Hansen.PanelData.fiv_orth
#print axioms Hansen.PanelData.fiv_moment
#print axioms Hansen.PanelData.fiv_SZY
#print axioms Hansen.PanelData.fiv_decomp
#print axioms Hansen.PanelData.fiv_measurable_ZX
#print axioms Hansen.PanelData.fiv_plim_SZX
#print axioms Hansen.PanelData.fiv_plim_W
#print axioms Hansen.PanelData.fiv_Q_det
#print axioms Hansen.PanelData.fiv_consistent
#print axioms Hansen.PanelData.fiv_measurable_SZX
#print axioms Hansen.PanelData.theorem_17_4
#print axioms Hansen.PanelData.fiv_homoskedastic
#print axioms Hansen.PanelData.fiv_assumption174_of_172
#print axioms Hansen.PanelData.fiv_assumption174_instance
#print axioms Hansen.PanelData.dyn_path_shift
#print axioms Hansen.PanelData.eq_17_83
#print axioms Hansen.PanelData.dyn_int_mul
#print axioms Hansen.PanelData.dyn_int2
#print axioms Hansen.PanelData.dyn_int3
#print axioms Hansen.PanelData.dyn_int2c
#print axioms Hansen.PanelData.dyn_int_mul_sub
#print axioms Hansen.PanelData.dyn_one_sub_sq_ne
#print axioms Hansen.PanelData.dyn_var
#print axioms Hansen.PanelData.dyn_autocov
#print axioms Hansen.PanelData.dyn_cov
#print axioms Hansen.PanelData.dyn_diff_rec
#print axioms Hansen.PanelData.eq_17_84
#print axioms Hansen.PanelData.dyn_dY2
#print axioms Hansen.PanelData.dyn_dY2_stat
#print axioms Hansen.PanelData.dyn_t3_cross
#print axioms Hansen.PanelData.dyn_abs_lt
#print axioms Hansen.PanelData.dyn_t3_var
#print axioms Hansen.PanelData.dyn_Q2
#print axioms Hansen.PanelData.dyn_fe_plim
#print axioms Hansen.PanelData.eq_17_85
#print axioms Hansen.PanelData.dynS
#print axioms Hansen.PanelData.dyn_sum_pow_reflect
#print axioms Hansen.PanelData.dyn_S_eq
#print axioms Hansen.PanelData.dyn_S_closed
#print axioms Hansen.PanelData.dyn_sum_id
#print axioms Hansen.PanelData.dyn_bound
#print axioms Hansen.PanelData.dyn_Q_quad
#print axioms Hansen.PanelData.dyn_feA_stat
#print axioms Hansen.PanelData.dynA
#print axioms Hansen.PanelData.dynNickell
#print axioms Hansen.PanelData.dyn_nickell_eq
#print axioms Hansen.PanelData.dyn_nickell_two
#print axioms Hansen.PanelData.eq_17_86_corrected
#print axioms Hansen.PanelData.dynPrinted
#print axioms Hansen.PanelData.eq_17_86_printed_false
#print axioms Hansen.PanelData.dyn_int_sub_mul_sub
#print axioms Hansen.PanelData.dyn_dY_dε
#print axioms Hansen.PanelData.dyn_dY_lag_dε
#print axioms Hansen.PanelData.eq_17_90_moments
#print axioms Hansen.PanelData.eq_17_88
#print axioms Hansen.PanelData.dynAH
#print axioms Hansen.PanelData.dyn_ah_consistent
#print axioms Hansen.PanelData.dyn_Du
#print axioms Hansen.PanelData.eq_17_97_Yu
#print axioms Hansen.PanelData.eq_17_97_Ysq
#print axioms Hansen.PanelData.dyn_gamma_num
#print axioms Hansen.PanelData.eq_17_97
#print axioms Hansen.PanelData.eq_17_97_unit_root
#print axioms Hansen.PanelData.eq_17_97_large_effect
#print axioms Hansen.PanelData.def_17_2_dX_dε
#print axioms Hansen.PanelData.def_17_2_lag
#print axioms Hansen.PanelData.def_17_2_strict
#print axioms Hansen.PanelData.eq_17_100_path
#print axioms Hansen.PanelData.dyn_dYu
#print axioms Hansen.PanelData.eq_17_100
#print axioms Hansen.PanelData.eq_17_101_of_stationary
#print axioms Hansen.PanelData.eq_17_102
#print axioms Hansen.PanelData.dyn_int4c
#print axioms Hansen.PanelData.dynInstW
#print axioms Hansen.PanelData.dynInstU
#print axioms Hansen.PanelData.dynInstEta
#print axioms Hansen.PanelData.dyn_inst_E
#print axioms Hansen.PanelData.dyn_inst_mom
#print axioms Hansen.PanelData.dyn_inst_W
#print axioms Hansen.PanelData.dyn_inst_ww
#print axioms Hansen.PanelData.dyn_inst_wη
#print axioms Hansen.PanelData.dyn_inst_ηη_uu
#print axioms Hansen.PanelData.dyn_inst_meas
#print axioms Hansen.PanelData.dyn_inst_Y0η
#print axioms Hansen.PanelData.dyn_inst_rel
#print axioms Hansen.PanelData.dyn_instance
#print axioms Hansen.PanelData.dynExX
#print axioms Hansen.PanelData.dynExE
#print axioms Hansen.PanelData.def_17_2_example
