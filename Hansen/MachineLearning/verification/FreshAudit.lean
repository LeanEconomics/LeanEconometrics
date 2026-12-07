import EMFInequalities.Vectors
import EMFMatrixAlgebra.Norms
import HANLeastSquaresAlgebra.Leverage
import Mathlib.Analysis.Normed.Group.Constructions
import HANModelSelection.Mallows
import EMFMatrixAlgebra.Basic
import HANLeastSquaresRegression.Exercises
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Basic.Real.Sign
import EMFInequalities.Probability
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import HAYFiniteSampleOLS.Moments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import HANModelSelection.Bock
import Mathlib.Data.Matrix.ColumnRowPartitioned
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# High-dimensional regression and `p`-norms (Hansen, §§29.3–29.4)

Hansen, *Econometrics* (2022), §29.3, pp. 923, and §29.4, p. 924.

The `p`-norm `‖a‖ₚ = (Σ|aⱼ|ᵖ)^{1/p}` is F2's `vectorsPNorm`, the Euclidean norm `‖a‖₂` is F1's
`vnorm`, the sup-norm `‖a‖∞ = maxⱼ |aⱼ|` is Mathlib's norm on `k → ℝ`, and we define the
`1`-norm `l1Norm` and the "0-norm" `l0Norm` (the number of non-zero entries).

Proved:
* §29.3: with more regressors than observations `X'X` is singular (Hansen Ch 3
  `lev_collinear_wide`), and the saturated-model counts `2¹⁰ = 1024`, `2²⁰ > 10⁶`
  (`norms_gram_singular_of_wide`, `norms_saturated_count`);
* the special cases `‖a‖₁`, `‖a‖₂` of the `p`-norm; block additivity `‖a‖ₚᵖ = ‖a₀‖ₚᵖ + ‖a₁‖ₚᵖ`
  (`norms_pnorm_one`, `norms_pnorm_two`, `norms_pnorm_additive`, `norms_l1_split`);
* Hölder (29.1) (F2 `eq_B_11`), its case `p = 1`, `q = ∞` (29.2), Minkowski (29.3) (F2
  `eq_B_13`), norm monotonicity `‖a‖₁ ≥ ‖a‖₂ ≥ ‖a‖∞` (`eq_29_1`, `eq_29_2`, `eq_29_3`,
  `norms_monotone`);
* (29.4) `‖a‖₁ ≤ ‖a‖₂‖a‖₀^{1/2}`, and its form on a set of coordinates used in the proof of
  Theorem 29.3 (`eq_29_4`, `norms_l1_on_le`);
* the "0-norm" is only heuristically a norm: it is not homogeneous (`norms_l0_not_homogeneous`).
-/

namespace Hansen.MachineLearning

open Matrix Finset Econometrics.MatrixAlgebra Econometrics.Inequalities

variable {k : Type*} [Fintype k]

/-- Hansen, p. 924: the `1`-norm `‖a‖₁ = Σⱼ |aⱼ|`. -/
def l1Norm (a : k → ℝ) : ℝ := ∑ j, |a j|

/-- Hansen, p. 924: the "0-norm" `‖a‖₀ = Σⱼ 1{aⱼ ≠ 0}`, the number of non-zero elements. -/
noncomputable def l0Norm (a : k → ℝ) : ℕ := by
  classical exact (univ.filter fun j => a j ≠ 0).card

theorem norms_l1Norm_nonneg (a : k → ℝ) : 0 ≤ l1Norm a :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- Hansen, p. 924: the `1`-norm is the `p`-norm with `p = 1`. -/
theorem norms_pnorm_one (a : k → ℝ) : vectorsPNorm 1 a = l1Norm a := by
  simp [vectorsPNorm, l1Norm]

/-- Hansen, p. 924: the `2`-norm is the `p`-norm with `p = 2` (F2 `vectors_vnorm_eq_pnorm`). -/
theorem norms_pnorm_two (a : k → ℝ) : vectorsPNorm 2 a = vnorm a :=
  (vectors_vnorm_eq_pnorm a).symm

/-- `‖a‖ₚᵖ = Σⱼ |aⱼ|ᵖ` for `p > 0`. -/
theorem norms_pnorm_rpow {m : Type*} [Fintype m] (b : m → ℝ) {p : ℝ} (hp : 0 < p) :
    vectorsPNorm p b ^ p = ∑ j, |b j| ^ p := by
  rw [vectorsPNorm, ← Real.rpow_mul (sum_nonneg fun j _ => by positivity), one_div,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Hansen, p. 924, **additivity**: for `a = (a₀, a₁)`, `‖a‖ₚᵖ = ‖a₀‖ₚᵖ + ‖a₁‖ₚᵖ` (`p > 0`). -/
theorem norms_pnorm_additive {l : Type*} [Fintype l] (a : k ⊕ l → ℝ) {p : ℝ} (hp : 0 < p) :
    vectorsPNorm p a ^ p =
      vectorsPNorm p (fun j => a (Sum.inl j)) ^ p +
        vectorsPNorm p (fun j => a (Sum.inr j)) ^ p := by
  rw [norms_pnorm_rpow _ hp, norms_pnorm_rpow _ hp, norms_pnorm_rpow _ hp, Fintype.sum_sum_type]

/-- Hansen, p. 924, additivity for the `1`-norm over a set of coordinates `S` and its
complement (the partition `β = (β₀, β₁)` of §29.11). -/
theorem norms_l1_split [DecidableEq k] (a : k → ℝ) (S : Finset k) :
    l1Norm a = ∑ j ∈ S, |a j| + ∑ j ∈ Sᶜ, |a j| :=
  (sum_add_sum_compl S _).symm

/-- Hansen, (29.1), p. 924, **Hölder's inequality**: `|a'b| ≤ ‖a‖ₚ‖b‖_q` for `1/p + 1/q = 1`
(F2 `eq_B_11`). -/
theorem eq_29_1 (a b : k → ℝ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    |a ⬝ᵥ b| ≤ vectorsPNorm p a * vectorsPNorm q b :=
  eq_B_11 a b hpq

/-- Hansen, (29.2), p. 924: the case `p = 1`, `q = ∞`, `|a'b| ≤ ‖a‖₁‖b‖∞`. -/
theorem eq_29_2 (a b : k → ℝ) : |a ⬝ᵥ b| ≤ l1Norm a * ‖b‖ := by
  calc |a ⬝ᵥ b| ≤ ∑ j, |a j * b j| := by
        simpa [dotProduct] using abs_sum_le_sum_abs (fun j => a j * b j) univ
    _ = ∑ j, |a j| * |b j| := by simp [abs_mul]
    _ ≤ ∑ j, |a j| * ‖b‖ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm b j) (abs_nonneg _)
    _ = l1Norm a * ‖b‖ := by rw [l1Norm, sum_mul]

/-- Hansen, (29.3), p. 924, **Minkowski's inequality**: `‖a + b‖ₚ ≤ ‖a‖ₚ + ‖b‖ₚ` for `p ≥ 1`
(F2 `eq_B_13`); for `p = 1`, `‖a + b‖₁ ≤ ‖a‖₁ + ‖b‖₁`. -/
theorem eq_29_3 (a b : k → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    vectorsPNorm p (a + b) ≤ vectorsPNorm p a + vectorsPNorm p b ∧
      l1Norm (a + b) ≤ l1Norm a + l1Norm b := by
  refine ⟨eq_B_13 a b hp, ?_⟩
  rw [l1Norm, l1Norm, l1Norm, ← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le _ _

/-- The Euclidean norm squared is `Σⱼ aⱼ²`. -/
theorem norms_vnorm_sq (a : k → ℝ) : vnorm a ^ 2 = ∑ j, a j ^ 2 := by
  rw [vnorm, Real.sq_sqrt (by simpa [dotProduct] using sum_nonneg fun j _ => mul_self_nonneg (a j))]
  simp [dotProduct, sq]

/-- Hansen, p. 924, **norm monotonicity**: `‖a‖₁ ≥ ‖a‖₂ ≥ ‖a‖∞`. -/
theorem norms_monotone (a : k → ℝ) : ‖a‖ ≤ vnorm a ∧ vnorm a ≤ l1Norm a := by
  have hv : 0 ≤ vnorm a := Real.sqrt_nonneg _
  constructor
  · refine (pi_norm_le_iff_of_nonneg hv).2 fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, vnorm]
    refine Real.sqrt_le_sqrt ?_
    simpa [dotProduct, sq] using
      single_le_sum (f := fun i => a i * a i) (fun i _ => mul_self_nonneg (a i)) (mem_univ j)
  · rw [← sq_le_sq₀ hv (norms_l1Norm_nonneg a), norms_vnorm_sq, l1Norm, sq, sum_mul_sum]
    calc ∑ j, a j ^ 2 = ∑ j, |a j| * |a j| := by simp [← sq]
      _ ≤ ∑ i, ∑ j, |a i| * |a j| := sum_le_sum fun i _ =>
          single_le_sum (f := fun j => |a i| * |a j|) (fun j _ => by positivity) (mem_univ i)

/-- Hansen, (29.4), p. 924, on a set of coordinates `S` (the form used in the proof of Theorem
29.3, p. 952): `Σ_{j∈S} |aⱼ| ≤ |S|^{1/2}‖a‖₂`. -/
theorem norms_l1_on_le (a : k → ℝ) (S : Finset k) :
    ∑ j ∈ S, |a j| ≤ Real.sqrt S.card * vnorm a := by
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |a j|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hS : ∑ j ∈ S, a j ^ 2 ≤ vnorm a ^ 2 := by
    rw [norms_vnorm_sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => sq_nonneg _
  have h0 : 0 ≤ ∑ j ∈ S, |a j| := sum_nonneg fun j _ => abs_nonneg _
  have hv : 0 ≤ Real.sqrt S.card * vnorm a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_le_pow_iff_left₀ h0 hv two_ne_zero, mul_pow, Real.sq_sqrt (by positivity)]
  calc (∑ j ∈ S, |a j|) ^ 2 ≤ S.card * ∑ j ∈ S, a j ^ 2 := hcs
    _ ≤ S.card * vnorm a ^ 2 := mul_le_mul_of_nonneg_left hS (by positivity)

/-- Hansen, (29.4), p. 924: `‖a‖₁ = Σⱼ |aⱼ| 1{aⱼ ≠ 0} ≤ ‖a‖₂‖a‖₀^{1/2}` (Hölder). -/
theorem eq_29_4 (a : k → ℝ) : l1Norm a ≤ vnorm a * Real.sqrt (l0Norm a) := by
  classical
  set S := univ.filter fun j => a j ≠ 0
  have h1 : l1Norm a = ∑ j ∈ S, |a j| := by
    rw [l1Norm, sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, abs_zero])
  have h2 : (l0Norm a : ℝ) = S.card := by
    simp only [l0Norm, S]
  rw [h1, h2, mul_comm]
  exact norms_l1_on_le a S

/-- Hansen, p. 924: the "0-norm" is "only heuristically labeled as a norm": it is not
homogeneous, `‖2a‖₀ ≠ 2‖a‖₀` for `a = (1)`. -/
theorem norms_l0_not_homogeneous :
    ∃ (a : Fin 1 → ℝ) (c : ℝ), (l0Norm (c • a) : ℝ) ≠ |c| * l0Norm a := by
  refine ⟨fun _ => 1, 2, ?_⟩
  have h : ∀ c : ℝ, c ≠ 0 → l0Norm (c • fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    intro c hc
    classical
    simp [l0Norm, hc]
  rw [h 2 two_ne_zero, show (fun _ : Fin 1 => (1 : ℝ)) = (1 : ℝ) • fun _ => 1 by simp,
    h 1 one_ne_zero]
  norm_num

/-- Hansen, §29.3, p. 923: when `p > n` the matrix `X'X` has deficient rank, so least squares is
not uniquely defined (Hansen Ch 3 `lev_collinear_wide`). -/
theorem norms_gram_singular_of_wide {n : Type*} [Fintype n] [DecidableEq k] (X : Matrix n k ℝ)
    (h : Fintype.card n < Fintype.card k) : (Xᵀ * X).det = 0 := by
  exact Hansen.LeastSquaresAlgebra.lev_collinear_wide X h

/-- Hansen, §29.3, p. 923: a saturated model in `r` binary variables has one regressor per cell
of `{0, 1}ʳ`: ten binary variables give `1024` regressors, twenty give over one million. -/
theorem norms_saturated_count :
    Fintype.card (Fin 10 → Bool) = 1024 ∧ 1000000 < Fintype.card (Fin 20 → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Statistical properties of ridge regression (Hansen, §29.6)

Hansen, *Econometrics* (2022), §29.6, pp. 928–929, and the proof of Theorem 29.2, p. 951.

**Setting.** Conditionally on the regressors (as in Hansen Ch 4 and Hayashi Ch 1): a fixed
`n × p` matrix `X`, `Y = Xβ + e` with a random error `e` that has finite second moments, mean
zero and covariance matrix `var[e | X] = D` (`D = diag{σ²(X₁), …, σ²(Xₙ)}` under random
sampling). The MSE matrix of an estimator `β̂` is `mse[β̂ | X] = E[(β̂ − β)(β̂ − β)']`
(`mseMat`).

Proved:
* for an affine estimator `β̂ = a + Me`, `mse = MDM' + (a − β)(a − β)'`, i.e. variance plus
  squared bias (`rmse_affine`);
* (29.8) `bias[β̂_ridge | X] = −λ(X'X + λIₚ)⁻¹β` (Hansen Ch 4 `exercise_4_23` for the mean),
  (29.9) `var[β̂_ridge | X] = (X'X + λIₚ)⁻¹X'DX(X'X + λIₚ)⁻¹`, the ridge and OLS MSE matrices
  (`eq_29_8`, `eq_29_9`, `rmse_ridge`, `rmse_ols`);
* the exact form of (29.28): `mse_ols − mse_ridge = λ(X'X + λI)⁻¹A(X'X + λI)⁻¹` with
  `A = Q⁻¹S + SQ⁻¹ + λQ⁻¹SQ⁻¹ − λββ'`, `Q = X'X`, `S = X'DX` (Hansen drops the PSD term
  `λQ⁻¹SQ⁻¹`) (`eq_29_28`);
* **Theorem 29.2** is false as printed: with heteroskedastic errors and
  `σ̲² = minₓ σ²(x)`, the condition `0 < λ < 2σ̲²/β'β` does not imply
  `mse[β̂_ridge | X] < mse[β̂_ols | X]` (`theorem_29_2_printed_false`, with the instance
  `rmse_gaussian_instance`); the step
  `λ_min(A) = 2 min α'(X'X)^{−1/2}X'DX(X'X)^{−1/2}α − λβ'β` of the proof is invalid;
* **Theorem 29.2** under homoskedasticity `D = σ²Iₙ` (Theobald 1974): for `0 < λ` with
  `λβ'β < 2σ²`, `mse[β̂_ols | X] − mse[β̂_ridge | X]` is positive definite
  (`theorem_29_2`);
* the pseudo-true value `β* = (X'X + λIₚ)⁻¹X'Xβ` is the mean of `β̂_ridge`, and the HC3 and
  homoskedastic covariance estimators (29.10) (`rmse_pseudo_true`, `ridgeVarHC3`,
  `ridgeVarHom`).
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 928: the MSE matrix `mse[β̂ | X] = E[(β̂ − β)(β̂ − β)' | X]` of an estimator
`β̂ : Ω → ℝᵖ` (conditional on `X`, the regressors being fixed). -/
noncomputable def mseMat (P : Measure Ω) (b : Ω → k → ℝ) (β : k → ℝ) : Matrix k k ℝ :=
  Matrix.of fun i j => ∫ ω, (b ω i - β i) * (b ω j - β j) ∂P

omit [Fintype k] [DecidableEq k] in
/-- Coordinates of an affine map of a square-integrable vector are square integrable. -/
theorem rmse_memLp_affine {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (a : k → ℝ) (M : Matrix k n ℝ) (i : k) :
    MemLp (fun ω => (a + M *ᵥ e ω) i) 2 P := by
  have h : (fun ω => (a + M *ᵥ e ω) i) = fun ω => a i + ∑ t, M i t * e ω t := by
    funext ω; simp only [Pi.add_apply, mulVec, dotProduct]
  rw [h]
  refine MemLp.add (memLp_const (a i)) ?_
  exact memLp_finsetSum univ fun t _ => (hL t).const_mul (M i t)

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 951: for an affine estimator `β̂ = a + Me` with `E[e] = 0` and `var[e] = D`,
`mse[β̂ | X] = MDM' + (a − β)(a − β)'` (variance plus squared bias). -/
theorem rmse_affine {e : Ω → n → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ} (hD : varMat P e = D)
    (a : k → ℝ) (M : Matrix k n ℝ) (β : k → ℝ) :
    mseMat P (fun ω => a + M *ᵥ e ω) β = M * D * Mᵀ + vecMulVec (a - β) (a - β) := by
  have hcov := moments_crossCov_affine hL (a - β) M (a - β) M
  rw [hD] at hcov
  have hmean := moments_meanVec_affine (fun i => (hL i).integrable one_le_two) (a - β) M
  rw [show meanVec P e = 0 from funext h0, mulVec_zero, add_zero] at hmean
  ext i j
  have hc := congrFun (congrFun hcov i) j
  simp only [crossCov, of_apply] at hc
  rw [covariance_eq_sub (rmse_memLp_affine hL (a - β) M i)
    (rmse_memLp_affine hL (a - β) M j)] at hc
  have hmi := congrFun hmean i
  have hmj := congrFun hmean j
  simp only [meanVec] at hmi hmj
  rw [hmi, hmj] at hc
  simp only [mseMat, of_apply, Matrix.add_apply, vecMulVec_apply]
  have e1 : ∀ ω, (a + M *ᵥ e ω) i - β i = (a - β + M *ᵥ e ω) i := fun ω => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have e2 : ∀ ω, (a + M *ᵥ e ω) j - β j = (a - β + M *ᵥ e ω) j := fun ω => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  simp only [e1, e2]
  have : ∫ ω, (a - β + M *ᵥ e ω) i * (a - β + M *ᵥ e ω) j ∂P =
      ∫ ω, ((fun ω => (a - β + M *ᵥ e ω) i) * fun ω => (a - β + M *ᵥ e ω) j) ω ∂P := rfl
  rw [this]
  linarith

omit [MeasurableSpace Ω] in
/-- The ridge estimator in the regression `Y = Xβ + e` is affine in `e`:
`β̂_ridge = (X'X + λIₚ)⁻¹X'Xβ + (X'X + λIₚ)⁻¹X'e`. -/
theorem rmse_ridge_affine (X : Matrix n k ℝ) (lam : ℝ) (β : k → ℝ) (e : Ω → n → ℝ) :
    (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) = fun ω =>
      (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) + ((Xᵀ * X + lam • 1)⁻¹ * Xᵀ) *ᵥ e ω := by
  funext ω
  simp only [ridgeCoef, mulVec_add, mulVec_mulVec]

omit [Fintype n] in
/-- The ridge bias algebra `(X'X + λIₚ)⁻¹X'Xβ − β = −λ(X'X + λIₚ)⁻¹β`. -/
theorem rmse_bias_alg (Q : Matrix k k ℝ) {lam : ℝ} (hu : IsUnit (Q + lam • 1).det)
    (β : k → ℝ) : (Q + lam • 1)⁻¹ *ᵥ (Q *ᵥ β) - β = -lam • ((Q + lam • 1)⁻¹ *ᵥ β) := by
  rw [show Q *ᵥ β = (Q + lam • 1) *ᵥ β - lam • β by
      rw [add_mulVec, smul_mulVec, one_mulVec]; abel,
    mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul,
    sub_sub_cancel_left, neg_smul]

/-- Hansen, (29.8), p. 928: `bias[β̂_ridge | X] = E[β̂_ridge | X] − β = −λ(X'X + λIₚ)⁻¹β`
(the mean is Hansen Ch 4 `exercise_4_23`). -/
theorem eq_29_8 (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ) {e : Ω → n → ℝ}
    (hint : ∀ i, Integrable (fun ω => e ω i) P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) - β =
      -lam • ((Xᵀ * X + lam • 1)⁻¹ *ᵥ β) := by
  have hm := (Hansen.LeastSquaresRegression.exercise_4_23 (P := P) X hlam β hint h0).1
  have hpd := ridge_posDef X (ridge_smul_one_posDef (k := k) hlam)
  have hu : IsUnit (Xᵀ * X + lam • 1).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  simp only [ridgeCoef]
  rw [hm, rmse_bias_alg _ hu]

/-- Hansen, (29.9), p. 928: `var[β̂_ridge | X] = (X'X + λIₚ)⁻¹(X'DX)(X'X + λIₚ)⁻¹`. -/
theorem eq_29_9 (X : Matrix n k ℝ) (lam : ℝ) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) {D : Matrix n n ℝ} (hD : varMat P e = D) :
    varMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) =
      (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X + lam • 1)⁻¹ := by
  rw [rmse_ridge_affine, moments_varMat_affine hL, hD, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
    transpose_one]
  simp only [Matrix.mul_assoc]

/-- Hansen, proof of Theorem 29.2, p. 951: `mse[β̂_ridge | X] =
(X'X + λIₚ)⁻¹(X'DX + λ²ββ')(X'X + λIₚ)⁻¹`. -/
theorem rmse_ridge (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β =
      (Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * D * X + lam ^ 2 • vecMulVec β β) * (Xᵀ * X + lam • 1)⁻¹ := by
  set A := Xᵀ * X + lam • (1 : Matrix k k ℝ) with hA
  have hpd := ridge_posDef X (ridge_smul_one_posDef (k := k) hlam)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hAt : Aᵀ = A := by
    rw [hA, transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_one]
  have hAit : (A⁻¹)ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, hAt]
  have hbias : A⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) - β = -lam • (A⁻¹ *ᵥ β) := rmse_bias_alg _ hu β
  have hv : vecMulVec (A⁻¹ *ᵥ β) (A⁻¹ *ᵥ β) = A⁻¹ * vecMulVec β β * A⁻¹ := by
    rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hAit]
  have hs : vecMulVec (-lam • (A⁻¹ *ᵥ β)) (-lam • (A⁻¹ *ᵥ β)) =
      lam ^ 2 • vecMulVec (A⁻¹ *ᵥ β) (A⁻¹ *ᵥ β) := by
    ext i j; simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
  rw [rmse_ridge_affine, rmse_affine hL h0 hD, hbias, hs, hv, transpose_mul, transpose_transpose,
    hAit, ← hA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Hansen, proof of Theorem 29.2, p. 951 (Hansen Ch 4 Theorem 4.2 with unbiasedness):
`mse[β̂_ols | X] = (X'X)⁻¹(X'DX)(X'X)⁻¹`. -/
theorem rmse_ols (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix n n ℝ}
    (hD : varMat P e = D) :
    mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β = (Xᵀ * X)⁻¹ * (Xᵀ * D * X) * (Xᵀ * X)⁻¹ := by
  have hQt : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [moments_ols_affine X hX β e, rmse_affine hL h0 hD, sub_self, zero_vecMulVec, add_zero,
    transpose_mul, transpose_transpose, hQt]
  simp only [Matrix.mul_assoc]

/-- Hansen, (29.28), p. 951, exact form: with `Q = X'X`, `S = X'DX` and `A = Q + λIₚ` invertible,
`Q⁻¹SQ⁻¹ − A⁻¹(S + λ²ββ')A⁻¹ = λA⁻¹(Q⁻¹S + SQ⁻¹ + λQ⁻¹SQ⁻¹ − λββ')A⁻¹`. -/
theorem eq_29_28 (Q S B : Matrix k k ℝ) (hQ : Q.det ≠ 0) (lam : ℝ)
    (hA : (Q + lam • 1).det ≠ 0) :
    Q⁻¹ * S * Q⁻¹ - (Q + lam • 1)⁻¹ * (S + lam ^ 2 • B) * (Q + lam • 1)⁻¹ =
      lam • ((Q + lam • 1)⁻¹ * (Q⁻¹ * S + S * Q⁻¹ + lam • (Q⁻¹ * S * Q⁻¹) - lam • B) *
        (Q + lam • 1)⁻¹) := by
  set A := Q + lam • (1 : Matrix k k ℝ) with hAdef
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have h1 : A⁻¹ * (1 + lam • Q⁻¹) = Q⁻¹ := by
    have : (1 : Matrix k k ℝ) + lam • Q⁻¹ = A * Q⁻¹ := by
      rw [hAdef, Matrix.add_mul, mul_nonsing_inv _ hQu, Matrix.smul_mul, Matrix.one_mul]
    rw [this, ← Matrix.mul_assoc, nonsing_inv_mul _ hAu, Matrix.one_mul]
  have h2 : (1 + lam • Q⁻¹) * A⁻¹ = Q⁻¹ := by
    have : (1 : Matrix k k ℝ) + lam • Q⁻¹ = Q⁻¹ * A := by
      rw [hAdef, Matrix.mul_add, nonsing_inv_mul _ hQu, Matrix.mul_smul, Matrix.mul_one]
    rw [this, Matrix.mul_assoc, mul_nonsing_inv _ hAu, Matrix.mul_one]
  calc Q⁻¹ * S * Q⁻¹ - A⁻¹ * (S + lam ^ 2 • B) * A⁻¹ =
        (A⁻¹ * (1 + lam • Q⁻¹)) * S * ((1 + lam • Q⁻¹) * A⁻¹) -
          A⁻¹ * (S + lam ^ 2 • B) * A⁻¹ := by rw [h1, h2]
    _ = _ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_sub,
        smul_smul]
      module

/-- The matrix `2σ²Iₚ + λσ²Q⁻¹ − λββ'` is positive definite when `λβ'β < 2σ²`, `λ > 0` and
`Q > 0` (Theobald's condition). -/
theorem rmse_theobald_posDef {Q : Matrix k k ℝ} (hQ : Q.PosDef) {σ2 lam : ℝ} (hσ : 0 < σ2)
    (hlam : 0 < lam) (β : k → ℝ) (hb : lam * (β ⬝ᵥ β) < 2 * σ2) :
    ((2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ - lam • vecMulVec β β).PosDef := by
  have hQi : Q⁻¹.PosDef := hQ.inv
  have hherm : ((2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ -
      lam • vecMulVec β β).IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    have h := hQi.isHermitian.apply i j
    simp only [star_trivial] at h ⊢
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, h,
      smul_eq_mul, one_apply, eq_comm (a := j)]
    ring
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx => ?_
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (by simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg (x i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
  have hq : 0 ≤ x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
    have := hQi.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hbb : x ⬝ᵥ (vecMulVec β β *ᵥ x) = (β ⬝ᵥ x) ^ 2 := by
    simp only [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x β, sq]
  have hcs : (β ⬝ᵥ x) ^ 2 ≤ (β ⬝ᵥ β) * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ β x
  rw [hbb]
  have h1 : 0 < (2 * σ2 - lam * (β ⬝ᵥ β)) * (x ⬝ᵥ x) := mul_pos (by linarith) hxx
  nlinarith [mul_nonneg (mul_nonneg hlam.le hσ.le) hq]

/-- **Theorem 29.2** under homoskedasticity (Hansen, p. 928; the version proved by Theobald,
1974): if `var[e | X] = σ²Iₙ`, `X'X > 0`, and `0 < λ` with `λβ'β < 2σ²` (i.e.
`0 < λ < 2σ²/β'β` for `β ≠ 0`), then `mse[β̂_ridge | X] < mse[β̂_ols | X]`: the difference
`mse[β̂_ols | X] − mse[β̂_ridge | X]` is positive definite. -/
theorem theorem_29_2 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) {lam : ℝ}
    (hlam : 0 < lam)
    (β : k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) (hb : lam * (β ⬝ᵥ β) < 2 * σ2) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hD : varMat P e = σ2 • 1) :
    (mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β -
      mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β).PosDef := by
  set Q := Xᵀ * X with hQdef
  have hQpd : Q.PosDef := (alg_gram_posDef_iff X).mpr hX
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hX
  have hApd : (Q + lam • 1).PosDef := ridge_posDef X (ridge_smul_one_posDef hlam)
  rw [rmse_ols X hX β hL h0 hD, rmse_ridge X hlam β hL h0 hD]
  have hS : Xᵀ * (σ2 • (1 : Matrix n n ℝ)) * X = σ2 • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hS, eq_29_28 Q (σ2 • Q) (vecMulVec β β) hX lam hApd.det_pos.ne']
  have hM : Q⁻¹ * (σ2 • Q) + σ2 • Q * Q⁻¹ + lam • (Q⁻¹ * (σ2 • Q) * Q⁻¹) -
      lam • vecMulVec β β =
      (2 * σ2) • (1 : Matrix k k ℝ) + (lam * σ2) • Q⁻¹ - lam • vecMulVec β β := by
    rw [Matrix.mul_smul, nonsing_inv_mul _ hQu, Matrix.smul_mul, mul_nonsing_inv _ hQu,
      smul_mul_assoc, Matrix.one_mul, smul_smul, two_mul, add_smul]
  rw [hM]
  have hT := rmse_theobald_posDef hQpd hσ hlam β hb
  set Ai := (Q + lam • (1 : Matrix k k ℝ))⁻¹
  have hAi : Aiᴴ = Ai := hApd.inv.isHermitian.eq
  have hinj : Function.Injective Ai.mulVec := by
    have hu : IsUnit Ai.det := isUnit_iff_ne_zero.mpr hApd.inv.det_pos.ne'
    exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det Ai).mpr hu)
  have hc := hT.conjTranspose_mul_mul_same hinj
  rw [hAi] at hc
  exact hc.smul hlam

/-- Non-vacuity of the error assumptions with a given diagonal covariance `D = diag(s)`,
`s > 0`: the coordinates of `N(0, D)` have finite second moments, mean zero and
`var[e] = D` (Hayashi Ch 1 `moments_gaussian`). -/
theorem rmse_gaussian_instance {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (hs : ∀ i, 0 < s i) :
    let P := multivariateGaussian 0 ((1 : ℝ) • diagonal s)
    let e : EuclideanSpace ℝ m → m → ℝ := fun x i => x i
    (∀ i, MemLp (fun ω => e ω i) 2 P) ∧ (∀ i, ∫ ω, e ω i ∂P = 0) ∧ varMat P e = diagonal s := by
  intro P e
  have hV : (diagonal s).PosDef := by rw [posDef_diagonal_iff]; exact hs
  have h := moments_gaussian (n := m) one_pos hV
  exact ⟨h.memLp, h.mean_zero, by rw [h.var_eq, one_smul]⟩

/-- **Theorem 29.2 as printed is false** (Hansen, p. 928): with heteroskedastic errors the
condition `0 < λ < 2σ̲²/β'β`, `σ̲² = minₓ σ²(x)`, does not imply
`mse[β̂_ridge | X] < mse[β̂_ols | X]`. Take `n = 3`, `p = 2`, rows of `X` equal to `(0, 0)`,
`(2, 3)`, `(−3, −2)`, `σ²(Xᵢ) = (1, 1, 100)` (so `σ̲² = 1`), `β = (2, −1)'` and `λ = 1/5`
(`< 2/5 = 2σ̲²/β'β`). For every error vector with these moments (one exists:
`rmse_gaussian_instance`) the direction `v = (3, 4)'` gives
`v'(mse[β̂_ols | X] − mse[β̂_ridge | X])v = −89/25 < 0`, so the difference is not positive
definite. -/
theorem theorem_29_2_printed_false {e : Ω → Fin 3 → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hD : varMat P e = diagonal (![1, 1, 100] : Fin 3 → ℝ)) :
    let X : Matrix (Fin 3) (Fin 2) ℝ := !![0, 0; 2, 3; -3, -2]
    let β : Fin 2 → ℝ := ![2, -1]
    let lam : ℝ := 1 / 5
    (∀ i, 1 ≤ (![1, 1, 100] : Fin 3 → ℝ) i) ∧ 0 < lam ∧ lam < 2 * 1 / (β ⬝ᵥ β) ∧
      ¬ (mseMat P (fun ω => olsCoef X (X *ᵥ β + e ω)) β -
        mseMat P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) β).PosDef := by
  intro X β lam
  refine ⟨fun i => by fin_cases i <;> norm_num, by norm_num [lam], by
    norm_num [lam, β, dotProduct, Fin.sum_univ_two], fun hpd => ?_⟩
  have hQ : Xᵀ * X = !![13, 12; 12, 13] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQi : (Xᵀ * X)⁻¹ = !![13 / 25, -12 / 25; -12 / 25, 13 / 25] := by
    rw [hQ]; refine inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hA : (Xᵀ * X + lam • 1)⁻¹ = !![55 / 126, -25 / 63; -25 / 63, 55 / 126] := by
    rw [hQ]; refine inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lam, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> norm_num
  have hX : (Xᵀ * X).det ≠ 0 := by rw [hQ, det_fin_two_of]; norm_num
  have hS : Xᵀ * diagonal (![1, 1, 100] : Fin 3 → ℝ) * X = !![904, 606; 606, 409] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply] <;> norm_num
  have hB : lam ^ 2 • vecMulVec β β = !![4 / 25, -2 / 25; -2 / 25, 1 / 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, β] <;> norm_num
  rw [rmse_ols X hX β hL h0 hD, rmse_ridge X (by norm_num [lam]) β hL h0 hD, hQi, hA, hS,
    hB] at hpd
  have hv := hpd.dotProduct_mulVec_pos (x := ![3, 4]) (by
    intro h; have := congrFun h 0; norm_num at this)
  simp only [star_trivial] at hv
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, dotProduct, mulVec, vecMul] at hv

/-- Hansen, p. 929: the pseudo-true value `β* = (X'X + λIₚ)⁻¹X'Xβ` is the mean of the ridge
estimator (Hansen Ch 4 `exercise_4_23`): ridge confidence intervals are valid for `β*`. -/
theorem rmse_pseudo_true (X : Matrix n k ℝ) {lam : ℝ} (hlam : 0 < lam) (β : k → ℝ)
    {e : Ω → n → ℝ} (hint : ∀ i, Integrable (fun ω => e ω i) P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) :
    meanVec P (fun ω => ridgeCoef X (lam • 1) (X *ᵥ β + e ω)) =
      (Xᵀ * X + lam • 1)⁻¹ *ᵥ ((Xᵀ * X) *ᵥ β) :=
  (Hansen.LeastSquaresRegression.exercise_4_23 X hlam β hint h0).1

/-- Hansen, (29.10), p. 929: the HC3-type covariance estimator for ridge,
`Ṽ = (X'X + λIₚ)⁻¹(Σᵢ XᵢXᵢ'ẽᵢ(λ)²)(X'X + λIₚ)⁻¹`, with the leave-one-out errors (29.6). -/
noncomputable def ridgeVarHC3 [DecidableEq n] (X : Matrix n k ℝ) (lam : ℝ) (Y : n → ℝ) :
    Matrix k k ℝ :=
  (Xᵀ * X + lam • 1)⁻¹ * (∑ i, ridgeLooResid X (lam • 1) Y i ^ 2 • vecMulVec (X i) (X i)) *
    (Xᵀ * X + lam • 1)⁻¹

/-- Hansen, p. 929: the homoskedastic estimator
`Ṽ⁰ = σ̃²(λ)(X'X + λIₚ)⁻¹X'X(X'X + λIₚ)⁻¹`, `σ̃²(λ) = n⁻¹Σᵢ ẽᵢ(λ)²`. -/
noncomputable def ridgeVarHom [DecidableEq n] (X : Matrix n k ℝ) (lam : ℝ) (Y : n → ℝ) :
    Matrix k k ℝ :=
  ((Fintype.card n : ℝ)⁻¹ * ∑ i, ridgeLooResid X (lam • 1) Y i ^ 2) •
    ((Xᵀ * X + lam • 1)⁻¹ * (Xᵀ * X) * (Xᵀ * X + lam • 1)⁻¹)

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Lasso, elastic net and post-Lasso (Hansen, §§29.8, 29.13–29.14)

Hansen, *Econometrics* (2022), §29.8, pp. 930–933, §29.13, p. 938, §29.14, p. 938.

The Lasso criterion is `SSE₁(β, λ) = (Y − Xβ)'(Y − Xβ) + λ‖β‖₁` (`lassoSSE`) and a Lasso
estimator is any minimiser (`IsLasso`). Hansen states the first-order conditions
`−2X_j'(Y − Xβ) + λ sgn(β_j) = 0`; for the non-differentiable `‖β‖₁` the correct optimality
conditions are the subgradient (Karush–Kuhn–Tucker) conditions: with `g = 2X'(Y − Xβ)`,
`|g_j| ≤ λ` for every `j` and `g_j = λ sgn(β_j)` when `β_j ≠ 0` (`LassoKKT`,
`lasso_kkt_iff_sign`).

Proved:
* the perturbation identity `SSE(β + d) = SSE(β) − g'd + ‖Xd‖²` (`lasso_ssr_add`);
* existence of a Lasso estimator for `λ > 0` and any `p` (also `p > n`), convexity of `SSE₁`
  (`lasso_exists`, `lasso_convexOn`);
* the characterisation: `β` is a Lasso estimator iff the KKT conditions hold
  (`lasso_isLasso_of_kkt`, `lasso_kkt_of_isLasso`, `lasso_isLasso_iff_kkt`);
* uniqueness: all Lasso estimators have the same fitted values `Xβ̂` and the same `‖β̂‖₁`,
  and the Lasso is unique when `X'X > 0` (`lasso_fitted_unique`, `lasso_unique_of_posDef`);
* the dual problem: `β̂_Lasso` minimises `SSE` over `‖β‖₁ ≤ τ` with `τ = ‖β̂_Lasso‖₁`
  (`lasso_constrained`);
* orthonormal regressors `X'X = Iₚ`: the Lasso is the soft-threshold of `β̂_ols` at `λ/2`
  (Hansen's displayed formula, p. 932), a continuous function that moves `β̂_ols` towards zero
  by `λ/2` (`softThreshold`, `lasso_softThreshold_eq`, `lasso_orthonormal`,
  `lasso_softThreshold_continuous`); the selection estimator is the discontinuous hard
  threshold (`hardThreshold`, `lasso_hardThreshold_not_continuous`);
* §29.14: under orthonormal regressors the post-Lasso estimator is the hard threshold of
  `β̂_ols` at `λ/2` (`postLasso`, `lasso_postLasso_orthonormal`);
* the Lasso is not invariant to rescaling or to rotations of the regressors (Lasso on
  `(X₁, X₂)` differs from Lasso on `(X₁ − X₂, X₂)`) (`lasso_not_scale_invariant`,
  `lasso_not_rotation_invariant`);
* §29.13: the elastic net contains Lasso (`α = 0`) and ridge (`α = 1`), and for `α > 0` its
  minimiser is unique (`enetSSE`, `enet_alpha_zero`, `enet_alpha_one`, `enet_unique`).

Not formalised: penalty selection by `K`-fold cross-validation and the "1se" rule, the LARS
algorithm and its equality with the Lasso path (algorithms; Hansen omits the demonstration).
-/

namespace Hansen.MachineLearning

open Matrix Finset Hayashi.FiniteSampleOLS

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Hansen, p. 930: the Lasso criterion `SSE₁(β, λ) = (Y − Xβ)'(Y − Xβ) + λ‖β‖₁`. -/
def lassoSSE (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : ℝ :=
  ssr X Y β + lam * l1Norm β

/-- Hansen, p. 930: `β` is a Lasso estimator, `β̂_Lasso = argmin_β SSE₁(β, λ)`. -/
def IsLasso (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : Prop :=
  ∀ b, lassoSSE X Y lam β ≤ lassoSSE X Y lam b

/-- The Lasso optimality (subgradient, Karush–Kuhn–Tucker) conditions: with
`g = 2X'(Y − Xβ)`, `|g_j| ≤ λ` and `g_jβ_j = λ|β_j|` for every `j`. -/
def LassoKKT (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) : Prop :=
  ∀ j, |2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j| ≤ lam ∧ 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j * β j = lam * |β j|

/-- Hansen, p. 930: the KKT conditions in Hansen's sign form: `|g_j| ≤ λ`, and
`−2X_j'(Y − Xβ) + λ sgn(β_j) = 0` whenever `β_j ≠ 0`. -/
theorem lasso_kkt_iff_sign (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) :
    LassoKKT X Y lam β ↔ ∀ j, |2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j| ≤ lam ∧
      (β j ≠ 0 → -(2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j) + lam * Real.sign (β j) = 0) := by
  refine forall_congr' fun j => and_congr_right fun hg => ?_
  set g := 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j
  rcases lt_trichotomy (β j) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    constructor
    · intro he _
      have : g = -lam := by
        have := mul_right_cancel₀ h.ne (show g * β j = (-lam) * β j by linarith)
        exact this
      linarith
    · intro he
      have := he h.ne
      have : g = -lam := by linarith
      rw [this]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    constructor
    · intro he _
      have := mul_right_cancel₀ h.ne' he
      linarith
    · intro he
      have := he h.ne'
      have : g = lam := by linarith
      rw [this]

/-- The perturbation identity `SSE(β + d) = SSE(β) − 2(X'(Y − Xβ))'d + (Xd)'(Xd)`. -/
theorem lasso_ssr_add (X : Matrix n k ℝ) (Y : n → ℝ) (β d : k → ℝ) :
    ssr X Y (β + d) = ssr X Y β - 2 * ((Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ d) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  have h : Y - X *ᵥ (β + d) = (Y - X *ᵥ β) - X *ᵥ d := by rw [mulVec_add]; abel
  rw [ssr, ssr, h, ← alg_dot_mulVec]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm (X *ᵥ d) Y, dotProduct_comm (X *ᵥ d) (X *ᵥ β)]
  ring

/-- Hansen, p. 930, sufficiency of the optimality conditions: a `β` satisfying the KKT
conditions minimises `SSE₁(β, λ)`. -/
theorem lasso_isLasso_of_kkt (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (β : k → ℝ)
    (h : LassoKKT X Y lam β) : IsLasso X Y lam β := by
  intro b
  set g := (2 : ℝ) • (Xᵀ *ᵥ (Y - X *ᵥ β))
  have hb := lasso_ssr_add X Y β (b - β)
  rw [add_sub_cancel] at hb
  have hq : 0 ≤ (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (b - β)) i)
  have hterm : ∀ j, 0 ≤ lam * |b j| - lam * |β j| - g j * (b j - β j) := by
    intro j
    obtain ⟨h1, h2⟩ := h j
    have hg : g j = 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j := by simp [g]
    rw [hg]
    set G := 2 * (Xᵀ *ᵥ (Y - X *ᵥ β)) j
    have e1 : G * b j ≤ |G| * |b j| := by rw [← abs_mul]; exact le_abs_self _
    have e2 : |G| * |b j| ≤ lam * |b j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have e3 : G * (b j - β j) = G * b j - G * β j := mul_sub _ _ _
    linarith
  have hsum : 0 ≤ lam * l1Norm b - lam * l1Norm β - g ⬝ᵥ (b - β) := by
    have := sum_nonneg fun j (_ : j ∈ univ) => hterm j
    simpa [l1Norm, mul_sum, dotProduct, sum_sub_distrib] using this
  have hgd : g ⬝ᵥ (b - β) = 2 * ((Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (b - β)) := by
    simp [g, smul_dotProduct]
    ring
  simp only [lassoSSE]
  linarith

/-- A one-dimensional optimality lemma: if `0 ≤ ct² − tg + λ(|b + t| − |b|)` for all `t`
(`c ≥ 0`, `λ > 0`), then `|g| ≤ λ` and `gb = λ|b|`. -/
theorem lasso_scalar_kkt {c g lam b : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (h : ∀ t, 0 ≤ c * t ^ 2 - t * g + lam * (|b + t| - |b|)) : |g| ≤ lam ∧ g * b = lam * |b| := by
  have hc1 : 0 < c + 1 := by linarith
  -- a step of size `s ∈ (0, d/(c + 1))` in a direction with slope `−d < 0` lowers the criterion
  have key : ∀ d s, 0 < d → 0 < s → s * (c + 1) ≤ d → s * (c * s - d) < 0 := by
    intro d s hd hs hsd
    refine mul_neg_of_pos_of_neg hs ?_
    nlinarith
  have hg : |g| ≤ lam := by
    by_contra hgt
    push Not at hgt
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [abs_of_nonneg hg0] at hgt
      set s := (g - lam) / (c + 1)
      have hs : 0 < s := div_pos (by linarith) hc1
      have hsd : s * (c + 1) ≤ g - lam := by rw [div_mul_cancel₀ _ hc1.ne']
      have h1 := h s
      have h2 : |b + s| - |b| ≤ s := by
        have := abs_add_le b s; rw [abs_of_pos hs] at this; linarith
      have := key (g - lam) s (by linarith) hs hsd
      nlinarith
    · rw [abs_of_neg hg0] at hgt
      set s := (-g - lam) / (c + 1)
      have hs : 0 < s := div_pos (by linarith) hc1
      have hsd : s * (c + 1) ≤ -g - lam := by rw [div_mul_cancel₀ _ hc1.ne']
      have h1 := h (-s)
      have h2 : |b + -s| - |b| ≤ s := by
        have := abs_add_le b (-s); rw [abs_neg, abs_of_pos hs] at this; linarith
      have := key (-g - lam) s (by linarith) hs hsd
      nlinarith
  refine ⟨hg, ?_⟩
  rcases lt_trichotomy b 0 with hb | hb | hb
  · -- `b < 0` forces `g = −λ`
    rw [abs_of_neg hb]
    by_contra hne
    have hgl : -lam < g := by
      rcases (abs_le.mp hg).1.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [← h']; ring) hne
    set s := min (-b / 2) ((g + lam) / (c + 1))
    have hs : 0 < s := lt_min (by linarith) (div_pos (by linarith) hc1)
    have hsd : s * (c + 1) ≤ g + lam :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hc1.le).trans
        (by rw [div_mul_cancel₀ _ hc1.ne'])
    have hsb : s ≤ -b / 2 := min_le_left _ _
    have h1 := h s
    have h2 : |b + s| - |b| = -s := by
      rw [abs_of_neg (by linarith), abs_of_neg hb]; ring
    rw [h2] at h1
    have := key (g + lam) s (by linarith) hs hsd
    nlinarith
  · rw [hb]; simp
  · rw [abs_of_pos hb]
    by_contra hne
    have hgl : g < lam := by
      rcases (abs_le.mp hg).2.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [h']) hne
    set s := min (b / 2) ((lam - g) / (c + 1))
    have hs : 0 < s := lt_min (by linarith) (div_pos (by linarith) hc1)
    have hsd : s * (c + 1) ≤ lam - g :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hc1.le).trans
        (by rw [div_mul_cancel₀ _ hc1.ne'])
    have hsb : s ≤ b / 2 := min_le_left _ _
    have h1 := h (-s)
    have h2 : |b + -s| - |b| = -s := by
      rw [abs_of_pos (by linarith), abs_of_pos hb]; ring
    rw [h2] at h1
    have := key (lam - g) s (by linarith) hs hsd
    nlinarith

/-- Changing one coordinate: `‖β + te_j‖₁ = ‖β‖₁ + |β_j + t| − |β_j|`. -/
theorem lasso_l1_add_single [DecidableEq k] (β : k → ℝ) (j : k) (t : ℝ) :
    l1Norm (β + t • Pi.single j 1) = l1Norm β + (|β j + t| - |β j|) := by
  have h : l1Norm (β + t • Pi.single j 1) - l1Norm β = |β j + t| - |β j| := by
    rw [l1Norm, l1Norm, ← sum_sub_distrib, sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  linarith

/-- Hansen, p. 930, necessity of the optimality conditions: every Lasso estimator (`λ > 0`)
satisfies the KKT conditions. -/
theorem lasso_kkt_of_isLasso (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (β : k → ℝ) (h : IsLasso X Y lam β) : LassoKKT X Y lam β := by
  classical
  intro j
  set ej : k → ℝ := Pi.single j 1
  have hc : 0 ≤ (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ ej) i)
  refine lasso_scalar_kkt (c := (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej)) hc hlam fun t => ?_
  have h1 := h (β + t • ej)
  rw [lassoSSE, lassoSSE, lasso_ssr_add, lasso_l1_add_single] at h1
  have e1 : (Xᵀ *ᵥ (Y - X *ᵥ β)) ⬝ᵥ (t • ej) = t * (Xᵀ *ᵥ (Y - X *ᵥ β)) j := by
    simp [ej, dotProduct_smul, mul_comm]
  have e2 : (X *ᵥ (t • ej)) ⬝ᵥ (X *ᵥ (t • ej)) = (X *ᵥ ej) ⬝ᵥ (X *ᵥ ej) * t ^ 2 := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [e1, e2] at h1
  simp only [ej] at h1 ⊢
  nlinarith

/-- **Characterisation of the Lasso** (Hansen, p. 930): for `λ > 0`, `β` minimises `SSE₁(β, λ)`
iff it satisfies the KKT conditions. -/
theorem lasso_isLasso_iff_kkt (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (β : k → ℝ) : IsLasso X Y lam β ↔ LassoKKT X Y lam β :=
  ⟨lasso_kkt_of_isLasso X Y hlam β, lasso_isLasso_of_kkt X Y β⟩

/-- For `a + b = 1`: `(au + bv)'(au + bv) = au'u + bv'v − ab(v − u)'(v − u)`. -/
theorem lasso_dot_comb {m : Type*} [Fintype m] (u v : m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      a * (u ⬝ᵥ u) + b * (v ⬝ᵥ v) - a * b * ((v - u) ⬝ᵥ (v - u)) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm v u]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- `SSE` along a convex combination: for `a + b = 1`,
`SSE(ax + by) = aSSE(x) + bSSE(y) − ab‖X(x − y)‖²`. -/
theorem lasso_ssr_comb (X : Matrix n k ℝ) (Y : n → ℝ) (x y : k → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    ssr X Y (a • x + b • y) =
      a * ssr X Y x + b * ssr X Y y - a * b * ((X *ᵥ (x - y)) ⬝ᵥ (X *ᵥ (x - y))) := by
  have hr : Y - X *ᵥ (a • x + b • y) = a • (Y - X *ᵥ x) + b • (Y - X *ᵥ y) := by
    ext i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-Y i) * hab
  have hd : X *ᵥ (x - y) = (Y - X *ᵥ y) - (Y - X *ᵥ x) := by rw [mulVec_sub]; abel
  rw [ssr, ssr, ssr, hr, hd, lasso_dot_comb _ _ hab]

/-- `‖·‖₁` is convex: `‖ax + by‖₁ ≤ a‖x‖₁ + b‖y‖₁` for `a, b ≥ 0`. -/
theorem lasso_l1_comb (x y : k → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    l1Norm (a • x + b • y) ≤ a * l1Norm x + b * l1Norm y := by
  rw [l1Norm, l1Norm, l1Norm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
    _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Hansen, p. 930: `SSE₁(·, λ)` is convex for `λ ≥ 0`. -/
theorem lasso_convexOn (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (lassoSSE X Y lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [lassoSSE, smul_eq_mul]
  rw [lasso_ssr_comb X Y x y hab]
  have hq : 0 ≤ a * b * ((X *ᵥ (x - y)) ⬝ᵥ (X *ᵥ (x - y))) := by
    refine mul_nonneg (mul_nonneg ha hb) ?_
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (x - y)) i)
  have hl := mul_le_mul_of_nonneg_left (lasso_l1_comb x y ha hb) hlam
  nlinarith

/-- Hansen, p. 930: for `λ > 0` the Lasso estimator exists, for every `X` (also `p > n`). -/
theorem lasso_exists (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ β, IsLasso X Y lam β := by
  have hcont : Continuous (lassoSSE X Y lam) := by
    unfold lassoSSE ssr l1Norm
    fun_prop
  have hssr0 : ∀ b, 0 ≤ ssr X Y b := fun b => by
    simpa [ssr, dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((Y - X *ᵥ b) i)
  set R := lassoSSE X Y lam 0 / lam
  have hR : 0 ≤ R := div_nonneg (by simpa [lassoSSE, l1Norm] using hssr0 0) hlam.le
  obtain ⟨β, hβK, hmin⟩ := (isCompact_closedBall (0 : k → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR⟩ hcont.continuousOn
  refine ⟨β, fun b => ?_⟩
  by_cases hb : b ∈ Metric.closedBall (0 : k → ℝ) R
  · exact hmin hb
  · have h0 : lassoSSE X Y lam β ≤ lassoSSE X Y lam 0 := hmin (Metric.mem_closedBall_self hR)
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hb
    have hl : ‖b‖ ≤ l1Norm b := (norms_monotone b).1.trans (norms_monotone b).2
    have h1 : lam * R < lam * l1Norm b := mul_lt_mul_of_pos_left (hb.trans_le hl) hlam
    rw [show lam * R = lassoSSE X Y lam 0 from mul_div_cancel₀ _ hlam.ne'] at h1
    have h2 := hssr0 b
    have h3 : lassoSSE X Y lam b = ssr X Y b + lam * l1Norm b := rfl
    linarith

/-- Hansen, p. 930: all Lasso estimators have the same fitted values `Xβ̂` and, for `λ > 0`,
the same `‖β̂‖₁`. -/
theorem lasso_fitted_unique (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {β β' : k → ℝ} (h1 : IsLasso X Y lam β) (h2 : IsLasso X Y lam β') :
    X *ᵥ β = X *ᵥ β' ∧ (0 < lam → l1Norm β = l1Norm β') := by
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := h1 ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β')
  have heq := h1 β'
  have heq' := h2 β
  simp only [lassoSSE] at hm heq heq'
  rw [lasso_ssr_comb X Y β β' hab] at hm
  have hl := mul_le_mul_of_nonneg_left (lasso_l1_comb β β' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) hlam
  have hq0 : (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) = 0 := by
    have : 0 ≤ (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) := by
      simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (β - β')) i)
    nlinarith
  have hfit : X *ᵥ β = X *ᵥ β' := by
    rw [dotProduct_self_eq_zero, mulVec_sub, sub_eq_zero] at hq0
    exact hq0
  refine ⟨hfit, fun hpos => ?_⟩
  have hs : ssr X Y β = ssr X Y β' := by rw [ssr, ssr, hfit]
  have : lam * l1Norm β = lam * l1Norm β' := by linarith
  exact mul_left_cancel₀ hpos.ne' this

/-- Hansen, p. 930: if `X'X > 0` (full column rank) the Lasso estimator is unique. -/
theorem lasso_unique_of_posDef (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hX : (Xᵀ * X).PosDef) {β β' : k → ℝ} (h1 : IsLasso X Y lam β) (h2 : IsLasso X Y lam β') :
    β = β' := by
  have hfit := (lasso_fitted_unique X Y hlam h1 h2).1
  by_contra hne
  have hpos := hX.dotProduct_mulVec_pos (x := β - β') (sub_ne_zero.mpr hne)
  rw [star_trivial, ← alg_quad_gram, mulVec_sub, hfit, sub_self] at hpos
  simp at hpos

/-- Hansen, pp. 930–931, the dual problem: a Lasso estimator `β̂` minimises `SSE(β)` over the
cross-polytope `‖β‖₁ ≤ τ` with `τ = ‖β̂‖₁` (`λ ≥ 0`). -/
theorem lasso_constrained (X : Matrix n k ℝ) (Y : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {β : k → ℝ} (h : IsLasso X Y lam β) (b : k → ℝ) (hb : l1Norm b ≤ l1Norm β) :
    ssr X Y β ≤ ssr X Y b := by
  have h1 := h b
  have := mul_le_mul_of_nonneg_left hb hlam
  simp only [lassoSSE] at h1
  linarith

/-- Hansen, p. 932: the soft-threshold function, written `z − max(−c, min(z, c))`. -/
def softThreshold (z c : ℝ) : ℝ := z - max (-c) (min z c)

/-- Hansen, p. 932: the soft threshold is `z − c` for `z > c`, `0` for `|z| ≤ c`, and `z + c`
for `z < −c`. -/
theorem lasso_softThreshold_eq (z : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    softThreshold z c = if c < z then z - c else if z < -c then z + c else 0 := by
  unfold softThreshold
  split_ifs with h1 h2
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_left h2.le]; ring
  · push Not at h1 h2
    rw [min_eq_left h1, max_eq_right h2]; ring

/-- Hansen, p. 932: the soft threshold (the Lasso transformation) is continuous. -/
theorem lasso_softThreshold_continuous (c : ℝ) : Continuous fun z => softThreshold z c := by
  unfold softThreshold
  fun_prop

/-- The soft threshold is non-zero exactly when `|z| > c`. -/
theorem lasso_softThreshold_ne_zero (z : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    softThreshold z c ≠ 0 ↔ c < |z| := by
  rw [lasso_softThreshold_eq z hc]
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith)]; constructor <;> intro <;> [exact h1; linarith]
  · rw [abs_of_neg (by linarith)]; constructor <;> intro <;> [linarith; linarith]
  · push Not at h1 h2
    simp only [ne_eq, not_true_eq_false, false_iff, not_lt]
    exact abs_le.mpr ⟨h2, h1⟩

/-- Hansen, p. 932: the hard-threshold (selection) function `z 1{|z| > c}`. -/
noncomputable def hardThreshold (z c : ℝ) : ℝ := if c < |z| then z else 0

/-- Hansen, p. 932: the selection estimator is a discontinuous transformation (at `z = c > 0`). -/
theorem lasso_hardThreshold_not_continuous {c : ℝ} (hc : 0 < c) :
    ¬ ContinuousAt (fun z => hardThreshold z c) c := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h (c / 2) (by linarith)
  have hz : dist (c + δ / 2) c < δ := by
    rw [Real.dist_eq, show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (by linarith)]; linarith
  have := hball hz
  have hzc : c < |c + δ / 2| := by rw [abs_of_pos (by linarith)]; linarith
  have hcc : ¬ c < |c| := by rw [abs_of_pos hc]; exact lt_irrefl c
  simp only [hardThreshold, hzc, hcc, ite_true, ite_false, Real.dist_eq, sub_zero] at this
  rw [abs_of_pos (by linarith)] at this
  linarith

/-- Hansen, p. 932: with orthonormal regressors `X'X = Iₚ` the Lasso estimator is unique and
equals the soft threshold of `β̂_ols` at `λ/2`, coordinate by coordinate. -/
theorem lasso_orthonormal (X : Matrix n k ℝ) [DecidableEq k] (hX : Xᵀ * X = 1) (Y : n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLasso X Y lam (fun j => softThreshold (olsCoef X Y j) (lam / 2)) ∧
      ∀ β, IsLasso X Y lam β → β = fun j => softThreshold (olsCoef X Y j) (lam / 2) := by
  have hols : olsCoef X Y = Xᵀ *ᵥ Y := by rw [olsCoef, hX, inv_one, one_mulVec]
  set b : k → ℝ := fun j => softThreshold (olsCoef X Y j) (lam / 2)
  have hg : ∀ j, 2 * (Xᵀ *ᵥ (Y - X *ᵥ b)) j = 2 * (olsCoef X Y j - b j) := by
    intro j
    rw [mulVec_sub, mulVec_mulVec, hX, one_mulVec, hols]; rfl
  have hkkt : LassoKKT X Y lam b := by
    intro j
    rw [hg j]
    have hb := lasso_softThreshold_eq (olsCoef X Y j) (show 0 ≤ lam / 2 by linarith)
    simp only [b] at hb ⊢
    rw [hb]
    set z := olsCoef X Y j
    split_ifs with h1 h2
    · rw [abs_of_pos (by linarith : 0 < z - lam / 2)]
      constructor <;> [rw [show 2 * (z - (z - lam / 2)) = lam by ring]; ring]
      rw [abs_of_pos hlam]
    · rw [abs_of_neg (by linarith : z + lam / 2 < 0)]
      constructor
      · rw [show 2 * (z - (z + lam / 2)) = -lam by ring, abs_neg, abs_of_pos hlam]
      · ring
    · push Not at h1 h2
      simp only [sub_zero, mul_zero, abs_zero, and_true]
      rw [abs_mul, abs_two]
      have := abs_le.mpr ⟨h2, h1⟩
      linarith
  have hL := lasso_isLasso_of_kkt X Y b hkkt
  refine ⟨hL, fun β hβ => ?_⟩
  have hpd : (Xᵀ * X).PosDef := by rw [hX]; exact PosDef.one
  exact lasso_unique_of_posDef X Y hlam.le hpd hβ hL

/-- Hansen, §29.14, p. 938: the post-Lasso estimator, least squares `(X_S'X_S)⁻¹X_S'Y` on the
regressors in `S` (the variables with non-zero Lasso coefficients), set to zero off `S`. -/
noncomputable def postLasso [DecidableEq k] (X : Matrix n k ℝ) (Y : n → ℝ) (S : Finset k) :
    k → ℝ :=
  fun j => if h : j ∈ S then olsCoef (X.submatrix id (fun i : S => i.1)) Y ⟨j, h⟩ else 0

/-- Hansen, §29.14, p. 938: with orthonormal regressors the post-Lasso estimator "precisely
equals a selection estimator": it is the hard threshold of `β̂_ols` at `λ/2`. -/
theorem lasso_postLasso_orthonormal [DecidableEq k] (X : Matrix n k ℝ) (hX : Xᵀ * X = 1)
    (Y : n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    postLasso X Y (univ.filter fun j => softThreshold (olsCoef X Y j) (lam / 2) ≠ 0) =
      fun j => hardThreshold (olsCoef X Y j) (lam / 2) := by
  have hols : olsCoef X Y = Xᵀ *ᵥ Y := by rw [olsCoef, hX, inv_one, one_mulVec]
  set S := univ.filter fun j => softThreshold (olsCoef X Y j) (lam / 2) ≠ 0
  have hS : (X.submatrix id (fun i : S => i.1))ᵀ * X.submatrix id (fun i : S => i.1) = 1 := by
    ext a b
    have h := congrFun (congrFun hX a.1) b.1
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id] at h ⊢
    rw [h, one_apply, one_apply]
    simp only [Subtype.ext_iff]
  funext j
  simp only [postLasso, hardThreshold]
  have hmem : j ∈ S ↔ lam / 2 < |olsCoef X Y j| := by
    simp only [S, mem_filter, mem_univ, true_and]
    exact lasso_softThreshold_ne_zero _ (by linarith)
  by_cases h : j ∈ S
  · simp only [h, ↓reduceDIte, hmem.mp h, ↓reduceIte]
    rw [olsCoef, hS, inv_one, one_mulVec, hols]
    simp [mulVec, dotProduct]
  · have h' : ¬ lam / 2 < |olsCoef X Y j| := fun h' => h (hmem.mpr h')
    simp only [h, h', ↓reduceDIte, ↓reduceIte]

/-- Hansen, p. 933: the Lasso is not invariant to rescaling the regressors. With `X = I₂`,
`Y = (1, 0)'`, `λ = 1` the Lasso is `(1/2, 0)'`; on the rescaled regressors `Z = X diag(2, 1)`
the rescaled coefficients `(1/4, 0)'` (same fit) are not the Lasso, since `(3/8, 0)'` does
better. -/
theorem lasso_not_scale_invariant :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let Y : Fin 2 → ℝ := ![1, 0]
    IsLasso X Y 1 ![1 / 2, 0] ∧ Z *ᵥ ![1 / 4, 0] = X *ᵥ ![1 / 2, 0] ∧
      ¬ IsLasso Z Y 1 ![1 / 4, 0] := by
  intro X Z Y
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h := (lasso_orthonormal X (by simp [X]) Y one_pos).1
    convert h using 1
    funext j; fin_cases j <;> simp [X, Y, olsCoef, softThreshold]; norm_num
  · funext i; fin_cases i <;> simp [X, Z, mulVec, dotProduct]; norm_num
  · have := h ![3 / 8, 0]
    simp [lassoSSE, ssr, l1Norm, Z, Y, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- Hansen, p. 933: the Lasso is not invariant to rotations of the regressors: Lasso on
`(X₁, X₂)` is not the same as Lasso on `(X₁ − X₂, X₂)`, although least squares is. With
`X = I₂`, `Y = (1, 0)'`, `λ = 1` the Lasso is `(1/2, 0)'`; the coefficients `(1/2, 1/2)'` give
the same fit on `Z = (X₁ − X₂, X₂)` but are not its Lasso (`(1/2, 0)'` does better). -/
theorem lasso_not_rotation_invariant :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -1, 1]
    let Y : Fin 2 → ℝ := ![1, 0]
    IsLasso X Y 1 ![1 / 2, 0] ∧ Z *ᵥ ![1 / 2, 1 / 2] = X *ᵥ ![1 / 2, 0] ∧
      ¬ IsLasso Z Y 1 ![1 / 2, 1 / 2] := by
  intro X Z Y
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h := (lasso_orthonormal X (by simp [X]) Y one_pos).1
    convert h using 1
    funext j; fin_cases j <;> simp [X, Y, olsCoef, softThreshold]; norm_num
  · funext i; fin_cases i <;> simp [X, Z, mulVec, dotProduct]
  · have := h ![1 / 2, 0]
    simp [lassoSSE, ssr, l1Norm, Z, Y, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- Hansen, §29.13, p. 938: the elastic net criterion
`SSE(β, λ, α) = (Y − Xβ)'(Y − Xβ) + λ(α‖β‖₂² + (1 − α)‖β‖₁)`, `0 ≤ α ≤ 1`. -/
def enetSSE (X : Matrix n k ℝ) (Y : n → ℝ) (lam α : ℝ) (β : k → ℝ) : ℝ :=
  ssr X Y β + lam * (α * (β ⬝ᵥ β) + (1 - α) * l1Norm β)

/-- Hansen, p. 938: the elastic net with `α = 0` is the Lasso. -/
theorem enet_alpha_zero (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) :
    enetSSE X Y lam 0 = lassoSSE X Y lam := by
  funext β; simp [enetSSE, lassoSSE]

/-- Hansen, p. 938: the elastic net with `α = 1` is ridge regression. -/
theorem enet_alpha_one [DecidableEq k] (X : Matrix n k ℝ) (Y : n → ℝ) (lam : ℝ) (β : k → ℝ) :
    enetSSE X Y lam 1 β = ridgeSSE X (lam • 1) Y β := by
  simp [enetSSE, ridgeSSE, smul_mulVec, dotProduct_smul]

/-- Hansen, p. 938: for `λ > 0` and `0 < α ≤ 1` the elastic net criterion is strictly convex,
so its minimiser is unique. -/
theorem enet_unique (X : Matrix n k ℝ) (Y : n → ℝ) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hα1 : α ≤ 1) {β β' : k → ℝ} (h1 : ∀ b, enetSSE X Y lam α β ≤ enetSSE X Y lam α b)
    (h2 : ∀ b, enetSSE X Y lam α β' ≤ enetSSE X Y lam α b) : β = β' := by
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := h1 ((1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β')
  have e1 := h1 β'
  have e2 := h2 β
  simp only [enetSSE] at hm e1 e2
  rw [lasso_ssr_comb X Y β β' hab, lasso_dot_comb β β' hab] at hm
  have hl := lasso_l1_comb β β' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hq1 : 0 ≤ (X *ᵥ (β - β')) ⬝ᵥ (X *ᵥ (β - β')) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (β - β')) i)
  have hq2 : 0 ≤ (β' - β) ⬝ᵥ (β' - β) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((β' - β) i)
  have h1a : 0 ≤ 1 - α := by linarith
  have hl' := mul_le_mul_of_nonneg_left hl h1a
  have hz : (β' - β) ⬝ᵥ (β' - β) = 0 := by
    by_contra hne
    have hpos : 0 < (β' - β) ⬝ᵥ (β' - β) := lt_of_le_of_ne hq2 (Ne.symm hne)
    have : 0 < lam * α * ((β' - β) ⬝ᵥ (β' - β)) := by positivity
    nlinarith
  rw [dotProduct_self_eq_zero, sub_eq_zero] at hz
  exact hz.symm

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic theory for the Lasso: the oracle inequality (Hansen, §§29.11–29.12)

Hansen, *Econometrics* (2022), §29.11, pp. 934–937 ((29.11)–(29.17), Assumption 29.1,
Theorem 29.3), the proof of Theorem 29.3, pp. 951–953 ((29.29)–(29.34)), and §29.12, p. 937
(Assumption 29.2).

**Setting.** Conditionally on the regressors: a fixed `n × p` matrix `X` with standardised
columns `n⁻¹X_j'X_j = 1`, `Y = Xβ + e`, `Qₙ = n⁻¹X'X`, the support `S = {j : β_j ≠ 0}`
(`lassoSupp`, `|S| = ‖β‖₀`), the cone `B = {b : ‖b_{Sᶜ}‖₁ ≤ 3‖b_S‖₁}` (`LassoCone`) and the
restricted eigenvalue condition (29.13) `b'Qₙb ≥ c²b'b` on `B` (`RECondition`). The errors are
independent with `e_i ~ N(0, σ²(X_i))`, `σ²(X_i) ≤ σ̄²` (more generally sub-Gaussian).

Proved:
* the deterministic part, for any Lasso estimator on the event `‖X'e‖∞ ≤ λ/4` (29.31):
  the basic inequality (29.32), the cone condition `β̂ − β ∈ B`, and with Assumption 29.1 the
  bounds (29.33)–(29.34) on `‖β̂ − β‖₂`, the regression fit `(β̂ − β)'Qₙ(β̂ − β)` and
  `‖β̂ − β‖₁` (`eq_29_32`, `rates_cone`, `rates_bounds`);
* with `λ = C(n log p)^{1/2}` (29.14), the rates (29.15)–(29.17) with Hansen's constants
  `D = 9C²/4c²`, `6C/c²`, `3C/2c²` (`theorem_29_3_det`);
* the maximal inequality (29.29)–(29.30): Gaussian (indeed sub-Gaussian) tails and Boole's
  inequality (F2 `eq_B_24`) give `P[‖n⁻¹X'e‖∞ > λ/4n] ≤ 2p·exp(−λ²/(32nσ̄²)) =
  2p^{1 − C²/32σ̄²}`; Hansen prints the exponent `λ²/16nV_nj` (`eq_29_29`, `eq_29_30`,
  `eq_29_30_power`, `eq_29_30_printed_exponent`);
* **Theorem 29.3**: with probability at least `1 − 2p^{1 − C²/32σ̄²}`, which is arbitrarily close
  to one for `C` large since `p > 1`, the three bounds hold (`theorem_29_3`,
  `theorem_29_3_prob_small`); non-vacuity of all hypotheses (`theorem_29_3_instance`);
* Assumption 29.1: `λ_min(Qₙ) ≥ c²` suffices (`rates_rec_of_eigen`);
* §29.12: with `Qₙ = Iₚ` and all coefficients equal to `δ > 0`, the best `K`-sparse
  approximation error is `r_K = δ` for every `K < p` (`rates_approx_constant`).

Approximate-sparsity rates (Belloni, Chen, Chernozhukov and Hansen, 2012) are cited by Hansen
without proof and are not formalised.
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS
  Econometrics.MatrixAlgebra Real
open scoped NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- Hansen, p. 935: the support `S = {j : β_j ≠ 0}` of `β` (the partition `β = (β₀, β₁)`). -/
noncomputable def lassoSupp (β : k → ℝ) : Finset k := by
  classical exact univ.filter fun j => β j ≠ 0

omit [DecidableEq k] in
/-- `|S| = ‖β‖₀`. -/
theorem rates_card_supp (β : k → ℝ) : ((lassoSupp β).card : ℝ) = l0Norm β := rfl

omit [DecidableEq k] in
/-- Off the support the coefficients vanish. -/
theorem rates_supp_compl [DecidableEq k] {β : k → ℝ} {j : k} (hj : j ∈ (lassoSupp β)ᶜ) :
    β j = 0 := by
  classical
  simp only [lassoSupp, mem_compl, mem_filter, mem_univ, true_and, not_not] at hj
  convert hj

/-- Hansen, p. 935: the cone `B = {b : ‖b₀‖₁ ≤ 3‖b₁‖₁}`, `b₁` the coordinates in `S`. -/
def LassoCone (S : Finset k) (b : k → ℝ) : Prop :=
  ∑ j ∈ Sᶜ, |b j| ≤ 3 * ∑ j ∈ S, |b j|

/-- **Assumption 29.1** (Hansen, (29.13), p. 935), the restricted eigenvalue condition for the
given regressors: `b'Qₙb ≥ c²b'b` for every `b` in the cone `B`, with `Qₙ = n⁻¹X'X`. -/
structure RECondition (X : Matrix n k ℝ) (S : Finset k) (c2 : ℝ) : Prop where
  pos : 0 < c2
  bound : ∀ b, LassoCone S b → c2 * (b ⬝ᵥ b) ≤ (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ b) ⬝ᵥ (X *ᵥ b))

/-- Hansen, p. 935: if `λ_min(Qₙ) ≥ c² > 0` (possible when `p ≤ n`), Assumption 29.1 holds for
every support. -/
theorem rates_rec_of_eigen (X : Matrix n k ℝ) (S : Finset k) {c2 : ℝ} (hc : 0 < c2)
    (h : ∀ b, c2 * (b ⬝ᵥ b) ≤ (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ b) ⬝ᵥ (X *ᵥ b))) :
    RECondition X S c2 :=
  ⟨hc, fun b _ => h b⟩

/-- Non-vacuity of Assumption 29.1 with standardised regressors: for `n = p` and
`X = n^{1/2}Iₙ`, `n⁻¹X_j'X_j = 1` and `b'Qₙb = b'b`, so the condition holds with `c² = 1` for
every support. -/
theorem rates_rec_instance [Nonempty k] (S : Finset k) :
    let X : Matrix k k ℝ := Real.sqrt (Fintype.card k) • 1
    (∀ j, ∑ i, X i j ^ 2 = Fintype.card k) ∧ RECondition X S 1 := by
  intro X
  have hc : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card k) ^ 2 = Fintype.card k := Real.sq_sqrt hc.le
  refine ⟨fun j => ?_, rates_rec_of_eigen X S one_pos fun b => ?_⟩
  · rw [sum_eq_single j]
    · simp [X, hs]
    · intro i _ hij; simp [X, one_apply, hij]
    · simp
  · have : (X *ᵥ b) ⬝ᵥ (X *ᵥ b) = Fintype.card k * (b ⬝ᵥ b) := by
      simp only [X, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← sq, hs]
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Hansen, (29.32), p. 952: on the event `‖X'e‖∞ ≤ λ/4` (29.31), any Lasso estimator
satisfies, with `δ = β̂ − β`, `δ'X'Xδ + (λ/2)‖δ_{Sᶜ}‖₁ ≤ (3λ/2)‖δ_S‖₁` (Hansen's form divided
by `n`: `Rₙ + (λ/2n)‖β̂₀ − β₀‖₁ ≤ (3λ/2n)‖β̂₁ − β₁‖₁`). -/
theorem eq_29_32 (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4) :
    (X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β)) + lam / 2 * ∑ j ∈ (lassoSupp β)ᶜ, |(βh - β) j| ≤
      3 * lam / 2 * ∑ j ∈ lassoSupp β, |(βh - β) j| := by
  set S := lassoSupp β
  set δ := βh - β with hδ
  have h := hβh β
  simp only [lassoSSE] at h
  have hres : X *ᵥ β + e - X *ᵥ β = e := by abel
  have hs0 : ssr X (X *ᵥ β + e) β = e ⬝ᵥ e := by rw [ssr, hres]
  have hs1 : ssr X (X *ᵥ β + e) βh = e ⬝ᵥ e - 2 * ((Xᵀ *ᵥ e) ⬝ᵥ δ) + (X *ᵥ δ) ⬝ᵥ (X *ᵥ δ) := by
    have := lasso_ssr_add X (X *ᵥ β + e) β δ
    rw [add_sub_cancel, hres] at this
    rw [this, hs0]
  rw [hs0, hs1] at h
  -- Hölder (29.2) and the event (29.31)
  have hnorm : ‖Xᵀ *ᵥ e‖ ≤ lam / 4 :=
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => by simpa using hev j
  have hhold : (Xᵀ *ᵥ e) ⬝ᵥ δ ≤ lam / 4 * l1Norm δ := by
    have := eq_29_2 δ (Xᵀ *ᵥ e)
    rw [dotProduct_comm] at this
    calc (Xᵀ *ᵥ e) ⬝ᵥ δ ≤ |(Xᵀ *ᵥ e) ⬝ᵥ δ| := le_abs_self _
      _ ≤ l1Norm δ * ‖Xᵀ *ᵥ e‖ := this
      _ ≤ l1Norm δ * (lam / 4) := mul_le_mul_of_nonneg_left hnorm (norms_l1Norm_nonneg δ)
      _ = lam / 4 * l1Norm δ := mul_comm _ _
  -- additivity of the 1-norm and `β₀ = 0`
  have hβh1 : l1Norm βh = ∑ j ∈ S, |βh j| + ∑ j ∈ Sᶜ, |δ j| := by
    rw [norms_l1_split βh S]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    simp [hδ, rates_supp_compl hj]
  have hβ1 : l1Norm β = ∑ j ∈ S, |β j| := by
    rw [norms_l1_split β S, add_eq_left]
    exact sum_eq_zero fun j hj => by simp [rates_supp_compl hj]
  have hδ1 : l1Norm δ = ∑ j ∈ S, |δ j| + ∑ j ∈ Sᶜ, |δ j| := norms_l1_split δ S
  have htri : ∑ j ∈ S, |β j| - ∑ j ∈ S, |βh j| ≤ ∑ j ∈ S, |δ j| := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := abs_sub_abs_le_abs_sub (β j) (βh j)
    rw [abs_sub_comm] at this
    simpa [hδ] using this
  have hlt := mul_le_mul_of_nonneg_left htri hlam
  nlinarith

/-- Hansen, p. 952: on the event (29.31) the Lasso error lies in the cone, `β̂ − β ∈ B`. -/
theorem rates_cone (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4) :
    LassoCone (lassoSupp β) (βh - β) := by
  have h := eq_29_32 X β e hlam.le hβh hev
  have hq : 0 ≤ (X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β)) := by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg ((X *ᵥ (βh - β)) i)
  unfold LassoCone
  nlinarith

/-- Hansen, (29.33)–(29.34) and the end of the proof of Theorem 29.3, pp. 952–953: on the event
(29.31) and under Assumption 29.1, with `s = ‖β‖₀` and `δ = β̂ − β`,
`‖δ‖₂ ≤ 3λs^{1/2}/(2c²n)`, `δ'Qₙδ ≤ 9λ²s/(4c²n²)` and `‖δ‖₁ ≤ 6λs/(c²n)`. -/
theorem rates_bounds (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {βh : k → ℝ} (hβh : IsLasso X (X *ᵥ β + e) lam βh) (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤ lam / 4)
    {c2 : ℝ} (hREC : RECondition X (lassoSupp β) c2) (hn : 0 < Fintype.card n) :
    vnorm (βh - β) ≤ 3 * lam * Real.sqrt (l0Norm β) / (2 * c2 * Fintype.card n) ∧
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β))) ≤
        9 * lam ^ 2 * l0Norm β / (4 * c2 * (Fintype.card n : ℝ) ^ 2) ∧
      l1Norm (βh - β) ≤ 6 * lam * l0Norm β / (c2 * Fintype.card n) := by
  have h32 := eq_29_32 X β e hlam.le hβh hev
  have hcone := rates_cone X β e hlam hβh hev
  have hrec := hREC.bound (βh - β) hcone
  set S := lassoSupp β
  set δ := βh - β
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hc := hREC.pos
  set v := vnorm δ
  set q := (X *ᵥ δ) ⬝ᵥ (X *ᵥ δ)
  set A := ∑ j ∈ S, |δ j|
  set r := Real.sqrt (l0Norm β)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = l0Norm β := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = δ ⬝ᵥ δ := Real.sq_sqrt (by
    simpa [dotProduct] using sum_nonneg fun i _ => mul_self_nonneg (δ i))
  have hA : A ≤ r * v := by
    have := norms_l1_on_le δ S
    rwa [rates_card_supp] at this
  have hAc : 0 ≤ ∑ j ∈ Sᶜ, |δ j| := sum_nonneg fun j _ => abs_nonneg _
  have hq : q ≤ 3 * lam / 2 * A := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ lam / 2) hAc
    linarith
  -- `c²n‖δ‖² ≤ δ'X'Xδ ≤ (3λ/2)s^{1/2}‖δ‖`
  have hkey : c2 * N * v ^ 2 ≤ 3 * lam / 2 * r * v := by
    have h1 : N * (c2 * (δ ⬝ᵥ δ)) ≤ q := (le_inv_mul_iff₀ hN).mp hrec
    rw [← hv2] at h1
    nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 3 * lam / 2)]
  have hv : v ≤ 3 * lam * r / (2 * c2 * N) := by
    rw [le_div_iff₀ (by positivity)]
    rcases hv0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    · nlinarith
  refine ⟨hv, ?_, ?_⟩
  · rw [inv_mul_le_iff₀ hN]
    calc q ≤ 3 * lam / 2 * A := hq
      _ ≤ 3 * lam / 2 * (r * v) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ 3 * lam / 2 * (r * (3 * lam * r / (2 * c2 * N))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hr0) (by positivity)
      _ = N * (9 * lam ^ 2 * l0Norm β / (4 * c2 * N ^ 2)) := by
          rw [← hr2]; field_simp; ring
  · have hδ1 : l1Norm δ = A + ∑ j ∈ Sᶜ, |δ j| := norms_l1_split δ S
    have hc3 : ∑ j ∈ Sᶜ, |δ j| ≤ 3 * A := hcone
    calc l1Norm δ ≤ 4 * A := by linarith
      _ ≤ 4 * (r * v) := by linarith
      _ ≤ 4 * (r * (3 * lam * r / (2 * c2 * N))) := by
          have := mul_le_mul_of_nonneg_left hv hr0; linarith
      _ = 6 * lam * l0Norm β / (c2 * N) := by rw [← hr2]; field_simp; ring

/-- `(n log p)^{1/2}/n = (log p/n)^{1/2}`. -/
theorem rates_sqrt_div {N : ℝ} (L : ℝ) (hN : 0 < N) :
    Real.sqrt (N * L) / N = Real.sqrt (L / N) := by
  rw [Real.sqrt_div' L hN.le, Real.sqrt_mul hN.le]
  have h := Real.sq_sqrt hN.le
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  field_simp
  rw [h]
  ring

/-- **Theorem 29.3**, deterministic part (Hansen, (29.15)–(29.17), pp. 936, 952–953): with
`λ = C(n log p)^{1/2}` (29.14), `C > 0`, `p > 1`, on the event `‖X'e‖∞ ≤ λ/4` and under
Assumption 29.1, `(β̂ − β)'Qₙ(β̂ − β) ≤ D‖β‖₀ log p/n` with `D = 9C²/4c²`,
`‖β̂ − β‖₁ ≤ D‖β‖₀(log p/n)^{1/2}` with `D = 6C/c²`, and
`‖β̂ − β‖₂ ≤ D‖β‖₀^{1/2}(log p/n)^{1/2}` with `D = 3C/2c²`. -/
theorem theorem_29_3_det (X : Matrix n k ℝ) (β : k → ℝ) (e : n → ℝ) {C : ℝ} (hC : 0 < C)
    (hp : 1 < Fintype.card k) (hn : 0 < Fintype.card n) {βh : k → ℝ}
    (hβh : IsLasso X (X *ᵥ β + e) (C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)))
      βh)
    (hev : ∀ j, |(Xᵀ *ᵥ e) j| ≤
      C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)) / 4)
    {c2 : ℝ} (hREC : RECondition X (lassoSupp β) c2) :
    (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh - β)) ⬝ᵥ (X *ᵥ (βh - β))) ≤
        9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
      l1Norm (βh - β) ≤
        6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
      vnorm (βh - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
        Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) := by
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  set L := Real.log (Fintype.card k)
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hp)
  have hc := hREC.pos
  have hNL : 0 ≤ N * L := by positivity
  have hlam : 0 < C * Real.sqrt (N * L) := mul_pos hC (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨h1, h2, h3⟩ := rates_bounds X β e hlam hβh hev hREC hn
  have hsq : Real.sqrt (N * L) ^ 2 = N * L := Real.sq_sqrt hNL
  have hsd := rates_sqrt_div L hN
  refine ⟨h2.trans_eq ?_, h3.trans_eq ?_, h1.trans_eq ?_⟩
  · rw [mul_pow, hsq]; field_simp; rw [hNdef]; ring
  · rw [← hsd]; field_simp; rw [hNdef]; ring
  · rw [← hsd]; field_simp; rw [hNdef]; ring

omit [DecidableEq k] in
/-- A sub-Gaussian parameter can be enlarged. -/
theorem rates_subgaussian_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {c c' : ℝ≥0} (h : HasSubgaussianMGF Z c P) (hc : c ≤ c') : HasSubgaussianMGF Z c' P := by
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have := mul_le_mul_of_nonneg_right this (sq_nonneg t)
  linarith

omit [DecidableEq k] in
/-- A centred Gaussian `N(0, v)` is sub-Gaussian with parameter `v` (its moment generating
function is `exp(vt²/2)`). -/
theorem rates_gaussian_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Z (gaussianReal 0 v) P) :
    HasSubgaussianMGF Z v P where
  integrable_exp_mul t := by
    refine Integrable.of_integral_ne_zero ?_
    have : mgf Z P t = ∫ ω, Real.exp (t * Z ω) ∂P := rfl
    rw [← this, mgf_gaussianReal h]
    exact (Real.exp_pos _).ne'
  mgf_le t := by rw [mgf_gaussianReal h]; simp

omit [DecidableEq k] in
/-- Hansen, (B.39) as used in (29.29), for sub-Gaussian variables: `P[|Z| > t] ≤ 2exp(−t²/2c)`. -/
theorem rates_tail_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF Z c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |Z ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  have hsub : {ω | t < |Z ω|} ⊆ {ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
    rcases lt_abs.mp hω with h1 | h1
    · left; linarith
    · right; linarith
  calc P.real {ω | t < |Z ω|} ≤ P.real ({ω | t ≤ Z ω} ∪ {ω | t ≤ (-Z) ω}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real {ω | t ≤ Z ω} + P.real {ω | t ≤ (-Z) ω} := Econometrics.Inequalities.eq_B_24 _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * c)) + Real.exp (-t ^ 2 / (2 * c)) :=
        add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht)
    _ = 2 * Real.exp (-t ^ 2 / (2 * c)) := by ring

omit [Fintype k] [DecidableEq k] in
/-- With independent sub-Gaussian errors `e_i` (parameters `s_i`), the score `X_j'e` is
sub-Gaussian with parameter `Σᵢ X_{ij}²s_i = nV_{nj}` (Hansen, p. 951). -/
theorem rates_column_subgaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Matrix n k ℝ) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    {s : n → ℝ≥0} (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) (j : k) :
    HasSubgaussianMGF (fun ω => (Xᵀ *ᵥ e ω) j)
      (∑ i, ⟨X i j ^ 2, sq_nonneg _⟩ * s i) P := by
  have hind' : iIndepFun (fun i ω => X i j * e ω i) P :=
    hind.comp (fun i x => X i j * x) fun i => measurable_const.mul measurable_id
  have h := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := univ)
    (c := fun i => ⟨X i j ^ 2, sq_nonneg _⟩ * s i) fun i _ => (hs i).const_mul (X i j)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [mulVec, dotProduct, transpose_apply]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (29.29), p. 951: for each regressor, `P[|X_j'e| > t] ≤ 2exp(−t²/(2nV_{nj}))`, with
`nV_{nj} = Σᵢ X_{ji}²σ²(X_i)` (equivalently `P[|(nV_{nj})^{−1/2}X_j'e| > x] ≤ 2exp(−x²/2)`). -/
theorem eq_29_29 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    {s : n → ℝ≥0} (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) (j : k) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ i, X i j ^ 2 * (s i : ℝ))) := by
  have h := rates_tail_abs (rates_column_subgaussian X hind hs j) ht
  convert h using 4
  push_cast
  rfl

omit [DecidableEq k] in
/-- Hansen, (29.30), p. 951, by Boole's inequality: with standardised regressors
(`Σᵢ X_{ij}² = n`) and `σ²(X_i) ≤ σ̄²`, `P[‖X'e‖∞ > t] ≤ 2p·exp(−t²/(2nσ̄²))`. -/
theorem eq_29_30 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) (hstd : ∀ j, ∑ i, X i j ^ 2 = Fintype.card n) {e : Ω → n → ℝ}
    (hind : iIndepFun (fun i ω => e ω i) P) {s : n → ℝ≥0}
    (hs : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P) {σ2 : ℝ≥0} (hσ : ∀ i, s i ≤ σ2)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Fintype.card k * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
  have hset : {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|} = ⋃ j, {ω | t < |(Xᵀ *ᵥ e ω) j|} := by
    ext ω; simp
  have hj : ∀ j, P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
    intro j
    have hle : (∑ i, ⟨X i j ^ 2, sq_nonneg _⟩ * s i : ℝ≥0) ≤ (Fintype.card n : ℝ≥0) * σ2 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      calc ∑ i, X i j ^ 2 * (s i : ℝ) ≤ ∑ i, X i j ^ 2 * (σ2 : ℝ) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hσ i)
              (sq_nonneg _)
        _ = Fintype.card n * σ2 := by rw [← sum_mul, hstd]
    have h := rates_tail_abs
      (rates_subgaussian_mono (rates_column_subgaussian X hind hs j) hle) ht
    convert h using 4
    push_cast
    ring
  rw [hset]
  calc P.real (⋃ j, {ω | t < |(Xᵀ *ᵥ e ω) j|}) ≤ ∑ j, P.real {ω | t < |(Xᵀ *ᵥ e ω) j|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : k, 2 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := sum_le_sum fun j _ => hj j
    _ = 2 * Fintype.card k * Real.exp (-t ^ 2 / (2 * (Fintype.card n * σ2))) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Hansen, (29.30), p. 951, with `t = λ/4`, `λ = C(n log p)^{1/2}`:
`2p·exp(−λ²/(32nσ̄²)) = 2p^{1 − C²/32σ̄²}` (`p > 1`, `σ̄² > 0`). -/
theorem eq_29_30_power {N p σ2 C : ℝ} (hN : 0 < N) (hp : 1 < p) (hσ : 0 < σ2) :
    2 * p * Real.exp (-(C * Real.sqrt (N * Real.log p) / 4) ^ 2 / (2 * (N * σ2))) =
      2 * p ^ (1 - C ^ 2 / (32 * σ2)) := by
  have hp0 : 0 < p := by linarith
  have hL : 0 ≤ Real.log p := (Real.log_pos hp).le
  have hsq : Real.sqrt (N * Real.log p) ^ 2 = N * Real.log p := Real.sq_sqrt (by positivity)
  have e1 : -(C * Real.sqrt (N * Real.log p) / 4) ^ 2 / (2 * (N * σ2)) =
      -(C ^ 2 / (32 * σ2)) * Real.log p := by
    rw [div_pow, mul_pow, hsq]; field_simp; ring
  rw [e1, Real.rpow_def_of_pos hp0, mul_assoc, ← Real.exp_log hp0]
  rw [Real.log_exp, ← Real.exp_add]
  congr 2
  ring

/-- Hansen, (29.30), p. 951, printed exponent: the Gaussian tail `2exp(−x²/2)` at
`x = λ/(4(nV)^{1/2})` is `2exp(−λ²/(32nV))`, not `2exp(−λ²/(16nV))` as printed (so the bound
is `2p^{1 − C²/32σ̄²}`, not `2p^{1 − C²/16σ̄²}`; the conclusion of Theorem 29.3 is
unaffected since `C` is taken large). -/
theorem eq_29_30_printed_exponent {lam w : ℝ} (hlam : lam ≠ 0) (hw : 0 < w) :
    (lam / (4 * Real.sqrt w)) ^ 2 / 2 = lam ^ 2 / (32 * w) ∧
      lam ^ 2 / (32 * w) ≠ lam ^ 2 / (16 * w) := by
  have hs : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw.le
  refine ⟨by rw [div_pow, mul_pow, hs]; ring, fun h => ?_⟩
  have h2 : 0 < lam ^ 2 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  nlinarith

/-- **Theorem 29.3** (Hansen, p. 936): with standardised regressors, `p > 1`, Assumption 29.1,
independent errors `e_i ~ N(0, σ²(X_i))` with `σ²(X_i) ≤ σ̄²`, and `λ = C(n log p)^{1/2}`,
every Lasso estimator satisfies the bounds (29.15)–(29.17) with
`D = 9C²/4c², 6C/c², 3C/2c²` with probability at least `1 − 2p^{1 − C²/32σ̄²}` (Hansen's
(29.30) prints `16` for `32`); by `theorem_29_3_prob_small` this is arbitrarily close to one
for `C` large. -/
theorem theorem_29_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Matrix n k ℝ) (hstd : ∀ j, ∑ i, X i j ^ 2 = Fintype.card n)
    (hp : 1 < Fintype.card k) (hn : 0 < Fintype.card n) (β : k → ℝ) {c2 : ℝ}
    (hREC : RECondition X (lassoSupp β) c2) {σ2 : ℝ≥0} (hσ : 0 < σ2) {s : n → ℝ≥0}
    (hs : ∀ i, s i ≤ σ2) {e : Ω → n → ℝ} (hind : iIndepFun (fun i ω => e ω i) P)
    (hgauss : ∀ i, HasLaw (fun ω => e ω i) (gaussianReal 0 (s i)) P) {C : ℝ} (hC : 0 < C)
    (βh : Ω → k → ℝ) (hβh : ∀ ω, IsLasso X (X *ᵥ β + e ω)
      (C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k))) (βh ω)) :
    1 - 2 * (Fintype.card k : ℝ) ^ (1 - C ^ 2 / (32 * σ2)) ≤ P.real {ω |
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh ω - β)) ⬝ᵥ (X *ᵥ (βh ω - β))) ≤
          9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
        l1Norm (βh ω - β) ≤
          6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
        vnorm (βh ω - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
          Real.sqrt (Real.log (Fintype.card k) / Fintype.card n)} := by
  set t := C * Real.sqrt (Fintype.card n * Real.log (Fintype.card k)) / 4
  have ht : 0 ≤ t := by positivity
  set good := {ω | ∀ j, |(Xᵀ *ᵥ e ω) j| ≤ t}
  set bad := {ω | ∃ j, t < |(Xᵀ *ᵥ e ω) j|}
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => e ω i) (s i) P :=
    fun i => rates_gaussian_subgaussian (hgauss i)
  have hbad : P.real bad ≤ 2 * (Fintype.card k : ℝ) ^ (1 - C ^ 2 / (32 * σ2)) := by
    have h := eq_29_30 X hstd hind hsub hs ht
    rw [eq_29_30_power (Nat.cast_pos.mpr hn) (by exact_mod_cast hp)
      (by exact_mod_cast hσ)] at h
    exact h
  have hcover : good ∪ bad = Set.univ := by
    ext ω
    simp only [good, bad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : ∀ j, |(Xᵀ *ᵥ e ω) j| ≤ t
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  have h1 : (1 : ℝ) ≤ P.real good + P.real bad := by
    have := Econometrics.Inequalities.eq_B_24 (μ := P) good bad
    rwa [hcover, probReal_univ] at this
  have hgood : good ⊆ {ω |
      (Fintype.card n : ℝ)⁻¹ * ((X *ᵥ (βh ω - β)) ⬝ᵥ (X *ᵥ (βh ω - β))) ≤
          9 * C ^ 2 / (4 * c2) * l0Norm β * Real.log (Fintype.card k) / Fintype.card n ∧
        l1Norm (βh ω - β) ≤
          6 * C / c2 * l0Norm β * Real.sqrt (Real.log (Fintype.card k) / Fintype.card n) ∧
        vnorm (βh ω - β) ≤ 3 * C / (2 * c2) * Real.sqrt (l0Norm β) *
          Real.sqrt (Real.log (Fintype.card k) / Fintype.card n)} :=
    fun ω hω => theorem_29_3_det X β (e ω) hC hp hn (hβh ω) hω hREC
  have h2 := measureReal_mono (μ := P) hgood (measure_ne_top _ _)
  linarith

/-- Hansen, p. 952: since `p > 1`, `2p^{1 − C²/32σ̄²}` can be made arbitrarily small by taking
`C` large, so Theorem 29.3 holds "with probability arbitrarily close to 1". -/
theorem theorem_29_3_prob_small {p σ2 : ℝ} (hp : 1 < p) (hσ : 0 < σ2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ C, C0 ≤ C → 2 * p ^ (1 - C ^ 2 / (32 * σ2)) ≤ ε := by
  set L := Real.log p
  have hL : 0 < L := Real.log_pos hp
  set M := 1 - Real.log (ε / 2) / L
  refine ⟨Real.sqrt (32 * σ2 * |M|), fun C hC => ?_⟩
  have hC0 : 0 ≤ Real.sqrt (32 * σ2 * |M|) := Real.sqrt_nonneg _
  have hCsq : 32 * σ2 * |M| ≤ C ^ 2 := by
    have := pow_le_pow_left₀ hC0 hC 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hM : M ≤ C ^ 2 / (32 * σ2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self M]
  have hx : L * (1 - C ^ 2 / (32 * σ2)) ≤ Real.log (ε / 2) := by
    have : 1 - C ^ 2 / (32 * σ2) ≤ Real.log (ε / 2) / L := by
      simp only [M] at hM; linarith
    calc L * (1 - C ^ 2 / (32 * σ2)) ≤ L * (Real.log (ε / 2) / L) :=
          mul_le_mul_of_nonneg_left this hL.le
      _ = Real.log (ε / 2) := by field_simp
  rw [Real.rpow_def_of_pos (by linarith)]
  have := Real.exp_le_exp.mpr hx
  rw [Real.exp_log (by positivity)] at this
  linarith

/-- Non-vacuity of the hypotheses of Theorem 29.3: `p = n = 2`, `X = 2^{1/2}I₂` (standardised,
Assumption 29.1 with `c² = 1` for every support), independent `N(0, 1)` errors (the coordinates
of the product Gaussian measure), and a Lasso estimator for every error vector. -/
theorem theorem_29_3_instance :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt (Fintype.card (Fin 2)) • 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    let e : (Fin 2 → ℝ) → Fin 2 → ℝ := fun ω i => ω i
    (∀ j, ∑ i, X i j ^ 2 = Fintype.card (Fin 2)) ∧ (∀ β, RECondition X (lassoSupp β) 1) ∧
      1 < Fintype.card (Fin 2) ∧ iIndepFun (fun i ω => e ω i) P ∧
      (∀ i, HasLaw (fun ω => e ω i) (gaussianReal 0 1) P) ∧
      ∀ (β : Fin 2 → ℝ) {lam : ℝ}, 0 < lam →
        ∃ βh : (Fin 2 → ℝ) → Fin 2 → ℝ, ∀ ω, IsLasso X (X *ᵥ β + e ω) lam (βh ω) := by
  intro X P e
  refine ⟨(rates_rec_instance ∅).1, fun β => (rates_rec_instance (lassoSupp β)).2, by simp,
    ?_, fun i => ?_, fun β lam hlam => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  · exact ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  · exact ⟨fun ω => Classical.choose (lasso_exists X (X *ᵥ β + e ω) hlam),
      fun ω => Classical.choose_spec (lasso_exists X (X *ᵥ β + e ω) hlam)⟩

/-- Hansen, §29.12, p. 937: with `Qₙ = Iₚ` and all coefficients equal to `δ > 0`, the best
`K`-sparse approximation error `r_K = min_{‖b‖₀ = K} ‖Qₙ(β − b)‖∞` equals `δ` for every
`K < p`: it does not decrease with `K`, so Assumption 29.2 (`r_K = O(K^{−s})`) fails when the
regressors cannot be ordered. -/
theorem rates_approx_constant {δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : K < Fintype.card k) :
    IsLeast {r | ∃ b : k → ℝ, l0Norm b = K ∧
      r = ‖(1 : Matrix k k ℝ) *ᵥ ((fun _ => δ) - b)‖} δ := by
  classical
  constructor
  · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset k)) (n := K)
      (by rw [card_univ]; exact hK.le)
    refine ⟨fun j => if j ∈ T then δ else 0, ?_, ?_⟩
    · have : (univ.filter fun j => (if j ∈ T then δ else 0) ≠ 0) = T := by
        ext j; by_cases h : j ∈ T <;> simp [h, hδ.ne']
      simp only [l0Norm]
      convert hT
    · obtain ⟨j0, hj0⟩ : ∃ j, j ∉ T := by
        by_contra hall
        push Not at hall
        have : T = univ := eq_univ_iff_forall.mpr hall
        rw [this, card_univ] at hT
        omega
      rw [one_mulVec]
      refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg hδ.le).2 fun j => ?_)
      · have := norm_le_pi_norm ((fun _ => δ) - fun j => if j ∈ T then δ else 0) j0
        simpa [hj0, abs_of_pos hδ] using this
      · by_cases h : j ∈ T <;> simp [h, abs_of_pos hδ, hδ.le]
  · rintro r ⟨b, hb, rfl⟩
    obtain ⟨j0, hj0⟩ : ∃ j, b j = 0 := by
      by_contra hall
      push Not at hall
      have : (univ.filter fun j => b j ≠ 0) = univ := filter_true_of_mem fun j _ => hall j
      have h2 : l0Norm b = (univ : Finset k).card := by
        simp only [l0Norm]; convert congrArg Finset.card this
      rw [card_univ] at h2
      omega
    rw [one_mulVec]
    have := norm_le_pi_norm ((fun _ => δ) - b) j0
    simpa [hj0, abs_of_pos hδ] using this

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lasso IV, double selection, post-regularisation and double/debiased machine learning
(Hansen, §§29.19–29.22)

Hansen, *Econometrics* (2022), §29.19, pp. 944–945 (Lasso IV, Theorem 29.4), §29.20,
pp. 945–947 (double selection, (29.22)–(29.24)), §29.21, pp. 947–949 (post-regularisation,
(29.25), Theorem 29.5), §29.22, pp. 949–950 (DML, Theorem 29.6), and the proofs on pp. 953–955.

Proposal decision 6 DEFERS the high-dimensional asymptotics of Lasso IV and of DML: the
distributional statements of Theorems 29.4, 29.5 and 29.6 (`p = pₙ → ∞`, sparsity rates such as
(29.19), (29.21), (29.26), triangular-array central limit theory) are recorded as deferred in
the source map. Everything else in these sections is proved here, conditionally on the
regressors where Hansen conditions on them:

* §29.19: when the instruments have full row rank (e.g. `p ≥ n`), every least-squares first
  stage fits exactly and 2SLS equals least squares (`inf_tsls_eq_ols_of_wide`); the Lasso IV
  and split-sample (cross-fit) Lasso IV estimators (`lassoIV`, `lassoSSIV`); the identities and
  bounds (29.37), (29.40) and the Schwarz step of the proof of Theorem 29.4 (`eq_29_37`,
  `eq_29_40`, `inf_schwarz`);
* (29.20) is misprinted: with `√n(β̂ − β) →d N(0, V)`, `V > 0`, the statistic normalised by
  `V^{−1/2}` is asymptotically `N(0, 1)`, while Hansen's `V√n(β̂ − β)` is asymptotically
  `N(0, V³)`, standard normal only when `V = 1` (scalar case; `eq_29_20`,
  `eq_29_20_printed_false`);
* §29.20: the reduced form (29.24) `Y = X'η + U`, `η = β + γθ`, `U = e + Vθ`, and
  `E[U | X] = 0` from `E[e | D, X] = 0` and `E[V | X] = 0` (`eq_29_24`, `inf_reduced_form_mean`);
* §29.21: the partialled-out equation (29.25), the two forms of the moment `m_PR`, Neyman
  orthogonality `∂m_PR/∂β = −E[VX'] = 0` (so `m_PR(θ, ·)` does not depend on `β`), against
  `∂m/∂β = −E[DX']` for the naive moment (`eq_29_25`, `inf_mPR_two_forms`,
  `inf_EVX_zero`, `inf_neyman_orthogonal`, `inf_naive_moment_shift`);
* the exact decomposition (29.41) of the post-regularisation estimator, its denominator and
  numerator (`postRegCoef`, `eq_29_41`);
* §29.22: DML2 by folds equals the stacked form; DML1 needs the factor `1/K` — as printed it
  is `K` times the common fold estimate (`dml2`, `dml1`, `inf_dml2_stack`, `inf_dml_agree`,
  `inf_dml1_printed_false`); the cross-fitting variance step (29.27): for a fixed
  (leave-fold-out) `d`, `n^{−1/2}d'X_k'e_k` has mean zero and variance at most
  `σ̄²d'(X_k'X_k/n)d` (`eq_29_27_moments`).
-/

namespace Hansen.MachineLearning

open Matrix Finset MeasureTheory ProbabilityTheory Hayashi.FiniteSampleOLS Filter
open scoped NNReal

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §29.19 Lasso IV -/

/-- Hansen, p. 944: the (Lasso) IV estimator `(X̂'X)⁻¹(X̂'Y)` with predicted regressors
`X̂ = ZΓ̂` (`Γ̂ = Γ̂_Lasso`, column by column). -/
noncomputable def lassoIV {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (Γh : Matrix p k ℝ)
    (X : Matrix n k ℝ) (Y : n → ℝ) : k → ℝ :=
  ((Z * Γh)ᵀ * X)⁻¹ *ᵥ ((Z * Γh)ᵀ *ᵥ Y)

/-- Hansen, p. 944: the split-sample (cross-fit) Lasso IV estimator
`(X̂_B'X_B + X̂_A'X_A)⁻¹(X̂_B'Y_B + X̂_A'Y_A)` with `X̂_B = Z_BΓ̂_A`, `X̂_A = Z_AΓ̂_B`. -/
noncomputable def lassoSSIV {a b p : Type*} [Fintype a] [Fintype b] [Fintype p]
    (ZA : Matrix a p ℝ) (XA : Matrix a k ℝ) (YA : a → ℝ) (ZB : Matrix b p ℝ)
    (XB : Matrix b k ℝ) (YB : b → ℝ) (ΓA ΓB : Matrix p k ℝ) : k → ℝ :=
  ((ZB * ΓA)ᵀ * XB + (ZA * ΓB)ᵀ * XA)⁻¹ *ᵥ ((ZB * ΓA)ᵀ *ᵥ YB + (ZA * ΓB)ᵀ *ᵥ YA)

/-- Hansen, p. 944: "if `p > n` the 2SLS estimator equals least squares". If the `n × p`
instrument matrix has full row rank (`ZZ'` invertible, which needs `p ≥ n`), every
least-squares first stage `Γ̂` (minimising `Σ‖X − ZΓ‖²` entrywise) fits exactly, `ZΓ̂ = X`, and
the IV estimator with `X̂ = ZΓ̂` is least squares. -/
theorem inf_tsls_eq_ols_of_wide {p : Type*} [Fintype p] [DecidableEq n] (Z : Matrix n p ℝ)
    (hZ : (Z * Zᵀ).det ≠ 0) (X : Matrix n k ℝ) (Γh : Matrix p k ℝ)
    (hΓ : ∀ Γ : Matrix p k ℝ, ∑ i, ∑ j, (X - Z * Γh) i j ^ 2 ≤ ∑ i, ∑ j, (X - Z * Γ) i j ^ 2)
    (Y : n → ℝ) : Z * Γh = X ∧ lassoIV Z Γh X Y = olsCoef X Y := by
  have hu : IsUnit (Z * Zᵀ).det := isUnit_iff_ne_zero.mpr hZ
  have h0 : X - Z * (Zᵀ * (Z * Zᵀ)⁻¹ * X) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul, sub_self]
  have hle := hΓ (Zᵀ * (Z * Zᵀ)⁻¹ * X)
  rw [h0] at hle
  simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero] at hle
  have hz : ∀ i j, (X - Z * Γh) i j = 0 := by
    intro i j
    have hnn : ∀ i, 0 ≤ ∑ j, (X - Z * Γh) i j ^ 2 := fun i => sum_nonneg fun j _ => sq_nonneg _
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp (le_antisymm hle
      (sum_nonneg fun i _ => hnn i)) i (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((X - Z * Γh) i j)).mp h1 j
      (mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have hfit : Z * Γh = X := by
    ext i j; have := hz i j; rw [Matrix.sub_apply] at this; linarith
  refine ⟨hfit, ?_⟩
  rw [lassoIV, olsCoef, hfit]

/-- Hansen, (29.37), p. 953 (`k = 1`): with `X̂ = Zγ̂` and `W = Zγ`,
`(X̂ − W)'(X̂ − W) = (γ̂ − γ)'Z'Z(γ̂ − γ)`. -/
theorem eq_29_37 {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (γh γ : p → ℝ) :
    (Z *ᵥ γh - Z *ᵥ γ) ⬝ᵥ (Z *ᵥ γh - Z *ᵥ γ) = (γh - γ) ⬝ᵥ ((Zᵀ * Z) *ᵥ (γh - γ)) := by
  rw [← mulVec_sub, alg_quad_gram]

/-- Hansen, p. 954, the Schwarz step: `|(X̂ − W)'X| ≤ ((X̂ − W)'(X̂ − W))^{1/2}(X'X)^{1/2}`. -/
theorem inf_schwarz (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) :=
  Econometrics.Inequalities.eq_B_12 u v

/-- Hansen, (29.40), p. 954, Hölder step (`k = 1`): `|(X̂ − W)'e| = |(γ̂ − γ)'Z'e| ≤
‖γ̂ − γ‖₁‖Z'e‖∞`. -/
theorem eq_29_40 {p : Type*} [Fintype p] (Z : Matrix n p ℝ) (γh γ : p → ℝ) (e : n → ℝ) :
    |(Z *ᵥ γh - Z *ᵥ γ) ⬝ᵥ e| ≤ l1Norm (γh - γ) * ‖Zᵀ *ᵥ e‖ := by
  rw [← mulVec_sub, dotProduct_comm, alg_dot_mulVec, dotProduct_comm]
  exact eq_29_2 _ _

/-! ### (29.20): the normaliser -/

/-- Hansen, (29.20), p. 945, corrected (scalar case): if `√n(β̂ − β) →d N(0, V)` with
`V = Q⁻¹ΩQ⁻¹ > 0`, then `V^{−1/2}√n(β̂ − β) →d N(0, 1)`. -/
theorem eq_29_20 {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Tn : ℕ → Ω → ℝ}
    {T : Ω' → ℝ} {v : ℝ≥0} (hv : 0 < v) (h : TendstoInDistribution Tn atTop T (fun _ => P) P')
    (hT : HasLaw T (gaussianReal 0 v) P') :
    TendstoInDistribution (fun m ω => (Real.sqrt v)⁻¹ * Tn m ω) atTop
        (fun ω => (Real.sqrt v)⁻¹ * T ω) (fun _ => P) P' ∧
      HasLaw (fun ω => (Real.sqrt v)⁻¹ * T ω) (gaussianReal 0 1) P' := by
  refine ⟨h.continuous_comp (continuous_const.mul continuous_id), ?_⟩
  have hc : HasLaw (fun x : ℝ => (Real.sqrt v)⁻¹ * x) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    have hv' : (0 : ℝ) < v := by exact_mod_cast hv
    simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt hv'.le, NNReal.coe_one]
    exact inv_mul_cancel₀ hv'.ne'
  exact hc.comp hT

/-- Hansen, (29.20), p. 945, as printed: `(Q⁻¹ΩQ⁻¹)√n(β̂ − β) →d N(0, V³)` (scalar case), which
is `N(0, 1)` only when `V = 1`; the normaliser must be `(Q⁻¹ΩQ⁻¹)^{−1/2}`. -/
theorem eq_29_20_printed_false {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T : Ω' → ℝ} {v : ℝ≥0} (hT : HasLaw T (gaussianReal 0 v) P') :
    HasLaw (fun ω => (v : ℝ) * T ω) (gaussianReal 0 (v ^ 3)) P' ∧
      (gaussianReal 0 (v ^ 3) = gaussianReal 0 1 ↔ v = 1) := by
  refine ⟨?_, ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩⟩
  · have hc : HasLaw (fun x : ℝ => (v : ℝ) * x) (gaussianReal 0 (v ^ 3)) (gaussianReal 0 v) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
    exact hc.comp hT
  · have h3 := congrArg (fun μ => Var[id; μ]) h
    simp only [variance_id_gaussianReal] at h3
    have : v ^ 3 = 1 := by exact_mod_cast h3
    exact (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)).mp this

/-! ### §29.20 Double selection -/

omit [DecidableEq k] in
/-- Hansen, (29.22)–(29.24), p. 946: substituting `D = X'γ + V` into `Y = Dθ + X'β + e` gives
the reduced form `Y = X'η + U` with `η = β + γθ` and `U = e + Vθ`. -/
theorem eq_29_24 (θ : ℝ) (x β γ : k → ℝ) (Y D e V : ℝ) (hY : Y = D * θ + x ⬝ᵥ β + e)
    (hD : D = x ⬝ᵥ γ + V) : Y = x ⬝ᵥ (β + θ • γ) + (e + V * θ) := by
  rw [hY, hD, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Hansen, (29.24), p. 946: `E[U | X] = 0` for `U = e + Vθ`, from `E[e | D, X] = 0` and
`E[V | X] = 0` (`σ(X) ⊆ σ(D, X)`, tower property). -/
theorem inf_reduced_form_mean {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {mX mDX : MeasurableSpace Ω} (hle : mX ≤ mDX) (hle0 : mDX ≤ m0)
    {e V : Ω → ℝ} (he : Integrable e P) (hV : Integrable V P) (he0 : P[e | mDX] =ᵐ[P] 0)
    (hV0 : P[V | mX] =ᵐ[P] 0) (θ : ℝ) :
    P[fun ω => e ω + V ω * θ | mX] =ᵐ[P] 0 := by
  have h1 : P[e | mX] =ᵐ[P] 0 := by
    have := (condExp_condExp_of_le (μ := P) (f := e) hle hle0).symm
    refine this.trans ?_
    refine (condExp_congr_ae he0).trans ?_
    rw [condExp_zero]
  have h2 : P[fun ω => V ω * θ | mX] =ᵐ[P] 0 := by
    have : (fun ω => V ω * θ) = θ • V := by funext ω; simp [mul_comm]
    rw [this]
    refine (condExp_smul θ V mX).trans ?_
    filter_upwards [hV0] with ω hω
    simp [hω]
  have hadd := condExp_add he (hV.mul_const θ) mX
  have : (fun ω => e ω + V ω * θ) = e + fun ω => V ω * θ := rfl
  rw [this]
  filter_upwards [hadd, h1, h2] with ω h h1 h2
  rw [h, Pi.add_apply, h1, h2]
  simp

/-! ### §29.21 Post-regularisation and Neyman orthogonality -/

omit [DecidableEq k] in
/-- Hansen, (29.25), p. 947: `Y − X'η = (D − X'γ)θ + e`. -/
theorem eq_29_25 (θ : ℝ) (x β γ : k → ℝ) (Y D e : ℝ) (hY : Y = D * θ + x ⬝ᵥ β + e) :
    Y - x ⬝ᵥ (β + θ • γ) = (D - x ⬝ᵥ γ) * θ + e := by
  rw [hY, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- Hansen, p. 947: the naive moment `m(θ, β) = E[D(Y − Dθ − X'β)]`. -/
noncomputable def naiveMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β : k → ℝ) : ℝ :=
  ∫ ω, D ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P

/-- Hansen, p. 948: the partialled-out moment `m_PR(θ, β) = E[(D − X'γ)(Y − Dθ − X'β)]`. -/
noncomputable def prMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β : k → ℝ) : ℝ :=
  ∫ ω, (D ω - X ω ⬝ᵥ γ) * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P

omit [DecidableEq k] in
/-- Hansen, p. 948: the two forms of `m_PR`:
`E[(D − X'γ)(Y − X'η − (D − X'γ)θ)] = E[(D − X'γ)(Y − Dθ − X'β)]` for `η = β + γθ`. -/
theorem inf_mPR_two_forms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β : k → ℝ) :
    ∫ ω, (D ω - X ω ⬝ᵥ γ) * (Y ω - X ω ⬝ᵥ (β + θ • γ) - (D ω - X ω ⬝ᵥ γ) * θ) ∂P =
      prMoment P Y D X γ θ β := by
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 948: `E[VX_j] = 0` when `E[V | X] = 0` (`X_j` measurable with respect to the
conditioning σ-algebra). -/
theorem inf_EVX_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m0) {V Xj : Ω → ℝ}
    (hXm : StronglyMeasurable[m] Xj) (hV : Integrable V P) (hVX : Integrable (Xj * V) P)
    (hV0 : P[V | m] =ᵐ[P] 0) : ∫ ω, Xj ω * V ω ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hXm hVX hV
  have h2 : ∫ ω, (P[Xj * V | m]) ω ∂P = ∫ ω, (Xj * V) ω ∂P := integral_condExp hm
  rw [show (∫ ω, Xj ω * V ω ∂P) = ∫ ω, (Xj * V) ω ∂P from rfl, ← h2]
  have : P[Xj * V | m] =ᵐ[P] 0 := by
    filter_upwards [h1, hV0] with ω h h0
    simp [h, h0]
  rw [integral_congr_ae this]
  simp

omit [DecidableEq k] in
/-- Hansen, pp. 947–948: a moment of the form `E[W(Y − Dθ − X'β)]` is affine in `β` with
gradient `−E[WX']`: `m(θ, β + b) = m(θ, β) − Σ_j b_jE[WX_j]`. -/
theorem inf_moment_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D W : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => W ω * X ω j) P) :
    ∫ ω, W ω * (Y ω - D ω * θ - X ω ⬝ᵥ (β + b)) ∂P =
      ∫ ω, W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) ∂P - ∑ j, b j * ∫ ω, W ω * X ω j ∂P := by
  have e1 : (fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ (β + b))) =
      fun ω => W ω * (Y ω - D ω * θ - X ω ⬝ᵥ β) - ∑ j, b j * (W ω * X ω j) := by
    funext ω
    have hx : X ω ⬝ᵥ (β + b) = X ω ⬝ᵥ β + ∑ j, X ω j * b j := by rw [dotProduct_add]; rfl
    rw [hx, show ∑ j, b j * (W ω * X ω j) = W ω * ∑ j, X ω j * b j by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring
  rw [e1, integral_sub h0 (integrable_finsetSum _ fun j _ => (hX j).const_mul _),
    integral_finsetSum _ fun j _ => (hX j).const_mul _]
  simp only [integral_const_mul]

omit [DecidableEq k] in
/-- Hansen, p. 948, **Neyman orthogonality**: since `E[VX'] = 0` (`inf_EVX_zero`), the
partialled-out moment does not depend on `β`: `∂m_PR(θ, β)/∂β = −E[VX'] = 0`, so
`m_PR(θ, β + b) = m_PR(θ, β)` for every `b`. -/
theorem inf_neyman_orthogonal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (γ : k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => (D ω - X ω ⬝ᵥ γ) * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => (D ω - X ω ⬝ᵥ γ) * X ω j) P)
    (hVX : ∀ j, ∫ ω, (D ω - X ω ⬝ᵥ γ) * X ω j ∂P = 0) :
    prMoment P Y D X γ θ (β + b) = prMoment P Y D X γ θ β := by
  rw [prMoment, prMoment, inf_moment_shift P Y D (fun ω => D ω - X ω ⬝ᵥ γ) X θ β b h0 hX]
  simp [hVX]

omit [DecidableEq k] in
/-- Hansen, p. 948: for the naive moment, `∂m(θ, β)/∂β = −E[DX']`:
`m(θ, β + b) = m(θ, β) − Σ_j b_jE[DX_j]`, which moves with `β` when `D` and `X` are correlated. -/
theorem inf_naive_moment_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y D : Ω → ℝ)
    (X : Ω → k → ℝ) (θ : ℝ) (β b : k → ℝ)
    (h0 : Integrable (fun ω => D ω * (Y ω - D ω * θ - X ω ⬝ᵥ β)) P)
    (hX : ∀ j, Integrable (fun ω => D ω * X ω j) P) :
    naiveMoment P Y D X θ (β + b) =
      naiveMoment P Y D X θ β - ∑ j, b j * ∫ ω, D ω * X ω j ∂P :=
  inf_moment_shift P Y D D X θ β b h0 hX

/-- Hansen, p. 947: the post-regularisation estimator `θ̂_PR = (V̂'V̂)⁻¹V̂'Û`. -/
noncomputable def postRegCoef (Vh Uh : n → ℝ) : ℝ := (Vh ⬝ᵥ Uh) / (Vh ⬝ᵥ Vh)

omit [DecidableEq k] in
/-- Hansen, (29.41) and the displays after it, p. 955: with `Y = Dθ + Xβ + e`, `V = D − Xγ`,
`η = β + γθ`, `V̂ = D − Xγ̂`, `Û = Y − Xη̂`, `d = γ̂ − γ`, `f = η̂ − η`:
`V̂'V̂ = V'V − 2d'X'V + d'X'Xd`, and
`V̂'Û − V̂'V̂θ = V'e − d'X'e − f'X'V + θd'X'V + d'X'Xf − θd'X'Xd`, so that
`θ̂_PR − θ` is their ratio (Hansen divides the numerator by `n^{1/2}` and the denominator
by `n`). -/
theorem eq_29_41 {N : Type*} [Fintype N] (X : Matrix N k ℝ) (Dv e : N → ℝ) (θ : ℝ)
    (β γ γh ηh : k → ℝ) :
    let Y := θ • Dv + X *ᵥ β + e
    let V := Dv - X *ᵥ γ
    let Vh := Dv - X *ᵥ γh
    let Uh := Y - X *ᵥ ηh
    let d := γh - γ
    let f := ηh - (β + θ • γ)
    Vh ⬝ᵥ Vh = V ⬝ᵥ V - 2 * ((X *ᵥ d) ⬝ᵥ V) + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) ∧
      Vh ⬝ᵥ Uh - θ * (Vh ⬝ᵥ Vh) = V ⬝ᵥ e - (X *ᵥ d) ⬝ᵥ e - (X *ᵥ f) ⬝ᵥ V +
        θ * ((X *ᵥ d) ⬝ᵥ V) + (X *ᵥ d) ⬝ᵥ (X *ᵥ f) - θ * ((X *ᵥ d) ⬝ᵥ (X *ᵥ d)) ∧
      (Vh ⬝ᵥ Vh ≠ 0 → postRegCoef Vh Uh - θ = (Vh ⬝ᵥ Uh - θ * (Vh ⬝ᵥ Vh)) / (Vh ⬝ᵥ Vh)) := by
  intro Y V Vh Uh d f
  have hV : Vh = V - X *ᵥ d := by
    simp only [Vh, V, d, mulVec_sub]; abel
  have hU : Uh = θ • Vh + (θ • (X *ᵥ d) - X *ᵥ f + e) := by
    simp only [Uh, Y, Vh, d, f, mulVec_sub, mulVec_add, mulVec_smul]
    module
  refine ⟨?_, ?_, fun hne => ?_⟩
  · rw [hV]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm V (X *ᵥ d)]
    ring
  · rw [hU, dotProduct_add, dotProduct_smul, smul_eq_mul, hV]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm V (X *ᵥ d), dotProduct_comm V (X *ᵥ f)]
    ring
  · rw [postRegCoef]
    field_simp

/-! ### §29.22 Double/debiased machine learning -/

/-- Hansen, p. 949, DML2: `θ̂_DML = (Σ_k V̂_k'V̂_k)⁻¹(Σ_k V̂_k'Û_k)` over the folds `k`
(`fold i` is the fold of observation `i`; `V̂`, `Û` computed with leave-fold-out estimators). -/
noncomputable def dml2 {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  (∑ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

/-- Hansen, p. 950, DML1 with the averaging factor `1/K`:
`θ̂_DML1 = K⁻¹Σ_k (V̂_k'V̂_k)⁻¹(V̂_k'Û_k)`. -/
noncomputable def dml1 {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

/-- Hansen, p. 950, DML1 as printed (without `1/K`). -/
noncomputable def dml1Printed {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) : ℝ :=
  ∑ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
    ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 949: "equivalently, stack `V̂_k` and `Û_k` into `n × 1` vectors and set
`θ̂_DML = (V̂'V̂)⁻¹(V̂'Û)`". -/
theorem inf_dml2_stack {K : ℕ} (fold : n → Fin K) (Vh Uh : n → ℝ) :
    dml2 fold Vh Uh = postRegCoef Vh Uh := by
  rw [dml2, postRegCoef, sum_fiberwise univ fold (fun i => Vh i * Uh i),
    sum_fiberwise univ fold (fun i => Vh i * Vh i)]
  rfl

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 950: if every fold gives the same estimate `r` (`V̂_k'Û_k = rV̂_k'V̂_k`,
`V̂_k'V̂_k ≠ 0`), DML1 and DML2 both equal `r`, while the printed DML1 equals `Kr`. -/
theorem inf_dml_agree {K : ℕ} (hK : 0 < K) (fold : n → Fin K) (Vh Uh : n → ℝ) (r : ℝ)
    (hr : ∀ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i =
      r * ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i)
    (hd : ∀ c, 0 < ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i) :
    dml1 fold Vh Uh = r ∧ dml2 fold Vh Uh = r ∧ dml1Printed fold Vh Uh = K * r := by
  have hfold : ∀ c, (∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i) /
      ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i = r := by
    intro c; rw [hr c, mul_div_assoc, div_self (hd c).ne', mul_one]
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [dml1, sum_congr rfl fun c _ => hfold c, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK', one_mul]
  · have hpos : 0 < ∑ c : Fin K, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i :=
      sum_pos (fun c _ => hd c) ⟨⟨0, hK⟩, mem_univ _⟩
    rw [dml2, sum_congr rfl fun c _ => hr c, ← mul_sum, mul_div_assoc, div_self hpos.ne',
      mul_one]
  · rw [dml1Printed, sum_congr rfl fun c _ => hfold c, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 950: DML1 is misprinted. With two or more folds and a common non-zero fold
estimate `r`, the printed `Σ_k(V̂_k'V̂_k)⁻¹(V̂_k'Û_k)` equals `Kr ≠ r`, so it is not an estimator
of `θ` (it is approximately `Kθ`); the corrected `dml1` has the factor `1/K`. -/
theorem inf_dml1_printed_false {K : ℕ} (hK : 2 ≤ K) (fold : n → Fin K) (Vh Uh : n → ℝ) {r : ℝ}
    (hr0 : r ≠ 0)
    (hr : ∀ c, ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Uh i =
      r * ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i)
    (hd : ∀ c, 0 < ∑ i ∈ univ.filter (fun i => fold i = c), Vh i * Vh i) :
    dml1Printed fold Vh Uh ≠ dml1 fold Vh Uh := by
  obtain ⟨h1, -, h3⟩ := inf_dml_agree (by omega) fold Vh Uh r hr hd
  rw [h1, h3]
  intro h
  have hK' : (K : ℝ) = 1 := mul_right_cancel₀ hr0 (by rw [h, one_mul])
  have : (K : ℝ) ≥ 2 := by exact_mod_cast hK
  linarith

omit [DecidableEq k] in
/-- Hansen, (29.27), p. 950, the cross-fitting step: for a fixed (leave-fold-out) `d = γ̂₋ₖ − γ`
and fold errors with mean zero and `var[e_k | X_k] = D ≤ σ̄²I`, the term `n^{−1/2}d'X_k'e_k` has
mean zero and second moment `n⁻¹d'X_k'DX_kd ≤ σ̄²d'(X_k'X_k/n)d`. -/
theorem eq_29_27_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Type*} [Fintype N] [DecidableEq N] (Xk : Matrix N k ℝ)
    (d : k → ℝ) {nn : ℝ} (hn : 0 < nn) {e : Ω → N → ℝ} (hL : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {D : Matrix N N ℝ} (hD : varMat P e = D) {σ2 : ℝ}
    (hDle : (σ2 • (1 : Matrix N N ℝ) - D).PosSemidef) :
    ∫ ω, (Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω)) ∂P = 0 ∧
      ∫ ω, ((Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω))) ^ 2 ∂P ≤
        σ2 * (nn⁻¹ * (d ⬝ᵥ ((Xkᵀ * Xk) *ᵥ d))) := by
  set c : N → ℝ := (Real.sqrt nn)⁻¹ • (Xk *ᵥ d)
  have hu : ∀ ω, (Real.sqrt nn)⁻¹ * (d ⬝ᵥ (Xkᵀ *ᵥ e ω)) = ∑ i, c i * e ω i := by
    intro ω
    rw [dotProduct_comm, ← alg_dot_mulVec]
    simp only [c, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [hu]
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => ((hL i).integrable one_le_two).const_mul _]
    simp [integral_const_mul, h0]
  · set M : Matrix Unit N ℝ := Matrix.of fun _ i => c i
    have hm := rmse_affine hL h0 hD (0 : Unit → ℝ) M 0
    have hm' := congrFun (congrFun hm ()) ()
    simp only [mseMat, of_apply, Pi.add_apply, Pi.zero_apply, zero_add, sub_zero, sub_self,
      vecMulVec_zero, Matrix.add_apply, Matrix.zero_apply, add_zero] at hm'
    have hMe : ∀ ω, (M *ᵥ e ω) () = ∑ i, c i * e ω i := fun ω => by
      simp [M, mulVec, dotProduct]
    simp only [hMe] at hm'
    have hq : (M * D * Mᵀ) () () = c ⬝ᵥ (D *ᵥ c) := by
      rw [dotProduct_mulVec]
      simp [M, Matrix.mul_apply, dotProduct, vecMul]
    have hpsd := hDle.dotProduct_mulVec_nonneg c
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hpsd
    have hcc : c ⬝ᵥ c = nn⁻¹ * (d ⬝ᵥ ((Xkᵀ * Xk) *ᵥ d)) := by
      simp only [c, smul_dotProduct, dotProduct_smul, smul_eq_mul, alg_quad_gram]
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hn.le]
    simp only [sq]
    rw [hm', hq, ← hcc]
    linarith

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Regression trees, bagging and random forests (Hansen, §§29.15–29.18)

Hansen, *Econometrics* (2022), §29.15, pp. 938–940, §29.16, pp. 940–942, §29.17, pp. 942–943,
§29.18, pp. 943–944.

Proved:
* the regression sample split (p. 939): on each branch the least-squares intercept is the branch
  mean, `Σ_{i∈A}(Yᵢ − μ)² = Σ_{i∈A}(Yᵢ − Ȳ_A)² + |A|(μ − Ȳ_A)²`, so for a given split `(d, γ)`
  the NLLS criterion is minimised at the two branch means (`tree_mean_decomp`, `splitSSE`,
  `tree_split_min`); the pruning criterion `C = Σêᵢ² + αN` (`pruneCrit`);
* bagging (p. 942): the probability that a given observation is absent from a nonparametric
  bootstrap sample of size `n` is `(1 − 1/n)ⁿ → e⁻¹ ≈ 0.37`, so a bootstrap sample contains about
  `63%` of the observations (`bag_oob_count`, `bag_oob_tendsto`, `bag_oob_bounds`); the bagging
  estimator and the infinitesimal-jackknife variance estimator (29.18) (`bagEst`, `ijVar`);
* random forests (p. 942): for `B` estimators with common variance `σ²` and pairwise correlation
  `ρ`, the variance of their average is `ρσ² + (1 − ρ)σ²/B`, which tends to `ρσ²` (not zero) as
  `B → ∞`: decorrelation reduces the variance of the bootstrap average
  (`forest_var_mean`, `forest_var_tendsto`).

Not formalised: the CART growth and pruning algorithms, honest trees, the Wager–Athey asymptotic
normality of random forests and the consistency of the infinitesimal jackknife (cited by Hansen
without proof), stacking (= Jackknife Model Averaging, Hansen Ch 28 `avg_jma`). The bagging
example's `E[θ̂_pms] = θ(1 − F₃(c, θ²))` (Bock's identity) is in `BaggingBock`.
-/

namespace Hansen.MachineLearning

open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS

/-- Hansen, p. 939: the branch mean `Ȳ_A`. -/
noncomputable def branchMean {n : Type*} (Y : n → ℝ) (A : Finset n) : ℝ :=
  (A.card : ℝ)⁻¹ * ∑ i ∈ A, Y i

/-- Hansen, p. 939: on a branch `A` the sum of squared errors of an intercept `μ` is
`Σ_{i∈A}(Yᵢ − μ)² = Σ_{i∈A}(Yᵢ − Ȳ_A)² + |A|(μ − Ȳ_A)²`; the branch mean is the least-squares
estimate of the regression function on the branch. -/
theorem tree_mean_decomp {n : Type*} (Y : n → ℝ) {A : Finset n} (hA : A.Nonempty) (μ : ℝ) :
    ∑ i ∈ A, (Y i - μ) ^ 2 =
      ∑ i ∈ A, (Y i - branchMean Y A) ^ 2 + A.card * (μ - branchMean Y A) ^ 2 := by
  set m := branchMean Y A
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hsum : ∑ i ∈ A, Y i = A.card * m := by
    simp only [m, branchMean]; field_simp
  have e : ∀ i ∈ A, (Y i - μ) ^ 2 = (Y i - m) ^ 2 + 2 * (m - μ) * (Y i - m) + (μ - m) ^ 2 :=
    fun i _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum,
    sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]
  ring

/-- Hansen, p. 939: the NLLS criterion of the regression sample split
`Y = μ₁1{X_d ≤ γ} + μ₂1{X_d > γ} + e` for a regressor `x = X_d` and threshold `γ`. -/
noncomputable def splitSSE {n : Type*} [Fintype n] (x Y : n → ℝ) (γ μ₁ μ₂ : ℝ) : ℝ :=
  ∑ i, (Y i - (if x i ≤ γ then μ₁ else μ₂)) ^ 2

/-- Hansen, p. 939: for a given split `(d, γ)` with both branches non-empty, the NLLS criterion
is minimised by the two branch means. -/
theorem tree_split_min {n : Type*} [Fintype n] (x Y : n → ℝ) (γ : ℝ)
    (h1 : (univ.filter fun i => x i ≤ γ).Nonempty)
    (h2 : (univ.filter fun i => ¬ x i ≤ γ).Nonempty) (μ₁ μ₂ : ℝ) :
    splitSSE x Y γ (branchMean Y (univ.filter fun i => x i ≤ γ))
        (branchMean Y (univ.filter fun i => ¬ x i ≤ γ)) ≤ splitSSE x Y γ μ₁ μ₂ := by
  have split : ∀ a b : ℝ, splitSSE x Y γ a b =
      ∑ i ∈ univ.filter (fun i => x i ≤ γ), (Y i - a) ^ 2 +
        ∑ i ∈ univ.filter (fun i => ¬ x i ≤ γ), (Y i - b) ^ 2 := by
    intro a b
    rw [splitSSE, ← sum_filter_add_sum_filter_not univ (fun i => x i ≤ γ)]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
    · exact sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]
  rw [split, split, tree_mean_decomp Y h1 μ₁, tree_mean_decomp Y h2 μ₂,
    tree_mean_decomp Y h1, tree_mean_decomp Y h2]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (univ.filter fun i => x i ≤ γ).card)
    (sq_nonneg (μ₁ - branchMean Y (univ.filter fun i => x i ≤ γ)))
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (univ.filter fun i => ¬ x i ≤ γ).card)
    (sq_nonneg (μ₂ - branchMean Y (univ.filter fun i => ¬ x i ≤ γ)))
  linarith

/-- Hansen, p. 939: the Mallows-type pruning criterion `C = Σᵢ êᵢ² + αN` for a tree with `N`
leaves. -/
def pruneCrit {n : Type*} [Fintype n] (resid : n → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ i, resid i ^ 2 + α * N

/-- Hansen, p. 940: the bagging estimator `m̂_bag(x) = B⁻¹Σ_b m̂*_b(x)` (also the random-forest
average `m̂_rf`, p. 943). -/
noncomputable def bagEst {B : ℕ} (mb : Fin B → ℝ) : ℝ := (B : ℝ)⁻¹ * ∑ b, mb b

/-- Hansen, (29.18), p. 942: the infinitesimal-jackknife variance estimator
`V̂ₙ(x) = Σᵢ (B⁻¹Σ_b (N_{ib} − N̄ᵢ)(m̂*_b(x) − m̂_bag(x)))²`, `N_{ib}` the number of times
observation `i` appears in bootstrap sample `b`. -/
noncomputable def ijVar {n : Type*} [Fintype n] {B : ℕ} (Nib : n → Fin B → ℝ)
    (mb : Fin B → ℝ) : ℝ :=
  ∑ i, ((B : ℝ)⁻¹ * ∑ b, (Nib i b - bagEst (Nib i)) * (mb b - bagEst mb)) ^ 2

/-- Hansen, p. 942: of the `nⁿ` equally likely nonparametric bootstrap samples (draws
`Fin n → Fin n`), exactly `(n − 1)ⁿ` omit a given observation `i`. -/
theorem bag_oob_count (n : ℕ) (i : Fin n) :
    (univ.filter fun f : Fin n → Fin n => ∀ k, f k ≠ i).card = (n - 1) ^ n := by
  have h : (univ.filter fun f : Fin n → Fin n => ∀ k, f k ≠ i) =
      Fintype.piFinset fun _ => univ.erase i := by
    ext f; simp
  rw [h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Hansen, p. 942: the probability `(1 − 1/n)ⁿ` that an observation is left out of a bootstrap
sample tends to `e⁻¹` (indexing by `n + 1` observations, `n ≥ 0`). -/
theorem bag_oob_tendsto :
    Tendsto (fun n : ℕ => ((univ.filter fun f : Fin (n + 1) → Fin (n + 1) => ∀ k, f k ≠ 0).card
      : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1)) atTop (𝓝 (Real.exp (-1))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, bag_oob_count, Nat.add_sub_cancel]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- Hansen, p. 942: `e⁻¹ ≈ 0.37` and `1 − e⁻¹ ≈ 0.63`: about 37% of the observations are left out
of a bootstrap sample and about 63% are present. -/
theorem bag_oob_bounds :
    0.36 < Real.exp (-1) ∧ Real.exp (-1) < 0.37 ∧ 0.63 < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 0.64 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have a1 : 0.36 < (Real.exp 1)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  have a2 : (Real.exp 1)⁻¹ < 0.37 := by
    rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  rw [he]
  refine ⟨a1, a2, by linarith, by linarith⟩

/-- Hansen, p. 942: if `B` estimators have common variance `σ²` and pairwise correlation `ρ`
(`var = σ²((1 − ρ)I + ρ11')`), their average has variance `ρσ² + (1 − ρ)σ²/B`. -/
theorem forest_var_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ} (hB : 0 < B) {m : Ω → Fin B → ℝ} (hL : ∀ b, MemLp (fun ω => m ω b) 2 P)
    {σ2 ρ : ℝ}
    (hV : varMat P m =
      σ2 • ((1 - ρ) • (1 : Matrix (Fin B) (Fin B) ℝ) + ρ • Matrix.of fun _ _ => 1)) :
    varMat P (fun ω => fun _ : Unit => bagEst (m ω)) () () = ρ * σ2 + (1 - ρ) * σ2 / B := by
  set A : Matrix Unit (Fin B) ℝ := Matrix.of fun _ _ => (B : ℝ)⁻¹
  have hfun : (fun ω => fun _ : Unit => bagEst (m ω)) = fun ω => 0 + A *ᵥ m ω := by
    funext ω u
    simp [A, bagEst, mulVec, dotProduct, mul_sum]
  rw [hfun, moments_varMat_affine hL, hV]
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [A, Matrix.mul_apply, transpose_apply, of_apply, Matrix.smul_apply, Matrix.add_apply,
    one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Hansen, p. 942: as `B → ∞` the variance of the average of correlated bootstrap estimators
tends to `ρσ²`, not to zero. -/
theorem forest_var_tendsto (σ2 ρ : ℝ) :
    Tendsto (fun B : ℕ => ρ * σ2 + (1 - ρ) * σ2 / B) atTop (𝓝 (ρ * σ2)) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat ((1 - ρ) * σ2)
  simpa using tendsto_const_nhds.add h

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bagging example via Bock's identity (Hansen, §29.16)

Hansen, *Econometrics* (2022), §29.16, pp. 940–941 (the example of Bühlmann and Yu, 2002).

For `θ̂ ~ N(θ, 1)` the selection estimator is `θ̂_pms = h(θ̂)` with `h(t) = t·1{t² ≥ c}`
(`bagSel`). Bock's identity (28.40) of the Hansen Ch 28 project (`eq_28_40`) gives
`E[θ̂_pms] = g(θ)` with `g(t) = t(1 − F₃(c, t²))` (`bagSmooth`), `F₃(·, λ)` the `χ²₃(λ)`
distribution function (`bag_mean_pms`); applied to the parametric bootstrap `θ̂* ~ N(θ̂, 1)` this
is the bagging estimator `θ̂_bag = E*[h(θ̂*)] = g(θ̂)` (`bag_bagging`). The step
`P(Q₃ ≥ c) = 1 − F₃(c, λ)` uses that `χ²₃(λ)` has no atoms (it has a density, Foundations F3
`ncm_density`; `bag_nc_singleton`).
-/

namespace Hansen.MachineLearning

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions Hansen.ModelSelection

/-- Hansen, p. 940: the selection function `h(t) = t·1{t² ≥ c}` (a 5% test sets `c = 3.84`). -/
noncomputable def bagSel (c t : ℝ) : ℝ := if c ≤ t ^ 2 then t else 0

/-- Hansen, p. 941: the smoothed function `g(t) = t(1 − F₃(c, t²))`, `F₃(x, λ) = P(χ²₃(λ) ≤ x)`. -/
noncomputable def bagSmooth (c t : ℝ) : ℝ := t * (1 - (ncChiSq 3 (t ^ 2)).real (Set.Iic c))

/-- The noncentral `χ²ₖ(λ)` law has no atoms (`k ≥ 1`, `λ ≥ 0`). -/
theorem bag_nc_singleton {k : ℕ} (hk : 0 < k) {lam : ℝ} (hl : 0 ≤ lam) (c : ℝ) :
    ncChiSq k lam {c} = 0 := by
  have hac : ncChiSq k lam ≪ volume := by
    rw [ncm_density hk hl]; exact withDensity_absolutelyContinuous _ _
  exact hac (Real.volume_singleton)

/-- **Hansen, p. 941** (via (28.38)/(28.40)): if `θ̂ ~ N(θ, 1)` then the selection estimator
`θ̂_pms = θ̂1{θ̂² ≥ c}` has mean `E[θ̂_pms] = θ(1 − F₃(c, θ²))`. -/
theorem bag_mean_pms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ} {θh : Ω → ℝ}
    (hθ : HasLaw θh (gaussianReal θ 1) P) (c : ℝ) :
    ∫ ω, bagSel c (θh ω) ∂P = bagSmooth c θ := by
  set g : ℝ → ℝ := (Set.Ici c).indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_Ici
  have hg1 : ∀ y, |g y| ≤ 1 := fun y ↦ by
    simp only [g, Set.indicator_apply]; split_ifs <;> simp
  have hpt : ∀ ω, bagSel c (θh ω) = θh ω * g (θh ω ^ 2) := fun ω ↦ by
    by_cases h : c ≤ θh ω ^ 2
    · simp [bagSel, g, h]
    · simp [bagSel, g, h]
  simp_rw [hpt]
  rw [eq_28_40 hθ hg hg1, integral_indicator_one measurableSet_Ici, bagSmooth]
  have := nc_isProbabilityMeasure 3 (θ ^ 2)
  congr 1
  rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' (bag_nc_singleton (by norm_num) (sq_nonneg θ) c))]

/-- **The bagging estimator** (Hansen, p. 941): with the parametric bootstrap `θ̂* ~ N(θ̂, 1)`,
`θ̂_bag = E*[h(θ̂*)] = g(θ̂) = θ̂(1 − F₃(c, θ̂²))`, the smoothed transformation of `θ̂`. -/
theorem bag_bagging (c t : ℝ) : ∫ x, bagSel c x ∂(gaussianReal t 1) = bagSmooth c t :=
  bag_mean_pms HasLaw.id c

end Hansen.MachineLearning

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

set_option linter.style.longLine false
#print axioms Hansen.MachineLearning.l1Norm
#print axioms Hansen.MachineLearning.l0Norm
#print axioms Hansen.MachineLearning.norms_l1Norm_nonneg
#print axioms Hansen.MachineLearning.norms_pnorm_one
#print axioms Hansen.MachineLearning.norms_pnorm_two
#print axioms Hansen.MachineLearning.norms_pnorm_rpow
#print axioms Hansen.MachineLearning.norms_pnorm_additive
#print axioms Hansen.MachineLearning.norms_l1_split
#print axioms Hansen.MachineLearning.eq_29_1
#print axioms Hansen.MachineLearning.eq_29_2
#print axioms Hansen.MachineLearning.eq_29_3
#print axioms Hansen.MachineLearning.norms_vnorm_sq
#print axioms Hansen.MachineLearning.norms_monotone
#print axioms Hansen.MachineLearning.norms_l1_on_le
#print axioms Hansen.MachineLearning.eq_29_4
#print axioms Hansen.MachineLearning.norms_l0_not_homogeneous
#print axioms Hansen.MachineLearning.norms_gram_singular_of_wide
#print axioms Hansen.MachineLearning.norms_saturated_count
#print axioms Hansen.MachineLearning.ridgeCoef
#print axioms Hansen.MachineLearning.ridgeSSE
#print axioms Hansen.MachineLearning.ridgeResid
#print axioms Hansen.MachineLearning.ridgeLev
#print axioms Hansen.MachineLearning.ridgeLooCoef
#print axioms Hansen.MachineLearning.ridgeLooResid
#print axioms Hansen.MachineLearning.ridgeCV
#print axioms Hansen.MachineLearning.ridgeMallows
#print axioms Hansen.MachineLearning.ridge_gram_posSemidef
#print axioms Hansen.MachineLearning.ridge_posDef
#print axioms Hansen.MachineLearning.ridge_smul_one_posDef
#print axioms Hansen.MachineLearning.ridge_spectral
#print axioms Hansen.MachineLearning.ridge_sse_expand
#print axioms Hansen.MachineLearning.ridge_normal_eq
#print axioms Hansen.MachineLearning.ridge_sse_decomp
#print axioms Hansen.MachineLearning.eq_29_5
#print axioms Hansen.MachineLearning.ridge_isMin
#print axioms Hansen.MachineLearning.ridge_unique_min
#print axioms Hansen.MachineLearning.ridge_constrained
#print axioms Hansen.MachineLearning.ridge_tau_eq
#print axioms Hansen.MachineLearning.ridge_group_penalty
#print axioms Hansen.MachineLearning.ridge_group_isMin
#print axioms Hansen.MachineLearning.theorem_29_1
#print axioms Hansen.MachineLearning.ridge_loo_lev_lt_one
#print axioms Hansen.MachineLearning.theorem_29_1_posDef
#print axioms Hansen.MachineLearning.ridge_cv_eq
#print axioms Hansen.MachineLearning.theorem_29_1_printed_false
#print axioms Hansen.MachineLearning.ridge_fitted_linear
#print axioms Hansen.MachineLearning.eq_29_7
#print axioms Hansen.MachineLearning.ridge_not_scale_invariant
#print axioms Hansen.MachineLearning.ridge_orthonormal
#print axioms Hansen.MachineLearning.mseMat
#print axioms Hansen.MachineLearning.rmse_memLp_affine
#print axioms Hansen.MachineLearning.rmse_affine
#print axioms Hansen.MachineLearning.rmse_ridge_affine
#print axioms Hansen.MachineLearning.rmse_bias_alg
#print axioms Hansen.MachineLearning.eq_29_8
#print axioms Hansen.MachineLearning.eq_29_9
#print axioms Hansen.MachineLearning.rmse_ridge
#print axioms Hansen.MachineLearning.rmse_ols
#print axioms Hansen.MachineLearning.eq_29_28
#print axioms Hansen.MachineLearning.rmse_theobald_posDef
#print axioms Hansen.MachineLearning.theorem_29_2
#print axioms Hansen.MachineLearning.rmse_gaussian_instance
#print axioms Hansen.MachineLearning.theorem_29_2_printed_false
#print axioms Hansen.MachineLearning.rmse_pseudo_true
#print axioms Hansen.MachineLearning.ridgeVarHC3
#print axioms Hansen.MachineLearning.ridgeVarHom
#print axioms Hansen.MachineLearning.lassoSSE
#print axioms Hansen.MachineLearning.IsLasso
#print axioms Hansen.MachineLearning.LassoKKT
#print axioms Hansen.MachineLearning.lasso_kkt_iff_sign
#print axioms Hansen.MachineLearning.lasso_ssr_add
#print axioms Hansen.MachineLearning.lasso_isLasso_of_kkt
#print axioms Hansen.MachineLearning.lasso_scalar_kkt
#print axioms Hansen.MachineLearning.lasso_l1_add_single
#print axioms Hansen.MachineLearning.lasso_kkt_of_isLasso
#print axioms Hansen.MachineLearning.lasso_isLasso_iff_kkt
#print axioms Hansen.MachineLearning.lasso_dot_comb
#print axioms Hansen.MachineLearning.lasso_ssr_comb
#print axioms Hansen.MachineLearning.lasso_l1_comb
#print axioms Hansen.MachineLearning.lasso_convexOn
#print axioms Hansen.MachineLearning.lasso_exists
#print axioms Hansen.MachineLearning.lasso_fitted_unique
#print axioms Hansen.MachineLearning.lasso_unique_of_posDef
#print axioms Hansen.MachineLearning.lasso_constrained
#print axioms Hansen.MachineLearning.softThreshold
#print axioms Hansen.MachineLearning.lasso_softThreshold_eq
#print axioms Hansen.MachineLearning.lasso_softThreshold_continuous
#print axioms Hansen.MachineLearning.lasso_softThreshold_ne_zero
#print axioms Hansen.MachineLearning.hardThreshold
#print axioms Hansen.MachineLearning.lasso_hardThreshold_not_continuous
#print axioms Hansen.MachineLearning.lasso_orthonormal
#print axioms Hansen.MachineLearning.postLasso
#print axioms Hansen.MachineLearning.lasso_postLasso_orthonormal
#print axioms Hansen.MachineLearning.lasso_not_scale_invariant
#print axioms Hansen.MachineLearning.lasso_not_rotation_invariant
#print axioms Hansen.MachineLearning.enetSSE
#print axioms Hansen.MachineLearning.enet_alpha_zero
#print axioms Hansen.MachineLearning.enet_alpha_one
#print axioms Hansen.MachineLearning.enet_unique
#print axioms Hansen.MachineLearning.lassoSupp
#print axioms Hansen.MachineLearning.rates_card_supp
#print axioms Hansen.MachineLearning.rates_supp_compl
#print axioms Hansen.MachineLearning.LassoCone
#print axioms Hansen.MachineLearning.RECondition
#print axioms Hansen.MachineLearning.RECondition.mk
#print axioms Hansen.MachineLearning.RECondition.pos
#print axioms Hansen.MachineLearning.RECondition.bound
#print axioms Hansen.MachineLearning.rates_rec_of_eigen
#print axioms Hansen.MachineLearning.rates_rec_instance
#print axioms Hansen.MachineLearning.eq_29_32
#print axioms Hansen.MachineLearning.rates_cone
#print axioms Hansen.MachineLearning.rates_bounds
#print axioms Hansen.MachineLearning.rates_sqrt_div
#print axioms Hansen.MachineLearning.theorem_29_3_det
#print axioms Hansen.MachineLearning.rates_subgaussian_mono
#print axioms Hansen.MachineLearning.rates_gaussian_subgaussian
#print axioms Hansen.MachineLearning.rates_tail_abs
#print axioms Hansen.MachineLearning.rates_column_subgaussian
#print axioms Hansen.MachineLearning.eq_29_29
#print axioms Hansen.MachineLearning.eq_29_30
#print axioms Hansen.MachineLearning.eq_29_30_power
#print axioms Hansen.MachineLearning.eq_29_30_printed_exponent
#print axioms Hansen.MachineLearning.theorem_29_3
#print axioms Hansen.MachineLearning.theorem_29_3_prob_small
#print axioms Hansen.MachineLearning.theorem_29_3_instance
#print axioms Hansen.MachineLearning.rates_approx_constant
#print axioms Hansen.MachineLearning.lassoIV
#print axioms Hansen.MachineLearning.lassoSSIV
#print axioms Hansen.MachineLearning.inf_tsls_eq_ols_of_wide
#print axioms Hansen.MachineLearning.eq_29_37
#print axioms Hansen.MachineLearning.inf_schwarz
#print axioms Hansen.MachineLearning.eq_29_40
#print axioms Hansen.MachineLearning.eq_29_20
#print axioms Hansen.MachineLearning.eq_29_20_printed_false
#print axioms Hansen.MachineLearning.eq_29_24
#print axioms Hansen.MachineLearning.inf_reduced_form_mean
#print axioms Hansen.MachineLearning.eq_29_25
#print axioms Hansen.MachineLearning.naiveMoment
#print axioms Hansen.MachineLearning.prMoment
#print axioms Hansen.MachineLearning.inf_mPR_two_forms
#print axioms Hansen.MachineLearning.inf_EVX_zero
#print axioms Hansen.MachineLearning.inf_moment_shift
#print axioms Hansen.MachineLearning.inf_neyman_orthogonal
#print axioms Hansen.MachineLearning.inf_naive_moment_shift
#print axioms Hansen.MachineLearning.postRegCoef
#print axioms Hansen.MachineLearning.eq_29_41
#print axioms Hansen.MachineLearning.dml2
#print axioms Hansen.MachineLearning.dml1
#print axioms Hansen.MachineLearning.dml1Printed
#print axioms Hansen.MachineLearning.inf_dml2_stack
#print axioms Hansen.MachineLearning.inf_dml_agree
#print axioms Hansen.MachineLearning.inf_dml1_printed_false
#print axioms Hansen.MachineLearning.eq_29_27_moments
#print axioms Hansen.MachineLearning.branchMean
#print axioms Hansen.MachineLearning.tree_mean_decomp
#print axioms Hansen.MachineLearning.splitSSE
#print axioms Hansen.MachineLearning.tree_split_min
#print axioms Hansen.MachineLearning.pruneCrit
#print axioms Hansen.MachineLearning.bagEst
#print axioms Hansen.MachineLearning.ijVar
#print axioms Hansen.MachineLearning.bag_oob_count
#print axioms Hansen.MachineLearning.bag_oob_tendsto
#print axioms Hansen.MachineLearning.bag_oob_bounds
#print axioms Hansen.MachineLearning.forest_var_mean
#print axioms Hansen.MachineLearning.forest_var_tendsto
#print axioms Hansen.MachineLearning.bagSel
#print axioms Hansen.MachineLearning.bagSmooth
#print axioms Hansen.MachineLearning.bag_nc_singleton
#print axioms Hansen.MachineLearning.bag_mean_pms
#print axioms Hansen.MachineLearning.bag_bagging
#print axioms Hansen.MachineLearning.exercise_29_1
#print axioms Hansen.MachineLearning.exercise_29_2
#print axioms Hansen.MachineLearning.exercise_29_3
#print axioms Hansen.MachineLearning.exercise_29_4
#print axioms Hansen.MachineLearning.ridgeRsq
#print axioms Hansen.MachineLearning.exercise_29_5
#print axioms Hansen.MachineLearning.exercise_29_6
#print axioms Hansen.MachineLearning.ex_dup_lassoSSE
#print axioms Hansen.MachineLearning.ex_l1_add_eq_iff
#print axioms Hansen.MachineLearning.exercise_29_7
#print axioms Hansen.MachineLearning.exercise_29_7_indeterminate
#print axioms Hansen.MachineLearning.exercise_29_7_sum
#print axioms Hansen.MachineLearning.exercise_29_8
