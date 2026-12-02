import HAYFiniteSampleOLS.Partitioned
import HANConditionalExpectation.LinearProjection
import EMFMatrixAlgebra.LinearSystems
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Samples, moment estimators and the least squares estimator

Hansen, *Econometrics* (2022), §§3.2–3.7, pp. 61–70.

The sample is a data matrix `X : Matrix n k ℝ` (row `X i` is the regressor vector `Xᵢ`) and a
vector `y : n → ℝ` over any finite index set of observations `n`. The least squares estimator is
Hayashi's `olsCoef X y = (X'X)⁻¹X'y` (`HAYFiniteSampleOLS`), which Hansen writes with sums
`(Σ XᵢXᵢ')⁻¹(Σ XᵢYᵢ)`; Hayashi's `eq_1_2_6` converts between the two.

Proved:
* Assumption 3.1 (`Assumption31`) with an instance;
* the empirical distribution `empMeasure n` (weight `1/n` on each observation): the sample mean
  is the expectation under it ((3.5), `eq_3_5`), and so is every moment estimator
  (`mom_momentEst_eq_integral`); the plug-in variance estimator `μ̂₂ − μ̂₁² = n⁻¹Σ(Yᵢ − Ȳ)²`
  (`mom_variance_plugin`);
* (3.6): `Ŝ(β) = SSE(β)/n` is the mean squared error `S(β)` of Chapter 2 under the empirical
  distribution (`eq_3_6`), and `SSE` is Hayashi's `ssr` (`mom_sse_eq_ssr`);
* Definition 3.1 (`IsLSEstimator`) and its equivalent `SSE` form (`mom_isLSEstimator_iff_sse`);
* one regressor: the quadratic `SSE(β)` (`mom_sse_one`), the minimiser of `a − 2bx + cx²`
  (`mom_quadratic_min`), (3.7) (`eq_3_7`), the intercept-only model (3.8) (`eq_3_8`);
* several regressors: the expansion of `SSE` (`mom_sse_expand`), the normal equations (3.10)
  (`eq_3_10`), the Hessian `2Σ XᵢXᵢ' ≥ 0` (`mom_hessian_posSemidef`), invertibility iff positive
  definiteness (`mom_gram_invertible_iff_posDef`);
* the moment form `β̂ = Q̂_XX⁻¹Q̂_XY` with `Q̂_XX`, `Q̂_XY` the Chapter 2 moments under the
  empirical distribution (`mom_qXX_emp`, `mom_qXY_emp`, `eq_3_11_moment`);
* **Theorem 3.1** in the book's form (`theorem_3_1`) and, as Chapter 2's Theorem 2.9.2 applied to
  the empirical distribution, the least squares estimator is the linear projection coefficient
  of the empirical distribution (`mom_theorem_3_1_projection`, with the instance
  `mom_assumption21_emp` of Chapter 2's Assumption 2.1);
* §3.7, exact arithmetic on the printed Table 3.1: column sums and the solution of the printed
  normal equations, which gives the intercept `0.702`, not the printed `0.698`
  (`mom_table_3_1_sums`, `mom_table_3_1_coef`; corrections, item 7).
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix MeasureTheory Hayashi.FiniteSampleOLS Hansen.ConditionalExpectation

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §3.2 Samples -/

omit [Fintype n] in
/-- Hansen, **Assumption 3.1** (p. 61): the observations `(Yᵢ, Xᵢ)`, `i = 1, …, n`, are
identically distributed, draws from a common distribution `F`: every observation `Zᵢ` has law
`F`. -/
def Assumption31 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (Z : n → Ω → E) (F : Measure E) : Prop :=
  ∀ i, P.map (Z i) = F

omit [Fintype n] in
/-- Assumption 3.1 is satisfiable: repeated draws of one random element `W` are identically
distributed with common law `P.map W`. -/
theorem mom_assumption31_instance {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (W : Ω → E) : Assumption31 P (fun (_ : n) => W) (P.map W) :=
  fun _ => rfl

/-! ### §3.3 Moment estimators -/

/-- Hansen, p. 62: the empirical distribution, the discrete distribution with weight `1/n` on
each observation. -/
noncomputable def empMeasure (n : Type*) [Fintype n] [MeasurableSpace n] : Measure n :=
  ((Fintype.card n : NNReal)⁻¹) • Measure.count

/-- Integration against the empirical distribution is the sample average. -/
theorem mom_integral_emp [MeasurableSpace n] [MeasurableSingletonClass n] (f : n → ℝ) :
    ∫ i, f i ∂(empMeasure n) = (Fintype.card n : ℝ)⁻¹ * ∑ i, f i := by
  rw [empMeasure, integral_smul_nnreal_measure, integral_count, NNReal.smul_def, smul_eq_mul]
  simp

/-- Hansen, (3.5) and p. 62: the sample mean `Ȳ = n⁻¹ Σ Yᵢ` is the expectation of `Y` under the
empirical distribution. -/
theorem eq_3_5 [MeasurableSpace n] [MeasurableSingletonClass n] (y : n → ℝ) :
    sampleMean y = ∫ i, y i ∂(empMeasure n) := by
  rw [mom_integral_emp, sampleMean, div_eq_inv_mul]

/-- Hansen, p. 63: the moment estimator `μ̂ = n⁻¹ Σ h(Yᵢ)` of `μ = E[h(Y)]`. -/
noncomputable def momentEst {α : Type*} (y : n → α) (h : α → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, h (y i)

/-- Hansen, p. 63: the moment estimator is `E[h(Y)]` under the empirical distribution. -/
theorem mom_momentEst_eq_integral [MeasurableSpace n] [MeasurableSingletonClass n] {α : Type*}
    (y : n → α) (h : α → ℝ) : momentEst y h = ∫ i, h (y i) ∂(empMeasure n) := by
  rw [mom_integral_emp, momentEst]

/-- Hansen, p. 63: the plug-in estimator of `σ² = E[Y²] − (E[Y])²` is
`σ̂² = μ̂₂ − μ̂₁² = n⁻¹ Σ (Yᵢ − Ȳ)²`. -/
theorem mom_variance_plugin [Nonempty n] (y : n → ℝ) :
    momentEst y (fun t => t ^ 2) - momentEst y id ^ 2 =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - sampleMean y) ^ 2 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : momentEst y id = sampleMean y := by
    rw [momentEst, sampleMean, div_eq_inv_mul]; rfl
  have hs : ∑ i, y i = Fintype.card n * sampleMean y := by
    rw [sampleMean, mul_div_cancel₀ _ hn]
  rw [hm, momentEst]
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
  field_simp
  ring

/-! ### §3.4 The least squares estimator -/

/-- Hansen, p. 63: the sum of squared errors `SSE(β) = Σ (Yᵢ − Xᵢ'β)²`. -/
def sse (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : ℝ := ∑ i, (y i - X i ⬝ᵥ β) ^ 2

/-- Hansen, (3.6), p. 63: `Ŝ(β) = n⁻¹ Σ (Yᵢ − Xᵢ'β)² = SSE(β)/n`. -/
noncomputable def sHat (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * sse X y β

omit [DecidableEq k] in
/-- `SSE(β)` is Hayashi's sum of squared residuals `(y − Xβ)'(y − Xβ)`. -/
theorem mom_sse_eq_ssr (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) : sse X y β = ssr X y β := by
  simp only [sse, ssr, dotProduct, Pi.sub_apply, sq]
  rfl

omit [DecidableEq k] in
/-- Hansen, (3.6), p. 63: `Ŝ(β)` is the moment estimator of the expected squared error
`S(β) = E[(Y − X'β)²]` of (3.4): it is Chapter 2's `S(β)` under the empirical distribution. -/
theorem eq_3_6 [MeasurableSpace n] [MeasurableSingletonClass n] (X : Matrix n k ℝ) (y : n → ℝ)
    (β : k → ℝ) : sHat X y β = mspe (empMeasure n) (fun i => X i) y β := by
  rw [mspe, mom_integral_emp, sHat, sse]

/-- Hansen, **Definition 3.1** (p. 64): `β̂` is a least squares estimator if it minimises
`Ŝ(β)`. -/
def IsLSEstimator (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) : Prop :=
  ∀ β, sHat X y b ≤ sHat X y β

omit [DecidableEq k] in
/-- Hansen, p. 64: since `Ŝ(β)` is a scale multiple of `SSE(β)`, `β̂` equivalently minimises
`SSE(β)`. -/
theorem mom_isLSEstimator_iff_sse [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (b : k → ℝ) :
    IsLSEstimator X y b ↔ ∀ β, sse X y b ≤ sse X y β := by
  have hn : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact forall_congr' fun β => mul_le_mul_iff_right₀ hn

/-! ### §3.5 One regressor -/

/-- Hansen, p. 64: with one regressor, `SSE(β) = Σ Yᵢ² − 2β Σ XᵢYᵢ + β² Σ Xᵢ²`. -/
theorem mom_sse_one (x y : n → ℝ) (β : ℝ) :
    sse (Matrix.of fun i (_ : Fin 1) => x i) y (fun _ => β) =
      ∑ i, y i ^ 2 - 2 * β * ∑ i, x i * y i + β ^ 2 * ∑ i, x i ^ 2 := by
  simp only [sse, dotProduct, Fin.sum_univ_one, Matrix.of_apply, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 64: the quadratic `a − 2bx + cx²` with `c > 0` is minimised at `x = b/c`. -/
theorem mom_quadratic_min (a b c x : ℝ) (hc : 0 < c) :
    a - 2 * b * (b / c) + c * (b / c) ^ 2 ≤ a - 2 * b * x + c * x ^ 2 := by
  have h : a - 2 * b * x + c * x ^ 2 - (a - 2 * b * (b / c) + c * (b / c) ^ 2) =
      c * (x - b / c) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg hc.le (sq_nonneg (x - b / c))]

/-- Hansen, (3.7), p. 64: with a single regressor and `Σ Xᵢ² > 0`, the least squares estimator is
`β̂ = Σ XᵢYᵢ / Σ Xᵢ²`. -/
theorem eq_3_7 (x y : n → ℝ) (hx : 0 < ∑ i, x i ^ 2) :
    olsCoef (Matrix.of fun i (_ : Fin 1) => x i) y = fun _ => (∑ i, x i * y i) / ∑ i, x i ^ 2 := by
  set X : Matrix n (Fin 1) ℝ := Matrix.of fun i _ => x i with hX
  have hXX : Xᵀ * X = !![∑ i, x i ^ 2] := by
    ext a b; fin_cases a; fin_cases b; simp [hX, mul_apply, sq]
  have hdet : (Xᵀ * X).det ≠ 0 := by rw [hXX]; simpa using hx.ne'
  refine (alg_normal_eq_unique X hdet y ?_).symm
  rw [hXX]
  ext a; fin_cases a
  simp [hX, mulVec, dotProduct, mul_div_cancel₀ _ hx.ne']

/-- Hansen, (3.8), p. 64: in the intercept-only model `Xᵢ = 1` the least squares estimator is the
sample mean `Ȳ` (Hayashi's `fwl_ols_oneCol`). -/
theorem eq_3_8 [Nonempty n] (y : n → ℝ) : olsCoef (oneCol n) y = ![sampleMean y] :=
  fwl_ols_oneCol y

/-! ### §3.6 Several regressors -/

omit [DecidableEq k] in
/-- Hansen, p. 65: `SSE(β) = Σ Yᵢ² − 2β' Σ XᵢYᵢ + β' (Σ XᵢXᵢ') β`. -/
theorem mom_sse_expand (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) :
    sse X y β = ∑ i, y i ^ 2 - 2 * (β ⬝ᵥ ∑ i, y i • X i) +
      β ⬝ᵥ ((∑ i, vecMulVec (X i) (X i)) *ᵥ β) := by
  rw [mom_sse_eq_ssr, eq_1_2_2, ← (eq_1_2_6 X y).1, ← (eq_1_2_6 X y).2,
    dotProduct_comm (Xᵀ *ᵥ y) β]
  congr 2
  simp [dotProduct, sq]

/-- Hansen, (3.10), p. 66: the normal equations `(Σ XᵢXᵢ') β̂ = Σ XᵢYᵢ` (the first-order
condition (3.9) divided by `2`; Hayashi's `eq_1_2_3_grad` computes the derivative). -/
theorem eq_3_10 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    (∑ i, vecMulVec (X i) (X i)) *ᵥ olsCoef X y = ∑ i, y i • X i := by
  rw [← (eq_1_2_6 X y).1, ← (eq_1_2_6 X y).2]
  exact (eq_1_2_3 X hX y).1

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 67: the Hessian `∂²SSE/∂β∂β' = 2 Σ XᵢXᵢ'` is positive semi-definite. -/
theorem mom_hessian_posSemidef [Finite k] (X : Matrix n k ℝ) :
    ((2 : ℝ) • ∑ i, vecMulVec (X i) (X i)).PosSemidef := by
  have hs : ∑ i, vecMulVec (X i) (X i) = Xᵀ * X := by
    ext a c
    simp [mul_apply, vecMulVec_apply, Matrix.sum_apply]
  rw [hs]
  have h := posSemidef_conjTranspose_mul_self X
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by norm_num)

/-- Hansen, p. 68: `Σ XᵢXᵢ'` is invertible if and only if it is positive definite. -/
theorem mom_gram_invertible_iff_posDef (X : Matrix n k ℝ) :
    (∑ i, vecMulVec (X i) (X i)).det ≠ 0 ↔ (∑ i, vecMulVec (X i) (X i)).PosDef := by
  rw [← (eq_1_2_6 X (0 : n → ℝ)).1, alg_gram_posDef_iff]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 67: `Q̂_XX = n⁻¹ Σ XᵢXᵢ'` is Chapter 2's `Q_XX` under the empirical
distribution. -/
theorem mom_qXX_emp [MeasurableSpace n] [MeasurableSingletonClass n] (X : Matrix n k ℝ) :
    qXX (empMeasure n) (fun i => X i) = (Fintype.card n : ℝ)⁻¹ • (Xᵀ * X) := by
  ext a b
  simp only [qXX, mom_integral_emp, Matrix.smul_apply, mul_apply, transpose_apply, smul_eq_mul]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 67: `Q̂_XY = n⁻¹ Σ XᵢYᵢ` is Chapter 2's `Q_XY` under the empirical
distribution. -/
theorem mom_qXY_emp [MeasurableSpace n] [MeasurableSingletonClass n] (X : Matrix n k ℝ)
    (y : n → ℝ) :
    qXY (empMeasure n) (fun i => X i) y = (Fintype.card n : ℝ)⁻¹ • (Xᵀ *ᵥ y) := by
  ext a
  simp only [qXY, mom_integral_emp, Pi.smul_apply, mulVec, dotProduct, transpose_apply,
    smul_eq_mul]

/-- Hansen, p. 68: the moment estimator `β̂ = Q̂_XX⁻¹ Q̂_XY` — the projection coefficient (3.1)
of the empirical distribution — is identical with (3.11). -/
theorem eq_3_11_moment [Nonempty n] [MeasurableSpace n] [MeasurableSingletonClass n]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X y = projCoef (empMeasure n) (fun i => X i) y := by
  rw [projCoef, mom_qXX_emp, mom_qXY_emp, eq_1_2_5' X hX y]

/-- Hansen, **Theorem 3.1** (p. 68): if `Σ XᵢXᵢ' > 0`, the least squares estimator exists, is
unique and equals `β̂ = (Σ XᵢXᵢ')⁻¹ (Σ XᵢYᵢ)`. -/
theorem theorem_3_1 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hX : (∑ i, vecMulVec (X i) (X i)).PosDef) (b : k → ℝ) :
    IsLSEstimator X y b ↔ b = (∑ i, vecMulVec (X i) (X i))⁻¹ *ᵥ ∑ i, y i • X i := by
  have hdet : (Xᵀ * X).det ≠ 0 := by
    rw [← alg_gram_posDef_iff, (eq_1_2_6 X y).1]; exact hX
  have hb : (∑ i, vecMulVec (X i) (X i))⁻¹ *ᵥ ∑ i, y i • X i = olsCoef X y := by
    rw [olsCoef, (eq_1_2_6 X y).1, (eq_1_2_6 X y).2]
  rw [hb, mom_isLSEstimator_iff_sse]
  simp only [mom_sse_eq_ssr]
  constructor
  · intro h
    exact alg_ols_unique_min X hdet y b (h _)
  · rintro rfl β
    exact (eq_1_2_1 X hdet y β).2

/-- Chapter 2's Assumption 2.1 holds for the empirical distribution of a sample with `X'X`
nonsingular (Hansen, p. 68: "invertible if (and only if) positive definite"). -/
theorem mom_assumption21_emp [Nonempty n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    Assumption21 (empMeasure n) (fun i => X i) y := by
  have : IsFiniteMeasure (empMeasure n) := by unfold empMeasure; infer_instance
  refine ⟨MemLp.of_discrete, fun _ => MemLp.of_discrete, ?_⟩
  rw [mom_qXX_emp]
  exact ((alg_gram_posDef_iff X).mpr hX).smul
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Hansen, **Theorem 3.1** (p. 68) as the analogue estimator of §3.4: when `X'X > 0` the
minimisers of `Ŝ(β)` are exactly the linear projection coefficients (Definition 2.5) of the
empirical distribution, and the unique one is `β̂`. A corollary of Chapter 2's Theorem 2.9.2
(`Hansen.ConditionalExpectation.theorem_2_9_2`). -/
theorem mom_theorem_3_1_projection [Nonempty n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
    (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (b : k → ℝ) :
    (IsLSEstimator X y b ↔ IsLinearProjCoef (empMeasure n) (fun i => X i) y b) ∧
      (IsLinearProjCoef (empMeasure n) (fun i => X i) y b ↔ b = olsCoef X y) := by
  refine ⟨forall_congr' fun β => by rw [eq_3_6, eq_3_6], ?_⟩
  rw [theorem_2_9_2 (mom_assumption21_emp X hX y), eq_3_11_moment X hX y]

/-! ### §3.7 Illustration: the printed numbers of Table 3.1 -/

/-- Hansen, Table 3.1 and §3.7, pp. 69–70, exact arithmetic on the printed inputs: the printed
entries of the columns wage, log(wage) and education × log(wage) sum to `514.60`, `62.63` and
`995.85` (the table prints `515`, `62.64`, `995.86`, the sums of the unrounded data), while
education and education² sum to the printed `314` and `5010`. -/
theorem mom_table_3_1_sums :
    (37.93 + 40.87 + 14.18 + 16.83 + 33.17 + 29.81 + 54.62 + 43.08 + 14.42 + 14.90 + 21.63 +
      11.09 + 10.00 + 31.73 + 11.06 + 18.75 + 27.35 + 24.04 + 36.06 + 23.08 : ℝ) = 514.60 ∧
    (3.64 + 3.71 + 2.65 + 2.82 + 3.50 + 3.39 + 4.00 + 3.76 + 2.67 + 2.70 + 3.07 + 2.41 + 2.30 +
      3.46 + 2.40 + 2.93 + 3.31 + 3.18 + 3.59 + 3.14 : ℝ) = 62.63 ∧
    (18 + 18 + 13 + 16 + 16 + 18 + 16 + 18 + 12 + 16 + 18 + 16 + 13 + 14 + 12 + 16 + 14 + 16 +
      18 + 16 : ℝ) = 314 ∧
    (324 + 324 + 169 + 256 + 256 + 324 + 256 + 324 + 144 + 256 + 324 + 256 + 169 + 196 + 144 +
      256 + 196 + 256 + 324 + 256 : ℝ) = 5010 ∧
    (65.44 + 66.79 + 34.48 + 45.17 + 56.03 + 61.11 + 64.00 + 67.73 + 32.03 + 43.23 + 55.44 +
      38.50 + 29.93 + 48.40 + 28.84 + 46.90 + 46.32 + 50.76 + 64.53 + 50.22 : ℝ) = 995.85 := by
  norm_num

/-- Hansen, §3.7, p. 70, exact arithmetic on the printed sums: with `Σ XᵢXᵢ' = [5010 314; 314 20]`
and `Σ XᵢYᵢ = (995.86, 62.64)'`, the normal equations (3.10) give
`β̂ = (248.24/1604, 1126.36/1604)' ≈ (0.1548, 0.7022)'`. The printed slope `0.155` agrees; the
printed intercept `0.698` (used in (3.12)) is not reproduced from the printed sums, which are
rounded. -/
theorem mom_table_3_1_coef :
    (!![5010, 314; 314, 20] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![995.86, 62.64] =
        ![248.24 / 1604, 1126.36 / 1604] ∧
      |248.24 / 1604 - (0.155 : ℝ)| < 0.0005 ∧ 0.0040 < 1126.36 / 1604 - (0.698 : ℝ) := by
  refine ⟨?_, by norm_num [abs_lt], by norm_num⟩
  have hdet : (!![5010, 314; 314, 20] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    rw [det_fin_two_of]; norm_num
  refine ((Econometrics.MatrixAlgebra.linsys_unique _ hdet _ _).mp ?_).symm
  ext j
  fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

end Hansen.LeastSquaresAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Residuals, the projection and annihilator matrices, error variance and R²

Hansen, *Econometrics* (2022), §§3.8–3.15, pp. 70–77.

Most of these facts are proved, in matrix form, in Hayashi Chapter 1 (`HAYFiniteSampleOLS`) and
in the projection API of the Foundations (`EMFMatrixAlgebra`: `projMat`, `annMat`); here they are
stated in Hansen's form (sums over observations, Hansen's numbering), citing those proofs.

Proved:
* (3.14)–(3.17): `Yᵢ = Xᵢ'β̂ + êᵢ`, `Σ Xᵢêᵢ = 0`, mean residual zero with a constant
  (`eq_3_15`, `eq_3_16`, `eq_3_17`);
* §3.9: `α̂ = Ȳ − X̄'β̂` and the demeaned formula (3.18) in both printed forms
  (`res_intercept`, `eq_3_18`);
* **Theorem 3.2** (`theorem_3_2`);
* §3.11: `PZ = Z` for `Z = XΓ`, `PY = Ŷ`, and for `X = 1ₙ`, `P = n⁻¹1ₙ1ₙ'`, `PY = 1ₙȲ`
  (`res_projMat_mul_range`, `res_projMat_fitted`, `res_projMat_oneCol`);
* **Theorem 3.3**, corrected (`theorem_3_3`, `res_theorem_3_3_part4`), with the counterexamples
  `theorem_3_3_printed_false_rank` and `theorem_3_3_part4_printed_false`;
* §3.12: (3.21)–(3.24) (`eq_3_21`, `eq_3_22`, `eq_3_23`, `eq_3_24`), and `M` for `X = 1ₙ`
  demeans (`res_annMat_oneCol`);
* §3.13: `σ̃²`, `σ̂²` ((3.25)–(3.27)), (3.28) (`eq_3_28`) and `σ̃² − σ̂² = n⁻¹e'Pe ≥ 0`
  (`res_sigmaTilde2_sub_sigmaHat2`);
* §3.14: (3.29), (3.30), the analysis of variance in both forms, and the two forms of `R²`
  (`eq_3_29`, `eq_3_30`, `res_anova`, `res_anova_centred`, `res_rsq_two_forms`);
* §3.15: `Ŷ` is the point of the range space `R(X)` closest to `Y`, and `ê ⟂ R(X)`
  (`res_projection_closest`).

Correction (docs/corrections.md, items 1–2): Theorem 3.3 assumes only `n ≥ k`; the inverse
`(X'X)⁻¹` needs `rank X = k`, and part 4 ("the eigenvalues of `P` are 1 and 0") has no zero
eigenvalue when `k = n`.
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §3.8 Least squares residuals -/

/-- Hansen, (3.14)–(3.15), p. 70: `Yᵢ = Ŷᵢ + êᵢ = Xᵢ'β̂ + êᵢ`. -/
theorem eq_3_15 (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    y i = fitted X y i + olsResid X y i ∧ y i = X i ⬝ᵥ olsCoef X y + olsResid X y i := by
  simp only [fitted, olsResid, Pi.sub_apply, mulVec]
  constructor <;> ring

/-- Hansen, (3.16), p. 71: `Σ Xᵢêᵢ = 0`. -/
theorem eq_3_16 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    ∑ i, olsResid X y i • X i = 0 := by
  rw [← (eq_1_2_6 X (olsResid X y)).2]
  exact (eq_1_2_3 X hX y).2

/-- Hansen, (3.17), p. 71: when `Xᵢ` contains a constant, `n⁻¹ Σ êᵢ = 0`. -/
theorem eq_3_17 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, olsResid X y i = 0 := by
  rw [alg_sum_resid_eq_zero X hX y hc, mul_zero]

/-! ### §3.9 Demeaned regressors -/

variable {k₂ : Type*} [Fintype k₂] [DecidableEq k₂]

/-- The vector of sample means `X̄` of the columns of `X`. -/
noncomputable def colMeans (X : Matrix n k ℝ) : k → ℝ := fun j => sampleMean fun i => X i j

omit [Fintype k] [DecidableEq k] in
/-- `Σ (Xᵢ − X̄) = 0`. -/
theorem res_sum_sub_colMeans [Nonempty n] (X : Matrix n k ℝ) : ∑ i, (X i - colMeans X) = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext j
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, colMeans, sampleMean, Pi.zero_apply]
  field_simp
  ring

omit [Fintype k] [DecidableEq k] [Fintype k₂] [DecidableEq k₂] in
/-- `Σ (Yᵢ − Ȳ) = 0`. -/
theorem res_sum_sub_mean [Nonempty n] (y : n → ℝ) : ∑ i, (y i - sampleMean y) = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean]
  field_simp
  ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, §3.9, p. 71: with the intercept `α̂` and slopes `β̂` (regressors `[1ₙ X]`), the first
normal equation gives `α̂ = Ȳ − X̄'β̂` (Hayashi's `fwl_demeaned_normal_equations`). -/
theorem res_intercept [Nonempty n] (X : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X)ᵀ * fromCols (oneCol n) X).det ≠ 0) (y : n → ℝ) :
    olsCoef (fromCols (oneCol n) X) y (Sum.inl 0) =
      sampleMean y - colMeans X ⬝ᵥ fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j) := by
  have h := (fwl_demeaned_normal_equations X hX y).1
  unfold colMeans
  linarith

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (3.18), p. 71, both printed forms: the slope coefficients of the regression on
`[1ₙ X]` are `β̂ = (Σ Xᵢ(Xᵢ − X̄)')⁻¹ Σ Xᵢ(Yᵢ − Ȳ) = (Σ (Xᵢ − X̄)(Xᵢ − X̄)')⁻¹ Σ (Xᵢ − X̄)(Yᵢ − Ȳ)`,
least squares on demeaned data without an intercept (Hayashi's `fwl_demeaned`). -/
theorem eq_3_18 [Nonempty n] (X : Matrix n k₂ ℝ)
    (hX : ((fromCols (oneCol n) X)ᵀ * fromCols (oneCol n) X).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
        (∑ i, vecMulVec (X i) (X i - colMeans X))⁻¹ *ᵥ ∑ i, (y i - sampleMean y) • X i ∧
      (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
        (∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X))⁻¹ *ᵥ
          ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
  classical
  obtain ⟨-, -, hy, hXc⟩ := fwl_centering_props y X
  have h2 : (fun j => olsCoef (fromCols (oneCol n) X) y (Sum.inr j)) =
      (∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X))⁻¹ *ᵥ
        ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
    rw [fwl_demeaned X hX y, olsCoef, (eq_1_2_6 (centering n * X) (centering n *ᵥ y)).1,
      (eq_1_2_6 (centering n * X) (centering n *ᵥ y)).2, hXc, hy]
    rfl
  refine ⟨?_, h2⟩
  rw [h2]
  have hA : ∑ i, vecMulVec (X i) (X i - colMeans X) =
      ∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X) := by
    have : ∑ i, vecMulVec (X i - colMeans X) (X i - colMeans X) =
        ∑ i, vecMulVec (X i) (X i - colMeans X) -
          vecMulVec (colMeans X) (∑ i, (X i - colMeans X)) := by
      ext a b
      simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.sub_apply, Pi.sub_apply,
        Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, res_sum_sub_colMeans, vecMulVec_zero, sub_zero]
  have hc : ∑ i, (y i - sampleMean y) • X i =
      ∑ i, (y i - sampleMean y) • (X i - colMeans X) := by
    have : ∑ i, (y i - sampleMean y) • (X i - colMeans X) =
        ∑ i, (y i - sampleMean y) • X i - (∑ i, (y i - sampleMean y)) • colMeans X := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _
    rw [this, res_sum_sub_mean, zero_smul, sub_zero]
  rw [hA, hc]

/-! ### §3.10 Matrix notation -/

/-- Hansen, **Theorem 3.2** (p. 73): `β̂ = (X'X)⁻¹(X'Y)`, `ê = Y − Xβ̂`, `X'ê = 0`. -/
theorem theorem_3_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X y = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) ∧ olsResid X y = y - X *ᵥ olsCoef X y ∧
      Xᵀ *ᵥ olsResid X y = 0 :=
  ⟨rfl, rfl, (eq_1_2_3 X hX y).2⟩

/-! ### §3.11 The projection matrix -/

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, p. 73: `PX = X`, and `PZ = Z` for every `Z = XΓ` in the range space of `X`. -/
theorem res_projMat_mul_range (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (Γ : Matrix k k₂ ℝ) : projMat X * X = X ∧ projMat X * (X * Γ) = X * Γ := by
  refine ⟨idem_projMat_mul_self X hX, ?_⟩
  rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]

/-- Hansen, p. 73: `PY = X(X'X)⁻¹X'Y = Xβ̂ = Ŷ`, the hat matrix. -/
theorem res_projMat_fitted (X : Matrix n k ℝ) (y : n → ℝ) :
    projMat X *ᵥ y = fitted X y := (alg_fitted_eq_proj X y).symm

/-- Hansen, p. 73: for `X = 1ₙ`, `P = 1ₙ(1ₙ'1ₙ)⁻¹1ₙ' = n⁻¹1ₙ1ₙ'` and `PY = 1ₙȲ`. -/
theorem res_projMat_oneCol [Nonempty n] (y : n → ℝ) :
    projMat (oneCol n) *ᵥ y = (fun _ => sampleMean y) ∧
      projMat (oneCol n) = (Fintype.card n : ℝ)⁻¹ • Matrix.of fun (_ _ : n) => (1 : ℝ) := by
  classical
  have hP : ∀ v : n → ℝ, projMat (oneCol n) *ᵥ v = fun _ => sampleMean v := by
    intro v
    rw [← alg_fitted_eq_proj, fitted, fwl_ols_oneCol]
    ext i
    simp [mulVec, dotProduct, oneCol]
  refine ⟨hP y, ?_⟩
  ext i j
  have h := congrFun (hP (Pi.single j 1)) i
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h, sampleMean, Finset.sum_pi_single']
  simp [div_eq_inv_mul]

/-! ### Theorem 3.3 -/

/-- Hansen, **Theorem 3.3** (p. 74), corrected: for an `n × k` matrix `X` of **rank `k`** (the
printed hypothesis `n ≥ k` does not make `X'X` invertible; corrections, item 1), the projection
matrix `P` is (1) symmetric, (2) idempotent, (3) `tr P = k`, (4) its eigenvalues are `0` or `1`,
(5) exactly `k` eigenvalues equal `1` and `n − k` equal `0`, and (6) `rank P = k`. The proofs are
F1's projection API (`idem_projMat_*`, `idem_rank_eq_trace`). -/
theorem theorem_3_3 [DecidableEq n] (X : Matrix n k ℝ) (hX : X.rank = Fintype.card k) :
    (projMat X)ᵀ = projMat X ∧ projMat X * projMat X = projMat X ∧
      (projMat X).trace = Fintype.card k ∧
      (∀ i, (idem_projMat_isHermitian X).eigenvalues i = 0 ∨
        (idem_projMat_isHermitian X).eigenvalues i = 1) ∧
      (Fintype.card {i // (idem_projMat_isHermitian X).eigenvalues i = 1} = Fintype.card k ∧
        Fintype.card {i // (idem_projMat_isHermitian X).eigenvalues i = 0} =
          Fintype.card n - Fintype.card k) ∧
      (projMat X).rank = Fintype.card k := by
  classical
  have hdet : (Xᵀ * X).det ≠ 0 := (idem_gram_det_ne_zero_iff X).mpr hX
  have hH := idem_projMat_isHermitian X
  have hI := idem_projMat_idempotent X hdet
  have h01 := idem_eigenvalues hH hI
  have h1 : Fintype.card {i // hH.eigenvalues i = 1} = Fintype.card k := by
    rw [← (idem_rank_eq_trace hH hI).2, idem_rank_projMat X hdet]
  refine ⟨idem_projMat_transpose X, hI, idem_trace_projMat X hdet, h01, ⟨h1, ?_⟩,
    idem_rank_projMat X hdet⟩
  rw [← h1, ← Fintype.card_subtype_compl]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
    rcases h01 i with h | h <;> simp [h])

/-- Hansen, Theorem 3.3.4 (p. 74), corrected: for `X` of rank `k`, `0` is an eigenvalue of `P`
exactly when `k < n`, and `1` is an eigenvalue exactly when `k > 0`. So "the eigenvalues of `P`
are 1 and 0" holds (both occur) only for `0 < k < n`. -/
theorem res_theorem_3_3_part4 [DecidableEq n] (X : Matrix n k ℝ) (hX : X.rank = Fintype.card k) :
    ((∃ i, (idem_projMat_isHermitian X).eigenvalues i = 0) ↔ Fintype.card k < Fintype.card n) ∧
      ((∃ i, (idem_projMat_isHermitian X).eigenvalues i = 1) ↔ 0 < Fintype.card k) := by
  obtain ⟨-, -, -, -, ⟨h1, h0⟩, -⟩ := theorem_3_3 X hX
  have hkn : Fintype.card k ≤ Fintype.card n := hX ▸ X.rank_le_card_height
  constructor
  · rw [← Fintype.card_pos_iff.trans (nonempty_subtype), h0]
    omega
  · rw [← Fintype.card_pos_iff.trans (nonempty_subtype), h1]

/-- Hansen, Theorem 3.3 (p. 74), printed hypothesis "`n ≥ k`" is not enough: `X = 0` (`n = 2`,
`k = 1`) has `n ≥ k`, yet `tr P = 0 ≠ k` and `rank P = 0 ≠ k` (with `(X'X)⁻¹` undefined; Lean's
convention `0⁻¹ = 0` gives `P = 0`). -/
theorem theorem_3_3_printed_false_rank :
    Fintype.card (Fin 1) ≤ Fintype.card (Fin 2) ∧
      (projMat (0 : Matrix (Fin 2) (Fin 1) ℝ)).trace ≠ Fintype.card (Fin 1) ∧
      (projMat (0 : Matrix (Fin 2) (Fin 1) ℝ)).rank ≠ Fintype.card (Fin 1) := by
  have hP : projMat (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by simp [projMat]
  refine ⟨by simp, ?_, ?_⟩
  · rw [hP]; simp
  · rw [hP, rank_zero]; simp

/-- Hansen, Theorem 3.3.4 (p. 74), printed: "the eigenvalues of `P` are 1 and 0" fails when
`k = n`: for `X = I₁` (`n = k = 1`, rank 1) `P` has no zero eigenvalue. -/
theorem theorem_3_3_part4_printed_false :
    ¬ ∃ i, (idem_projMat_isHermitian (1 : Matrix (Fin 1) (Fin 1) ℝ)).eigenvalues i = 0 := by
  rw [(res_theorem_3_3_part4 (1 : Matrix (Fin 1) (Fin 1) ℝ) (by simp)).1]
  simp

/-! ### §3.12 The annihilator matrix -/

omit [Fintype k₂] [DecidableEq k₂] in
/-- Hansen, (3.21), p. 74: `MX = 0`; `MZ = 0` for `Z = XΓ` in the range space of `X`; `MP = 0`;
`M` is symmetric and idempotent. -/
theorem eq_3_21 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (Γ : Matrix k k₂ ℝ) :
    annMat X * X = 0 ∧ annMat X * (X * Γ) = 0 ∧ annMat X * projMat X = 0 ∧
      (annMat X)ᵀ = annMat X ∧ annMat X * annMat X = annMat X := by
  refine ⟨idem_annMat_mul_self X hX, ?_, (idem_projMat_mul_annMat X hX).2,
    idem_annMat_transpose X, idem_annMat_idempotent X hX⟩
  rw [← Matrix.mul_assoc, idem_annMat_mul_self X hX, Matrix.zero_mul]

/-- Hansen, (3.22), p. 75: `tr M = n − k`, and hence `rank M = n − k`. -/
theorem eq_3_22 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (annMat X).trace = Fintype.card n - Fintype.card k ∧
      ((annMat X).rank : ℝ) = Fintype.card n - Fintype.card k :=
  ⟨idem_trace_annMat X hX, idem_rank_annMat X hX⟩

/-- Hansen, (3.23), p. 75: `MY = Y − PY = Y − Xβ̂ = ê`. -/
theorem eq_3_23 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) :
    annMat X *ᵥ y = olsResid X y :=
  (alg_resid_eq_ann X y).1.symm

omit [Fintype k] [DecidableEq k] in
/-- Hansen, p. 75: for `X = 1ₙ` the annihilator creates demeaned values, `MY = Y − 1ₙȲ`
(Hayashi's `fwl_centering_props`). -/
theorem res_annMat_oneCol [DecidableEq n] [Nonempty n] (y : n → ℝ) :
    annMat (oneCol n) *ᵥ y = y - fun _ => sampleMean y :=
  (fwl_centering_props y (0 : Matrix n n ℝ)).2.2.1

/-- Hansen, (3.24), p. 75: if `Y = Xβ + e`, then `ê = MY = M(Xβ + e) = Me`. -/
theorem eq_3_24 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (e : n → ℝ) : olsResid X (X *ᵥ β + e) = annMat X *ᵥ e :=
  alg_resid_eq_ann_err X hX β e

/-! ### §3.13 Estimation of error variance -/

/-- Hansen, (3.25) and (3.27), p. 75: the idealised estimator `σ̃² = n⁻¹ Σ eᵢ² = n⁻¹e'e`
computed from the (unobserved) errors. -/
noncomputable def sigmaTilde2 (e : n → ℝ) : ℝ := (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ e)

/-- Hansen, (3.26)–(3.27), p. 75: the feasible estimator `σ̂² = n⁻¹ Σ êᵢ² = n⁻¹ê'ê`. -/
noncomputable def sigmaHat2 (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * (olsResid X y ⬝ᵥ olsResid X y)

/-- Hansen, (3.26), p. 75: the sum form `σ̂² = n⁻¹ Σ êᵢ²`. -/
theorem res_sigmaHat2_sum (X : Matrix n k ℝ) (y : n → ℝ) :
    sigmaHat2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, olsResid X y i ^ 2 := by
  simp [sigmaHat2, dotProduct, sq]

/-- Hansen, (3.28), p. 75: if `Y = Xβ + e`, `σ̂² = n⁻¹ê'ê = n⁻¹e'MMe = n⁻¹e'Me`. -/
theorem eq_3_28 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ)
    (e : n → ℝ) : sigmaHat2 X (X *ᵥ β + e) = (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (annMat X *ᵥ e)) := by
  rw [sigmaHat2, (eq_1_2_12 X hX β e).2]

/-- Hansen, p. 76: `σ̃² − σ̂² = n⁻¹e'e − n⁻¹e'Me = n⁻¹e'Pe ≥ 0`; the feasible estimator is
numerically smaller than the idealised one. -/
theorem res_sigmaTilde2_sub_sigmaHat2 (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) (e : n → ℝ) :
    sigmaTilde2 e - sigmaHat2 X (X *ᵥ β + e) =
        (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) ∧
      sigmaHat2 X (X *ᵥ β + e) ≤ sigmaTilde2 e := by
  classical
  have h : sigmaTilde2 e - sigmaHat2 X (X *ᵥ β + e) =
      (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) := by
    rw [eq_3_28 X hX β e, sigmaTilde2, annMat, sub_mulVec, one_mulVec, dotProduct_sub]
    ring
  refine ⟨h, ?_⟩
  have hP := ((idem_projMat_annMat_posSemidef X hX).1).dotProduct_mulVec_nonneg e
  rw [star_trivial] at hP
  have : 0 ≤ (Fintype.card n : ℝ)⁻¹ * (e ⬝ᵥ (projMat X *ᵥ e)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hP
  linarith

/-! ### §3.14 Analysis of variance -/

/-- Hansen, (3.29), p. 76: `Y = PY + MY = Ŷ + ê`. -/
theorem eq_3_29 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) :
    y = projMat X *ᵥ y + annMat X *ᵥ y ∧ y = fitted X y + olsResid X y := by
  constructor
  · rw [annMat, sub_mulVec, one_mulVec]; abel
  · rw [olsResid, fitted]; abel

/-- Hansen, (3.30), p. 76: the decomposition is orthogonal, `Ŷ'ê = (PY)'(MY) = Y'PMY = 0`. -/
theorem eq_3_30 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    fitted X y ⬝ᵥ olsResid X y = 0 ∧ (projMat X *ᵥ y) ⬝ᵥ (annMat X *ᵥ y) = 0 := by
  refine ⟨alg_fitted_dot_resid X hX y, ?_⟩
  rw [← alg_fitted_eq_proj, ← (alg_resid_eq_ann X y).1]
  exact alg_fitted_dot_resid X hX y

/-- Hansen, p. 76: `Y'Y = Ŷ'Ŷ + ê'ê`, i.e. `Σ Yᵢ² = Σ Ŷᵢ² + Σ êᵢ²` (Hayashi's `eq_1_2_15`). -/
theorem res_anova (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    ∑ i, y i ^ 2 = ∑ i, fitted X y i ^ 2 + ∑ i, olsResid X y i ^ 2 := by
  have h := eq_1_2_15 X hX y
  simpa [dotProduct, sq] using h

/-- Hansen, p. 76, the analysis-of-variance formula: when `X` contains a constant,
`(Ŷ − 1ₙȲ)'ê = 0` and `Σ (Yᵢ − Ȳ)² = Σ (Ŷᵢ − Ȳ)² + Σ êᵢ²` (Hayashi's `eq_1_2_17`). -/
theorem res_anova_centred (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (fitted X y - fun _ => sampleMean y) ⬝ᵥ olsResid X y = 0 ∧
      ∑ i, (y i - sampleMean y) ^ 2 =
        ∑ i, (fitted X y i - sampleMean y) ^ 2 + ∑ i, olsResid X y i ^ 2 := by
  refine ⟨?_, eq_1_2_17 X hX y hc⟩
  rw [sub_dotProduct, alg_fitted_dot_resid X hX y]
  have hs := alg_sum_resid_eq_zero X hX y hc
  simp only [dotProduct, ← Finset.mul_sum, hs, mul_zero, sub_zero]

/-- Hansen, p. 76: the two printed forms of the coefficient of determination agree when `X`
contains a constant: `R² = Σ (Ŷᵢ − Ȳ)²/Σ (Yᵢ − Ȳ)² = 1 − Σ êᵢ²/Σ (Yᵢ − Ȳ)²` (Hayashi's `rsq`,
`alg_rsq_bounds`), and `0 ≤ R² ≤ 1`. -/
theorem res_rsq_two_forms (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (hy : 0 < tss y) :
    (∑ i, (fitted X y i - sampleMean y) ^ 2) / tss y = 1 - (∑ i, olsResid X y i ^ 2) / tss y ∧
      0 ≤ rsq X y ∧ rsq X y ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := alg_rsq_bounds X hX y hc hy
  refine ⟨?_, h2, h3⟩
  rw [← h1, rsq]
  simp [dotProduct, sq]

/-! ### §3.15 Projections -/

/-- Hansen, §3.15, p. 77: the fitted value `Ŷ = PY` lies in the range space `R(X)`, the residual
`ê = Y − Ŷ` is orthogonal to every vector of `R(X)`, and `Ŷ` is the point of `R(X)` closest to
`Y`. -/
theorem res_projection_closest (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    (∃ b, fitted X y = X *ᵥ b) ∧ (∀ b, (X *ᵥ b) ⬝ᵥ olsResid X y = 0) ∧
      ∀ b, (y - fitted X y) ⬝ᵥ (y - fitted X y) ≤ (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) := by
  refine ⟨⟨olsCoef X y, rfl⟩, fun b => ?_, fun b => ?_⟩
  · rw [dotProduct_comm, alg_dot_mulVec, (eq_1_2_3 X hX y).2, zero_dotProduct]
  · exact (eq_1_2_1 X hX y b).2

end Hansen.LeastSquaresAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Leverage, leave-one-out regression, influence, computation and collinearity

Hansen, *Econometrics* (2022), §§3.19–3.24, pp. 81–89.

The leverage value `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ` (3.40) is Hayashi's `leverage` (Hayashi's `pᵢ`), and the
leave-one-out formula is Hayashi's (1.2.19) (`Hayashi.FiniteSampleOLS.eq_1_2_19`); here they are
put in Hansen's form.

Proved:
* **Theorem 3.6** (`theorem_3_6`): `0 ≤ hᵢᵢ ≤ 1`, `hᵢᵢ ≥ 1/n` with an intercept (new here, by
  Cauchy–Schwarz on `hᵢᵢ = Σⱼ Pⱼᵢ²` and `Σⱼ Pⱼᵢ = 1`), `Σ hᵢᵢ = k`;
* the maximal leverage `h̄` (3.41): `k/n ≤ h̄ ≤ 1`, complete balance `hᵢᵢ = h̄ = k/n`, and a
  dummy regressor equal to `1` for a single observation gives `hᵢᵢ = 1` and `êᵢ = 0`
  (`hBar`, `lev_hBar_bounds`, `lev_balanced`, `lev_single_dummy`);
* the leave-one-out estimator (3.42) (`looCoef`, `eq_3_42`); `X₍₋ᵢ₎` has full rank iff
  `hᵢᵢ < 1`, by `det(X'X − XᵢXᵢ') = det(X'X)(1 − hᵢᵢ)` (`lev_det_loo`, `lev_loo_rank_iff`);
* **Theorem 3.7**, corrected with the hypothesis `hᵢᵢ < 1` (`theorem_3_7`), and the
  counterexample `theorem_3_7_printed_false` (`hᵢᵢ = 1`: the leave-one-out least squares problem
  has minimisers with different predictions, so `β̂₍₋ᵢ₎` and `ẽᵢ` are undefined);
* (3.45) `ẽ = M*ê` with `M* = (Iₙ − diag hᵢᵢ)⁻¹` (`eq_3_45`), (3.46) (`looSigma2`, `eq_3_46`);
* §3.21: (3.48), `Ŷᵢ − Ỹᵢ = hᵢᵢẽᵢ`, and `Influence = max|Ŷᵢ − Ỹᵢ| = max|hᵢᵢẽᵢ|` (`eq_3_48`,
  `lev_fitted_sub_loo`, `lev_influence`);
* §3.23: (3.50) and (3.51) are algebraically identical (`eq_3_50_3_51`, F1's `linsys_unique`);
* §3.24: `X'X` is singular iff the columns of `X` are linearly dependent, and the collinearity
  cases 1, 3, 4 and 6 (`lev_collinear_iff`, `lev_collinear_repeated`, `lev_dummy_sq`,
  `lev_collinear_zero_col`, `lev_collinear_wide`).
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-! ### §3.19 Leverage values -/

/-- `hᵢᵢ = Σⱼ Pⱼᵢ²`, since `P` is symmetric and idempotent. -/
theorem lev_leverage_eq_sum_sq (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    leverage X i = ∑ j, projMat X j i ^ 2 := by
  have hT := idem_projMat_transpose X
  have h := congrFun (congrFun (idem_projMat_idempotent X hX) i) i
  rw [eq_1_2_20, ← h, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, ← hT, transpose_apply, hT]

/-- With an intercept, `Σⱼ Pⱼᵢ = 1`: the vector of ones lies in the range of `X`, so `P1 = 1`. -/
theorem lev_sum_projMat_col (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (i : n) : ∑ j, projMat X j i = 1 := by
  obtain ⟨c, hc⟩ := hc
  have h1 : projMat X *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 :=
    (idem_projMat_mulVec_eq_self_iff X hX _).mpr ⟨c, hc.symm⟩
  have := congrFun h1 i
  simp only [mulVec, dotProduct, mul_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← idem_projMat_transpose X, transpose_apply, idem_projMat_transpose]

/-- Hansen, **Theorem 3.6** (p. 82), for `X` of rank `k` (needed for `(X'X)⁻¹` in (3.40); as
throughout the chapter): (1) `0 ≤ hᵢᵢ ≤ 1`; (2) `hᵢᵢ ≥ 1/n` if `X` includes an intercept;
(3) `Σᵢ hᵢᵢ = k`. Parts 1 and 3 are Hayashi's (1.2.21) (`eq_1_2_21`). -/
theorem theorem_3_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (∀ i, 0 ≤ leverage X i ∧ leverage X i ≤ 1) ∧
      ((∃ c : k → ℝ, X *ᵥ c = fun _ => 1) → ∀ i, (Fintype.card n : ℝ)⁻¹ ≤ leverage X i) ∧
      ∑ i, leverage X i = Fintype.card k := by
  refine ⟨(eq_1_2_21 X hX).1, fun hc i => ?_, (eq_1_2_21 X hX).2⟩
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => projMat X j i)
  rw [lev_sum_projMat_col X hX hc i, ← lev_leverage_eq_sum_sq X hX i, Finset.card_univ] at hcs
  rw [inv_le_iff_one_le_mul₀' hn]
  simpa using hcs

/-- Hansen, (3.41), p. 82: the maximal leverage value `h̄ = maxᵢ hᵢᵢ`. -/
noncomputable def hBar [Nonempty n] (X : Matrix n k ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (leverage X)

/-- Hansen, p. 82: `k/n ≤ h̄ ≤ 1` (the average leverage is `k/n` by Theorem 3.6.3). -/
theorem lev_hBar_bounds [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (Fintype.card k : ℝ) / Fintype.card n ≤ hBar X ∧ hBar X ≤ 1 := by
  obtain ⟨h01, -, hsum⟩ := theorem_3_6 X hX
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [div_le_iff₀ hn, ← hsum]
    calc ∑ i, leverage X i ≤ ∑ _i : n, hBar X :=
          Finset.sum_le_sum fun i hi => Finset.le_sup' (leverage X) hi
      _ = hBar X * Fintype.card n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  · exact Finset.sup'_le _ _ fun i _ => (h01 i).2

/-- Hansen, p. 82: complete balance — if all leverage values are equal then
`hᵢᵢ = h̄ = k/n`. -/
theorem lev_balanced [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (heq : ∀ i j, leverage X i = leverage X j) (i : n) :
    leverage X i = (Fintype.card k : ℝ) / Fintype.card n ∧ hBar X = leverage X i := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum := (theorem_3_6 X hX).2.2
  have hc : ∑ j, leverage X j = Fintype.card n * leverage X i := by
    rw [Finset.sum_congr rfl fun j _ => heq j i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  refine ⟨by rw [eq_div_iff hn, mul_comm, ← hc, hsum], ?_⟩
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => (heq j i).le) ?_
  exact Finset.le_sup' (leverage X) (Finset.mem_univ i)

/-- Hansen, p. 82: the most extreme case `h̄ = 1` occurs with a dummy regressor that equals `1`
for observation `i` only: then `hᵢᵢ = 1`, and the residual `êᵢ = 0` whatever `Y`. -/
theorem lev_single_dummy [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n)
    (j : k) (hj : ∀ l, X l j = if l = i then 1 else 0) (y : n → ℝ) :
    leverage X i = 1 ∧ olsResid X y i = 0 := by
  have hs : projMat X *ᵥ Pi.single i 1 = Pi.single i 1 := by
    refine (idem_projMat_mulVec_eq_self_iff X hX _).mpr ⟨Pi.single j 1, ?_⟩
    ext l
    simp [mulVec, dotProduct, Pi.single_apply, hj]
  have hcol : ∀ l, projMat X l i = if l = i then 1 else 0 := fun l => by
    have := congrFun hs l
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  refine ⟨by rw [eq_1_2_20, hcol]; simp, ?_⟩
  rw [(alg_resid_eq_ann X y).1, annMat, sub_mulVec, one_mulVec, Pi.sub_apply]
  have : (projMat X *ᵥ y) i = y i := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun l _ hl => by
      rw [← idem_projMat_transpose X, transpose_apply, hcol]; simp [hl]) (by simp)]
    rw [← idem_projMat_transpose X, transpose_apply, hcol]; simp
  rw [this, sub_self]

/-! ### §3.20 Leave-one-out regression -/

/-- Hansen, (3.42), p. 83: the leave-one-out estimator `β̂₍₋ᵢ₎`, least squares on the sample
without observation `i`. -/
noncomputable def looCoef [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : k → ℝ :=
  olsCoef (X.submatrix (fun j : {j // j ≠ i} => j.1) id) (fun j => y j.1)

/-- Hansen, p. 83: the leave-one-out prediction error `ẽᵢ = Yᵢ − Ỹᵢ = Yᵢ − Xᵢ'β̂₍₋ᵢ₎`. -/
noncomputable def looResid [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) : ℝ :=
  y i - X i ⬝ᵥ looCoef X y i

omit [Fintype k] [DecidableEq k] in
/-- `Σ_{j≠i} XⱼXⱼ' = X'X − XᵢXᵢ'` and `Σ_{j≠i} XⱼYⱼ = X'Y − XᵢYᵢ`. -/
theorem lev_loo_moments [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    (X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ * X.submatrix (fun j : {j // j ≠ i} => j.1) id
        = Xᵀ * X - vecMulVec (X i) (X i) ∧
      (X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ *ᵥ (fun j => y j.1) =
        Xᵀ *ᵥ y - y i • X i := by
  set Xd := X.submatrix (fun j : {j // j ≠ i} => j.1) id
  constructor
  · rw [(eq_1_2_6 Xd (fun j => y j.1)).1, (eq_1_2_6 X y).1]
    exact alg_sum_ne i (fun j => vecMulVec (X j) (X j))
  · rw [(eq_1_2_6 Xd (fun j => y j.1)).2, (eq_1_2_6 X y).2]
    exact alg_sum_ne i (fun j => y j • X j)

/-- Hansen, (3.42), p. 83: `β̂₍₋ᵢ₎ = (Σ_{j≠i} XⱼXⱼ')⁻¹(Σ_{j≠i} XⱼYⱼ) = (X'X − XᵢXᵢ')⁻¹(X'Y − XᵢYᵢ)
= (X₍₋ᵢ₎'X₍₋ᵢ₎)⁻¹X₍₋ᵢ₎'Y₍₋ᵢ₎`. -/
theorem eq_3_42 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) (i : n) :
    looCoef X y i = (∑ j : {j // j ≠ i}, vecMulVec (X j) (X j))⁻¹ *ᵥ
        ∑ j : {j // j ≠ i}, y j • X j ∧
      looCoef X y i = (Xᵀ * X - vecMulVec (X i) (X i))⁻¹ *ᵥ (Xᵀ *ᵥ y - y i • X i) := by
  obtain ⟨h1, h2⟩ := lev_loo_moments X y i
  constructor
  · unfold looCoef olsCoef
    rw [(eq_1_2_6 _ (fun j : {j // j ≠ i} => y j.1)).1,
      (eq_1_2_6 _ (fun j : {j // j ≠ i} => y j.1)).2]
    rfl
  · unfold looCoef olsCoef
    rw [h1, h2]

/-- `det(X'X − XᵢXᵢ') = det(X'X)(1 − hᵢᵢ)` (the matrix determinant lemma, F1's
`basic_det_add_smul_vecMulVec`). -/
theorem lev_det_loo (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    (Xᵀ * X - vecMulVec (X i) (X i)).det = (Xᵀ * X).det * (1 - leverage X i) := by
  have h := basic_det_add_smul_vecMulVec (Xᵀ * X) hX (X i) (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h, leverage]
  ring

/-- Hansen, p. 83 (implicit in (3.42)): when `X'X` is nonsingular, `X₍₋ᵢ₎'X₍₋ᵢ₎` is nonsingular
(so that `β̂₍₋ᵢ₎` exists) if and only if `hᵢᵢ < 1`. -/
theorem lev_loo_rank_iff [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (i : n) :
    ((X.submatrix (fun j : {j // j ≠ i} => j.1) id)ᵀ *
        X.submatrix (fun j : {j // j ≠ i} => j.1) id).det ≠ 0 ↔ leverage X i < 1 := by
  rw [(lev_loo_moments X 0 i).1, lev_det_loo X hX i]
  have hle := ((eq_1_2_21 X hX).1 i).2
  constructor
  · intro h
    refine lt_of_le_of_ne hle fun he => h ?_
    rw [he, sub_self, mul_zero]
  · intro h
    exact mul_ne_zero hX (sub_ne_zero.mpr (ne_of_gt h))

/-- Hansen, **Theorem 3.7** (p. 83), corrected with the hypothesis `hᵢᵢ < 1` (equivalently,
`X₍₋ᵢ₎` has full rank, `lev_loo_rank_iff`): the leave-one-out estimator and prediction error are
`β̂₍₋ᵢ₎ = β̂ − (X'X)⁻¹Xᵢẽᵢ` (3.43) and `ẽᵢ = (1 − hᵢᵢ)⁻¹êᵢ` (3.44). The core is Hayashi's
(1.2.19) (`eq_1_2_19`). -/
theorem theorem_3_7 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    looCoef X y i = olsCoef X y - looResid X y i • ((Xᵀ * X)⁻¹ *ᵥ X i) ∧
      looResid X y i = (1 - leverage X i)⁻¹ * olsResid X y i := by
  have hd := eq_1_2_19 X hX y i hi.ne
  have h1 : looCoef X y i = olsCoef X y -
      ((1 - leverage X i)⁻¹ * olsResid X y i) • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
    rw [sub_eq_iff_eq_add] at hd
    rw [looCoef, hd, neg_smul, neg_add_eq_sub]
  have h2 : looResid X y i = (1 - leverage X i)⁻¹ * olsResid X y i := by
    have hq : (1 - leverage X i) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
    have hl : X i ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) = leverage X i := rfl
    rw [looResid, h1, dotProduct_sub, dotProduct_smul, smul_eq_mul, hl]
    have he : olsResid X y i = y i - X i ⬝ᵥ olsCoef X y := rfl
    rw [he]
    field_simp
    ring
  refine ⟨?_, h2⟩
  rw [h1, h2]

/-- Hansen, Theorem 3.7 (p. 83), printed without the hypothesis `hᵢᵢ < 1`: false. With
`X = I₂` (rank 2) and `i = 0`, `h₀₀ = 1` (a dummy equal to one for observation `0` only, p. 82),
`X₍₋₀₎'X₍₋₀₎` is singular, and for every `Y` the leave-one-out least squares problem has two
minimisers `b`, `b'` whose predictions `X₀'b ≠ X₀'b'` differ: `β̂₍₋₀₎`, `Ỹ₀` and `ẽ₀` are not
determined, so (3.43)–(3.44) cannot hold as stated. -/
theorem theorem_3_7_printed_false :
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    (Xᵀ * X).det ≠ 0 ∧ leverage X 0 = 1 ∧
      ((X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id)ᵀ *
        X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id).det = 0 ∧
      ∀ y : Fin 2 → ℝ, ∃ b b' : Fin 2 → ℝ,
        (∀ β, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) b ≤
          ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) β) ∧
        (∀ β, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) b' ≤
          ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id) (fun j => y j.1) β) ∧
        X 0 ⬝ᵥ b ≠ X 0 ⬝ᵥ b' := by
  intro X
  have hX : (Xᵀ * X).det ≠ 0 := by simp [X]
  have hlev : leverage X 0 = 1 := by simp [X, leverage]
  refine ⟨hX, hlev, ?_, fun y => ?_⟩
  · rw [(lev_loo_moments X 0 0).1, lev_det_loo X hX 0, hlev, sub_self, mul_zero]
  · have hz : ∀ c : ℝ, ssr (X.submatrix (fun j : {j : Fin 2 // j ≠ 0} => j.1) id)
        (fun j => y j.1) ![c, y 1] = 0 := by
      intro c
      simp only [ssr, dotProduct]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨j, hj⟩ := j
      fin_cases j
      · exact absurd rfl hj
      · simp [X, mulVec, dotProduct, Matrix.one_apply]
    refine ⟨![0, y 1], ![1, y 1], fun β => ?_, fun β => ?_, ?_⟩
    · rw [hz]; exact alg_dot_self_nonneg _
    · rw [hz]; exact alg_dot_self_nonneg _
    · simp [X, dotProduct]

/-- Hansen, (3.45), p. 84: with `M* = (Iₙ − diag{h₁₁, …, hₙₙ})⁻¹ = diag{(1 − hᵢᵢ)⁻¹}`, the
prediction errors are `ẽ = M*ê` (when every `hᵢᵢ < 1`). -/
theorem eq_3_45 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    (1 - diagonal (leverage X))⁻¹ = diagonal (fun i => (1 - leverage X i)⁻¹) ∧
      (fun i => looResid X y i) = diagonal (fun i => (1 - leverage X i)⁻¹) *ᵥ olsResid X y := by
  constructor
  · refine Matrix.inv_eq_right_inv ?_
    rw [← diagonal_one, diagonal_sub, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hlt i)))
  · funext i
    rw [mulVec_diagonal, (theorem_3_7 X hX y i (hlt i)).2]

/-- Hansen, (3.46), p. 84: the sample mean squared prediction error `σ̃² = n⁻¹ Σ ẽᵢ²`. -/
noncomputable def looSigma2 [DecidableEq n] (X : Matrix n k ℝ) (y : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, looResid X y i ^ 2

/-- Hansen, (3.46), p. 84: `σ̃² = n⁻¹ Σ ẽᵢ² = n⁻¹ Σ (1 − hᵢᵢ)⁻²êᵢ²` (when every `hᵢᵢ < 1`). -/
theorem eq_3_46 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    looSigma2 X y =
      (Fintype.card n : ℝ)⁻¹ * ∑ i, ((1 - leverage X i) ^ 2)⁻¹ * olsResid X y i ^ 2 := by
  rw [looSigma2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(theorem_3_7 X hX y i (hlt i)).2, mul_pow, inv_pow]

/-! ### §3.21 Influential observations -/

/-- Hansen, (3.48), p. 84: `β̂ − β̂₍₋ᵢ₎ = (X'X)⁻¹Xᵢẽᵢ`. -/
theorem eq_3_48 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (i : n)
    (hi : leverage X i < 1) :
    olsCoef X y - looCoef X y i = looResid X y i • ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  rw [(theorem_3_7 X hX y i hi).1, sub_sub_cancel]

/-- Hansen, p. 85: `Ŷᵢ − Ỹᵢ = Xᵢ'β̂ − Xᵢ'β̂₍₋ᵢ₎ = Xᵢ'(X'X)⁻¹Xᵢẽᵢ = hᵢᵢẽᵢ`. -/
theorem lev_fitted_sub_loo [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (i : n) (hi : leverage X i < 1) :
    fitted X y i - X i ⬝ᵥ looCoef X y i = leverage X i * looResid X y i := by
  have h : fitted X y i = X i ⬝ᵥ olsCoef X y := rfl
  rw [h, ← dotProduct_sub, eq_3_48 X hX y i hi, dotProduct_smul, smul_eq_mul, leverage, mul_comm]

/-- Hansen, p. 86: `Influence = maxᵢ |Ŷᵢ − Ỹᵢ| = maxᵢ |hᵢᵢẽᵢ|` (when every `hᵢᵢ < 1`). -/
theorem lev_influence [DecidableEq n] [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (hlt : ∀ i, leverage X i < 1) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => |fitted X y i - X i ⬝ᵥ looCoef X y i|) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |leverage X i * looResid X y i|) := by
  congr 1
  funext i
  rw [lev_fitted_sub_loo X hX y i (hlt i)]

/-! ### §3.23 Numerical computation -/

/-- Hansen, (3.50)–(3.51), p. 87: with `A = X'X`, `c = X'Y`, solving `Aβ̂ = c` and computing
`β̂ = A⁻¹c` are algebraically identical (F1's `linsys_unique`). -/
theorem eq_3_50_3_51 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (b : k → ℝ) :
    (Xᵀ * X) *ᵥ b = Xᵀ *ᵥ y ↔ b = olsCoef X y :=
  linsys_unique (Xᵀ * X) hX b (Xᵀ *ᵥ y)

/-! ### §3.24 Collinearity errors -/

/-- Hansen, §3.24, p. 88: `X'X` is singular exactly when the regressors are linearly dependent,
`Xc = 0` for some `c ≠ 0` (Hayashi's `alg_gram_det_ne_zero_iff`). -/
theorem lev_collinear_iff (X : Matrix n k ℝ) :
    (Xᵀ * X).det = 0 ↔ ∃ c : k → ℝ, c ≠ 0 ∧ X *ᵥ c = 0 := by
  rw [← not_iff_not, not_exists, ← ne_eq, alg_gram_det_ne_zero_iff]
  exact forall_congr' fun c => by tauto

/-- Hansen, §3.24, p. 88, case 1 (the same regressor twice): two equal columns make `X'X`
singular. -/
theorem lev_collinear_repeated (X : Matrix n k ℝ) (j j' : k) (hjj : j ≠ j')
    (h : ∀ i, X i j = X i j') : (Xᵀ * X).det = 0 := by
  rw [lev_collinear_iff]
  refine ⟨Pi.single j 1 - Pi.single j' 1, fun h0 => ?_, ?_⟩
  · have := congrFun h0 j
    simp [hjj] at this
  · ext i
    rw [mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    simp [mulVec, dotProduct, Pi.single_apply, h]

omit [Fintype n] in
/-- Hansen, §3.24, p. 88, case 3: a dummy variable equals its square, so including both repeats a
regressor. -/
theorem lev_dummy_sq (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) : (fun i => d i ^ 2) = d := by
  funext i
  rcases hd i with h | h <;> simp [h]

/-- Hansen, §3.24, p. 88, cases 4–5: a regressor that is identically zero (a dummy with no
variation in the sub-sample, or an empty interaction) makes `X'X` singular. -/
theorem lev_collinear_zero_col (X : Matrix n k ℝ) (j : k) (h : ∀ i, X i j = 0) :
    (Xᵀ * X).det = 0 := by
  rw [lev_collinear_iff]
  refine ⟨Pi.single j 1, fun h0 => by simpa using congrFun h0 j, ?_⟩
  ext i
  simp [mulVec, dotProduct, Pi.single_apply, h]

/-- Hansen, §3.24, p. 88, case 6: with more regressors than observations, `X'X` is singular. -/
theorem lev_collinear_wide (X : Matrix n k ℝ) (h : Fintype.card n < Fintype.card k) :
    (Xᵀ * X).det = 0 := by
  by_contra hX
  have := (idem_gram_det_ne_zero_iff X).mp hX
  have := X.rank_le_card_height
  omega

end Hansen.LeastSquaresAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises of Chapter 3

Hansen, *Econometrics* (2022), §3.26, Exercises 3.1–3.25, pp. 93–96 (the analytic parts).

Exercises 3.24–3.26 are empirical; their analytic content is covered by Theorem 3.5
(`exercise_3_24`) and the normal equations (`exercise_3_25`). Where an exercise asks a question
("Under what condition…?", "Is equality possible?", "For which observations…?") the answer is
stated as an `↔`. Exercise 3.22 is answered "No" with a counterexample (`exercise_3_22`).

Exercise 3.18: `β̂₍₋ᵢ₎ = β̂` iff `êᵢ = 0` or `Xᵢ = 0` (the second case, a zero regressor row, is
easily overlooked). Exercise 3.21: `β̃₁ = β̂₁` and `β̃₂ = β̂₂` iff `Σ X₁ᵢX₂ᵢ = 0` or `β̂ = 0`.
-/

namespace Hansen.LeastSquaresAlgebra

open Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra

variable {n k k₁ k₂ : Type*} [Fintype n] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 3.1, p. 93: the moment equations `n⁻¹ Σ (Yᵢ − m) = 0` and
`n⁻¹ Σ ((Yᵢ − m)² − s) = 0` have the unique solution `m = Ȳ`, `s = n⁻¹ Σ (Yᵢ − Ȳ)²`: the sample
mean and the (moment) sample variance. -/
theorem exercise_3_1 [Nonempty n] (y : n → ℝ) (m s : ℝ) :
    ((Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m) = 0 ∧
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ((y i - m) ^ 2 - s) = 0) ↔
      m = sampleMean y ∧ s = (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - sampleMean y) ^ 2 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m) = 0 ↔ m = sampleMean y := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sampleMean,
      mul_eq_zero, inv_eq_zero, eq_div_iff hn]
    constructor
    · rintro (h | h)
      · exact absurd h hn
      · linarith
    · intro h; right; linarith
  have hs : ∀ m', (Fintype.card n : ℝ)⁻¹ * ∑ i, ((y i - m') ^ 2 - s) = 0 ↔
      s = (Fintype.card n : ℝ)⁻¹ * ∑ i, (y i - m') ^ 2 := by
    intro m'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hn, one_mul, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨h1, h2⟩
    have hm' := hm.mp h1
    subst hm'
    exact ⟨rfl, (hs _).mp h2⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨hm.mpr rfl, (hs _).mpr h2⟩

/-- Hansen, Exercise 3.2, p. 93: with `Z = XC`, `C` nonsingular, the regression of `Y` on `Z` has
coefficients `β̃ = C⁻¹β̂` and the same residuals and fitted values as the regression on `X`
(Hayashi's `alg_ols_mul_right`). -/
theorem exercise_3_2 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix k k ℝ)
    (hC : C.det ≠ 0) (y : n → ℝ) :
    olsCoef (X * C) y = C⁻¹ *ᵥ olsCoef X y ∧ olsResid (X * C) y = olsResid X y ∧
      fitted (X * C) y = fitted X y := by
  obtain ⟨h1, h2⟩ := alg_ols_mul_right X hX C hC y
  refine ⟨h1, h2, ?_⟩
  have e : ∀ Z : Matrix n k ℝ, fitted Z y = y - olsResid Z y := fun Z => by
    rw [olsResid, fitted, sub_sub_cancel]
  rw [e, e, h2]

/-- Hansen, Exercise 3.3, p. 94: `X'ê = 0`. -/
theorem exercise_3_3 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    Xᵀ *ᵥ olsResid X y = 0 :=
  (eq_1_2_3 X hX y).2

/-- Hansen, Exercise 3.4, p. 94: for `X = [X₁ X₂]`, `X₂'ê = 0` (and `X₁'ê = 0`). -/
theorem exercise_3_4 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    X₂ᵀ *ᵥ olsResid (fromCols X₁ X₂) y = 0 ∧ X₁ᵀ *ᵥ olsResid (fromCols X₁ X₂) y = 0 := by
  have h := (eq_1_2_3 _ hX y).2
  rw [fwl_transpose_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at h
  exact ⟨h.2, h.1⟩

/-- Hansen, Exercise 3.5, p. 94: regressing the residuals `ê` on `X` gives the coefficient `0`. -/
theorem exercise_3_5 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X (olsResid X y) = 0 := by
  rw [olsCoef, (eq_1_2_3 X hX y).2, mulVec_zero]

/-- Hansen, Exercise 3.6, p. 94: regressing `Ŷ = X(X'X)⁻¹X'Y` on `X` gives `β̂`. -/
theorem exercise_3_6 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) :
    olsCoef X (fitted X y) = olsCoef X y := by
  have h := (alg_ols_add_mulVec X hX 0 (olsCoef X y)).1
  rw [zero_add] at h
  rw [fitted, h, olsCoef, mulVec_zero, mulVec_zero, zero_add]

/-- Hansen, Exercise 3.7, p. 94: if `X = [X₁ X₂]` then `PX₁ = X₁` and `MX₁ = 0`. -/
theorem exercise_3_7 [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) :
    projMat (fromCols X₁ X₂) * X₁ = X₁ ∧ annMat (fromCols X₁ X₂) * X₁ = 0 := by
  have hX₁ : X₁ = fromCols X₁ X₂ * fromRows (1 : Matrix k₁ k₁ ℝ) 0 := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hP := (res_projMat_mul_range _ hX (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ))).2
  have hM := (eq_3_21 _ hX (fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ))).2.1
  rw [← hX₁] at hP hM
  exact ⟨hP, hM⟩

/-- Hansen, Exercise 3.8, p. 94: `MM = M` (F1's `idem_annMat_idempotent`). -/
theorem exercise_3_8 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    annMat X * annMat X = annMat X :=
  idem_annMat_idempotent X hX

/-- Hansen, Exercise 3.9, p. 94: `tr M = n − k` (F1's `idem_trace_annMat`). -/
theorem exercise_3_9 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) :
    (annMat X).trace = Fintype.card n - Fintype.card k :=
  idem_trace_annMat X hX

/-- Hansen, Exercise 3.10, p. 94: if `X = [X₁ X₂]` and `X₁'X₂ = 0` then `P = P₁ + P₂`. -/
theorem exercise_3_10 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (h12 : X₁ᵀ * X₂ = 0) :
    projMat (fromCols X₁ X₂) = projMat X₁ + projMat X₂ := by
  obtain ⟨h₁, h₂⟩ := prt_gram_blocks X₁ X₂ hX
  set X := fromCols X₁ X₂
  set P := projMat X
  set Q := projMat X₁ + projMat X₂
  have h21 : X₂ᵀ * X₁ = 0 := by rw [← transpose_transpose (X₂ᵀ * X₁), transpose_mul,
    transpose_transpose, h12, transpose_zero]
  have hQ : Q = X * fromRows ((X₁ᵀ * X₁)⁻¹ * X₁ᵀ) ((X₂ᵀ * X₂)⁻¹ * X₂ᵀ) := by
    rw [fromCols_mul_fromRows]
    simp only [Q, projMat, Matrix.mul_assoc]
  have hQX : Q * X = X := by
    simp only [Q, X, mul_fromCols, Matrix.add_mul]
    rw [idem_projMat_mul_self X₁ h₁, idem_projMat_mul_self X₂ h₂]
    simp only [projMat, Matrix.mul_assoc, h12, h21, Matrix.mul_zero]
    ext i (j | j) <;> simp
  have hPQ : P * Q = Q := by rw [hQ, ← Matrix.mul_assoc, idem_projMat_mul_self X hX]
  have hQP : Q * P = P := by simp only [P, projMat, ← Matrix.mul_assoc, hQX]
  have hQt : Qᵀ = Q := by
    simp only [Q, transpose_add, idem_projMat_transpose]
  calc P = Pᵀ := (idem_projMat_transpose X).symm
    _ = (Q * P)ᵀ := by rw [hQP]
    _ = P * Q := by rw [transpose_mul, idem_projMat_transpose, hQt]
    _ = Q := hPQ

/-- Hansen, Exercise 3.11, p. 94: when `X` contains a constant, `n⁻¹ Σ Ŷᵢ = Ȳ`. -/
theorem exercise_3_11 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, fitted X y i = sampleMean y := by
  have hs := alg_sum_resid_eq_zero X hX y hc
  have : ∑ i, fitted X y i = ∑ i, y i := by
    have h : ∀ i, fitted X y i = y i - olsResid X y i := fun i => by
      simp [olsResid, fitted]
    simp only [h, Finset.sum_sub_distrib, hs, sub_zero]
  rw [this, sampleMean, div_eq_inv_mul]

/-! ### Exercises 3.12–3.13: dummy variables -/

/-- The regressors `[1ₙ D₁ D₂]` of (3.52), with `D₂ = 1 − D₁`. -/
def ex312X52 (d : n → ℝ) : Matrix n (Fin 3) ℝ := Matrix.of fun i j => ![1, d i, 1 - d i] j

/-- The regressors `[D₁ D₂]` of (3.53). -/
def ex312X53 (d : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![d i, 1 - d i] j

/-- The regressors `[1ₙ D₁]` of (3.54). -/
def ex312X54 (d : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![1, d i] j

/-- The reparametrisation `[D₁ D₂] = [1ₙ D₁] C`. -/
def ex312C : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -1]

/-- `[D₁ D₂]` has full rank when both groups are non-empty. -/
theorem ex312_det53 (d : n → ℝ) (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) :
    ((ex312X53 d)ᵀ * ex312X53 d).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro c hc
  obtain ⟨i, hi⟩ := h1
  obtain ⟨l, hl⟩ := h0
  have a : c 0 = 0 := by
    simpa [ex312X53, mulVec, dotProduct, Fin.sum_univ_two, hi] using congrFun hc i
  have b : c 1 = 0 := by
    simpa [ex312X53, mulVec, dotProduct, Fin.sum_univ_two, hl] using congrFun hc l
  funext j; fin_cases j
  · exact a
  · exact b

/-- `[1ₙ D₁]` has full rank when both groups are non-empty. -/
theorem ex312_det54 (d : n → ℝ) (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) :
    ((ex312X54 d)ᵀ * ex312X54 d).det ≠ 0 := by
  rw [alg_gram_det_ne_zero_iff]
  intro c hc
  obtain ⟨i, hi⟩ := h1
  obtain ⟨l, hl⟩ := h0
  have b : c 0 = 0 := by
    simpa [ex312X54, mulVec, dotProduct, Fin.sum_univ_two, hl] using congrFun hc l
  have a : c 0 + c 1 = 0 := by
    simpa [ex312X54, mulVec, dotProduct, Fin.sum_univ_two, hi] using congrFun hc i
  funext j; fin_cases j
  · exact b
  · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]; linarith

/-- Hansen, Exercise 3.12, p. 94: (3.52) cannot be estimated by OLS — the regressors
`[1ₙ D₁ D₂]` are collinear (`D₁ + D₂ = 1ₙ`), so `X'X` is singular; (a) (3.53) and (3.54) are
reparametrisations of each other, `[D₁ D₂] = [1ₙ D₁]C`, with the same residuals and
`μ̂ = α̂₂`, `φ̂ = α̂₁ − α̂₂` (neither is more general); (b) `1ₙ'D₁ = n₁`, `1ₙ'D₂ = n₂`. -/
theorem exercise_3_12 (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) (h1 : ∃ i, d i = 1)
    (h0 : ∃ i, d i = 0) (y : n → ℝ) :
    ((ex312X52 d)ᵀ * ex312X52 d).det = 0 ∧
      (ex312X54 d * ex312C = ex312X53 d ∧
        olsCoef (ex312X54 d) y =
          ![olsCoef (ex312X53 d) y 1, olsCoef (ex312X53 d) y 0 - olsCoef (ex312X53 d) y 1] ∧
        olsResid (ex312X53 d) y = olsResid (ex312X54 d) y) ∧
      (∑ i, d i = ((Finset.univ.filter fun i => d i = 1).card : ℝ) ∧
        ∑ i, (1 - d i) = ((Finset.univ.filter fun i => d i = 0).card : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lev_collinear_iff]
    refine ⟨![1, -1, -1], fun h => by simpa using congrFun h 0, ?_⟩
    ext i
    simp [ex312X52, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hXC : ex312X54 d * ex312C = ex312X53 d := by
      ext i j
      fin_cases j <;> simp [ex312X54, ex312X53, ex312C, mul_apply, Fin.sum_univ_two]
      ring
    have hC : ex312C.det ≠ 0 := by simp [ex312C, det_fin_two]
    obtain ⟨hb, hr⟩ := alg_ols_mul_right (ex312X54 d) (ex312_det54 d h1 h0) ex312C hC y
    rw [hXC] at hb hr
    refine ⟨hXC, ?_, hr⟩
    have hu : IsUnit ex312C.det := isUnit_iff_ne_zero.mpr hC
    have : olsCoef (ex312X54 d) y = ex312C *ᵥ olsCoef (ex312X53 d) y := by
      rw [hb, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    rw [this]
    ext j
    fin_cases j <;> simp [ex312C, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · constructor
    · rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hd i with h | h <;> simp [h]
    · rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hd i with h | h <;> simp [h]

/-- The group means: `Ȳ₁ = Σ D₁ᵢYᵢ / Σ D₁ᵢ` (men) and `Ȳ₂ = Σ D₂ᵢYᵢ / Σ D₂ᵢ` (women). -/
noncomputable def groupMeans (d v : n → ℝ) : Fin 2 → ℝ :=
  ![(∑ i, d i * v i) / ∑ i, d i, (∑ i, (1 - d i) * v i) / ∑ i, (1 - d i)]

/-- The within-group demeaned variable `v − D₁v̄₁ − D₂v̄₂`. -/
noncomputable def groupDemean (d v : n → ℝ) : n → ℝ :=
  fun i => v i - d i * groupMeans d v 0 - (1 - d i) * groupMeans d v 1

/-- Hansen, Exercise 3.13(a), p. 94: in the regression of `Y` on `[D₁ D₂]`, `γ̂₁ = Ȳ₁` and
`γ̂₂ = Ȳ₂`, the group sample means; consequently the residuals are the within-group demeaned
values `Y − D₁Ȳ₁ − D₂Ȳ₂`. -/
theorem exercise_3_13_a (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) (h1 : ∃ i, d i = 1)
    (h0 : ∃ i, d i = 0) (y : n → ℝ) :
    olsCoef (ex312X53 d) y = groupMeans d y ∧ olsResid (ex312X53 d) y = groupDemean d y := by
  have hdd : ∀ i, d i * d i = d i := fun i => by rcases hd i with h | h <;> simp [h]
  have hd01 : ∀ i, d i * (1 - d i) = 0 := fun i => by rcases hd i with h | h <;> simp [h]
  have hd10 : ∀ i, (1 - d i) * d i = 0 := fun i => by rcases hd i with h | h <;> simp [h]
  have hd11 : ∀ i, (1 - d i) * (1 - d i) = 1 - d i := fun i => by
    rcases hd i with h | h <;> simp [h]
  have hpos : 0 < ∑ i, d i := by
    obtain ⟨i, hi⟩ := h1
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ d j := fun j _ => by rcases hd j with h | h <;> simp [h]
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [hi] at this; linarith
  have hpos' : 0 < ∑ i, (1 - d i) := by
    obtain ⟨i, hi⟩ := h0
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ 1 - d j := fun j _ => by
      rcases hd j with h | h <;> simp [h]
    have := Finset.single_le_sum hnn (Finset.mem_univ i)
    rw [hi] at this; linarith
  have hne : (Fintype.card n : ℝ) - ∑ i, d i ≠ 0 := by
    have : ∑ i, (1 - d i) = (Fintype.card n : ℝ) - ∑ i, d i := by
      simp [Finset.sum_sub_distrib]
    linarith
  have hG : (ex312X53 d)ᵀ * ex312X53 d = !![∑ i, d i, 0; 0, ∑ i, (1 - d i)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [ex312X53, mul_apply, hdd, hd01, hd10, hd11]
  have hc : olsCoef (ex312X53 d) y = groupMeans d y := by
    refine (alg_normal_eq_unique _ (ex312_det53 d h1 h0) y ?_).symm
    rw [hG]
    ext j
    fin_cases j <;> simp [groupMeans, mulVec, dotProduct, ex312X53, Fin.sum_univ_two] <;>
      field_simp
  refine ⟨hc, ?_⟩
  rw [olsResid, hc]
  ext i
  simp [groupDemean, mulVec, dotProduct, ex312X53, Fin.sum_univ_two]
  ring

/-- Hansen, Exercise 3.13(b)–(c), pp. 94–95: (b) `Y* = Y − D₁Ȳ₁ − D₂Ȳ₂` and
`X* = X − D₁X̄₁' − D₂X̄₂'` are the residuals of the regressions of `Y` and of the columns of `X`
on the group dummies (within-group demeaning), `Y* = M_D Y`, `X* = M_D X`; (c) hence, by
Frisch–Waugh–Lovell, `β̃ = β̂`: the regression of `Y*` on `X*` reproduces the slope
coefficients of the regression of `Y` on `[D₁ D₂ X]`. -/
theorem exercise_3_13_bc [DecidableEq n] (d : n → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1)
    (h1 : ∃ i, d i = 1) (h0 : ∃ i, d i = 0) (X : Matrix n k ℝ)
    (hX : ((fromCols (ex312X53 d) X)ᵀ * fromCols (ex312X53 d) X).det ≠ 0) (y : n → ℝ) :
    annMat (ex312X53 d) *ᵥ y = groupDemean d y ∧
      annMat (ex312X53 d) * X = Matrix.of (fun i j => groupDemean d (fun l => X l j) i) ∧
      (fun j => olsCoef (fromCols (ex312X53 d) X) y (Sum.inr j)) =
        olsCoef (Matrix.of fun i j => groupDemean d (fun l => X l j) i) (groupDemean d y) := by
  have h53 := ex312_det53 d h1 h0
  have hY : annMat (ex312X53 d) *ᵥ y = groupDemean d y := by
    rw [← (alg_resid_eq_ann _ y).1, (exercise_3_13_a d hd h1 h0 y).2]
  have hXs : annMat (ex312X53 d) * X = Matrix.of (fun i j => groupDemean d (fun l => X l j) i) := by
    ext i j
    have := congrFun ((alg_resid_eq_ann (ex312X53 d) (fun l => X l j)).1.symm.trans
      (exercise_3_13_a d hd h1 h0 (fun l => X l j)).2) i
    rw [of_apply, ← this]
    rfl
  refine ⟨hY, hXs, ?_⟩
  rw [(fwl _ X h53 hX y).1, hY, hXs]

/-! ### Exercise 3.14: recursive least squares -/

/-- Hansen, Exercise 3.14, p. 95: adding the observation `(Yₙ₊₁, Xₙ₊₁)` to a sample with `X'X`
nonsingular updates the estimate by
`β̂ₙ₊₁ = β̂ₙ + (1 + Xₙ₊₁'(Xₙ'Xₙ)⁻¹Xₙ₊₁)⁻¹(Xₙ'Xₙ)⁻¹Xₙ₊₁(Yₙ₊₁ − Xₙ₊₁'β̂ₙ)` (Sherman–Morrison,
F1's `basic_sherman_morrison`). The enlarged sample is indexed by `Option n`, `none` being the
new observation. -/
theorem exercise_3_14 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (x : k → ℝ)
    (yn : ℝ) :
    olsCoef (Matrix.of fun o : Option n => o.elim x fun j => X j) (fun o => o.elim yn y) =
      olsCoef X y + ((1 + x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x))⁻¹ * (yn - x ⬝ᵥ olsCoef X y)) •
        ((Xᵀ * X)⁻¹ *ᵥ x) := by
  set Xa : Matrix (Option n) k ℝ := Matrix.of fun o : Option n => o.elim x fun j => X j
  set ya : Option n → ℝ := fun o => o.elim yn y
  have hA : Xaᵀ * Xa = Xᵀ * X + vecMulVec x x := by
    rw [(eq_1_2_6 Xa ya).1, (eq_1_2_6 X y).1, Fintype.sum_option, add_comm]
    rfl
  have hc : Xaᵀ *ᵥ ya = Xᵀ *ᵥ y + yn • x := by
    rw [(eq_1_2_6 Xa ya).2, (eq_1_2_6 X y).2, Fintype.sum_option, add_comm]
    rfl
  have hq : 0 < 1 + x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x) := by
    have hpd : (Xᵀ * X)⁻¹.PosSemidef := ((alg_gram_posDef_iff X).mpr hX).posSemidef.inv
    have := hpd.dotProduct_mulVec_nonneg x
    rw [star_trivial] at this
    linarith
  have key : ∀ v : k → ℝ, ((Xᵀ * X)⁻¹ * vecMulVec x x * (Xᵀ * X)⁻¹) *ᵥ v =
      (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • ((Xᵀ * X)⁻¹ *ᵥ x) := by
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec,
      show MulOpposite.op (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • x = (x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ v)) • x by
        ext i; simp [mul_comm], mulVec_smul]
  rw [olsCoef, hA, hc, basic_sherman_morrison (Xᵀ * X) hX x hq.ne', sub_mulVec, smul_mulVec, key,
    mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hb : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y) = olsCoef X y := rfl
  rw [hb]
  set p := x ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ x)
  have hq' : 1 + p ≠ 0 := hq.ne'
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-! ### Exercises 3.15–3.16: R² -/

/-- Hansen, Exercise 3.15, p. 95: the sample correlation
`Σ (uᵢ − ū)(vᵢ − v̄) / √(Σ (uᵢ − ū)² Σ (vᵢ − v̄)²)`. -/
noncomputable def sampleCorr (u v : n → ℝ) : ℝ :=
  (∑ i, (u i - sampleMean u) * (v i - sampleMean v)) /
    Real.sqrt ((∑ i, (u i - sampleMean u) ^ 2) * ∑ i, (v i - sampleMean v) ^ 2)

/-- Hansen, Exercise 3.15, p. 95: when `X` contains a constant, `R²` is the square of the sample
correlation between `Y` and `Ŷ`. -/
theorem exercise_3_15 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) (hy : 0 < tss y) :
    rsq X y = sampleCorr y (fitted X y) ^ 2 := by
  have hmean : sampleMean (fitted X y) = sampleMean y := by
    rw [sampleMean, ← exercise_3_11 X hX y hc, div_eq_inv_mul]
  set S := ∑ i, (fitted X y i - sampleMean y) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have horth := (res_anova_centred X hX y hc).1
  have hnum : ∑ i, (y i - sampleMean y) * (fitted X y i - sampleMean y) = S := by
    have hsplit : ∀ i, y i - sampleMean y =
        (fitted X y i - sampleMean y) + olsResid X y i := fun i => by
      simp [olsResid, fitted]
    simp only [hsplit, add_mul, Finset.sum_add_distrib]
    simp only [dotProduct, Pi.sub_apply] at horth
    rw [show ∑ i, olsResid X y i * (fitted X y i - sampleMean y) = 0 by
      rw [← horth]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
    simp [S, sq]
  have hr := (alg_rsq_bounds X hX y hc hy).1
  rw [sampleCorr, hmean, hnum, hr]
  change S / tss y = (S / Real.sqrt (tss y * S)) ^ 2
  rw [div_pow, Real.sq_sqrt (mul_nonneg hy.le hS)]
  rcases hS.eq_or_lt with h | h
  · rw [← h]; simp
  · field_simp

/-- Hansen, Exercise 3.16, p. 95: adding regressors cannot lower `R²`: with `R₁²` from the
regression on `X₁` and `R₂²` from the regression on `[X₁ X₂]`, `R₂² ≥ R₁²`, with equality exactly
when `β̂₂ = 0`. -/
theorem exercise_3_16 [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) (hy : 0 < tss y) :
    rsq X₁ y ≤ rsq (fromCols X₁ X₂) y ∧
      (rsq X₁ y = rsq (fromCols X₁ X₂) y ↔
        (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = 0) := by
  obtain ⟨h₁, -⟩ := prt_gram_blocks X₁ X₂ hX
  set X := fromCols X₁ X₂
  set b := olsCoef X y
  have hsse1 : olsResid X₁ y ⬝ᵥ olsResid X₁ y = ssr X y (Sum.elim (olsCoef X₁ y) 0) := by
    rw [ssr, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
    rfl
  have hsse : olsResid X y ⬝ᵥ olsResid X y = ssr X y b := rfl
  have hle : ssr X y b ≤ ssr X y (Sum.elim (olsCoef X₁ y) 0) := (eq_1_2_1 X hX y _).2
  constructor
  · rw [rsq, rsq, hsse1, hsse]
    have := div_le_div_of_nonneg_right hle hy.le
    linarith
  · rw [rsq, rsq, hsse1, hsse]
    constructor
    · intro h
      have he : ssr X y (Sum.elim (olsCoef X₁ y) 0) = ssr X y b := by
        field_simp at h; linarith
      have := alg_ols_unique_min X hX y _ he.le
      funext j
      have := congrFun this (Sum.inr j)
      simpa using this.symm
    · intro h2
      have hb : b = Sum.elim (fun j => b (Sum.inl j)) 0 := by
        funext j
        cases j with
        | inl j => rfl
        | inr j => exact congrFun h2 j
      have hfit : X *ᵥ b = X₁ *ᵥ fun j => b (Sum.inl j) := by
        conv_lhs => rw [hb]
        rw [fromCols_mulVec_sumElim, mulVec_zero, add_zero]
      have hres : olsResid X y = y - X₁ *ᵥ fun j => b (Sum.inl j) := by
        rw [olsResid, ← hfit]
      have hn1 : X₁ᵀ *ᵥ (y - X₁ *ᵥ fun j => b (Sum.inl j)) = 0 := by
        rw [← hres]; exact (exercise_3_4 X₁ X₂ hX y).2
      have hb1 := alg_normal_eq_unique' X₁ h₁ y hn1
      have : ssr X y b = ssr X y (Sum.elim (olsCoef X₁ y) 0) := by
        rw [← hb1]
        conv_lhs => rw [hb]
      rw [this]

/-! ### Exercises 3.17–3.20: leave-one-out -/

/-- Hansen, Exercise 3.17, p. 95: when every `hᵢᵢ < 1`, `σ̃² ≥ σ̂²` ((3.46) against (3.26)), with
equality exactly when `êᵢ = 0` for every observation with `hᵢᵢ > 0`. -/
theorem exercise_3_17 [DecidableEq n] [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0)
    (y : n → ℝ) (hlt : ∀ i, leverage X i < 1) :
    sigmaHat2 X y ≤ looSigma2 X y ∧
      (sigmaHat2 X y = looSigma2 X y ↔ ∀ i, leverage X i = 0 ∨ olsResid X y i = 0) := by
  have h0 : ∀ i, 0 ≤ leverage X i := fun i => ((eq_1_2_21 X hX).1 i).1
  have hn : (0 : ℝ) < (Fintype.card n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hdiff : looSigma2 X y - sigmaHat2 X y = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 := by
    rw [eq_3_46 X hX y hlt, res_sigmaHat2_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i, 0 ≤ (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 := by
    intro i
    have hp : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    have hle : (1 - leverage X i) ^ 2 ≤ 1 := by nlinarith [h0 i, hlt i]
    have : 1 ≤ ((1 - leverage X i) ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.mpr hle
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hsum : 0 ≤ ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 :=
    Finset.sum_nonneg fun i _ => hterm i
  refine ⟨by nlinarith [mul_nonneg hn.le hsum], ?_⟩
  have hzero : ∀ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 ↔
      leverage X i = 0 ∨ olsResid X y i = 0 := by
    intro i
    have hp : 0 < 1 - leverage X i := sub_pos.mpr (hlt i)
    rw [mul_eq_zero, sub_eq_zero, inv_eq_one, sq_eq_zero_iff]
    constructor
    · rintro (h | h)
      · left
        have : 1 - leverage X i = 1 := by nlinarith [h]
        linarith
      · exact Or.inr h
    · rintro (h | h)
      · left; rw [h]; norm_num
      · exact Or.inr h
  constructor
  · intro h
    have h' : ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 := by
      have : (Fintype.card n : ℝ)⁻¹ *
          ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 := by
        rw [← hdiff, h, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hn.ne'
    intro i
    exact (hzero i).mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp h' i
      (Finset.mem_univ i))
  · intro h
    have h' : ∑ i, (((1 - leverage X i) ^ 2)⁻¹ - 1) * olsResid X y i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => (hzero i).mpr (h i)
    have := hdiff
    rw [h', mul_zero, sub_eq_zero] at this
    exact this.symm

/-- Hansen, Exercise 3.18, p. 95: when `hᵢᵢ < 1`, `β̂₍₋ᵢ₎ = β̂` exactly when `êᵢ = 0` (equivalently
`ẽᵢ = 0`) or the regressor row `Xᵢ` is zero. -/
theorem exercise_3_18 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    (looCoef X y i = olsCoef X y ↔ olsResid X y i = 0 ∨ X i = 0) ∧
      (olsResid X y i = 0 ↔ looResid X y i = 0) := by
  have hq : (1 - leverage X i)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hi))
  have he : olsResid X y i = 0 ↔ looResid X y i = 0 := by
    rw [(theorem_3_7 X hX y i hi).2, mul_eq_zero, or_iff_right hq]
  refine ⟨?_, he⟩
  rw [(theorem_3_7 X hX y i hi).1, sub_eq_self, smul_eq_zero, ← he]
  have hinj : (Xᵀ * X)⁻¹ *ᵥ X i = 0 ↔ X i = 0 := by
    constructor
    · intro h
      have := congrArg (fun v => (Xᵀ * X) *ᵥ v) h
      simp only [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), one_mulVec,
        mulVec_zero] at this
      exact this
    · intro h; rw [h, mulVec_zero]
  rw [hinj]

omit [Fintype k] [DecidableEq k] in
/-- Hansen, Exercise 3.19, p. 95: in the intercept-only model `Yᵢ = β + eᵢ` (with `n ≥ 2`), the
leave-one-out prediction error is `ẽᵢ = (n/(n − 1))(Yᵢ − Ȳ)`. -/
theorem exercise_3_19 [DecidableEq n] (y : n → ℝ) (hn : 1 < Fintype.card n) (i : n) :
    looResid (oneCol n) y i =
      (Fintype.card n / (Fintype.card n - 1 : ℝ)) * (y i - sampleMean y) := by
  have : Nonempty n := ⟨i⟩
  have hdet := (fwl_oneCol_gram (n := n)).2
  have hcard : (1 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hlev : leverage (oneCol n) i = (Fintype.card n : ℝ)⁻¹ := by
    rw [eq_1_2_20, (res_projMat_oneCol y).2]
    simp
  have hlt : leverage (oneCol n) i < 1 := by
    rw [hlev]; exact inv_lt_one_of_one_lt₀ hcard
  have hres : olsResid (oneCol n) y i = y i - sampleMean y := by
    rw [← eq_3_23, res_annMat_oneCol]; rfl
  rw [(theorem_3_7 (oneCol n) hdet y i hlt).2, hlev, hres]
  have h1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card n : ℝ) ≠ 0 := by linarith
  field_simp

/-- `Pⱼᵢ = Xⱼ'(X'X)⁻¹Xᵢ`. -/
theorem ex_projMat_apply (X : Matrix n k ℝ) (j i : n) :
    projMat X j i = X j ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ X i) := by
  simp only [projMat, mul_apply, dotProduct, mulVec, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Hansen, Exercise 3.20, p. 95: the leave-one-out estimator
`σ̂²₍₋ᵢ₎ = (n − 1)⁻¹ Σ_{j≠i} (Yⱼ − Xⱼ'β̂₍₋ᵢ₎)²` of `σ²` equals
`(n/(n − 1))σ̂² − êᵢ²/((n − 1)(1 − hᵢᵢ))` (when `hᵢᵢ < 1`). -/
theorem exercise_3_20 [DecidableEq n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (i : n) (hi : leverage X i < 1) :
    ((Fintype.card n : ℝ) - 1)⁻¹ * ∑ j : {j // j ≠ i}, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 =
      Fintype.card n / (Fintype.card n - 1 : ℝ) * sigmaHat2 X y -
        olsResid X y i ^ 2 / ((Fintype.card n - 1) * (1 - leverage X i)) := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨hb, he⟩ := theorem_3_7 X hX y i hi
  have hq : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hi)
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsym : ∀ a b, projMat X a b = projMat X b a := fun a b => by
    rw [← transpose_apply (projMat X) b a, idem_projMat_transpose]
  have hr : ∀ j, y j - X j ⬝ᵥ looCoef X y i =
      olsResid X y j + looResid X y i * projMat X j i := by
    intro j
    rw [hb, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← ex_projMat_apply]
    have : olsResid X y j = y j - X j ⬝ᵥ olsCoef X y := rfl
    rw [this]
    ring
  have hPe : ∑ j, olsResid X y j * projMat X j i = 0 := by
    have h0 : projMat X *ᵥ olsResid X y = 0 := by
      rw [(alg_resid_eq_ann X y).1, mulVec_mulVec, (idem_projMat_mul_annMat X hX).1,
        zero_mulVec]
    have := congrFun h0 i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hsym, mul_comm]
  have hfull : ∑ j, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 =
      olsResid X y ⬝ᵥ olsResid X y + looResid X y i ^ 2 * leverage X i := by
    have hexp : ∀ j, (y j - X j ⬝ᵥ looCoef X y i) ^ 2 = olsResid X y j * olsResid X y j +
        2 * looResid X y i * (olsResid X y j * projMat X j i) +
        looResid X y i ^ 2 * projMat X j i ^ 2 := fun j => by rw [hr j]; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hPe, ← lev_leverage_eq_sum_sq X hX i, mul_zero,
      add_zero]
    rfl
  have hri : y i - X i ⬝ᵥ looCoef X y i = looResid X y i := rfl
  have hsub := alg_sum_ne i (fun j => (y j - X j ⬝ᵥ looCoef X y i) ^ 2)
  rw [hsub, hfull, hri, sigmaHat2, he]
  by_cases h1 : (Fintype.card n : ℝ) - 1 = 0
  · simp [h1]
  · field_simp
    ring

/-- Hansen, Exercise 3.21, p. 95: the regressors `X = [X₁ X₂]` with scalar `X₁ᵢ`, `X₂ᵢ`. -/
def ex321X (x₁ x₂ : n → ℝ) : Matrix n (Fin 2) ℝ := Matrix.of fun i j => ![x₁ i, x₂ i] j

/-- Hansen, Exercise 3.21, p. 95: the "one regressor at a time" estimators
`β̃₁ = Σ X₁ᵢYᵢ/Σ X₁ᵢ²`, `β̃₂ = Σ X₂ᵢYᵢ/Σ X₂ᵢ²` equal the joint estimators `β̂₁`, `β̂₂` exactly
when the regressors are orthogonal, `Σ X₁ᵢX₂ᵢ = 0`, or the joint estimate is `β̂ = 0`. -/
theorem exercise_3_21 (x₁ x₂ y : n → ℝ) (hX : ((ex321X x₁ x₂)ᵀ * ex321X x₁ x₂).det ≠ 0) :
    (olsCoef (Matrix.of fun i (_ : Fin 1) => x₁ i) y 0 = olsCoef (ex321X x₁ x₂) y 0 ∧
        olsCoef (Matrix.of fun i (_ : Fin 1) => x₂ i) y 0 = olsCoef (ex321X x₁ x₂) y 1) ↔
      (∑ i, x₁ i * x₂ i = 0 ∨ olsCoef (ex321X x₁ x₂) y = 0) := by
  set b := olsCoef (ex321X x₁ x₂) y
  have hpos : ∀ c : Fin 2, 0 < ∑ i, ex321X x₁ x₂ i c ^ 2 := by
    intro c
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (ex321X x₁ x₂ i c)).eq_or_lt with h | h
    · exfalso
      refine hX (lev_collinear_zero_col _ c fun i => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (ex321X x₁ x₂ j c)).mp
        h.symm i (Finset.mem_univ i)
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · exact h
  have h1 : 0 < ∑ i, x₁ i ^ 2 := hpos 0
  have h2 : 0 < ∑ i, x₂ i ^ 2 := hpos 1
  rw [eq_3_7 x₁ y h1, eq_3_7 x₂ y h2]
  have hn : ((ex321X x₁ x₂)ᵀ * ex321X x₁ x₂) *ᵥ b = (ex321X x₁ x₂)ᵀ *ᵥ y :=
    (eq_1_2_3 _ hX y).1
  clear_value b
  have n0 := congrFun hn 0
  have n1 := congrFun hn 1
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, ex321X, of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at n0 n1
  set S₁₁ := ∑ i, x₁ i ^ 2
  set S₂₂ := ∑ i, x₂ i ^ 2
  set S := ∑ i, x₁ i * x₂ i
  have e11 : ∑ i, x₁ i * x₁ i = S₁₁ := by simp [S₁₁, sq]
  have e22 : ∑ i, x₂ i * x₂ i = S₂₂ := by simp [S₂₂, sq]
  have e21 : ∑ i, x₂ i * x₁ i = S := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e11] at n0
  rw [e22, e21] at n1
  have c1 : (∑ i, x₁ i * y i) / S₁₁ = b 0 ↔ S * b 1 = 0 := by
    rw [div_eq_iff h1.ne']
    constructor <;> intro h <;> linarith
  have c2 : (∑ i, x₂ i * y i) / S₂₂ = b 1 ↔ S * b 0 = 0 := by
    rw [div_eq_iff h2.ne']
    constructor <;> intro h <;> linarith
  rw [c1, c2]
  constructor
  · rintro ⟨hb1, hb0⟩
    by_cases hS : S = 0
    · exact Or.inl hS
    · right
      funext j
      fin_cases j
      · exact (mul_eq_zero.mp hb0).resolve_left hS
      · exact (mul_eq_zero.mp hb1).resolve_left hS
  · rintro (hS | hb)
    · rw [hS]; simp
    · rw [hb]; simp

/-- Hansen, Exercise 3.22, p. 96: if `X₁'X₂ = 0`, regressing the residuals `ũ` of `Y` on `X₁` on
`X₂` reproduces the coefficient `β̂₂` of the joint regression. (Without orthogonality the answer
is "No": `exercise_3_22_counterexample`; the correct two-step regression also residualises
`X₂`, Theorem 3.5.) -/
theorem exercise_3_22 [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (h12 : X₁ᵀ * X₂ = 0) (y : n → ℝ) :
    olsCoef X₂ (olsResid X₁ y) = fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j) := by
  classical
  have hMX : annMat X₁ * X₂ = X₂ := by
    simp only [annMat, projMat, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h12,
      Matrix.mul_zero, sub_zero]
  have hXM : X₂ᵀ * annMat X₁ = X₂ᵀ := by
    rw [← idem_annMat_transpose X₁, ← transpose_mul, hMX]
  rw [prt_coef_inr X₁ X₂ hX y, hXM, olsCoef, (alg_resid_eq_ann X₁ y).1]
  congr 1
  rw [mulVec_mulVec, hXM]

/-- Hansen, Exercise 3.22, p. 96: in general `β̃₂ ≠ β̂₂`. With `X₁ = 1₃`, `X₂ = (0, 1, 2)'` and
`Y = (0, 1, 2)'`, the joint regression gives `β̂₂ = 1`, while regressing the residuals
`ũ = (−1, 0, 1)'` on `X₂` gives `β̃₂ = 2/5`. -/
theorem exercise_3_22_counterexample :
    let X₁ := oneCol (Fin 3)
    let X₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ => (i : ℝ)
    let y : Fin 3 → ℝ := fun i => (i : ℝ)
    ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0 ∧
      (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) = ![1] ∧
      olsCoef X₂ (olsResid X₁ y) = ![2 / 5] := by
  intro X₁ X₂ y
  have hdet : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0 := by
    rw [alg_gram_det_ne_zero_iff]
    intro d hd
    have a := congrFun hd 0
    have b := congrFun hd 1
    simp [X₁, X₂, mulVec, dotProduct, oneCol] at a b
    funext j
    rcases j with j | j <;> fin_cases j
    · simpa using a
    · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      linarith
  have hb : olsCoef (fromCols X₁ X₂) y = Sum.elim ![0] ![1] := by
    refine (alg_normal_eq_unique' _ hdet y ?_).symm
    have : y - fromCols X₁ X₂ *ᵥ Sum.elim ![0] ![1] = 0 := by
      rw [fromCols_mulVec_sumElim]
      ext i
      simp [X₁, X₂, y, oneCol]
    rw [this, mulVec_zero]
  refine ⟨hdet, ?_, ?_⟩
  · rw [hb]; rfl
  · have hm : sampleMean y = 1 := by
      simp [sampleMean, y, Fin.sum_univ_three]
      norm_num
    have hu : olsResid X₁ y = fun i : Fin 3 => (i : ℝ) - 1 := by
      rw [← eq_3_23, res_annMat_oneCol, hm]
      rfl
    rw [hu, show X₂ = Matrix.of fun (i : Fin 3) (_ : Fin 1) => (i : ℝ) from rfl,
      eq_3_7 (fun i : Fin 3 => (i : ℝ)) _ (by simp [Fin.sum_univ_three]; norm_num)]
    funext j
    simp [Fin.sum_univ_three]
    norm_num

/-- The block matrix `C = [I −I; 0 I]` of Exercise 3.23. -/
def exC (m : Type*) [DecidableEq m] : Matrix (m ⊕ m) (m ⊕ m) ℝ :=
  fromBlocks (1 : Matrix m m ℝ) (-1) 0 1

/-- Hansen, Exercise 3.23, p. 96: `Z = [X₁, X₂ − X₁] = XC` with the nonsingular
`C = [I −I; 0 I]`, so the regressions of `Y` on `X` and on `Z` have the same residuals and
`σ̃² = σ̂²` (Exercise 3.2). -/
theorem exercise_3_23 [Fintype k₁] [DecidableEq k₁] (X₁ X₂ : Matrix n k₁ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    fromCols X₁ (X₂ - X₁) = fromCols X₁ X₂ * exC k₁ ∧
      olsResid (fromCols X₁ (X₂ - X₁)) y = olsResid (fromCols X₁ X₂) y ∧
      sigmaHat2 (fromCols X₁ (X₂ - X₁)) y = sigmaHat2 (fromCols X₁ X₂) y := by
  have hZ : fromCols X₁ (X₂ - X₁) = fromCols X₁ X₂ * exC k₁ := by
    rw [exC, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, neg_add_eq_sub]
  have hC : (exC k₁).det ≠ 0 := by
    rw [exC, det_fromBlocks_zero₂₁]; simp
  have hr := (alg_ols_mul_right _ hX _ hC y).2
  rw [← hZ] at hr
  exact ⟨hZ, hr, by rw [sigmaHat2, sigmaHat2, hr]⟩

/-- Hansen, Exercise 3.24(b)–(c), p. 96 (analytic content): the residual regression reproduces
the slope `β̂₂` and the sum of squared errors of the full regression (Theorem 3.5); its `R²`
is computed about a different dependent variable `ẽ₁` and need not agree. -/
theorem exercise_3_24 [DecidableEq n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    [DecidableEq k₂] (X₁ : Matrix n k₁ ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols X₁ X₂)ᵀ * fromCols X₁ X₂).det ≠ 0) (y : n → ℝ) :
    (fun j => olsCoef (fromCols X₁ X₂) y (Sum.inr j)) =
        olsCoef (annMat X₁ * X₂) (olsResid X₁ y) ∧
      olsResid (annMat X₁ * X₂) (olsResid X₁ y) ⬝ᵥ olsResid (annMat X₁ * X₂) (olsResid X₁ y) =
        olsResid (fromCols X₁ X₂) y ⬝ᵥ olsResid (fromCols X₁ X₂) y := by
  obtain ⟨-, -, h3, h4⟩ := theorem_3_5 X₁ X₂ hX y
  exact ⟨h3, by rw [h4]⟩

/-- Hansen, Exercise 3.25, p. 96 (analytic content): with an intercept, the normal equations make
`Σ êᵢ = 0`, `Σ Xⱼᵢêᵢ = 0` for every regressor `j`, and `Σ Ŷᵢêᵢ = 0` (parts (a), (b), (c), (f));
the sums (d), (e), (g) are not restricted. -/
theorem exercise_3_25 (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hc : ∃ c : k → ℝ, X *ᵥ c = fun _ => 1) :
    ∑ i, olsResid X y i = 0 ∧ (∀ j, ∑ i, X i j * olsResid X y i = 0) ∧
      ∑ i, fitted X y i * olsResid X y i = 0 := by
  refine ⟨alg_sum_resid_eq_zero X hX y hc, fun j => ?_, ?_⟩
  · have := congrFun (eq_1_2_3 X hX y).2 j
    simpa [mulVec, dotProduct] using this
  · simpa [dotProduct] using alg_fitted_dot_resid X hX y

end Hansen.LeastSquaresAlgebra

set_option linter.style.longLine false
#print axioms Hansen.LeastSquaresAlgebra.Assumption31
#print axioms Hansen.LeastSquaresAlgebra.mom_assumption31_instance
#print axioms Hansen.LeastSquaresAlgebra.empMeasure
#print axioms Hansen.LeastSquaresAlgebra.mom_integral_emp
#print axioms Hansen.LeastSquaresAlgebra.eq_3_5
#print axioms Hansen.LeastSquaresAlgebra.momentEst
#print axioms Hansen.LeastSquaresAlgebra.mom_momentEst_eq_integral
#print axioms Hansen.LeastSquaresAlgebra.mom_variance_plugin
#print axioms Hansen.LeastSquaresAlgebra.sse
#print axioms Hansen.LeastSquaresAlgebra.sHat
#print axioms Hansen.LeastSquaresAlgebra.mom_sse_eq_ssr
#print axioms Hansen.LeastSquaresAlgebra.eq_3_6
#print axioms Hansen.LeastSquaresAlgebra.IsLSEstimator
#print axioms Hansen.LeastSquaresAlgebra.mom_isLSEstimator_iff_sse
#print axioms Hansen.LeastSquaresAlgebra.mom_sse_one
#print axioms Hansen.LeastSquaresAlgebra.mom_quadratic_min
#print axioms Hansen.LeastSquaresAlgebra.eq_3_7
#print axioms Hansen.LeastSquaresAlgebra.eq_3_8
#print axioms Hansen.LeastSquaresAlgebra.mom_sse_expand
#print axioms Hansen.LeastSquaresAlgebra.eq_3_10
#print axioms Hansen.LeastSquaresAlgebra.mom_hessian_posSemidef
#print axioms Hansen.LeastSquaresAlgebra.mom_gram_invertible_iff_posDef
#print axioms Hansen.LeastSquaresAlgebra.mom_qXX_emp
#print axioms Hansen.LeastSquaresAlgebra.mom_qXY_emp
#print axioms Hansen.LeastSquaresAlgebra.eq_3_11_moment
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_1
#print axioms Hansen.LeastSquaresAlgebra.mom_assumption21_emp
#print axioms Hansen.LeastSquaresAlgebra.mom_theorem_3_1_projection
#print axioms Hansen.LeastSquaresAlgebra.mom_table_3_1_sums
#print axioms Hansen.LeastSquaresAlgebra.mom_table_3_1_coef
#print axioms Hansen.LeastSquaresAlgebra.eq_3_15
#print axioms Hansen.LeastSquaresAlgebra.eq_3_16
#print axioms Hansen.LeastSquaresAlgebra.eq_3_17
#print axioms Hansen.LeastSquaresAlgebra.colMeans
#print axioms Hansen.LeastSquaresAlgebra.res_sum_sub_colMeans
#print axioms Hansen.LeastSquaresAlgebra.res_sum_sub_mean
#print axioms Hansen.LeastSquaresAlgebra.res_intercept
#print axioms Hansen.LeastSquaresAlgebra.eq_3_18
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_2
#print axioms Hansen.LeastSquaresAlgebra.res_projMat_mul_range
#print axioms Hansen.LeastSquaresAlgebra.res_projMat_fitted
#print axioms Hansen.LeastSquaresAlgebra.res_projMat_oneCol
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_3
#print axioms Hansen.LeastSquaresAlgebra.res_theorem_3_3_part4
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_3_printed_false_rank
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_3_part4_printed_false
#print axioms Hansen.LeastSquaresAlgebra.eq_3_21
#print axioms Hansen.LeastSquaresAlgebra.eq_3_22
#print axioms Hansen.LeastSquaresAlgebra.eq_3_23
#print axioms Hansen.LeastSquaresAlgebra.res_annMat_oneCol
#print axioms Hansen.LeastSquaresAlgebra.eq_3_24
#print axioms Hansen.LeastSquaresAlgebra.sigmaTilde2
#print axioms Hansen.LeastSquaresAlgebra.sigmaHat2
#print axioms Hansen.LeastSquaresAlgebra.res_sigmaHat2_sum
#print axioms Hansen.LeastSquaresAlgebra.eq_3_28
#print axioms Hansen.LeastSquaresAlgebra.res_sigmaTilde2_sub_sigmaHat2
#print axioms Hansen.LeastSquaresAlgebra.eq_3_29
#print axioms Hansen.LeastSquaresAlgebra.eq_3_30
#print axioms Hansen.LeastSquaresAlgebra.res_anova
#print axioms Hansen.LeastSquaresAlgebra.res_anova_centred
#print axioms Hansen.LeastSquaresAlgebra.res_rsq_two_forms
#print axioms Hansen.LeastSquaresAlgebra.res_projection_closest
#print axioms Hansen.LeastSquaresAlgebra.prt_gram_blocks
#print axioms Hansen.LeastSquaresAlgebra.prt_swap_det
#print axioms Hansen.LeastSquaresAlgebra.prt_ols_swap
#print axioms Hansen.LeastSquaresAlgebra.eq_3_32
#print axioms Hansen.LeastSquaresAlgebra.prt_coef_inr
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_4
#print axioms Hansen.LeastSquaresAlgebra.eq_3_34
#print axioms Hansen.LeastSquaresAlgebra.prt_inv_smul
#print axioms Hansen.LeastSquaresAlgebra.prt_schur
#print axioms Hansen.LeastSquaresAlgebra.eq_3_39
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_5
#print axioms Hansen.LeastSquaresAlgebra.lev_leverage_eq_sum_sq
#print axioms Hansen.LeastSquaresAlgebra.lev_sum_projMat_col
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_6
#print axioms Hansen.LeastSquaresAlgebra.hBar
#print axioms Hansen.LeastSquaresAlgebra.lev_hBar_bounds
#print axioms Hansen.LeastSquaresAlgebra.lev_balanced
#print axioms Hansen.LeastSquaresAlgebra.lev_single_dummy
#print axioms Hansen.LeastSquaresAlgebra.looCoef
#print axioms Hansen.LeastSquaresAlgebra.looResid
#print axioms Hansen.LeastSquaresAlgebra.lev_loo_moments
#print axioms Hansen.LeastSquaresAlgebra.eq_3_42
#print axioms Hansen.LeastSquaresAlgebra.lev_det_loo
#print axioms Hansen.LeastSquaresAlgebra.lev_loo_rank_iff
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_7
#print axioms Hansen.LeastSquaresAlgebra.theorem_3_7_printed_false
#print axioms Hansen.LeastSquaresAlgebra.eq_3_45
#print axioms Hansen.LeastSquaresAlgebra.looSigma2
#print axioms Hansen.LeastSquaresAlgebra.eq_3_46
#print axioms Hansen.LeastSquaresAlgebra.eq_3_48
#print axioms Hansen.LeastSquaresAlgebra.lev_fitted_sub_loo
#print axioms Hansen.LeastSquaresAlgebra.lev_influence
#print axioms Hansen.LeastSquaresAlgebra.eq_3_50_3_51
#print axioms Hansen.LeastSquaresAlgebra.lev_collinear_iff
#print axioms Hansen.LeastSquaresAlgebra.lev_collinear_repeated
#print axioms Hansen.LeastSquaresAlgebra.lev_dummy_sq
#print axioms Hansen.LeastSquaresAlgebra.lev_collinear_zero_col
#print axioms Hansen.LeastSquaresAlgebra.lev_collinear_wide
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_1
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_2
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_3
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_4
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_5
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_6
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_7
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_8
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_9
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_10
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_11
#print axioms Hansen.LeastSquaresAlgebra.ex312X52
#print axioms Hansen.LeastSquaresAlgebra.ex312X53
#print axioms Hansen.LeastSquaresAlgebra.ex312X54
#print axioms Hansen.LeastSquaresAlgebra.ex312C
#print axioms Hansen.LeastSquaresAlgebra.ex312_det53
#print axioms Hansen.LeastSquaresAlgebra.ex312_det54
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_12
#print axioms Hansen.LeastSquaresAlgebra.groupMeans
#print axioms Hansen.LeastSquaresAlgebra.groupDemean
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_13_a
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_13_bc
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_14
#print axioms Hansen.LeastSquaresAlgebra.sampleCorr
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_15
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_16
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_17
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_18
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_19
#print axioms Hansen.LeastSquaresAlgebra.ex_projMat_apply
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_20
#print axioms Hansen.LeastSquaresAlgebra.ex321X
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_21
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_22
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_22_counterexample
#print axioms Hansen.LeastSquaresAlgebra.exC
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_23
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_24
#print axioms Hansen.LeastSquaresAlgebra.exercise_3_25
