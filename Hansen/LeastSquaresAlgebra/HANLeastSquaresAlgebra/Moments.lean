/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Partitioned
import HANConditionalExpectation.LinearProjection
import EMFMatrixAlgebra.LinearSystems
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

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
