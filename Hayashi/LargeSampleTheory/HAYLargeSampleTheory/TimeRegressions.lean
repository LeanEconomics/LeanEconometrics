/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Homoskedasticity
import EMFAsymptotics.FixedRegressors

/-!
# Time regressions

Hayashi, *Econometrics* (2000), §2.12, pp. 160–164, with Review Questions 2.12.1–2.12.2.

The time regression (2.12.1) `yₜ = α + δt + εₜ`, `t = 1, …, n`, with `xₜ = (1, t)'` and
`β = (α, δ)'` (2.12.2) (observation `t` is index `i = t − 1`). The OLS estimator is Chapter 1's
`b = (X'X)⁻¹X'y` (2.12.3) on the data matrix `timeX n`.

Proved:
* the scaling algebra: with `Υₙ = diag(√n, n^{3/2})` (2.12.6), `X'X = ΥₙQₙΥₙ` and
  `X'ε = Υₙvₙ` (2.12.8), where `Qₙ = Σₜ wₜwₜ'` and `vₙ = Σₜ wₜεₜ` with `wₜ = Υₙ⁻¹xₜ` (F4's
  `trendWeight`); `det Qₙ = (n + 1)(n − 1)/(12n²) > 0` for `n ≥ 2`, so `X'X` is nonsingular;
  the sampling error (2.12.4) and (2.12.7): `Υₙ(b − β) = Qₙ⁻¹vₙ` (`eq_2_12_7`);
* **Proposition 2.11**: `(√n(α̂ − α), n^{3/2}(δ̂ − δ))' →d N(0, σ²Q⁻¹)`,
  `Q = [[1, 1/2], [1/2, 1/3]]` (`prop_2_11`), from F4's (2.12.10)–(2.12.11);
* Review Question 2.12.2's first part: if `vₙ →d N(0, V)` then `Υₙ(b − β) →d N(0, Q⁻¹VQ⁻¹)`
  (`time_review_2_12_2`);
* the residual sum of squares `e'e = ε'ε − vₙ'Qₙ⁻¹vₙ` (`time_ssr`) and Review Question 2.12.1:
  `s² →p σ²` (`time_review_2_12_1`);
* (2.12.12)–(2.12.15): the usual `t`-values equal `[Υₙ(b − β)]ⱼ/√(s²[Qₙ⁻¹]ⱼⱼ)` (`time_t_eq`) and
  are asymptotically `N(0, 1)` for `α` and for `δ` (`time_t_clt`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.FiniteSampleOLS

/-- Hayashi, (2.12.2), p. 161: the data matrix with rows `xₜ' = (1, t)`, `t = i + 1`. -/
def timeX (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i => ![1, (i : ℝ) + 1]

/-- Hayashi, (2.12.6), p. 161: the scaling vector `(√n, n^{3/2})` of `Υₙ`. -/
noncomputable def timeU (n : ℕ) : Fin 2 → ℝ := ![√(n : ℝ), (n : ℝ) * √(n : ℝ)]

/-- `Qₙ = Υₙ⁻¹(Σ xₜxₜ')Υₙ⁻¹ = Σ wₜwₜ'` (2.12.8). -/
noncomputable def timeQ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp

/-- `Υₙwₜ = xₜ`. -/
theorem time_U_mul_w {n : ℕ} (hn : 0 < n) (i : Fin n) (a : Fin 2) :
    timeU n a * (trendWeight n i).ofLp a = timeX n i a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  fin_cases a <;> simp [timeU, trendWeight, timeX] <;> field_simp

/-- Hayashi, (2.12.8), p. 162: `X'X = ΥₙQₙΥₙ`. -/
theorem time_XtX {n : ℕ} (hn : 0 < n) :
    (timeX n).transpose * timeX n = diagonal (timeU n) * timeQ n * diagonal (timeU n) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, timeQ, Matrix.sum_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply, vecMulVec_apply]
  rw [← time_U_mul_w hn i a, ← time_U_mul_w hn i b]
  ring

/-- Hayashi, (2.12.8), p. 162: `X'ε = Υₙvₙ`. -/
theorem time_Xte {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    (timeX n).transpose *ᵥ e =
      diagonal (timeU n) *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp := by
  ext a
  rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← time_U_mul_w hn i a]
  ring

/-- Hayashi, (2.12.9), p. 162: `det Qₙ = (n + 1)(n − 1)/(12n²)`, positive for `n ≥ 2`. -/
theorem time_det_Q {n : ℕ} (hn : 2 ≤ n) : (timeQ n).det ≠ 0 := by
  rw [timeQ, eq_2_12_9 (by omega), Matrix.det_fin_two_of]
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show (1 : ℝ) * (((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)) -
      ((n : ℝ) + 1) / (2 * n) * (((n : ℝ) + 1) / (2 * n)) = ((n : ℝ) + 1) * (n - 1) / (12 * n ^ 2)
    by field_simp; ring]
  have : (0 : ℝ) < ((n : ℝ) + 1) * (n - 1) / (12 * n ^ 2) := by
    apply div_pos <;> nlinarith
  exact this.ne'

/-- Hayashi, (2.12.1), p. 160: `yₜ = α + δt + εₜ`, `t = i + 1`. -/
def timeY (n : ℕ) (α δ : ℝ) (e : Fin n → ℝ) : Fin n → ℝ := fun i => α + δ * ((i : ℝ) + 1) + e i

/-- `y = Xβ + ε` with `β = (α, δ)'`. -/
theorem time_y_eq (n : ℕ) (α δ : ℝ) (e : Fin n → ℝ) :
    timeY n α δ e = timeX n *ᵥ ![α, δ] + e := by
  funext i
  simp [timeY, timeX]

/-- `Υₙ` is nonsingular for `n ≥ 1`. -/
theorem time_det_U {n : ℕ} (hn : 0 < n) : (diagonal (timeU n)).det ≠ 0 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [det_diagonal, Fin.prod_univ_two]
  simp only [timeU, Matrix.cons_val_zero, Matrix.cons_val_one]
  positivity

/-- `X'X` is nonsingular for `n ≥ 2`. -/
theorem time_det_XtX {n : ℕ} (hn : 2 ≤ n) : ((timeX n).transpose * timeX n).det ≠ 0 := by
  rw [time_XtX (by omega), det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero (time_det_U (by omega)) (time_det_Q hn)) (time_det_U (by omega))

/-- Hayashi, (2.12.4) and (2.12.7), p. 162: `Υₙ(b − β) = Qₙ⁻¹vₙ` for `n ≥ 2`. -/
theorem eq_2_12_7 {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) :
    diagonal (timeU n) *ᵥ (olsCoef (timeX n) (timeY n α δ e) - ![α, δ]) =
      (timeQ n)⁻¹ *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp := by
  have hU : IsUnit (diagonal (timeU n)).det := isUnit_iff_ne_zero.2 (time_det_U (by omega))
  rw [time_y_eq, eq_1_2_14 _ (time_det_XtX hn), time_XtX (by omega), time_Xte (by omega),
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]

/-- `Q = [[1, 1/2], [1/2, 1/3]]` is positive definite. -/
theorem time_Q_posDef : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]

/-- The OLS estimator `b = (α̂, δ̂)'` of the time regression from the first `n` observations. -/
noncomputable def timeB {Ω : Type*} (α δ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  olsCoef (timeX n) (timeY n α δ fun i => ε i ω)

/-- The scaled sampling error `Υₙ(b − β) = (√n(α̂ − α), n^{3/2}(δ̂ − δ))'`. -/
noncomputable def timeScaled {Ω : Type*} (α δ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (diagonal (timeU n) *ᵥ (timeB α δ ε n ω - ![α, δ]))

/-- `Qₙ →p Q` and `Qₙ⁻¹ →p Q⁻¹` (deterministic limits, (2.12.10)). -/
theorem time_plim_Qinv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    PlimMat P (fun n (_ : Ω) => (timeQ n)⁻¹) (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ := by
  have hQ : PlimMat P (fun n (_ : Ω) => timeQ n) !![1, 1 / 2; 1 / 2, 1 / 3] := fun i j =>
    modes_tendstoInMeasure_of_tendsto_const (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 eq_2_12_10 i) j)
  exact cmt_plimMat_inv hQ ((Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).1)

/-- The time-regression estimator is a measurable function of the errors. -/
theorem time_measurable_scaled {Ω : Type*} [MeasurableSpace Ω] {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i)) (α δ : ℝ) (n : ℕ) : Measurable (timeScaled α δ ε n) := by
  have hy : Measurable fun ω => timeY n α δ fun i => ε i ω :=
    measurable_pi_iff.2 fun i => measurable_const.add (hε i)
  have hb : Measurable fun ω => timeB α δ ε n ω :=
    (Continuous.matrix_mulVec continuous_const
      (Continuous.matrix_mulVec continuous_const continuous_id)).measurable.comp hy
  exact (PiLp.continuous_toLp 2 _).measurable.comp ((Continuous.matrix_mulVec continuous_const
    continuous_id).measurable.comp (hb.sub measurable_const))

/-- Hayashi, **Proposition 2.11** (pp. 162–163): in the time regression (2.12.1) with `εₜ`
independent white noise (`E εₜ = 0`, `E εₜ² = σ²`),
`(√n(α̂ − α), n^{3/2}(δ̂ − δ))' →d N(0, σ²Q⁻¹)`, `Q = [[1, 1/2], [1/2, 1/3]]`. The book also
assumes `E εₜ⁴ < ∞`, which is not needed. -/
theorem prop_2_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (α δ : ℝ) :
    TendstoInDistribution (timeScaled α δ ε) atTop id (fun _ => P)
      (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹)) := by
  have hσ : 0 ≤ ∫ ω, ε 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hv := eq_2_12_11 hε hL2 h0
  have hS : ((∫ ω, ε 0 ω ^ 2 ∂P) •
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    time_Q_posDef.posSemidef.smul hσ
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (timeQ n)⁻¹
      (∑ i : Fin n, ε i ω • trendWeight n i)) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hε.measurable i).smul_const _
    exact ((slutsky_continuous_mulVecE _).measurable.comp h2).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hv (time_plim_Qinv P) hm
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      !![1, 1 / 2; 1 / 2, 1 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.transpose_nonsing_inv, hQt, homo_inv_smul_inv] at h1
  refine setup_tendstoInDistribution_congr h1 2 (fun n hn ω => ?_)
    fun n => (time_measurable_scaled hε.measurable α δ n).aemeasurable
  rw [timeScaled, timeB, eq_2_12_7 hn]
  rfl

/-- Hayashi, **Review Question 2.12.2** (p. 164), first part: if `{εₜ}` is a general process
with `vₙ →d N(0, V)`, then `Υₙ(b − β) →d N(0, Q⁻¹VQ⁻¹)`; in particular `α̂` and `δ̂` are
consistent. -/
theorem time_review_2_12_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hεm : ∀ i, Measurable (ε i))
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (hv : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) (α δ : ℝ) :
    TendstoInDistribution (timeScaled α δ ε) atTop id (fun _ => P)
      (multivariateGaussian 0 ((!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ * V *
        (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (timeQ n)⁻¹
      (∑ i : Fin n, ε i ω • trendWeight n i)) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hεm i).smul_const _
    exact ((slutsky_continuous_mulVecE _).measurable.comp h2).aemeasurable
  have h1 := lemma_2_4_c_gaussian hV hv (time_plim_Qinv P) hm
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      !![1, 1 / 2; 1 / 2, 1 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.transpose_nonsing_inv, hQt] at h1
  refine setup_tendstoInDistribution_congr h1 2 (fun n hn ω => ?_)
    fun n => (time_measurable_scaled hεm α δ n).aemeasurable
  rw [timeScaled, timeB, eq_2_12_7 hn]
  rfl

/-! ### `s²` and the `t`-values -/

/-- `e'e = ε'ε − vₙ'Qₙ⁻¹vₙ` for `n ≥ 2` (the residual sum of squares of the time regression). -/
theorem time_ssr {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) :
    olsResid (timeX n) (timeY n α δ e) ⬝ᵥ olsResid (timeX n) (timeY n α δ e) =
      e ⬝ᵥ e - (∑ i : Fin n, e i • trendWeight n i).ofLp ⬝ᵥ
        ((timeQ n)⁻¹ *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp) := by
  set X := timeX n
  set v := (∑ i : Fin n, e i • trendWeight n i).ofLp
  have hX := time_det_XtX hn
  have hXu : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.2 hX
  set d := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)
  have hd : olsCoef X (timeY n α δ e) - ![α, δ] = d := by
    rw [time_y_eq]
    exact eq_1_2_14 X hX _ e
  have hres : olsResid X (timeY n α δ e) = e - X *ᵥ d := by
    rw [olsResid, ← hd, Matrix.mulVec_sub, time_y_eq]
    abel
  have hXd : (Xᵀ * X) *ᵥ d = Xᵀ *ᵥ e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hXu, Matrix.one_mulVec]
  have hq : (Xᵀ *ᵥ e) ⬝ᵥ d = v ⬝ᵥ ((timeQ n)⁻¹ *ᵥ v) := by
    have hU : IsUnit (diagonal (timeU n)).det := isUnit_iff_ne_zero.2 (time_det_U (by omega))
    have hw : ∀ w : Fin 2 → ℝ, ((diagonal (timeU n))⁻¹ *ᵥ w) ᵥ* diagonal (timeU n) = w :=
      fun w => by
        rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    rw [show d = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) from rfl, time_XtX (by omega), time_Xte (by omega) e,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hU, Matrix.mul_one, ← Matrix.mulVec_mulVec, dotProduct_comm,
      Matrix.dotProduct_mulVec, hw, dotProduct_comm]
  rw [hres, ← hq]
  have h1 : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ e) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, dotProduct_comm, ← hXd]
    exact dotProduct_comm _ _
  have h2 : e ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ e) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm (X *ᵥ d) e]
  ring

/-- `n/(n − 2) → 1`. -/
theorem time_tendsto_n_div : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
  have h := ols_tendsto_n_div (k := Fin 2)
  simpa using h

/-- Hayashi, **Review Question 2.12.1** (p. 164): in the time regression with independent white
noise errors, `s² = e'e/(n − 2) →p σ²`. -/
theorem time_review_2_12_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (α δ : ℝ) :
    TendstoInMeasure P (fun n ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) atTop
      (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
  -- `(1/n) ε'ε →p σ²`
  have hsq : RandomSample P (fun i ω => ε i ω ^ 2) := hε.comp (measurable_id.pow_const 2)
  have h1 := theorem_6_1 hsq (hL2.integrable_sq)
  -- `(1/n) vₙ'Qₙ⁻¹vₙ →p 0`
  have hv := eq_2_12_11 hε hL2 h0
  have hQ : PlimMat P (fun n (_ : Ω) => timeQ n) !![1, 1 / 2; 1 / 2, 1 / 3] := fun i j =>
    modes_tendstoInMeasure_of_tendsto_const (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 eq_2_12_10 i) j)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (∑ i : Fin n, ε i ω • trendWeight n i)
      (mulVecE (timeQ n)⁻¹ (∑ i : Fin n, ε i ω • trendWeight n i))) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hε.measurable i).smul_const _
    exact ((continuous_id.inner (slutsky_continuous_mulVecE _)).measurable.comp h2).aemeasurable
  have hW := lemma_2_4_d hv hQ (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).1 hm
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop 0 :=
    modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 := stochorder_isop_smul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hW)
  have h2' : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      inner ℝ (∑ i : Fin n, ε i ω • trendWeight n i)
        (mulVecE (timeQ n)⁻¹ (∑ i : Fin n, ε i ω • trendWeight n i))) atTop (fun _ => 0) := by
    exact h2
  have hm1 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-1 : ℝ)) atTop (fun _ => -1) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h3 := cmt_plim_mul (cmt_plim_add h1 (cmt_plim_mul hm1 h2'))
    (modes_tendstoInMeasure_of_tendsto_const (P := P) time_tendsto_n_div)
  simp only [mul_zero, add_zero, mul_one] at h3
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [olsS2, time_ssr (by omega : 2 ≤ n), Fintype.card_fin,
    Econometrics.Asymptotics.sampleMean, smul_eq_mul, Nat.cast_ofNat]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ε i ω ^ 2) n]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
  rw [dotProduct_comm ((timeQ n)⁻¹ *ᵥ _)]
  simp only [dotProduct, sq]
  field_simp
  ring

/-- `Υₙ` has positive diagonal for `n ≥ 1`. -/
theorem time_U_pos {n : ℕ} (hn : 0 < n) (j : Fin 2) : 0 < timeU n j := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  fin_cases j
  · simpa [timeU] using hs
  · simpa [timeU] using mul_pos hn' hs

/-- `Υₙ⁻¹ = diag(1/√n, n^{−3/2})`. -/
theorem time_U_inv {n : ℕ} (hn : 0 < n) :
    (diagonal (timeU n))⁻¹ = diagonal fun j => (timeU n j)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  exact inv_mul_cancel₀ (time_U_pos hn j).ne'

/-- Hayashi, (2.12.12)–(2.12.13) and (2.12.15), pp. 163–164: for `n ≥ 2` the usual `t`-value
for `βⱼ` (Chapter 1's `t`-ratio) is `[Υₙ(b − β)]ⱼ/√(s²[Qₙ⁻¹]ⱼⱼ)`. -/
theorem time_t_eq {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) (j : Fin 2) :
    tRatio (timeX n) (timeY n α δ e) j (![α, δ] j) =
      (diagonal (timeU n) *ᵥ (olsCoef (timeX n) (timeY n α δ e) - ![α, δ])) j /
        √(olsS2 (timeX n) (timeY n α δ e) * (timeQ n)⁻¹ j j) := by
  have hu := time_U_pos (by omega : 0 < n) j
  have hinv : ((timeX n).transpose * timeX n)⁻¹ j j = (timeU n j)⁻¹ * (timeQ n)⁻¹ j j *
      (timeU n j)⁻¹ := by
    rw [time_XtX (by omega), Matrix.mul_inv_rev, Matrix.mul_inv_rev, time_U_inv (by omega),
      ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [tRatio, hinv, Matrix.mulVec_diagonal]
  rw [show olsS2 (timeX n) (timeY n α δ e) * ((timeU n j)⁻¹ * (timeQ n)⁻¹ j j * (timeU n j)⁻¹) =
      (olsS2 (timeX n) (timeY n α δ e) * (timeQ n)⁻¹ j j) / timeU n j ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le, div_div_eq_mul_div]
  simp only [Pi.sub_apply]
  ring

/-- Chapter 1's `b` and `s²` are continuous functions of `y` for a fixed data matrix. -/
theorem time_continuous_ols {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) :
    Continuous (fun y => olsCoef X y) ∧ Continuous (fun y => olsS2 X y) := by
  have hb : Continuous (fun y => olsCoef X y) :=
    Continuous.matrix_mulVec continuous_const (Continuous.matrix_mulVec continuous_const
      continuous_id)
  refine ⟨hb, ?_⟩
  have hr : Continuous (fun y => olsResid X y) :=
    continuous_id.sub (Continuous.matrix_mulVec continuous_const hb)
  exact (Continuous.dotProduct hr hr).div_const _

/-- The `t`-values and `s²` of the time regression are measurable. -/
theorem time_measurable_t {Ω : Type*} [MeasurableSpace Ω] {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i)) (α δ : ℝ) (n : ℕ) (j : Fin 2) :
    Measurable (fun ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) ∧
      Measurable (fun ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) := by
  have hy : Measurable fun ω => timeY n α δ fun i => ε i ω :=
    measurable_pi_iff.2 fun i => measurable_const.add (hε i)
  obtain ⟨hb, hs⟩ := time_continuous_ols (timeX n)
  have hs' := hs.measurable.comp hy
  refine ⟨hs', ?_⟩
  exact ((((measurable_pi_apply j).comp hb.measurable).comp hy).sub measurable_const).div
    (Real.continuous_sqrt.measurable.comp (hs'.mul measurable_const))

/-- Hayashi, (2.12.14)–(2.12.15), p. 164: in the time regression with independent white noise
errors (`σ² > 0`), the `t`-values for `α` and for `δ` (Chapter 1's `t`-ratios) are asymptotically
`N(0, 1)`: inference is as in the stationary case. -/
theorem time_t_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (α δ : ℝ) (j : Fin 2) :
    TendstoInDistribution
      (fun n ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hQi := (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).2
  set v := (∫ ω, ε 0 ω ^ 2 ∂P) * (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ j j
  have hv : 0 < v := mul_pos hσ hQi.diag_pos
  have hb := prop_2_11 hε hL2 h0 α δ
  have hS : ((∫ ω, ε 0 ω ^ 2 ∂P) •
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosSemidef :=
    hQi.posSemidef.smul hσ.le
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hS (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad, Matrix.smul_apply, smul_eq_mul] at hl
  have hX := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  have hD := cmt_plim_mul (time_review_2_12_1 hε hL2 h0 α δ) (time_plim_Qinv P j j)
  have h2 := test_div_sqrt hv hX hD fun n =>
    (time_measurable_t hε.measurable α δ n j).1.mul measurable_const
  refine setup_tendstoInDistribution_congr h2 2 (fun n hn ω => ?_)
    fun n => (time_measurable_t hε.measurable α δ n j).2.aemeasurable
  rw [time_t_eq hn]
  simp [timeScaled, timeB, EuclideanSpace.inner_single_right]

end Hayashi.LargeSampleTheory
