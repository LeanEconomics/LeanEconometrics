/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANLeastSquaresRegression.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hold-out and cross-validation criteria (Hansen, §§28.7–28.10)

Hansen, *Econometrics* (2022), §28.7, pp. 877–878 (hold-out), §28.8, pp. 878–879
(cross-validation), §28.9, pp. 880–881 (K-fold) and §28.10, pp. 881–882 (CV versus the other
criteria).

Proved:
* the hold-out estimator `σ̃²_{N,P} = P⁻¹Σ ẽ²_{N,i}` is unbiased for `MSFE_N` when every
  evaluation error has mean square `MSFE_N`, and so is the flipped average
  `(σ̃²_{N,P} + ω̃²_{N,P})/2` (`cv_holdout_unbiased`, `cv_flip_unbiased`);
* the least-squares CV criterion `CV = n⁻¹Σẽᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` (`cv_closed_form`, a
  corollary of Hansen Ch 3 `eq_3_46` and Theorem 3.7) and its unbiasedness for the average
  leave-one-out MSFE, `MSFE_{n−1}` (`cv_unbiased`, a corollary of Hansen Ch 4
  `theorem_4_6_loo`);
* K-fold CV (`kfoldCV`): with `K = n` singleton folds it is leave-one-out CV
  (`cv_kfold_singletons`); the standard error `s(CV)` (`kfoldSE`);
* §28.10: `(1 − h)⁻² ≥ 1 + 2h`, so `CV ≥ n⁻¹Σ(1 + 2hᵢᵢ)êᵢ²` (`cv_inv_sq_ge`, `cv_ge_shibata`),
  and `Σhᵢᵢêᵢ² = tr((X'X)⁻¹Σ XᵢXᵢ'êᵢ²)` (`cv_leverage_trace`), the steps of Hansen's
  first-order comparison of CV with Shibata's criterion.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Hansen.LeastSquaresRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hansen, §28.7, p. 878: the hold-out estimator `σ̃²_{N,P} = P⁻¹ Σ_{i ∈ eval} ẽ²_{N,i}` has
expectation `MSFE_N` when each evaluation error has `E[ẽ²_{N,i}] = MSFE_N`. -/
theorem cv_holdout_unbiased {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (r : ι → Ω → ℝ)
    (hr : ∀ i ∈ s, Integrable (r i) P) {msfe : ℝ} (hm : ∀ i ∈ s, ∫ ω, r i ω ∂P = msfe) :
    ∫ ω, (s.card : ℝ)⁻¹ * ∑ i ∈ s, r i ω ∂P = msfe := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [integral_const_mul, integral_finsetSum _ hr, Finset.sum_congr rfl hm,
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

omit [IsProbabilityMeasure P] in
/-- Hansen, §28.7, p. 878: with `N = P` the flipped estimator `ω̃²_{N,P}` and the average
`(σ̃²_{N,P} + ω̃²_{N,P})/2` are also unbiased for `MSFE_N`. -/
theorem cv_flip_unbiased {a b : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) {msfe : ℝ}
    (hma : ∫ ω, a ω ∂P = msfe) (hmb : ∫ ω, b ω ∂P = msfe) :
    ∫ ω, (a ω + b ω) / 2 ∂P = msfe := by
  rw [integral_div, integral_add ha hb, hma, hmb]; ring

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Hansen, §28.8, p. 879: the least-squares cross-validation criterion
`CV = n⁻¹Σẽᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` (with every `hᵢᵢ < 1`). Corollary of Hansen Ch 3
`eq_3_46` (Theorem 3.7). -/
theorem cv_closed_form (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    looSigma2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, looResid X y i ^ 2 ∧
      looSigma2 X y =
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ((1 - leverage X i) ^ 2)⁻¹ * olsResid X y i ^ 2 :=
  ⟨rfl, eq_3_46 X hX y hlt⟩

/-- Hansen, §28.8, p. 879: the CV criterion is unbiased for `MSFE_{n−1}`, the average over `i` of
the mean squared prediction error `σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ` of the estimator computed without
observation `i` (Hansen Ch 4 `theorem_4_6_loo`, for independent observations, `D` diagonal). -/
theorem cv_unbiased (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (hlt : ∀ i, leverage X i < 1) :
    ∫ ω, looSigma2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i)) :=
  theorem_4_6_loo X hX β hL h0 hD hlt

/-- Hansen, §28.9, p. 880: the K-fold criterion `CV = K⁻¹Σₖ CVₖ`, `CVₖ = nₖ⁻¹Σ_{i∈Iₖ} ẽᵢ²`, for a
fold assignment `fold : n → κ` and prediction errors `err` (each computed without its fold). -/
noncomputable def kfoldCV {κ : Type*} [Fintype κ] [DecidableEq κ] (fold : n → κ)
    (err : n → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((Finset.univ.filter fun i => fold i = j).card : ℝ)⁻¹ *
    ∑ i ∈ Finset.univ.filter (fun i => fold i = j), err i ^ 2

/-- Hansen, §28.9, p. 880: the standard error `s(CV) = (K(K − 1))^{−1/2}(Σₖ(CVₖ − CV)²)^{1/2}`. -/
noncomputable def kfoldSE {κ : Type*} [Fintype κ] (cvk : κ → ℝ) : ℝ :=
  Real.sqrt (((Fintype.card κ : ℝ) * (Fintype.card κ - 1))⁻¹ *
    ∑ j, (cvk j - (Fintype.card κ : ℝ)⁻¹ * ∑ j', cvk j') ^ 2)

omit [DecidableEq n] in
/-- Hansen, §28.9, p. 880: "If `K = n` the method is identical to leave-one-out cross
validation": with singleton folds (a bijective fold assignment) `kfoldCV = n⁻¹Σẽᵢ²`. -/
theorem cv_kfold_singletons {κ : Type*} [Fintype κ] [DecidableEq κ] (fold : n ≃ κ)
    (err : n → ℝ) : kfoldCV fold err = (Fintype.card n : ℝ)⁻¹ * ∑ i, err i ^ 2 := by
  unfold kfoldCV
  have hs : ∀ j, Finset.univ.filter (fun i => fold i = j) = {fold.symm j} := by
    intro j; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  simp only [hs, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    Fintype.card_congr fold]
  congr 1
  exact Fintype.sum_equiv fold.symm _ _ fun _ => rfl

/-- Hansen, §28.10, p. 882: `(1 − h)⁻² ≥ 1 + 2h` for `0 ≤ h < 1` (the expansion
`(1 − x)⁻² ≃ 1 + 2x` is a lower bound). -/
theorem cv_inv_sq_ge {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : 1 + 2 * h ≤ ((1 - h) ^ 2)⁻¹ := by
  have hp : 0 < (1 - h) ^ 2 := by nlinarith
  rw [← one_div, le_div_iff₀ hp]
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 3 - 2 * h)]

/-- Hansen, §28.10, p. 882: `CV ≥ n⁻¹Σ(1 + 2hᵢᵢ)êᵢ²` (the first step of the comparison with
Shibata's criterion). -/
theorem cv_ge_shibata (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) (h0 : ∀ i, 0 ≤ leverage X i) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 + 2 * leverage X i) * olsResid X y i ^ 2 ≤
      looSigma2 X y := by
  rw [eq_3_46 X hX y hlt]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (cv_inv_sq_ge (h0 i) (hlt i)) (sq_nonneg _)) (by positivity)

omit [DecidableEq n] in
/-- Hansen, §28.10, p. 882: `Σhᵢᵢêᵢ² = Σ Xᵢ'(X'X)⁻¹Xᵢ êᵢ² = tr((X'X)⁻¹Σ XᵢXᵢ'êᵢ²)` (for any
weights `êᵢ²`). -/
theorem cv_leverage_trace (X : Matrix n k ℝ) (r : n → ℝ) :
    ∑ i, leverage X i * r i =
      ((Xᵀ * X)⁻¹ * ∑ i, r i • vecMulVec (X i) (X i)).trace := by
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, leverage, trace_mul_comm, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec,
    dotProduct_comm]

end Hansen.ModelSelection
