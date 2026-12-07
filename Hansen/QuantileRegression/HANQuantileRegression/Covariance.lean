/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Conditional
import HANNonparametricRegression.FiniteSample
import HANNonparametricRegression.KernelTable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Covariance matrices of quantile regression (Hansen §§24.7–24.9, pp. 798–801)

Population matrices `Ω_τ = E[XX'ψ_τ²]`, `Q = E[XX']`, `Q_τ = E[XX' f_τ(0 | X)]`
(`omegaTau`, `qMat`, `qTau`, with the conditional density at zero a function `f₀` of `x`).

* **Correct specification** (p. 799, Exercise 24.11): if `Q_τ[Y | X] = X'β_τ` and `F(· | x)` has
  no atoms then `E[ψ_τ² | X = x] = τ(1 − τ)` (`psi_sq_integral`, `psi_sq_cond`) and
  `Ω_τ = τ(1 − τ)Q` (`exercise_24_11`).
* **Quantile independence** (24.19) (Exercise 24.10): `f_τ(0 | x) = f_τ(0)` gives
  `Q_τ = E[XX'] f_τ(0)` (`eq_24_19`), positive definite when `E[XX'] ≻ 0` and `f_τ(0) > 0`
  (`eq_24_19_posDef`); the weaker sufficient condition of p. 798 (`qTau_posDef_of_set`).
* The three levels `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`, `V_τᶜ = τ(1 − τ)Q_τ⁻¹QQ_τ⁻¹`,
  `V_τ⁰ = τ(1 − τ)f_τ(0)⁻²Q⁻¹` (`vTau`, `vTau_correct`, `vTau_indep`), and the rescaling by `σ`
  (`vTau_indep_sigma`).
* Estimators (§24.8): `Q̂ = n⁻¹ Σ XᵢXᵢ'`, the uniform-kernel `Q̂_τ = (2nh)⁻¹ Σ XᵢXᵢ'1{|êᵢ| < h}`,
  which for `X = 1` is Chapter 19's kernel density estimator `f̂(0)` of the residuals with the
  rescaled rectangular kernel (`qHat_tau_scalar`), and `Ω̂_τ = n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. **Printed
  error** (p. 800): `Ω̂_τ` is printed with `1/h`; the printed matrix is `(n/h)Ω̂_τ`
  (`omegaHat_printed_eq`) and differs from the sample analogue of `Ω_τ` (`omegaHat_printed_false`).
  All are positive semidefinite (`omegaHat_posSemidef`, `qHatTau_posSemidef`).
* Clustering (§24.9): `Ω̂^cluster` (`omegaHatCluster`), positive semidefinite, and equal to `Ω̂_τ`
  with one observation per cluster (`omegaHatCluster_singletons`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Hansen.MEstimators (checkFn)
open Hansen.NonparametricRegression (fHat kernRescale rectKernel)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ}

/-- Hansen, Theorem 24.4 (p. 798): `Ω_τ = E[XX'ψ_τ²]`, `ψ_τ = τ − 1{Y < X'β_τ}`. -/
noncomputable def omegaTau (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → Fin k → ℝ) (τ : ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * psiTau τ (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P

/-- Hansen, p. 799: `Q = E[XX']`. -/
noncomputable def qMat (P : Measure Ω) (X : Ω → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j ∂P

/-- Hansen, (24.18), p. 798: `Q_τ = E[XX' f_τ(0 | X)]`, with `f₀(x) = f_τ(0 | x)`. -/
noncomputable def qTau (P : Measure Ω) (X : Ω → Fin k → ℝ) (f₀ : (Fin k → ℝ) → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ ω, X ω i * X ω j * f₀ (X ω) ∂P

/-- Hansen, Theorem 24.4 (p. 798): the sandwich `V_τ = Q_τ⁻¹Ω_τQ_τ⁻¹`. -/
noncomputable def vTau (Qτ Ωτ : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Qτ⁻¹ * Ωτ * Qτ⁻¹

/-- `ψ_τ(y − θ)² = τ² + (1 − 2τ)1{y < θ}`. -/
theorem psiTau_sq (τ θ y : ℝ) :
    psiTau τ (y - θ) ^ 2 = τ ^ 2 + (1 - 2 * τ) * (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
  rw [psiTau_sub_eq]
  by_cases h : y < θ
  · simp only [Set.indicator, Set.mem_Iio, h, ↓reduceIte]
    ring
  · simp only [Set.indicator, Set.mem_Iio, h, ↓reduceIte]
    ring

/-- `E ψ_τ(Y − θ)² = τ² + (1 − 2τ)P(Y < θ)`. -/
theorem psi_sq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (τ θ : ℝ) :
    ∫ y, psiTau τ (y - θ) ^ 2 ∂μ = τ ^ 2 + (1 - 2 * τ) * μ.real (Set.Iio θ) := by
  simp only [psiTau_sq]
  rw [integral_add (integrable_const _)
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul _), integral_const,
    integral_const_mul, integral_indicator_const _ measurableSet_Iio]
  simp

/-- Hansen, p. 799: at the `τ`-quantile of a law without atoms, `E ψ_τ² = τ(1 − τ)`. -/
theorem psi_sq_cond {μ : Measure ℝ} [IsProbabilityMeasure μ] (hatom : ∀ y, μ {y} = 0)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ y, psiTau τ (y - Econometrics.SamplingDistributions.quantile (cdf μ) τ) ^ 2 ∂μ =
      τ * (1 - τ) := by
  rw [psi_sq_integral, quantile_Iio_eq hatom hτ0 hτ1]
  ring

/-- **Exercise 24.11** (Hansen, pp. 799, 810): under correct specification `Q_τ[Y | X] = X'β`
with `F(· | x)` continuous, `Ω_τ = E[XX'ψ_τ²] = τ(1 − τ)Q` (`E‖X‖² < ∞`). -/
theorem exercise_24_11 {Y : Ω → ℝ} {X : Ω → Fin k → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {β : Fin k → ℝ} (hcorrect : ∀ᵐ x ∂(P.map X), condQuantile Y X P τ x = x ⬝ᵥ β)
    (hatom : ∀ᵐ x ∂(P.map X), ∀ y, condDistrib Y X P x {y} = 0) :
    omegaTau P Y X τ β = (τ * (1 - τ)) • qMat P X := by
  ext i j
  simp only [omegaTau, qMat, Matrix.smul_apply, smul_eq_mul]
  set f : (Fin k → ℝ) × ℝ → ℝ := fun p => p.1 i * p.1 j * psiTau τ (p.2 - p.1 ⬝ᵥ β) ^ 2 with hf
  have hlinm : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hfm : Measurable f :=
    (((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply j).comp
      measurable_fst)).mul (((measurable_psiTau τ).comp
        (measurable_snd.sub (hlinm.comp measurable_fst))).pow_const 2)
  have hfi : Integrable f (P.map fun ω => (X ω, Y ω)) := by
    rw [integrable_map_measure hfm.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    refine Integrable.mono' ((hXX i j).norm.const_mul ((|τ| + 1) ^ 2))
      (hfm.comp (hX.prodMk hY)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, hf, Real.norm_eq_abs, abs_mul]
    rw [mul_comm ((|τ| + 1) ^ 2), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    unfold psiTau
    split_ifs
    · exact (abs_sub _ _).trans (by simp)
    · simp
  have h1 : ∫ ω, X ω i * X ω j * psiTau τ (Y ω - X ω ⬝ᵥ β) ^ 2 ∂P =
      ∫ x, ∫ y, f (x, y) ∂(condDistrib Y X P x) ∂(P.map X) := by
    rw [← Measure.integral_compProd (by rwa [compProd_map_condDistrib hX.aemeasurable
      hY.aemeasurable]), compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      integral_map (hX.prodMk hY).aemeasurable hfm.aestronglyMeasurable]
  have h2 : ∫ x, ∫ y, f (x, y) ∂(condDistrib Y X P x) ∂(P.map X) =
      ∫ x, τ * (1 - τ) * (x i * x j) ∂(P.map X) := by
    refine integral_congr_ae ?_
    filter_upwards [hcorrect, hatom] with x hx hxa
    simp only [hf]
    rw [integral_const_mul, ← hx]
    unfold condQuantile
    rw [psi_sq_cond hxa hτ0 hτ1]
    ring
  have hm : Measurable fun a : Fin k → ℝ => a i * a j := by fun_prop
  rw [h1, h2, integral_const_mul, integral_map hX.aemeasurable hm.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
/-- **(24.19)**, Exercise 24.10 (Hansen, pp. 798, 810): under quantile independence
`f_τ(0 | x) = f_τ(0)` for all `x`, `Q_τ = E[XX'] f_τ(0)`. -/
theorem eq_24_19 (X : Ω → Fin k → ℝ) (c : ℝ) :
    qTau P X (fun _ => c) = c • qMat P X := by
  ext i j
  simp only [qTau, qMat, Matrix.smul_apply, smul_eq_mul, integral_mul_const]
  ring

omit [IsProbabilityMeasure P] in
/-- Hansen, p. 798: under quantile independence, (24.18) holds if `E[XX'] ≻ 0` and
`f_τ(0) > 0`. -/
theorem eq_24_19_posDef (X : Ω → Fin k → ℝ) {c : ℝ} (hc : 0 < c) (hQ : (qMat P X).PosDef) :
    (qTau P X (fun _ => c)).PosDef := by
  rw [eq_24_19]
  exact hQ.smul hc

omit [IsProbabilityMeasure P] in
/-- The quadratic form of `qTau`: for bounded measurable `g` and `E‖X‖² < ∞`,
`v'E[XX'g(X)]v = E[(X'v)²g(X)]` (and the integrand is integrable). -/
theorem qTau_quadForm {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) (v : Fin k → ℝ)
    {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) (hB : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable (fun ω => (X ω ⬝ᵥ v) ^ 2 * g (X ω)) P ∧
      v ⬝ᵥ (qTau P X g).mulVec v = ∫ ω, (X ω ⬝ᵥ v) ^ 2 * g (X ω) ∂P := by
  obtain ⟨B, hB⟩ := hB
  have hint : ∀ i j, Integrable (fun ω => v i * (X ω i * X ω j * g (X ω) * v j)) P := by
    intro i j
    refine Integrable.const_mul (Integrable.mul_const ?_ _) _
    refine Integrable.mono' ((hXX i j).norm.const_mul B)
      ((hXX i j).1.mul (hg.comp hX).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  have hpt : ∀ ω, (X ω ⬝ᵥ v) ^ 2 * g (X ω) =
      ∑ i, ∑ j, v i * (X ω i * X ω j * g (X ω) * v j) := by
    intro ω
    simp only [dotProduct]
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hI : Integrable (fun ω => ∑ i, ∑ j, v i * (X ω i * X ω j * g (X ω) * v j)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  simp only [hpt]
  refine ⟨hI, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [dotProduct, Matrix.mulVec, qTau]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_const]

omit [IsProbabilityMeasure P] in
/-- Hansen, p. 798, the weaker sufficient condition for (24.18): if `f₀ ≥ 0`, `f₀ ≤ D`,
`f₀ ≥ c > 0` on a set `S` and `E[XX' 1{X ∈ S}] ≻ 0` (`E‖X‖² < ∞`), then `Q_τ ≻ 0`. -/
theorem qTau_posDef_of_set {X : Ω → Fin k → ℝ} (hX : Measurable X)
    (hXX : ∀ i j, Integrable (fun ω => X ω i * X ω j) P) {f₀ : (Fin k → ℝ) → ℝ}
    (hf₀ : Measurable f₀) {D : ℝ} (hfD : ∀ x, f₀ x ≤ D) (hf0 : ∀ x, 0 ≤ f₀ x) {S : Set (Fin k → ℝ)}
    (hS : MeasurableSet S) {c : ℝ} (hc : 0 < c) (hfc : ∀ x ∈ S, c ≤ f₀ x)
    (hQS : (qTau P X (S.indicator fun _ => 1)).PosDef) : (qTau P X f₀).PosDef := by
  have hsymm : (qTau P X f₀).IsHermitian := by
    ext i j
    simp only [qTau, Matrix.conjTranspose_apply, star_trivial]
    congr 1
    funext ω
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_
  simp only [star_trivial]
  have hquad := fun g hg hB => qTau_quadForm (P := P) hX hXX v (g := g) hg hB
  obtain ⟨hi1, he1⟩ := hquad f₀ hf₀ ⟨max D 0, fun x => by
    rw [abs_of_nonneg (hf0 x)]
    exact (hfD x).trans (le_max_left _ _)⟩
  obtain ⟨hi2, he2⟩ := hquad (S.indicator fun _ => 1) (measurable_const.indicator hS)
    ⟨1, fun x => by
      simp only [Set.indicator]
      split_ifs <;> simp⟩
  have hpos := hQS.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos
  rw [he2] at hpos
  rw [he1]
  have hle : ∫ ω, c * ((X ω ⬝ᵥ v) ^ 2 * (S.indicator (fun _ => (1 : ℝ)) (X ω))) ∂P ≤
      ∫ ω, (X ω ⬝ᵥ v) ^ 2 * f₀ (X ω) ∂P := by
    refine integral_mono (hi2.const_mul c) hi1 fun ω => ?_
    simp only [Set.indicator]
    split_ifs with h
    · nlinarith [hfc _ h, sq_nonneg (X ω ⬝ᵥ v)]
    · simp only [mul_zero]
      exact mul_nonneg (sq_nonneg _) (hf0 _)
  rw [integral_const_mul] at hle
  nlinarith

/-! ### The three asymptotic covariance matrices -/

/-- Hansen, p. 799, correct specification: with `Ω_τ = τ(1 − τ)Q`,
`V_τ = V_τᶜ = τ(1 − τ)Q_τ⁻¹QQ_τ⁻¹`. -/
theorem vTau_correct (Qτ Q : Matrix (Fin k) (Fin k) ℝ) (τ : ℝ) :
    vTau Qτ ((τ * (1 - τ)) • Q) = (τ * (1 - τ)) • (Qτ⁻¹ * Q * Qτ⁻¹) := by
  simp only [vTau, Matrix.mul_smul, Matrix.smul_mul]

/-- Hansen, p. 799, quantile independence: with `Q_τ = f_τ(0)Q` (`f_τ(0) ≠ 0`, `Q` invertible)
and `Ω_τ = τ(1 − τ)Q`, `V_τ = V_τ⁰ = τ(1 − τ)f_τ(0)⁻²Q⁻¹`. -/
theorem vTau_indep (Q : Matrix (Fin k) (Fin k) ℝ) (hQ : IsUnit Q.det) {f : ℝ} (hf : f ≠ 0)
    (τ : ℝ) : vTau (f • Q) ((τ * (1 - τ)) • Q) = (τ * (1 - τ) / f ^ 2) • Q⁻¹ := by
  have hinv : (f • Q)⁻¹ = f⁻¹ • Q⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hQ, smul_smul,
      inv_mul_cancel₀ hf, one_smul]
  simp only [vTau, hinv, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
  congr 1
  field_simp

/-- Hansen, p. 799: with `u = e/σ` and `g_τ(0) = σf_τ(0)`,
`V_τ⁰ = τ(1 − τ)g_τ(0)⁻²σ²Q⁻¹`, a scale multiple of the homoskedastic least-squares matrix
`σ²Q⁻¹`. -/
theorem vTau_indep_sigma (Q : Matrix (Fin k) (Fin k) ℝ) {f σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) :
    (τ * (1 - τ) / f ^ 2) • Q⁻¹ = (τ * (1 - τ) / (σ * f) ^ 2) • (σ ^ 2 • Q⁻¹) := by
  rw [smul_smul]
  congr 1
  by_cases hf : f = 0
  · simp [hf]
  · field_simp

/-! ### Estimators (§24.8) and clustering (§24.9) -/

variable {n : ℕ}

/-- Hansen, p. 799: `Q̂ = n⁻¹ Σ XᵢXᵢ'`. -/
noncomputable def qHat (X : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 799: `Q̂_τ = (2nh)⁻¹ Σ XᵢXᵢ' 1{|êᵢ| < h}` (uniform kernel, bandwidth `h`). -/
noncomputable def qHatTau (X : Fin n → Fin k → ℝ) (e : Fin n → ℝ) (h : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (2 * n * h)⁻¹ • ∑ i, (if |e i| < h then (1 : ℝ) else 0) • Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 800 (corrected): `Ω̂_τ = n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. -/
noncomputable def omegaHat (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, ψ i ^ 2 • Matrix.vecMulVec (X i) (X i)

/-- Hansen, p. 800, as printed: `Ω̂_τ = h⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²`. -/
noncomputable def omegaHatPrinted (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) (h : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  h⁻¹ • ∑ i, ψ i ^ 2 • Matrix.vecMulVec (X i) (X i)

/-- **Printed error** (Hansen, p. 800): the printed `Ω̂_τ` is `(n/h)` times the sample analogue
`n⁻¹ Σ XᵢXᵢ'ψ̂ᵢ²` of `Ω_τ = E[XX'ψ_τ²]`; no bandwidth enters `Ω̂_τ`. -/
theorem omegaHat_printed_eq (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) {h : ℝ} (hn : n ≠ 0) :
    omegaHatPrinted X ψ h = ((n : ℝ) / h) • omegaHat X ψ := by
  simp only [omegaHatPrinted, omegaHat, smul_smul]
  congr 1
  field_simp

/-- **Printed error** (Hansen, p. 800): one observation `X = 1`, `ψ̂ = 1`, bandwidth `h = 1/2`:
the printed `Ω̂_τ` is `2`, the sample second moment `E_n[X²ψ̂²]` is `1`. -/
theorem omegaHat_printed_false :
    omegaHatPrinted (n := 1) (k := 1) (fun _ _ => 1) (fun _ => 1) (1 / 2) 0 0 = 2 ∧
      omegaHat (n := 1) (k := 1) (fun _ _ => 1) (fun _ => 1) 0 0 = 1 := by
  simp [omegaHatPrinted, omegaHat, Matrix.vecMulVec]

/-- `aa'` is positive semidefinite. -/
theorem psd_vecMulVec_self (a : Fin k → ℝ) : (Matrix.vecMulVec a a).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star a

/-- `Ω̂_τ` is positive semidefinite. -/
theorem omegaHat_posSemidef (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ) :
    (omegaHat X ψ).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  exact (psd_vecMulVec_self (X i)).smul (sq_nonneg _)

/-- `Q̂_τ` is positive semidefinite (`h > 0`). -/
theorem qHatTau_posSemidef (X : Fin n → Fin k → ℝ) (e : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    (qHatTau X e h).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (by positivity))
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  refine (psd_vecMulVec_self (X i)).smul ?_
  split_ifs <;> norm_num

/-- Hansen, p. 799: with a single regressor `X = 1`, the uniform-kernel `Q̂_τ` is Chapter 19's
kernel density estimator (19.19) of the residuals at `0`, `f̂(0) = (nh)⁻¹ Σ K(êᵢ/h)`, with the
uniform kernel `K(u) = ½1{|u| < 1}` = the rectangular kernel of Table 19.1 rescaled by `√3`. -/
theorem qHat_tau_scalar (e : Fin n → ℝ) {h : ℝ} (hh : 0 < h) :
    qHatTau (k := 1) (fun _ _ => 1) e h 0 0 =
      fHat (kernRescale rectKernel (Real.sqrt 3)) e 0 h := by
  have hK : ∀ u : ℝ, kernRescale rectKernel (Real.sqrt 3) u = if |u| < 1 then 1 / 2 else 0 := by
    intro u
    have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
    simp only [kernRescale, rectKernel, Set.indicator, Set.mem_Ioo]
    have e1 : (-Real.sqrt 3 < Real.sqrt 3 * u ∧ Real.sqrt 3 * u < Real.sqrt 3) ↔ |u| < 1 := by
      rw [abs_lt]
      constructor
      · rintro ⟨a, b⟩
        constructor <;> nlinarith
      · rintro ⟨a, b⟩
        constructor <;> nlinarith
    by_cases hu : |u| < 1
    · simp only [e1, hu, ↓reduceIte]
      field_simp
    · simp only [e1, hu, ↓reduceIte, mul_zero]
  simp only [qHatTau, fHat, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_one, sub_zero, hK]
  have he : ∀ i, (|e i / h| < 1) ↔ |e i| < h := by
    intro i
    rw [abs_div, abs_of_pos hh, div_lt_one hh]
  simp only [he]
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · field_simp
  · simp

/-- Hansen, §24.9, p. 800: the cluster-robust `Ω̂^cluster = n⁻¹ Σ_g (Σ_{ℓ ∈ g} X_ℓψ̂_ℓ)(Σ_{ℓ ∈ g}
X_ℓψ̂_ℓ)'`, for clusters `g : Fin n → Fin G` (observation `i` lies in cluster `g i`). -/
noncomputable def omegaHatCluster {G : ℕ} (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n → Fin G) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • ∑ c, Matrix.vecMulVec (∑ i ∈ Finset.univ.filter (fun i => g i = c), ψ i • X i)
    (∑ i ∈ Finset.univ.filter (fun i => g i = c), ψ i • X i)

/-- `Ω̂^cluster` is positive semidefinite. -/
theorem omegaHatCluster_posSemidef {G : ℕ} (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n → Fin G) : (omegaHatCluster X ψ g).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.2 (Nat.cast_nonneg n))
  exact Matrix.posSemidef_sum _ fun c _ => psd_vecMulVec_self _

/-- Hansen, §24.9: with one observation per cluster (`g` a bijection), `Ω̂^cluster = Ω̂_τ`. -/
theorem omegaHatCluster_singletons (X : Fin n → Fin k → ℝ) (ψ : Fin n → ℝ)
    (g : Fin n ≃ Fin n) : omegaHatCluster X ψ g = omegaHat X ψ := by
  unfold omegaHatCluster omegaHat
  congr 1
  rw [← Equiv.sum_comp g]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : Finset.univ.filter (fun j => g j = g i) = {i} := by
    ext j
    simp [g.injective.eq_iff]
  rw [hf, Finset.sum_singleton, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, sq]

end Hansen.QuantileRegression
