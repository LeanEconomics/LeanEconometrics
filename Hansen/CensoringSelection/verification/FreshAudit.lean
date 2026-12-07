import EMFSamplingDistributions.TruncatedNormal
import EMFSamplingDistributions.MillsRatio
import HAYMaximumLikelihoodExamples.Tobit
import EMFSamplingDistributions.GaussianConditioning
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import EMFExtremumEstimators.MaximumLikelihood
import EMFErgodicStationary.Ergodic
import EMFExtremumEstimators.ConditionalML
import HANQuantileRegression.Conditional
import Mathlib.Probability.CDF
import HANBinaryChoice.IVProbit
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import HAYSingleEquationGMM.Setup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import EMFExtremumEstimators.GMMNormality
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Censored regression functions (Hansen, §§27.2–27.3, pp. 853–856)

The Tobit (Type 1) censored regression model (27.1): `Y* = X'β + e`, `e | X ~ N(0, σ²)`,
`Y = max(Y*, 0)`, and the truncated variable `Y# = Y` if `Y > 0` (missing otherwise). The
regressors are held fixed at `X = x` (the conditioning on `X`), the error is a random variable `e`
with `e ~ N(0, σ²)`; the truncated distribution is the law of `Y*` conditional on `Y* > 0`
(Mathlib's conditional measure `P[|Y* > 0]`).

* `censY`, `eq_27_1`: the censoring rule; `Y* ≤ Y` and `Y = 0` iff `Y* ≤ 0` (`cens_le`,
  `cens_eq_zero_iff`).
* `cens_hasLaw_latent`: `Y* | X = x ~ N(x'β, σ²)`.
* `cens_prob`: the censoring probability `P[Y* < 0 | X] = P[Y = 0 | X] = Φ(−X'β/σ)` (F3
  `tn_prob_Iic`, Hayashi `eq_8_3_5`).
* `eq_27_2`, `eq_27_3`: the censored mean `m(x) = x'βΦ(x'β/σ) + σφ(x'β/σ)` and the truncated
  mean `m#(x) = x'β + σλ(x'β/σ)`, `λ = φ/Φ` (corollaries of F3 `tn_censored_mean`,
  `tn_truncated_mean`).
* `cens_mean_order`: `m*(x) < m(x) < m#(x)` (F3 `tn_mean_order`; the book states the weak
  inequalities, strict when the censoring probability is positive, which under normality it always
  is).
* Slopes (marginal effects) of the regression functions in Figure 27.2(a), and the attenuation
  noted on p. 863 ("censoring attenuates (flattens) the regression function"):
  `cens_hasDerivAt_censMean`, `cens_hasFDerivAt_censored` (`∂m(x)/∂x = βΦ(x'β/σ)`),
  `cens_hasDerivAt_truncMean`, `cens_hasFDerivAt_truncated`
  (`∂m#(x)/∂x = β(1 − λ(a)(a + λ(a)))`, `a = x'β/σ`), with the factors strictly between `0` and
  `1` (`cens_factor_bounds`).

The numerical censoring probabilities of Figure 27.2(b) (98%, 50%, 2%) are not formalised.
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, (27.1)**, p. 854: the censoring rule `Y = max(Y*, 0)`. -/
noncomputable def censY (ys : ℝ) : ℝ := max ys 0

/-- **Hansen, (27.1)**, p. 854: `Y = Y*` if `Y* > 0` and `Y = 0` otherwise; this is Hayashi's
censoring rule (8.3.2)–(8.3.3) with `c = 0` (Hayashi `eq_8_3_3`). -/
theorem eq_27_1 (ys : ℝ) : censY ys = if 0 < ys then ys else 0 :=
  (eq_8_3_3 ys 0).symm

/-- Hansen, p. 856: `Y* ≤ Y` and `0 ≤ Y`. -/
theorem cens_le (ys : ℝ) : ys ≤ censY ys ∧ 0 ≤ censY ys :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- `|max(Y*, 0)| ≤ |Y*|`. -/
theorem cens_abs_le (a : ℝ) : |censY a| ≤ |a| := by
  rcases le_total a 0 with h | h
  · rw [censY, max_eq_right h, abs_zero]
    exact abs_nonneg a
  · rw [censY, max_eq_left h]

/-- Hansen, p. 854: `Y = 0` exactly when `Y* ≤ 0` (Hayashi `eq_8_3_7`). -/
theorem cens_eq_zero_iff (ys : ℝ) : censY ys = 0 ↔ ys ≤ 0 :=
  max_eq_right_iff

/-- Hansen, (27.1), p. 854: with `x` fixed and `e ~ N(0, σ²)`, `Y* = x'β + e ~ N(x'β, σ²)`. -/
theorem cens_hasLaw_latent {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0}
    (he : HasLaw e (gaussianReal 0 v) P) (x β : Fin k → ℝ) :
    HasLaw (fun ω ↦ x ⬝ᵥ β + e ω) (gaussianReal (x ⬝ᵥ β) v) P := by
  have hc : HasLaw (fun t : ℝ ↦ x ⬝ᵥ β + t) (gaussianReal (x ⬝ᵥ β) v) (gaussianReal 0 v) := by
    refine ⟨(measurable_const_add _).aemeasurable, ?_⟩
    rw [show (fun t : ℝ ↦ x ⬝ᵥ β + t) = (fun t ↦ t + x ⬝ᵥ β) from funext fun t ↦ add_comm _ _,
      gaussianReal_map_add_const, zero_add]
  exact hc.comp he

/-- **Hansen, §27.3**, p. 855: the censoring probability
`P[Y* < 0 | X = x] = P[Y = 0 | X = x] = P[e < −x'β] = Φ(−x'β/σ)`. -/
theorem cens_prob {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    P.real {ω | x ⬝ᵥ β + e ω < 0} = normCDF (-(x ⬝ᵥ β) / √(v : ℝ)) ∧
      P.real {ω | censY (x ⬝ᵥ β + e ω) = 0} = normCDF (-(x ⬝ᵥ β) / √(v : ℝ)) := by
  have hY := cens_hasLaw_latent he x β
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hIic : P.real {ω | censY (x ⬝ᵥ β + e ω) = 0} = normCDF (-(x ⬝ᵥ β) / √(v : ℝ)) := by
    have e1 : {ω | censY (x ⬝ᵥ β + e ω) = 0} = (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic 0 := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, cens_eq_zero_iff]
    rw [e1, ← map_measureReal_apply hYm measurableSet_Iic, hY.map_eq, tn_prob_Iic _ hv,
      zero_sub]
  refine ⟨?_, hIic⟩
  rw [← hIic]
  have e1 : {ω | x ⬝ᵥ β + e ω < 0} = (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iio 0 := rfl
  have e2 : {ω | censY (x ⬝ᵥ β + e ω) = 0} = (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, cens_eq_zero_iff]
  rw [e1, e2, ← map_measureReal_apply hYm measurableSet_Iio,
    ← map_measureReal_apply hYm measurableSet_Iic, hY.map_eq]
  have := nullSingletonClass_gaussianReal (μ := x ⬝ᵥ β) hv
  exact measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0))

/-- The censored regression function `m(x) = μΦ(μ/σ) + σφ(μ/σ)` as a function of the latent mean
`μ = x'β`. -/
noncomputable def censMean (σ μ : ℝ) : ℝ := μ * normCDF (μ / σ) + σ * normPDF (μ / σ)

/-- The truncated regression function `m#(x) = μ + σλ(μ/σ)`, `λ = φ/Φ`, as a function of the
latent mean `μ = x'β`. -/
noncomputable def truncMean (σ μ : ℝ) : ℝ := μ + σ * millsLower (μ / σ)

/-- **Hansen, (27.2)**, p. 856 (Exercise 27.1): the censored mean
`m(x) = E[Y | X = x] = x'βΦ(x'β/σ) + σφ(x'β/σ)` (F3 `tn_censored_mean`). -/
theorem eq_27_2 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    ∫ ω, censY (x ⬝ᵥ β + e ω) ∂P = censMean √(v : ℝ) (x ⬝ᵥ β) := by
  have hY := cens_hasLaw_latent he x β
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hcm : Measurable fun y : ℝ ↦ censY y := measurable_id.max measurable_const
  rw [← integral_map hYm.aemeasurable hcm.aestronglyMeasurable, hY.map_eq]
  exact tn_censored_mean _ hv

/-- **Hansen, (27.3)**, p. 856 (Exercise 27.1): the truncated mean
`m#(x) = E[Y# | X = x] = E[Y* | Y* > 0, X = x] = x'β + σλ(x'β/σ)` (F3 `tn_truncated_mean`). -/
theorem eq_27_3 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) =
      truncMean √(v : ℝ) (x ⬝ᵥ β) := by
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have h := tn_hasLaw_cond (cens_hasLaw_latent he x β) hYm (measurableSet_Ioi (a := (0 : ℝ)))
  rw [h.integral_eq]
  exact tn_truncated_mean _ hv

/-- **Hansen, §27.3**, p. 856: `m*(x) < m(x) < m#(x)`, with `m*(x) = x'β` (F3 `tn_mean_order`). The
book states the weak inequalities, strict when the censoring probability is positive; under
normality the censoring probability `Φ(−x'β/σ)` is always positive. -/
theorem cens_mean_order {k : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (x β : Fin k → ℝ) :
    x ⬝ᵥ β < censMean √(v : ℝ) (x ⬝ᵥ β) ∧
      censMean √(v : ℝ) (x ⬝ᵥ β) < truncMean √(v : ℝ) (x ⬝ᵥ β) :=
  tn_mean_order _ hv

/-- The slope of the censored regression function: `dm/dμ = Φ(μ/σ)`. -/
theorem cens_hasDerivAt_censMean {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    HasDerivAt (censMean σ) (normCDF (μ / σ)) μ := by
  have hd : HasDerivAt (fun t ↦ t / σ) (1 / σ) μ := (hasDerivAt_id μ).div_const σ
  have h1 := (hasDerivAt_id μ).mul ((ncdf_hasDerivAt (μ / σ)).comp μ hd)
  have h2 := ((ncdf_hasDerivAt_pdf (μ / σ)).comp μ hd).const_mul σ
  have h := h1.add h2
  have ef : censMean σ = fun t ↦ id t * (normCDF ∘ fun t ↦ t / σ) t +
      σ * (normPDF ∘ fun t ↦ t / σ) t := rfl
  rw [ef]
  convert h using 1
  simp only [id, Function.comp_def]
  field_simp
  ring

/-- The slope of the truncated regression function:
`dm#/dμ = 1 + λ'(μ/σ) = 1 − λ(a)(a + λ(a))`, `a = μ/σ`. -/
theorem cens_hasDerivAt_truncMean {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    HasDerivAt (truncMean σ)
      (1 - millsLower (μ / σ) * (μ / σ + millsLower (μ / σ))) μ := by
  have hd : HasDerivAt (fun t ↦ t / σ) (1 / σ) μ := (hasDerivAt_id μ).div_const σ
  have h := (hasDerivAt_id μ).add (((mills_hasDerivAt_lower (μ / σ)).comp μ hd).const_mul σ)
  have ef : truncMean σ = fun t ↦ id t + σ * (millsLower ∘ fun t ↦ t / σ) t := rfl
  rw [ef]
  convert h using 1
  field_simp
  ring

/-- Hansen, p. 863 ("censoring attenuates (flattens) the regression function"): the slope factors
of the censored and truncated regression functions lie strictly between `0` and `1`:
`0 < Φ(a) < 1` and `0 < 1 − λ(a)(a + λ(a)) < 1` (F3 `tn_millsLower_factor`). -/
theorem cens_factor_bounds (a : ℝ) :
    (0 < normCDF a ∧ normCDF a < 1) ∧
      (0 < 1 - millsLower a * (a + millsLower a) ∧ 1 - millsLower a * (a + millsLower a) < 1) := by
  obtain ⟨h1, h2⟩ := tn_millsLower_factor a
  exact ⟨⟨ncdf_pos a, ncdf_lt_one a⟩, by linarith, by linarith⟩

/-- Hansen, §27.3, Figure 27.2(a): the marginal effect of the censored regression function,
`∂m(x)/∂x = βΦ(x'β/σ)`: `x ↦ m(x)` has Fréchet derivative `h ↦ Φ(x'β/σ)β'h`. -/
theorem cens_hasFDerivAt_censored {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (β x : Fin k → ℝ) :
    HasFDerivAt (fun x ↦ censMean σ (x ⬝ᵥ β)) (normCDF (x ⬝ᵥ β / σ) • logitL β) x := by
  have hl : HasFDerivAt (fun x : Fin k → ℝ ↦ x ⬝ᵥ β) (logitL β) x := by
    have := (logitL β).hasFDerivAt (x := x)
    convert this using 1
    funext y
    rw [logitL_apply, dotProduct_comm]
  exact (cens_hasDerivAt_censMean hσ (x ⬝ᵥ β)).comp_hasFDerivAt x hl

/-- Hansen, §27.3, Figure 27.2(a): the marginal effect of the truncated regression function,
`∂m#(x)/∂x = β(1 − λ(a)(a + λ(a)))`, `a = x'β/σ`. -/
theorem cens_hasFDerivAt_truncated {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (β x : Fin k → ℝ) :
    HasFDerivAt (fun x ↦ truncMean σ (x ⬝ᵥ β))
      ((1 - millsLower (x ⬝ᵥ β / σ) * (x ⬝ᵥ β / σ + millsLower (x ⬝ᵥ β / σ))) • logitL β) x := by
  have hl : HasFDerivAt (fun x : Fin k → ℝ ↦ x ⬝ᵥ β) (logitL β) x := by
    have := (logitL β).hasFDerivAt (x := x)
    convert this using 1
    funext y
    rw [logitL_apply, dotProduct_comm]
  exact (cens_hasDerivAt_truncMean hσ (x ⬝ᵥ β)).comp_hasFDerivAt x hl

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bias of least squares: Greene's formula (Hansen, §27.4, pp. 856–857)

Write the censored model with an explicit intercept, `Y* = α + X'β + e`, `Y = max(Y*, 0)`, with
`X ~ N(0, Σ)` (a Gaussian vector with mean zero), `e ~ N(0, σ²)` and `e` independent of `X`.
Greene (1981) showed that the best linear predictor slope of `Y` on `X` is (27.4)
`β_BLP = β(1 − π)`, `π = P[Y = 0]`. Hansen's derivation uses Goldberger's trick, which is
followed here.

* `greene_partial`, `greene_goldberger`: Goldberger's identity
  `E[(Y* − α)Y* | Y* > 0] = σ_Y²` for `Y* ~ N(α, σ_Y²)` (from the truncated-normal moments of
  F3, `tn_partial_mean_Ioi`, `tn_partial_sq_Ioi`); `greene_shift` is the form
  `E[(Y* − α) max(Y*, 0)] = σ_Y² P[Y* > 0]` used below.
* `greene_latent_law`: `Y* − α ~ N(0, σ_Y²)` with `σ_Y² = σ² + var(X'β) ≥ σ²`
  (Hansen: `σ_Y² = σ² + β'Σβ`, `greene_var_eq`).
* `greene_cross`: the projection step. The projection of `X_j` on `Y*` is
  `X_j = cov(X_j, Y*)σ_Y⁻²(Y* − α) + u` with `u` independent of `Y*` (F3 `gc_biv_indep`, since
  `(Y*, X_j)` is a Gaussian pair, Mathlib `IndepFun.hasGaussianLaw`), so
  `E[X_j Y] = E[X_j Y* | Y* > 0](1 − π) = E[X_j Y*](1 − π)`.
* `eq_27_4`: Greene's formula `β_BLP = E[XX']⁻¹E[XY] = β(1 − π)`.
* `greene_instance`: the hypotheses hold (one standard normal regressor and an independent
  standard normal error on `ℝ × ℝ`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Goldberger's identity, partial form (Hansen, p. 857): for `Y* ~ N(α, σ_Y²)`,
`∫_{Y* > 0} (Y* − α)Y* = σ_Y² P[Y* > 0]`. -/
theorem greene_partial (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y in Set.Ioi 0, (y - α) * y ∂(gaussianReal α w) =
      (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
  have hi1 : Integrable (fun y : ℝ ↦ y) (gaussianReal α w) :=
    (memLp_id_gaussianReal (μ := α) (v := w) 1).integrable le_rfl
  have hi2 : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal α w) :=
    (memLp_id_gaussianReal (μ := α) (v := w) 2).integrable_sq
  have e : ∀ y : ℝ, (y - α) * y = y ^ 2 - α * y := fun y ↦ by ring
  simp_rw [e]
  rw [integral_sub hi2.integrableOn (hi1.const_mul α).integrableOn, integral_const_mul,
    tn_partial_sq_Ioi α hw 0, tn_partial_mean_Ioi α hw 0, tn_prob_Ioi α hw 0]
  have hσ : 0 < √(w : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hws : (w : ℝ) / √(w : ℝ) = √(w : ℝ) := by
    rw [div_eq_iff hσ.ne', Real.mul_self_sqrt w.coe_nonneg]
  have hwu : (w : ℝ) * ((0 - α) / √(w : ℝ)) = -(α * √(w : ℝ)) := by
    calc (w : ℝ) * ((0 - α) / √(w : ℝ)) = -α * ((w : ℝ) / √(w : ℝ)) := by ring
      _ = -(α * √(w : ℝ)) := by rw [hws]; ring
  linear_combination normPDF ((0 - α) / √(w : ℝ)) * hwu

/-- **Goldberger's identity** (Hansen, §27.4, p. 857):
`E[(Y* − α)Y* | Y* > 0] = var[Y* | Y* > 0] + (E[Y* | Y* > 0] − α)E[Y* | Y* > 0] = σ_Y²`
for `Y* ~ N(α, σ_Y²)`. -/
theorem greene_goldberger (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y, (y - α) * y ∂((gaussianReal α w)[|Set.Ioi 0]) = w := by
  rw [tn_integral_cond, greene_partial α hw]
  have hp : 0 < (gaussianReal α w).real (Set.Ioi 0) := by
    rw [tn_prob_Ioi α hw 0]
    linarith [ncdf_lt_one ((0 - α) / √(w : ℝ))]
  field_simp

/-- Goldberger's identity in the form used for (27.4): for `T ~ N(0, σ_Y²)` and `Y* = α + T`,
`E[T max(Y*, 0)] = σ_Y² P[Y* > 0]`. -/
theorem greene_shift (α : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ t, t * max (α + t) 0 ∂(gaussianReal 0 w) =
      (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
  rw [← greene_partial α hw, ← integral_indicator measurableSet_Ioi]
  have hmap : gaussianReal α w = (gaussianReal 0 w).map (fun t ↦ t + α) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [hmap, integral_map (measurable_add_const α).aemeasurable]
  · congr 1
    funext t
    by_cases ht : 0 < t + α
    · rw [Set.indicator_of_mem (show t + α ∈ Set.Ioi 0 from ht), add_comm α t,
        max_eq_left ht.le]
      ring
    · rw [Set.indicator_of_notMem (show t + α ∉ Set.Ioi 0 from ht), add_comm α t,
        max_eq_right (not_lt.1 ht), mul_zero]
  · exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).aestronglyMeasurable

/-- The Gaussian pair `(X, e)`: a Gaussian vector and an independent normal error are jointly
Gaussian (Mathlib `IndepFun.hasGaussianLaw`). -/
theorem greene_pair {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P) :
    HasGaussianLaw (fun ω ↦ (X ω, e ω)) P :=
  IndepFun.hasGaussianLaw hX he.hasGaussianLaw hind

/-- For each coordinate `j`, `(X'β + e, X_j)` is a Gaussian pair. -/
theorem greene_pair_coord {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P)
    (β : Fin k → ℝ) (j : Fin k) :
    HasGaussianLaw (fun ω ↦ (X ω ⬝ᵥ β + e ω, X ω j)) P := by
  let L : (Fin k → ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
    ((logitL β).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
      ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ))
  have h := (greene_pair hX he hind).map_fun L
  have hf : (fun ω ↦ L (X ω, e ω)) = fun ω ↦ (X ω ⬝ᵥ β + e ω, X ω j) := by
    funext ω
    simp only [L, ContinuousLinearMap.prod_apply, _root_.add_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, logitL_apply,
      dotProduct_comm β]
  rwa [hf] at h

/-- `X'β + e` is Gaussian. -/
theorem greene_index_gauss {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (he : HasLaw e (gaussianReal 0 v) P) (hind : IndepFun X e P)
    (β : Fin k → ℝ) : HasGaussianLaw (fun ω ↦ X ω ⬝ᵥ β + e ω) P := by
  let L : (Fin k → ℝ) × ℝ →L[ℝ] ℝ :=
    (logitL β).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ) +
      ContinuousLinearMap.snd ℝ (Fin k → ℝ) ℝ
  have h := (greene_pair hX he hind).map_fun L
  have hf : (fun ω ↦ L (X ω, e ω)) = fun ω ↦ X ω ⬝ᵥ β + e ω := by
    funext ω
    simp only [L, _root_.add_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      logitL_apply, dotProduct_comm β]
  rwa [hf] at h

/-- The means: `E[X'β] = 0` and `E[X'β + e] = 0` when `E X = 0` and `E e = 0`. -/
theorem greene_mean {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (he : HasLaw e (gaussianReal 0 v) P)
    (β : Fin k → ℝ) : ∫ ω, X ω ⬝ᵥ β ∂P = 0 ∧ ∫ ω, X ω ⬝ᵥ β + e ω ∂P = 0 := by
  have hc : ∀ l, Integrable (fun ω ↦ X ω l) P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).integrable
  have h1 : ∫ ω, X ω ⬝ᵥ β ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun l _ ↦ (hc l).mul_const _]
    simp [integral_mul_const, hX0]
  have he0 : ∫ ω, e ω ∂P = 0 := by
    rw [he.integral_eq, integral_id_gaussianReal]
  refine ⟨h1, ?_⟩
  have hi : Integrable (fun ω ↦ X ω ⬝ᵥ β) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun l _ ↦ (hc l).mul_const _
  rw [integral_add hi he.hasGaussianLaw.integrable, h1, he0, add_zero]

/-- **Hansen, §27.4**, p. 856: `Y* − α = X'β + e ~ N(0, σ_Y²)` with
`σ_Y² = var(X'β) + σ²`. -/
theorem greene_latent_law {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (he : HasLaw e (gaussianReal 0 v) P)
    (hind : IndepFun X e P) (β : Fin k → ℝ) :
    HasLaw (fun ω ↦ X ω ⬝ᵥ β + e ω)
        (gaussianReal 0 (Var[fun ω ↦ X ω ⬝ᵥ β; P] + v).toNNReal) P ∧
      Var[fun ω ↦ X ω ⬝ᵥ β + e ω; P] = Var[fun ω ↦ X ω ⬝ᵥ β; P] + v := by
  have hd : HasGaussianLaw (fun ω ↦ X ω ⬝ᵥ β) P := by
    have := hX.map_fun (logitL β)
    simpa only [logitL_apply, dotProduct_comm β] using this
  have hind' : IndepFun (fun ω ↦ X ω ⬝ᵥ β) e P :=
    hind.comp (φ := fun x : Fin k → ℝ ↦ x ⬝ᵥ β) (ψ := id)
      (Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).mul_const _) measurable_id
  have hve : Var[e; P] = v := by
    rw [he.variance_eq, variance_id_gaussianReal]
  have hvar : Var[fun ω ↦ X ω ⬝ᵥ β + e ω; P] = Var[fun ω ↦ X ω ⬝ᵥ β; P] + v := by
    rw [hind'.variance_fun_add hd.memLp_two he.hasGaussianLaw.memLp_two, hve]
  refine ⟨⟨(greene_index_gauss hX he hind β).aemeasurable, ?_⟩, hvar⟩
  rw [(greene_index_gauss hX he hind β).map_eq_gaussianReal, (greene_mean hX hX0 he β).2, hvar]

/-- Hansen, p. 856: `σ_Y² = σ² + β'Σβ`, `Σ = E[XX']` (for mean-zero `X`). -/
theorem greene_var_eq {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0) (β : Fin k → ℝ) :
    Var[fun ω ↦ X ω ⬝ᵥ β; P] = β ⬝ᵥ (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P) *ᵥ β := by
  have hP := hX.isProbabilityMeasure
  have hc : ∀ l, MemLp (fun ω ↦ X ω l) 2 P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).memLp_two
  have hd : MemLp (fun ω ↦ X ω ⬝ᵥ β) 2 P := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun l _ ↦ (hc l).mul_const _
  have h0 : ∫ ω, X ω ⬝ᵥ β ∂P = 0 := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun l _ ↦ ((hc l).integrable one_le_two).mul_const _]
    simp [integral_mul_const, hX0]
  have hm : ∀ i l, Integrable (fun ω ↦ X ω i * X ω l) P := fun i l ↦ (hc i).integrable_mul (hc l)
  have hpt : ∀ ω, (X ω ⬝ᵥ β) ^ 2 = ∑ i, β i * ∑ l, X ω i * X ω l * β l := fun ω ↦ by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [variance_eq_sub hd, h0]
  simp only [Pi.pow_apply, hpt]
  rw [integral_finsetSum _ fun i _ ↦ (integrable_finsetSum _ fun l _ ↦
    (hm i l).mul_const _).const_mul _]
  simp only [dotProduct, mulVec, Matrix.of_apply]
  norm_num
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ (hm i l).mul_const _]
  simp only [integral_mul_const]

/-- **Hansen, §27.4**, p. 857, the projection step: for every regressor `X_j`,
`E[X_j Y] = E[X_j Y* | Y* > 0](1 − π) = E[X_j Y*](1 − π)`, `π = P[Y = 0]`. The proof is
Hansen's: the projection of `X_j` on `Y*` is `X_j = cov(X_j, Y*)σ_Y⁻²(Y* − α) + u` with `u`
independent of `Y*` (F3 `gc_biv_indep`), and Goldberger's identity (`greene_shift`). -/
theorem greene_cross {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hXm : Measurable X) (hem : Measurable e)
    (hind : IndepFun X e P) (α : ℝ) (β : Fin k → ℝ) (j : Fin k) :
    ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P =
      (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) *
        ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P := by
  have hP := hX.isProbabilityMeasure
  set T : Ω → ℝ := fun ω ↦ X ω ⬝ᵥ β + e ω with hTdef
  have hpair : HasGaussianLaw (fun ω ↦ (T ω, X ω j)) P := greene_pair_coord hX he hind β j
  obtain ⟨hlaw, hvar⟩ := greene_latent_law hX hX0 he hind β
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hVpos : 0 < Var[T; P] := by
    rw [hvar]
    have := variance_nonneg (fun ω ↦ X ω ⬝ᵥ β) P
    linarith
  set w : ℝ≥0 := (Var[fun ω ↦ X ω ⬝ᵥ β; P] + v).toNNReal with hwdef
  have hwv : (w : ℝ) = Var[T; P] := by
    rw [hwdef, Real.coe_toNNReal _ (by rw [← hvar]; exact hVpos.le), hvar]
  have hw : w ≠ 0 := by
    intro h
    have : (w : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hTm : Measurable T :=
    (Finset.measurable_sum _ fun l _ ↦ ((measurable_pi_apply l).comp hXm).mul_const _).add hem
  have hXj : HasGaussianLaw (fun ω ↦ X ω j) P := hpair.snd
  have hXj2 : MemLp (fun ω ↦ X ω j) 2 P := hXj.memLp_two
  have hT2 : MemLp T 2 P := hpair.fst.memLp_two
  have hT0 : ∫ ω, T ω ∂P = 0 := (greene_mean hX hX0 he β).2
  set b : ℝ := cov[fun ω ↦ X ω j, T; P] / Var[T; P] with hb
  set U : Ω → ℝ := fun ω ↦ X ω j - b * T ω with hU
  have hindU : IndepFun T U P := gc_biv_indep hpair hVpos.ne'
  set g : ℝ → ℝ := fun t ↦ max (α + t) 0 with hg
  have hgm : Measurable g := (measurable_const_add α).max measurable_const
  have hY2 : MemLp (fun ω ↦ g (T ω)) 2 P := by
    refine MemLp.of_le ((memLp_const α).add hT2) (hgm.comp hTm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, Pi.add_apply, hg]
    exact cens_abs_le _
  have hU2 : MemLp U 2 P := hXj2.sub (hT2.const_mul b)
  have hTY : Integrable (fun ω ↦ T ω * g (T ω)) P := hT2.integrable_mul hY2
  have hUY : Integrable (fun ω ↦ U ω * g (T ω)) P := hU2.integrable_mul hY2
  -- the decomposition `X_j Y = b(TY) + UY`
  have hdec : ∀ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 = b * (T ω * g (T ω)) + U ω * g (T ω) :=
    fun ω ↦ by simp only [hU, hg, hTdef, add_assoc]; ring
  simp_rw [hdec]
  rw [integral_add (hTY.const_mul b) hUY, integral_const_mul]
  -- `E[UY] = E[U]E[Y] = 0`
  have hindUY : IndepFun U (fun ω ↦ g (T ω)) P := hindU.symm.comp measurable_id hgm
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    rw [hU, integral_sub (hXj2.integrable one_le_two) ((hT2.integrable one_le_two).const_mul b),
      integral_const_mul, hX0 j, hT0, mul_zero, sub_zero]
  rw [hindUY.integral_fun_mul_eq_mul_integral hU2.aestronglyMeasurable
    (hgm.comp hTm).aestronglyMeasurable, hU0, zero_mul, add_zero]
  -- `E[TY] = σ_Y² P[Y* > 0]` (Goldberger)
  have hlaw' : HasLaw T (gaussianReal 0 w) P := hlaw
  have hTY' : ∫ ω, T ω * g (T ω) ∂P = (w : ℝ) * (gaussianReal α w).real (Set.Ioi 0) := by
    rw [← greene_shift α hw]
    exact hlaw'.integral_comp (f := fun t ↦ t * g t) (by fun_prop)
  -- `P[Y* > 0] = 1 − π`
  have hprob : (gaussianReal α w).real (Set.Ioi 0) =
      1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0} := by
    have hmap : gaussianReal α w = (P.map T).map (fun t ↦ t + α) := by
      rw [hlaw'.map_eq, gaussianReal_map_add_const, zero_add]
    have hs : {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0} =
        (T ⁻¹' ((fun t ↦ t + α) ⁻¹' Set.Ioi 0))ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ioi, not_lt,
        max_eq_right_iff, hTdef]
      constructor <;> intro h <;> linarith
    rw [hs, probReal_compl_eq_one_sub (hTm (measurableSet_Ioi.preimage
      (measurable_add_const α))), hmap, map_measureReal_apply (measurable_add_const α)
      measurableSet_Ioi, map_measureReal_apply hTm
      (measurableSet_Ioi.preimage (measurable_add_const α)), sub_sub_cancel]
  -- `E[X_j Y*] = cov(X_j, Y*)`
  have hcov : cov[fun ω ↦ X ω j, T; P] = ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P := by
    rw [covariance_eq_sub hXj2 hT2, hT0, mul_zero, sub_zero]
    have e1 : ∀ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) = α * X ω j + X ω j * T ω := fun ω ↦ by
      simp only [hTdef]; ring
    simp_rw [e1]
    rw [integral_add (f := fun ω ↦ α * X ω j) (g := fun ω ↦ X ω j * T ω)
      ((hXj2.integrable one_le_two).const_mul α) (hXj2.integrable_mul hT2),
      integral_const_mul, hX0 j, mul_zero, zero_add]
    rfl
  rw [hTY', hprob, ← hcov, hb, hwv]
  field_simp

/-- **Hansen, (27.4)**, p. 856, **Greene's formula**: in the censored model
`Y* = α + X'β + e`, `Y = max(Y*, 0)` with `X ~ N(0, Σ)` and `e ~ N(0, σ²)` independent of `X`,
`E[XY] = (1 − π)E[XY*] = (1 − π)E[XX']β` and the best linear predictor slope is
`β_BLP = E[XX']⁻¹E[XY] = β(1 − π)`, `π = P[Y = 0]` the censoring probability. -/
theorem eq_27_4 {P : Measure Ω} {k : ℕ} {X : Ω → Fin k → ℝ} {e : Ω → ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hX : HasGaussianLaw X P) (hX0 : ∀ j, ∫ ω, X ω j ∂P = 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hXm : Measurable X) (hem : Measurable e)
    (hind : IndepFun X e P) (α : ℝ) (β : Fin k → ℝ)
    (hQ : (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P).det ≠ 0) :
    (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
        (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) •
          ((Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P) *ᵥ β) ∧
      (Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P)⁻¹ *ᵥ
          (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
        (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) • β := by
  have hP := hX.isProbabilityMeasure
  set Q := Matrix.of fun i l ↦ ∫ ω, X ω i * X ω l ∂P with hQdef
  have hc : ∀ l, MemLp (fun ω ↦ X ω l) 2 P := fun l ↦
    (hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) l)).memLp_two
  have he2 : MemLp e 2 P := he.hasGaussianLaw.memLp_two
  have he0 : ∫ ω, e ω ∂P = 0 := by rw [he.integral_eq, integral_id_gaussianReal]
  -- `E[X_j Y*] = (E[XX']β)_j`
  have hlat : ∀ j, ∫ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) ∂P = (Q *ᵥ β) j := by
    intro j
    have e1 : ∀ ω, X ω j * (α + X ω ⬝ᵥ β + e ω) =
        α * X ω j + ∑ l, X ω j * X ω l * β l + X ω j * e ω := fun ω ↦ by
      rw [dotProduct, mul_add, mul_add, Finset.mul_sum]
      congr 1
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [e1]
    have hindj : IndepFun (fun ω ↦ X ω j) e P :=
      hind.comp (φ := fun x : Fin k → ℝ ↦ x j) (ψ := id) (measurable_pi_apply j) measurable_id
    have hs : Integrable (fun ω ↦ ∑ l, X ω j * X ω l * β l) P :=
      integrable_finsetSum _ fun l _ ↦ ((hc j).integrable_mul (hc l)).mul_const _
    rw [integral_add (f := fun ω ↦ α * X ω j + ∑ l, X ω j * X ω l * β l)
      (g := fun ω ↦ X ω j * e ω) (((hc j).integrable one_le_two).const_mul α |>.add hs)
      ((hc j).integrable_mul he2), integral_add (f := fun ω ↦ α * X ω j)
      (g := fun ω ↦ ∑ l, X ω j * X ω l * β l) (((hc j).integrable one_le_two).const_mul α) hs,
      integral_const_mul, hX0 j, mul_zero, zero_add,
      hindj.integral_fun_mul_eq_mul_integral (hc j).aestronglyMeasurable he2.aestronglyMeasurable,
      hX0 j, zero_mul, add_zero, integral_finsetSum (f := fun l ω ↦ X ω j * X ω l * β l) _
        fun l _ ↦ ((hc j).integrable_mul (hc l)).mul_const _]
    simp only [mulVec, dotProduct, hQdef, Matrix.of_apply, integral_mul_const]
  have h1 : (fun j ↦ ∫ ω, X ω j * max (α + X ω ⬝ᵥ β + e ω) 0 ∂P) =
      (1 - P.real {ω | max (α + X ω ⬝ᵥ β + e ω) 0 = 0}) • (Q *ᵥ β) := by
    funext j
    rw [greene_cross hv hX hX0 he hXm hem hind α β j, hlat j]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hQ), one_mulVec]

/-- The standard normal product law on `ℝ × ℝ`. -/
noncomputable def greeneP : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The coordinates of `greeneP` are standard normal. -/
theorem greene_coord_laws :
    HasLaw (fun ω : ℝ × ℝ ↦ ω.1) (gaussianReal 0 1) greeneP ∧
      HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 1) greeneP := by
  refine ⟨⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩⟩
  · rw [greeneP, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [greeneP, Measure.map_snd_prod, measure_univ, one_smul]

/-- Non-vacuity of (27.4): one standard normal regressor `X = ω₁` and an independent standard
normal error `e = ω₂` on `(ℝ × ℝ, N(0, 1) ⊗ N(0, 1))` satisfy every hypothesis of `eq_27_4`
(`E[XX'] = 1`). -/
theorem greene_instance :
    HasGaussianLaw (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) greeneP ∧
      (∀ j, ∫ ω, (fun _ : Fin 1 ↦ ω.1) j ∂greeneP = 0) ∧
      HasLaw (fun ω : ℝ × ℝ ↦ ω.2) (gaussianReal 0 (1 : ℝ≥0)) greeneP ∧
      Measurable (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) ∧ Measurable (fun ω : ℝ × ℝ ↦ ω.2) ∧
      IndepFun (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) (fun ω : ℝ × ℝ ↦ ω.2) greeneP ∧
      (Matrix.of fun i l : Fin 1 ↦ ∫ ω, (fun _ : Fin 1 ↦ ω.1) i *
        (fun _ : Fin 1 ↦ ω.1) l ∂greeneP).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := greene_coord_laws
  have hG : HasGaussianLaw (fun ω : ℝ × ℝ ↦ fun _ : Fin 1 ↦ ω.1) greeneP := by
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    exact h1.hasGaussianLaw.map_fun L
  have hm1 : ∫ ω, ω.1 ∂greeneP = 0 := by rw [h1.integral_eq, integral_id_gaussianReal]
  refine ⟨hG, fun _ ↦ hm1, h2, by fun_prop, measurable_snd, ?_, ?_⟩
  · exact indepFun_prod (X := fun x : ℝ ↦ fun _ : Fin 1 ↦ x) (Y := id) (by fun_prop)
      measurable_id
  · rw [Matrix.det_fin_one, Matrix.of_apply]
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2)
    simp only [Pi.pow_apply, id] at hv
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at hv
    have hsq : ∫ ω, ω.1 * ω.1 ∂greeneP = 1 := by
      have := h1.integral_comp (f := fun x ↦ x * x) (by fun_prop)
      simp only [Function.comp_def] at this
      rw [this]
      simp only [← sq]
      norm_num at hv
      linarith
    simp only [hsq]
    norm_num

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Tobit estimator (Hansen, §27.5, pp. 857–858)

The Tobit model is Hayashi's (§8.3) with censoring point `c = 0`; the density, likelihood,
reparameterisation and concavity are proved there (Hayashi Ch 8 `Tobit`) and are restated here
as Hansen's corollaries (proposal decision 1).

* `tobitCdf`, `tobit_cdf`: the mixed distribution function `F(y | x) = 0` for `y < 0` and
  `Φ((y − x'β)/σ)` for `y ≥ 0`.
* `hansenTobitDens`, `tobit_dens_eq`, `tobit_density`: the density
  `f(y | x) = Φ(−x'β/σ)^{1{y = 0}}[σ⁻¹φ((y − x'β)/σ)]^{1{y > 0}}` with respect to Lebesgue measure
  on `(0, ∞)` plus a unit atom at `0` (footnote 3; Hayashi `eq_8_3_6`).
* `tobitLik`, `tobit_loglik`: the log likelihood
  `ℓₙ(β, σ²) = Σ_{Yᵢ=0} log Φ(−Xᵢ'β/σ) − ½Σ_{Yᵢ>0}(log(2πσ²) + σ⁻²(Yᵢ − Xᵢ'β)²)` is the sum of the
  log densities (Hayashi `eq_8_3_8`).
* `olsenLik`, `eq_27_5`: Olsen's reparameterisation `γ = β/σ`, `ν = 1/σ` (27.5);
  `tobit_olsen_eq_hayashi`: (27.5) is Hayashi's (8.3.10) with `c = 0`.
* `tobit_olsen_concave`: (27.5) is globally concave in `(γ, ν)` on `ν > 0` (Hayashi
  `tobit_concave`, Olsen 1978).
* The Hessian of the first term: `tobit_hasFDerivAt_logcdf`, `tobit_hasFDerivAt_score`
  (`∂²/∂γ∂γ' log Φ(−x'γ) = xx'λ'(−x'γ)`), `tobitHess`, `tobit_hess_quad`
  (`h'Hh = Σ_{Yᵢ=0} λ'(−Xᵢ'γ)(Xᵢ'h)²`), `tobit_hess_nsd` (negative semidefinite since `λ' < 0`),
  `tobit_hess_nd` (negative definite when the regressors of the censored observations span `ℝᵏ`),
  and `tobit_hess_nd_printed_false`: the printed "negative definite" fails without that condition
  (corrections).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, p. 857: the Tobit distribution function `F(y | x) = 0` for `y < 0`,
`Φ((y − x'β)/σ)` for `y ≥ 0`. -/
noncomputable def tobitCdf (σ μ y : ℝ) : ℝ := if y < 0 then 0 else normCDF ((y - μ) / σ)

/-- **Hansen, §27.5**, p. 857: the censored variable `Y = max(Y*, 0)`, `Y* | X = x ~ N(x'β, σ²)`,
has distribution function `F(y | x)`: `P[Y ≤ y] = 0` for `y < 0` and `Φ((y − x'β)/σ)` for
`y ≥ 0`. -/
theorem tobit_cdf {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) (y : ℝ) :
    P.real {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = tobitCdf √(v : ℝ) (x ⬝ᵥ β) y := by
  have hY := cens_hasLaw_latent he x β
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  unfold tobitCdf
  split_ifs with hy
  · have : {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_le (cens_le _).2
    rw [this, measureReal_empty]
  · have : {ω | censY (x ⬝ᵥ β + e ω) ≤ y} = (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic y := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, censY, max_le_iff,
        and_iff_left_iff_imp]
      intro _
      exact not_lt.1 hy
    rw [this, ← map_measureReal_apply hYm measurableSet_Iic, hY.map_eq, tn_prob_Iic _ hv]

/-- Hansen, p. 857: the Tobit density
`f(y | x) = Φ(−x'β/σ)^{1{y = 0}}[σ⁻¹φ((y − x'β)/σ)]^{1{y > 0}}`. -/
noncomputable def hansenTobitDens (σ μ y : ℝ) : ℝ :=
  normCDF (-μ / σ) ^ (if y = 0 then 1 else 0) *
    (σ⁻¹ * normPDF ((y - μ) / σ)) ^ (if 0 < y then 1 else 0)

/-- Hansen's density is Hayashi's (8.3.6) with `c = 0` on the support `y ≥ 0`. -/
theorem tobit_dens_eq {k : ℕ} (x β : Fin k → ℝ) (σ2 : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    hansenTobitDens √σ2 (x ⬝ᵥ β) y = tobitDens 0 (y, x) (β, σ2) := by
  unfold hansenTobitDens tobitDens
  rcases hy.lt_or_eq with h | h
  · simp [h, h.ne']
  · subst h
    simp [zero_sub, neg_div]

/-- **Hansen, §27.5**, p. 857 and footnote 3: the law of `Y = max(Y*, 0)` has density
`f(y | x)` with respect to Lebesgue measure on `(0, ∞)` plus a unit atom at `0`: for every
nonnegative measurable `g`, `E g(Y) = ∫ f(y | x)g(y) d(λ|(0,∞) + δ₀)(y)` (Hayashi `eq_8_3_6`). -/
theorem tobit_density {k : ℕ} (x β : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t, g (censY t) ∂(gaussianReal (x ⬝ᵥ β) σ2.toNNReal) =
      ∫⁻ y, ENNReal.ofReal (hansenTobitDens √σ2 (x ⬝ᵥ β) y) * g y
        ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) := by
  have h := eq_8_3_6 (θ := (β, σ2)) 0 x hσ hg
  simp only at h
  rw [show (fun t ↦ g (censY t)) = fun t ↦ g (max t 0) from rfl, h,
    lintegral_add_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
    tobit_dens_eq x β σ2 le_rfl]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [tobit_dens_eq x β σ2 (le_of_lt hy)]

/-- **Hansen, §27.5**, p. 857: the Tobit log likelihood
`ℓₙ(β, σ²) = Σ_{Yᵢ=0} log Φ(−Xᵢ'β/σ) − ½ Σ_{Yᵢ>0}(log(2πσ²) + σ⁻²(Yᵢ − Xᵢ'β)²)`. -/
noncomputable def tobitLik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ2 : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), Real.log (normCDF (-(X i ⬝ᵥ β) / √σ2)) -
    (1 / 2) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
      (Real.log (2 * Real.pi * σ2) + (Y i - X i ⬝ᵥ β) ^ 2 / σ2)

/-- **Hansen, §27.5**, p. 857: for censored data (`Yᵢ ≥ 0`), `ℓₙ(β, σ²) = Σᵢ log f(Yᵢ | Xᵢ)`
(Hayashi `eq_8_3_8`, `eq_8_3_9`). -/
theorem tobit_loglik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (hY : ∀ i, 0 ≤ Y i)
    (β : Fin k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    ∑ i ∈ Finset.range n, Real.log (hansenTobitDens √σ2 (X i ⬝ᵥ β) (Y i)) =
      tobitLik Y X n β σ2 := by
  have h1 : ∀ i, Real.log (hansenTobitDens √σ2 (X i ⬝ᵥ β) (Y i)) =
      tobitLogF 0 (Y i, X i) (β, σ2) := fun i ↦ by
    rw [tobit_dens_eq (X i) β σ2 (hY i), eq_8_3_8 0 _ (θ := (β, σ2)) hσ]
  simp_rw [h1]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ 0 < Y i), add_comm]
  unfold tobitLik
  have hf : (Finset.range n).filter (fun i ↦ ¬ 0 < Y i) =
      (Finset.range n).filter (fun i ↦ Y i = 0) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, le_antisymm b (hY i)⟩, fun ⟨a, b⟩ ↦ ⟨a, b.le⟩⟩
  rw [hf, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : Y i = 0 := (Finset.mem_filter.1 hi).2
    simp only [tobitLogF, h0, lt_irrefl, ↓reduceIte, zero_sub, neg_div]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : 0 < Y i := (Finset.mem_filter.1 hi).2
    simp only [tobitLogF, h0, ↓reduceIte, nrLogF]
    rw [Real.log_mul (by positivity) hσ.ne']
    ring

/-- **Hansen, (27.5)**, p. 858: Olsen's reparameterised log likelihood
`ℓₙ(γ, ν) = Σ_{Yᵢ=0} log Φ(−Xᵢ'γ) + Σ_{Yᵢ>0} log(ν/√(2π)) − ½ Σ_{Yᵢ>0}(Yᵢν − Xᵢ'γ)²`. -/
noncomputable def olsenLik {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ)
    (ν : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), Real.log (normCDF (-(X i ⬝ᵥ γ))) +
    ∑ _i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), Real.log (ν / √(2 * Real.pi)) +
    (-(1 / 2)) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), (Y i * ν - X i ⬝ᵥ γ) ^ 2

/-- **Hansen, (27.5)**, p. 858: with `γ = β/σ` and `ν = 1/σ`, `ℓₙ(β, σ²) = ℓₙ(γ, ν)`. -/
theorem eq_27_5 {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) {σ : ℝ}
    (hσ : 0 < σ) : tobitLik Y X n β (σ ^ 2) = olsenLik Y X n (σ⁻¹ • β) σ⁻¹ := by
  unfold tobitLik olsenLik
  have hs : √(σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have hdot : ∀ x : Fin k → ℝ, x ⬝ᵥ (σ⁻¹ • β) = x ⬝ᵥ β / σ := fun x ↦ by
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
  simp only [hs, hdot, neg_div]
  have h2π : 0 < 2 * Real.pi := by positivity
  rw [sub_eq_add_neg, add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div (inv_pos.2 hσ).ne' (Real.sqrt_pos.2 h2π).ne', Real.log_inv,
    Real.log_mul h2π.ne' (by positivity), Real.log_sqrt h2π.le, Real.log_pow]
  field_simp
  push_cast
  ring

/-- (27.5) is Hayashi's reparameterised Tobit log likelihood (8.3.10) with `c = 0`, in Hayashi's
parameter `λ = (γ', ν)'` (`Fin.init λ = γ`, `λ_last = ν`). -/
theorem tobit_olsen_eq_hayashi {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (hY : ∀ i, 0 ≤ Y i) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) :
    olsenLik Y X n (Fin.init l) (l (Fin.last k)) =
      ∑ i ∈ Finset.range n, tobitLogFt 0 (Y i, X i) l := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ 0 < Y i)]
  have hf : (Finset.range n).filter (fun i ↦ ¬ 0 < Y i) =
      (Finset.range n).filter (fun i ↦ Y i = 0) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, le_antisymm b (hY i)⟩, fun ⟨a, b⟩ ↦ ⟨a, b.le⟩⟩
  rw [hf]
  unfold olsenLik
  have h1 : ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), tobitLogFt 0 (Y i, X i) l =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
        Real.log (normCDF (-(X i ⬝ᵥ Fin.init l))) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : Y i = 0 := (Finset.mem_filter.1 hi).2
    simp only [tobitLogFt, h0, lt_irrefl, ↓reduceIte, mul_zero, zero_sub]
  have h2 : ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i), tobitLogFt 0 (Y i, X i) l =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
        (Real.log (l (Fin.last k) / √(2 * Real.pi)) +
          (-(1 / 2)) * (Y i * l (Fin.last k) - X i ⬝ᵥ Fin.init l) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h0 : 0 < Y i := (Finset.mem_filter.1 hi).2
    simp only [tobitLogFt, h0, ↓reduceIte, nrLogFt]
    have h2π : 0 < 2 * Real.pi := by positivity
    rw [Real.log_div hl.ne' (Real.sqrt_pos.2 h2π).ne', Real.log_sqrt h2π.le]
    ring
  rw [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Hansen, §27.5**, p. 858 (Olsen 1978): the reparameterised log likelihood (27.5) is globally
concave in `(γ, ν)` on `ν > 0`, in Hayashi's coordinates `λ = (γ', ν)'` (Hayashi
`tobit_concave`). -/
theorem tobit_olsen_concave {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (hY : ∀ i, 0 ≤ Y i) :
    ConcaveOn ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)}
      (fun l ↦ olsenLik Y X n (Fin.init l) (l (Fin.last k))) := by
  have hΛ : Convex ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last k)).isLinear
  have hsum : ∀ m, ConcaveOn ℝ {l : Fin (k + 1) → ℝ | 0 < l (Fin.last k)}
      (fun l ↦ ∑ i ∈ Finset.range m, tobitLogFt 0 (Y i, X i) l) := by
    intro m
    induction m with
    | zero => simpa using concaveOn_const (0 : ℝ) hΛ
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (tobit_concave 0 (Y m, X m))
  exact (hsum n).congr fun l hl ↦ (tobit_olsen_eq_hayashi Y X n hY hl).symm

/-- The derivative of Hansen's Mills ratio, `λ'(t) = −λ(t)(t + λ(t))` (F3
`mills_hasDerivAt_lower`). -/
noncomputable def millsLowerDeriv (t : ℝ) : ℝ := -(millsLower t * (t + millsLower t))

/-- Hansen, p. 858: `λ'(u) < 0` (F3 `mills_lower_factor`). -/
theorem tobit_millsLowerDeriv_neg (t : ℝ) : millsLowerDeriv t < 0 := by
  unfold millsLowerDeriv
  linarith [(mills_lower_factor t).1]

/-- Hansen, p. 858: the gradient of the first term of (27.5) for one censored observation,
`∂/∂γ log Φ(−x'γ) = −xλ(−x'γ)`. -/
theorem tobit_hasFDerivAt_logcdf {k : ℕ} (x γ : Fin k → ℝ) :
    HasFDerivAt (fun γ ↦ Real.log (normCDF (-(x ⬝ᵥ γ))))
      ((-millsLower (-(x ⬝ᵥ γ))) • logitL x) γ := by
  have hl : HasFDerivAt (fun γ : Fin k → ℝ ↦ -(x ⬝ᵥ γ)) (-logitL x) γ :=
    (logitL x).hasFDerivAt.neg
  have h := (mills_hasDerivAt_logCdf (-(x ⬝ᵥ γ))).comp_hasFDerivAt γ hl
  exact h.congr_fderiv (by rw [smul_neg, ← neg_smul])

/-- Hansen, p. 858: the Hessian of the first term of (27.5) for one censored observation,
row `j`: `∂/∂γ (−x_jλ(−x'γ)) = λ'(−x'γ)x_j x'`, i.e. `∂²/∂γ∂γ' log Φ(−x'γ) = xx'λ'(−x'γ)`. -/
theorem tobit_hasFDerivAt_score {k : ℕ} (x γ : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (fun γ ↦ -millsLower (-(x ⬝ᵥ γ)) * x j)
      ((millsLowerDeriv (-(x ⬝ᵥ γ)) * x j) • logitL x) γ := by
  have hl : HasFDerivAt (fun γ : Fin k → ℝ ↦ -(x ⬝ᵥ γ)) (-logitL x) γ :=
    (logitL x).hasFDerivAt.neg
  have hd : HasDerivAt (fun t ↦ -millsLower t * x j) (-millsLowerDeriv (-(x ⬝ᵥ γ)) * x j)
      (-(x ⬝ᵥ γ)) := by
    simpa [millsLowerDeriv] using (mills_hasDerivAt_lower (-(x ⬝ᵥ γ))).neg.mul_const (x j)
  have h := hd.comp_hasFDerivAt γ hl
  exact h.congr_fderiv (by rw [smul_neg, ← neg_smul, neg_mul, neg_neg])

/-- Hansen, p. 858: the Hessian of `Σ_{Yᵢ=0} log Φ(−Xᵢ'γ)`, `Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)`. -/
noncomputable def tobitHess {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
    millsLowerDeriv (-(X i ⬝ᵥ γ)) • vecMulVec (X i) (X i)

/-- The quadratic form of the Hessian: `h'Hh = Σ_{Yᵢ=0} λ'(−Xᵢ'γ)(Xᵢ'h)²`. -/
theorem tobit_hess_quad {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ h : Fin k → ℝ) :
    h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) = ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
      millsLowerDeriv (-(X i ⬝ᵥ γ)) * (X i ⬝ᵥ h) ^ 2 := by
  unfold tobitHess
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm h (X i)]
  ring

/-- **Hansen, §27.5**, p. 858, corrected: the Hessian `Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)` of the first term of
(27.5) is negative semidefinite (since `λ' < 0`), so the first term is concave. -/
theorem tobit_hess_nsd {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ h : Fin k → ℝ) :
    h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) ≤ 0 := by
  rw [tobit_hess_quad]
  exact Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonpos_of_nonneg (tobit_millsLowerDeriv_neg _).le (sq_nonneg _)

/-- **Hansen, §27.5**, p. 858, corrected: the Hessian is negative definite when the regressors of
the censored observations span `ℝᵏ` (no `h ≠ 0` is orthogonal to all of them). -/
theorem tobit_hess_nd {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (γ : Fin k → ℝ)
    (hspan : ∀ h : Fin k → ℝ, h ≠ 0 →
      ∃ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0), X i ⬝ᵥ h ≠ 0)
    {h : Fin k → ℝ} (hh : h ≠ 0) : h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) < 0 := by
  rw [tobit_hess_quad]
  obtain ⟨i, hi, hne⟩ := hspan h hh
  exact Finset.sum_neg' (fun j _ ↦
    mul_nonpos_of_nonpos_of_nonneg (tobit_millsLowerDeriv_neg _).le (sq_nonneg _))
    ⟨i, hi, mul_neg_of_neg_of_pos (tobit_millsLowerDeriv_neg _)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne)))⟩

/-- **Hansen, §27.5**, p. 858, the printed claim is false in general: "`Σ_{Yᵢ=0} XᵢXᵢ'λ'(−Xᵢ'γ)` is
negative definite". With one uncensored observation (`n = 1`, `Y₀ = 1`) the sum is empty and the
Hessian is zero. -/
theorem tobit_hess_nd_printed_false :
    ¬ ∀ (Y : ℕ → ℝ) (X : ℕ → Fin 1 → ℝ) (n : ℕ) (γ h : Fin 1 → ℝ), h ≠ 0 →
      h ⬝ᵥ (tobitHess Y X n γ *ᵥ h) < 0 := by
  intro H
  have := H (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 (fun _ ↦ 1) (fun h ↦ by simpa using congrFun h 0)
  rw [tobit_hess_quad] at this
  have he : (Finset.range 1).filter (fun i ↦ (fun _ ↦ (1 : ℝ)) i = 0) = ∅ := by
    ext i
    simp
  rw [he, Finset.sum_empty] at this
  exact lt_irrefl _ this

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of the Tobit maximum likelihood estimator (Hansen, §27.5, p. 858)

Hansen (p. 858) cites Amemiya (1973) for the asymptotics of Tobit ML; Hayashi (§8.3,
pp. 518–521) proves the density, the reparameterisation and the concavity of the log likelihood
but leaves consistency unverified. Here consistency is a corollary of F6's Proposition 7.6
(`prop_7_6`, conditional ML with a concave log likelihood), in Olsen's/Hayashi's parameter
`λ = (δ', γ)'` (`δ = β/σ`, `γ = 1/σ`) on `Θ = {γ > 0}` with censoring point `0`.

* `tobitParams`: the parameter space `Θ = {λ | γ > 0}` (open and convex).
* `tcons_dens_eq_exp`: on `Θ` the Tobit density (Hayashi (8.3.6) at `(β, σ²) = τ⁻¹(λ)`) is
  `exp` of the reparameterised log likelihood (8.3.10), so the objective is Hansen's (27.5)`/n`.
* `tcons_density`: it integrates to one against Lebesgue measure on `(0, ∞)` plus a unit atom at
  `0` (Hayashi `eq_8_3_6`).
* `tcons_abs_le`, `tcons_integrable`: `E|log f(y | x; λ)| < ∞` when `E y² < ∞` and `E x² < ∞`
  (F3's `mills_neg_log_cdf_le` bounds `|log Φ|`).
* `tcons_ident_pointwise`, `tcons_ident`: identification from the uncensored part: if the
  densities at `λ` and `λ₀` agree almost surely, then for almost every `x` they agree Lebesgue-a.e.
  on `(0, ∞)`, hence everywhere there (continuity), which forces `γ = γ₀` and `x'δ = x'δ₀`;
  nonsingular `E(xx')` then gives `λ = λ₀`.
* `tobit_consistent`: for a random sample with Tobit conditional density at `λ₀`, finite second
  moments and nonsingular `E(xx')`, the Tobit ML estimator exists with probability approaching
  one, every maximiser selection is consistent, and a measurable consistent selection exists.
* `tobit_isCondDensity`: the Tobit conditional density hypothesis holds when
  `y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`.
* `tobit_consistent_instance`: non-vacuity (an intercept-only design, `y = max(1 + ε, 0)`,
  `ε ~ N(0, 1)` i.i.d.).

The hypothesis `E y² < ∞` is assumed (it is implied by the model and `E x² < ∞`, but is not
derived here).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §27.5**, p. 858 (Hayashi p. 520): the Tobit parameter space in Olsen's
parameterisation, `Θ = {λ = (δ', γ)' | γ > 0}`. -/
def tobitParams (k : ℕ) : Set (Fin (k + 1) → ℝ) := {l | 0 < l (Fin.last k)}

/-- **Hayashi, p. 520**: `Θ = {γ > 0}` is open. -/
theorem tcons_params_open (k : ℕ) : IsOpen (tobitParams k) :=
  isOpen_lt continuous_const (continuous_apply _)

/-- **Hayashi, p. 520**: `Θ = {γ > 0}` is convex. -/
theorem tcons_params_convex (k : ℕ) : Convex ℝ (tobitParams k) :=
  (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last k)).isLinear

/-- **Hayashi, (8.3.6)**, p. 519: the Tobit density is positive when `σ² > 0`. -/
theorem tcons_dens_pos {k : ℕ} (c : ℝ) (w : ℝ × (Fin k → ℝ)) {θ : (Fin k → ℝ) × ℝ}
    (hσ : 0 < θ.2) : 0 < tobitDens c w θ := by
  unfold tobitDens
  split_ifs
  · exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hσ)) (ncdf_pdf_pos _)
  · exact ncdf_pos _

/-- **Hayashi, (8.3.10)**, p. 519: `σ² = 1/γ² > 0` on `γ > 0`. -/
theorem tcons_var_pos {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) :
    0 < (nrTauInv l).2 :=
  one_div_pos.2 (pow_pos hl 2)

/-- **Hayashi, (8.3.8)–(8.3.10)**, p. 519: on `γ > 0` the Tobit density at `(β, σ²) = τ⁻¹(λ)` is
`exp` of the reparameterised log likelihood, `f(y | x; τ⁻¹(λ)) = exp m̃(w; λ)`. -/
theorem tcons_dens_eq_exp {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) : tobitDens 0 w (nrTauInv l) = Real.exp (tobitLogFt 0 w l) := by
  rw [← eq_8_3_10 0 w hl, ← eq_8_3_8 0 w (tcons_var_pos hl),
    Real.exp_log (tcons_dens_pos 0 w (tcons_var_pos hl))]

/-- **Hayashi, (8.3.6)**, p. 519 (Hansen footnote 3): for `γ > 0` the Tobit density
`exp m̃(·, x; λ)` integrates to one against Lebesgue measure on `(0, ∞)` plus a unit atom at
`0` (Hayashi `eq_8_3_6` with `g = 1`). -/
theorem tcons_density {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (x : Fin k → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l))
      ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) = 1 := by
  have h := eq_8_3_6 (θ := nrTauInv l) 0 x (tcons_var_pos hl) (g := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [h]
  exact lintegral_congr fun y ↦ by rw [tcons_dens_eq_exp _ hl]

/-- **Hayashi, (8.3.10)**, p. 519: the reparameterised Tobit log likelihood is measurable in the
data. -/
theorem tcons_logFt_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tobitLogFt 0 w l := by
  have hd : Measurable fun w : ℝ × (Fin k → ℝ) ↦ w.2 ⬝ᵥ Fin.init l :=
    (continuous_snd.dotProduct continuous_const).measurable
  unfold tobitLogFt nrLogFt
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ ?_
  · exact measurable_const.sub (measurable_const.mul
      (((measurable_const.mul measurable_fst).sub hd).pow_const 2))
  · exact Real.measurable_log.comp (ncdf_continuous.measurable.comp (measurable_const.sub hd))

/-- **Hayashi, (8.3.10)**, p. 519, with F3's `mills_neg_log_cdf_le`: the envelope
`|m̃(w; λ)| ≤ |−½log(2π) + log γ| + ½(γy − x'δ)² + log √(2π) + (x'δ)²/2 + |x'δ|`. -/
theorem tcons_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    |tobitLogFt 0 w l| ≤ |-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))| +
      (1 / 2) * (l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2 +
      (Real.log √(2 * Real.pi) + (w.2 ⬝ᵥ Fin.init l) ^ 2 / 2 + |w.2 ⬝ᵥ Fin.init l|) := by
  set A := -(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))
  set s := l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l
  set a := w.2 ⬝ᵥ Fin.init l
  have hL : 0 ≤ Real.log √(2 * Real.pi) := Real.log_nonneg (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three]))
  have hC : 0 ≤ Real.log √(2 * Real.pi) + a ^ 2 / 2 + |a| := by positivity
  unfold tobitLogFt
  split_ifs
  · have e : nrLogFt w l = A - (1 / 2) * s ^ 2 := rfl
    rw [e, abs_le]
    constructor <;> nlinarith [le_abs_self A, neg_abs_le A, sq_nonneg s]
  · obtain ⟨h1, h2, h3⟩ := mills_neg_log_cdf_le (l (Fin.last k) * 0 - a)
    simp only [mul_zero, zero_sub, neg_sq, abs_neg] at h1 h2 h3 ⊢
    rw [h1]
    nlinarith [abs_nonneg A, sq_nonneg s]

/-- **Hayashi, p. 520** (condition (b) of Proposition 7.6): if `E y² < ∞` and `E x² < ∞`, then
`E|m̃(w; λ)| < ∞` for every `λ` (by `tcons_abs_le`). -/
theorem tcons_integrable {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W0 : Ω → ℝ × (Fin k → ℝ)} (hW0 : Measurable W0) (hy : MemLp (fun ω ↦ (W0 ω).1) 2 P)
    (hx : ∀ i, MemLp (fun ω ↦ (W0 ω).2 i) 2 P) (l : Fin (k + 1) → ℝ) :
    Integrable (fun ω ↦ tobitLogFt 0 (W0 ω) l) P := by
  have hd := ebas_memLp_dot (x := fun ω ↦ (W0 ω).2) hx (Fin.init l)
  have hs : MemLp (fun ω ↦ l (Fin.last k) * (W0 ω).1 - (W0 ω).2 ⬝ᵥ Fin.init l) 2 P :=
    (hy.const_mul _).sub hd
  have hdom : Integrable (fun ω ↦
      |-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last k))| +
        (1 / 2) * (l (Fin.last k) * (W0 ω).1 - (W0 ω).2 ⬝ᵥ Fin.init l) ^ 2 +
        (Real.log √(2 * Real.pi) + ((W0 ω).2 ⬝ᵥ Fin.init l) ^ 2 / 2 +
          |(W0 ω).2 ⬝ᵥ Fin.init l|)) P :=
    ((integrable_const _).add (hs.integrable_sq.const_mul _)).add
      (((integrable_const _).add (hd.integrable_sq.div_const _)).add
        (hd.integrable one_le_two).abs)
  refine hdom.mono' ((tcons_logFt_measurable l).comp hW0).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact tcons_abs_le (W0 ω) l

/-- **Hayashi, p. 516 adapted to §8.3** (identification from the uncensored part): if the
uncensored log densities `m̃((y, x); λ)` and `m̃((y, x); λ₀)` agree for all `y > 0`, then
`γ = γ₀` and `x'δ = x'δ₀` (compare the quadratics in `y` at `y = 1, 2, 3`). -/
theorem tcons_ident_pointwise {k : ℕ} (x : Fin k → ℝ) {l l₀ : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) (hl₀ : 0 < l₀ (Fin.last k))
    (h : ∀ y, 0 < y → nrLogFt (y, x) l = nrLogFt (y, x) l₀) :
    l (Fin.last k) = l₀ (Fin.last k) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
  set g := l (Fin.last k)
  set g₀ := l₀ (Fin.last k)
  set a := x ⬝ᵥ Fin.init l
  set a₀ := x ⬝ᵥ Fin.init l₀
  have hE : ∀ y, nrLogFt (y, x) l - nrLogFt (y, x) l₀ =
      (Real.log g - Real.log g₀ - (1 / 2) * (a ^ 2 - a₀ ^ 2)) +
      (g * a - g₀ * a₀) * y - (1 / 2) * (g ^ 2 - g₀ ^ 2) * y ^ 2 := fun y ↦ by
    simp only [nrLogFt, g, g₀, a, a₀]
    ring
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  rw [← sub_eq_zero, hE] at h1 h2 h3
  have hq : g ^ 2 - g₀ ^ 2 = 0 := by linear_combination (-1 : ℝ) * h1 + 2 * h2 - h3
  have hg : g = g₀ := by
    have : g ^ 2 = g₀ ^ 2 := by linarith
    exact (sq_eq_sq₀ hl.le hl₀.le).1 this
  refine ⟨hg, ?_⟩
  have hb : g * a - g₀ * a₀ = 0 := by linear_combination h2 - h1 + (3 / 2 : ℝ) * hq
  rw [hg] at hb
  have : g₀ * (a - a₀) = 0 := by linear_combination hb
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hl₀.ne'
  · linarith

/-- **Hayashi, p. 520** (condition (a) of Proposition 7.6 for Tobit): if `y` given `x` has the
Tobit density at `λ₀`, `E(xx')` is nonsingular and `λ ≠ λ₀` with `γ > 0`, then
`f(y | x; λ) ≠ f(y | x; λ₀)` with positive probability. If not, the densities agree
`ν`-a.e. for almost every `x`, hence Lebesgue-a.e. on `(0, ∞)`, hence (continuity) everywhere on
`(0, ∞)`, so `γ = γ₀` and `x'δ = x'δ₀` almost surely (`tcons_ident_pointwise`). -/
theorem tcons_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W0 : Ω → ℝ × (Fin k → ℝ)} (hW0 : Measurable W0) {μx : Measure (Fin k → ℝ)}
    {l₀ : Fin (k + 1) → ℝ} (hl₀ : 0 < l₀ (Fin.last k))
    (hcond : IsCondDensity P W0 μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ Real.exp (tobitLogFt 0 w l₀))
    (hx : ∀ i, MemLp (fun ω ↦ (W0 ω).2 i) 2 P) (hdet : (ebasMxx P fun ω ↦ (W0 ω).2).det ≠ 0)
    {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (hne : l ≠ l₀) :
    P {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} ≠ 0 := by
  have hFm : Measurable fun w : ℝ × (Fin k → ℝ) ↦ Real.exp (tobitLogFt 0 w l) :=
    Real.measurable_exp.comp (tcons_logFt_measurable l)
  have hF₀m : Measurable fun w : ℝ × (Fin k → ℝ) ↦ Real.exp (tobitLogFt 0 w l₀) :=
    Real.measurable_exp.comp (tcons_logFt_measurable l₀)
  set D : Set (ℝ × (Fin k → ℝ)) :=
    {w | Real.exp (tobitLogFt 0 w l) ≠ Real.exp (tobitLogFt 0 w l₀)} with hDdef
  have hD : MeasurableSet D := (measurableSet_eq_fun hFm hF₀m).compl
  set I : (Fin k → ℝ) → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) *
    D.indicator 1 (y, x) ∂(volume.restrict (Set.Ioi 0) + Measure.dirac 0) with hIdef
  have hIm : Measurable I := by
    have : Measurable fun p : (Fin k → ℝ) × ℝ ↦
        ENNReal.ofReal (Real.exp (tobitLogFt 0 (p.2, p.1) l₀)) * D.indicator 1 (p.2, p.1) :=
      (ENNReal.measurable_ofReal.comp (hF₀m.comp measurable_swap)).mul
        ((measurable_one.indicator hD).comp measurable_swap)
    exact this.lintegral_prod_right'
  set S : Set (Fin k → ℝ) := {x | I x ≠ 0} with hSdef
  have hS : MeasurableSet S := hIm (measurableSet_singleton 0).compl
  -- off `S`, the uncensored densities agree on `(0, ∞)`
  have hpt : ∀ x, x ∉ S →
      l (Fin.last k) = l₀ (Fin.last k) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
    intro x hx0
    have hI0 : I x = 0 := by simpa [hSdef] using hx0
    have hmx : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) *
        D.indicator 1 (y, x) :=
      (ENNReal.measurable_ofReal.comp (hF₀m.comp (measurable_id.prodMk measurable_const))).mul
        ((measurable_one.indicator hD).comp (measurable_id.prodMk measurable_const))
    rw [hIdef] at hI0
    simp only at hI0
    rw [lintegral_add_measure, add_eq_zero] at hI0
    have hae := (lintegral_eq_zero_iff hmx).1 hI0.1
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae
    set U : Set ℝ := {y | 0 < y ∧ nrLogFt (y, x) l ≠ nrLogFt (y, x) l₀} with hUdef
    have hUo : IsOpen U :=
      isOpen_Ioi.inter (isOpen_ne_fun (by simp only [nrLogFt]; fun_prop)
        (by simp only [nrLogFt]; fun_prop))
    have hU0 : volume U = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) hae
      obtain ⟨hy0, hyne⟩ := hy
      have hmem : (y, x) ∈ D := by
        simp only [hDdef, Set.mem_ofPred_eq, tobitLogFt, hy0, ↓reduceIte]
        exact fun he ↦ hyne (Real.exp_injective he)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Pi.zero_apply, not_imp]
      refine ⟨hy0, mul_ne_zero ?_ ?_⟩
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      · rw [Set.indicator_of_mem hmem]
        exact one_ne_zero
    have hUe : U = ∅ := (hUo.measure_eq_zero_iff volume).1 hU0
    refine tcons_ident_pointwise x hl hl₀ fun y hy ↦ ?_
    by_contra hne'
    have : y ∈ U := ⟨hy, hne'⟩
    rw [hUe] at this
    exact this
  -- the probability that `x ∈ S` is `μx S`
  have hPS : P {ω | (W0 ω).2 ∈ S} = μx S := by
    have h := hcond (fun w ↦ S.indicator 1 w.2) ((measurable_one.indicator hS).comp measurable_snd)
    simp only at h
    have hmS : MeasurableSet {ω | (W0 ω).2 ∈ S} := (measurable_snd.comp hW0) hS
    rw [← lintegral_indicator_one hmS, ← lintegral_indicator_one hS]
    refine (lintegral_congr fun ω ↦ ?_).trans (h.trans (lintegral_congr fun x ↦ ?_))
    · simp [Set.indicator_apply]
    · have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (Real.exp (tobitLogFt 0 (y, x) l₀)) :=
        ENNReal.measurable_ofReal.comp (hF₀m.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const _ hm, tcons_density hl₀ x, one_mul]
  intro H
  have hPD : P {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} =
      ∫⁻ x, I x ∂μx := by
    have h := hcond (D.indicator 1) (measurable_one.indicator hD)
    have hpre : MeasurableSet (W0 ⁻¹' D) := hW0 hD
    rw [show {ω | Real.exp (tobitLogFt 0 (W0 ω) l) ≠ Real.exp (tobitLogFt 0 (W0 ω) l₀)} =
      W0 ⁻¹' D from rfl, ← lintegral_indicator_one hpre]
    exact (lintegral_congr fun _ ↦ Set.indicator_comp_right (s := D) (g := 1) W0).trans h
  have hμS : μx S = 0 := by
    have h0 := (lintegral_eq_zero_iff hIm).1 (hPD ▸ H)
    rw [Filter.EventuallyEq, ae_iff] at h0
    simpa [hSdef] using h0
  have hPS0 : P {ω | (W0 ω).2 ∈ S} = 0 := hPS.trans hμS
  by_cases hδ : Fin.init l = Fin.init l₀
  · have hγ : l (Fin.last k) ≠ l₀ (Fin.last k) := fun hγ ↦ hne (by
      rw [← Fin.snoc_init_self l, ← Fin.snoc_init_self l₀, hδ, hγ])
    have : {ω | (W0 ω).2 ∈ S} = Set.univ := Set.eq_univ_of_forall fun ω ↦
      Classical.byContradiction fun h ↦ hγ (hpt _ h).1
    rw [this, measure_univ] at hPS0
    exact one_ne_zero hPS0
  · have h := (eq_8_1_10 (x := fun ω ↦ (W0 ω).2) (y := fun _ ↦ true) hx hdet hδ).1
    exact h (measure_mono_null (fun ω hω ↦
      Classical.byContradiction fun h' ↦ hω (hpt _ h').2) hPS0)

/-- **Hansen, §27.5**, p. 858 (consistency of Tobit ML; Hayashi §8.3, p. 520, citing Amemiya
1973): let `{yᵢ, xᵢ}` be a random sample whose conditional density of `y` given `x` is the Tobit
density (Hayashi (8.3.6), censoring at `0`) at `λ₀ = (δ₀', γ₀)'`, `γ₀ > 0`, with respect to
Lebesgue measure on `(0, ∞)` plus a unit atom at `0`; suppose `E y² < ∞`, `E x² < ∞` and
`E(xx')` is nonsingular. Then, maximising Hansen's (27.5)`/n` (Hayashi's (8.3.10) averaged) over
`Θ = {γ > 0}`: a maximiser exists with probability approaching one, every selection of maximisers
is consistent for `λ₀`, and a measurable consistent selection exists (F6 `prop_7_6`). -/
theorem tobit_consistent {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {μx : Measure (Fin k → ℝ)}
    {l₀ : Fin (k + 1) → ℝ} (hl₀ : 0 < l₀ (Fin.last k))
    (hcond : IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ tobitDens 0 w (nrTauInv l₀))
    (hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P) (hx : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0) :
    Tendsto (fun n ↦ P {ω | ¬ ∃ l ∈ tobitParams k,
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l}) atTop
        (𝓝 0) ∧
    (∀ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams k,
        IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l) →
        lh n ω ∈ tobitParams k ∧
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) (lh n ω)) →
      TendstoInMeasure P lh atTop (fun _ ↦ l₀)) ∧
    ∃ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n, Measurable (lh n)) ∧
      (∀ n ω, lh n ω ∈ tobitParams k) ∧
      Tendsto (fun n ↦ P {ω | ¬ IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω)
        (tobitParams k) (lh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcond' : IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
      fun w ↦ Real.exp (tobitLogFt 0 w l₀) := by
    have e : (fun w ↦ tobitDens 0 w (nrTauInv l₀)) = fun w ↦ Real.exp (tobitLogFt 0 w l₀) :=
      funext fun w ↦ tcons_dens_eq_exp w hl₀
    rwa [e] at hcond
  have hθ₀ : l₀ ∈ interior (tobitParams k) := by
    rw [(tcons_params_open k).interior_eq]
    exact hl₀
  have h := prop_7_6 (f := fun w l ↦ Real.exp (tobitLogFt 0 w l)) (Θ := tobitParams k)
    hW.measurable hst herg hcond' (fun _ _ _ ↦ Real.exp_pos _)
    (fun _ hl x ↦ tcons_density hl x) (tcons_params_convex k) hθ₀
    (fun w ↦ by simp only [Real.log_exp]; exact tobit_concave 0 w)
    (fun l _ ↦ Real.measurable_exp.comp (tcons_logFt_measurable l))
    (fun _ hl hne ↦ tcons_ident (hW.measurable 0) hl₀ hcond' hx hdet hl hne)
    (fun l _ ↦ by simpa only [Real.log_exp] using
      tcons_integrable (hW.measurable 0) hy hx l)
  simp only [Real.log_exp] at h
  exact h

/-- **Hansen, §27.5**, p. 857 (Hayashi (8.3.1)–(8.3.6), pp. 518–519): if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`, where `(β₀, σ₀²) = τ⁻¹(λ₀)`,
then `y` given `x` has the Tobit conditional density at `λ₀` with respect to Lebesgue measure on
`(0, ∞)` plus a unit atom at `0`, the law of `x` being `P.map x` (independence gives the product
law of `(e, x)`, Tonelli gives the iterated integral, and Hayashi `eq_8_3_6` the inner one). -/
theorem tobit_isCondDensity {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    {x : Ω → Fin k → ℝ} (he : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P) :
    IsCondDensity P (fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω)) (P.map x)
      (volume.restrict (Set.Ioi 0) + Measure.dirac 0) fun w ↦ tobitDens 0 w (nrTauInv l₀) := by
  intro g hg
  set β := (nrTauInv l₀).1
  set v := (nrTauInv l₀).2.toNNReal
  have hG : Measurable fun p : ℝ × (Fin k → ℝ) ↦ g (max (p.2 ⬝ᵥ β + p.1) 0, p.2) :=
    hg.comp ((((continuous_snd.dotProduct continuous_const).measurable.add measurable_fst).max
      measurable_const).prodMk measurable_snd)
  have hprod : P.map (fun ω ↦ (e ω, x ω)) = (P.map e).prod (P.map x) :=
    (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hxm.aemeasurable).1 hind
  rw [← lintegral_map hG (he.prodMk hxm), hprod, hlaw.map_eq, lintegral_prod_symm' _ hG]
  refine lintegral_congr fun z ↦ ?_
  have hc : Measurable fun t : ℝ ↦ g (max t 0, z) :=
    hg.comp ((measurable_id.max measurable_const).prodMk measurable_const)
  have hmap : gaussianReal (z ⬝ᵥ β) v = (gaussianReal 0 v).map (z ⬝ᵥ β + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  have h := eq_8_3_6 (θ := nrTauInv l₀) 0 z (tcons_var_pos hl₀) (g := fun t ↦ g (t, z))
    (hg.comp (measurable_id.prodMk measurable_const))
  rw [← h, hmap, lintegral_map hc (measurable_const_add _)]

/-- **Hansen, §27.5**, p. 858 (non-vacuity of `tobit_consistent`): an intercept-only Tobit
design, `x ≡ 1`, `y = max(1 + ε, 0)` with `ε ~ N(0, 1)` i.i.d. (`λ₀ = (1, 1)`, i.e. `β₀ = 1`,
`σ₀ = 1`), satisfies every hypothesis of `tobit_consistent`, so Tobit ML is consistent there. -/
theorem tobit_consistent_instance :
    ∃ (P : Measure (ℕ → ℝ)) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ)) (μx : Measure (Fin 1 → ℝ))
      (l₀ : Fin (1 + 1) → ℝ),
      IsProbabilityMeasure P ∧ RandomSample P W ∧ 0 < l₀ (Fin.last 1) ∧
      IsCondDensity P (W 0) μx (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
        (fun w ↦ tobitDens 0 w (nrTauInv l₀)) ∧
      MemLp (fun ω ↦ (W 0 ω).1) 2 P ∧ (∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P) ∧
      (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 ∧
      ∀ lh : ℕ → (ℕ → ℝ) → (Fin (1 + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams 1,
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams 1) l) →
          lh n ω ∈ tobitParams 1 ∧
            IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams 1) (lh n ω)) →
        TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  set l₀ : Fin (1 + 1) → ℝ := fun _ ↦ 1
  have hl₀ : 0 < l₀ (Fin.last 1) := one_pos
  have hg : Measurable fun b : ℝ ↦ (max (1 + b) 0, (fun _ ↦ 1 : Fin 1 → ℝ)) :=
    ((measurable_const_add 1).max measurable_const).prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω ↦ (max (1 + ω t) 0, fun _ ↦ 1)
  have hW : RandomSample P W := hrs.comp hg
  have hβ : (fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 = 1 := by
    simp [nrTauInv, l₀, dotProduct]
  have hv : (nrTauInv l₀).2.toNNReal = 1 := by
    simp [nrTauInv, l₀]
  have hcond : IsCondDensity P (W 0) (P.map fun _ ↦ (fun _ ↦ 1 : Fin 1 → ℝ))
      (volume.restrict (Set.Ioi 0) + Measure.dirac 0) (fun w ↦ tobitDens 0 w (nrTauInv l₀)) := by
    have hlaw : HasLaw (fun ω : ℕ → ℝ ↦ ω 0) (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P := by
      rw [hv]
      exact hsf 0
    have h := tobit_isCondDensity (measurable_pi_apply 0) measurable_const hl₀ hlaw
      (indepFun_const_right _ (fun _ ↦ 1 : Fin 1 → ℝ))
    have e : (fun ω : ℕ → ℝ ↦ (max ((fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 + ω 0) 0,
        (fun _ ↦ 1 : Fin 1 → ℝ))) = W 0 := by
      funext ω
      rw [hβ]
    rwa [e] at h
  have hx : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun _ ↦ memLp_const 1
  have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
    have hmap : P.map (fun ω : ℕ → ℝ ↦ ω 0) = gaussianReal 0 1 := (hsf 0).map_eq
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap] at h
    have h0 : MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2 P :=
      (memLp_map_measure_iff (by rw [hmap]; exact aestronglyMeasurable_id)
        (measurable_pi_apply 0).aemeasurable).1 h
    have h1 : MemLp ((fun _ : ℕ → ℝ ↦ (1 : ℝ)) + fun ω : ℕ → ℝ ↦ ω 0) 2 P :=
      (memLp_const (1 : ℝ)).add h0
    refine h1.of_le ((measurable_const_add 1).comp (measurable_pi_apply 0) |>.max
      measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    simp only [W, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_le]
    constructor
    · exact (neg_nonpos.2 (abs_nonneg _)).trans (le_max_right _ _)
    · exact max_le (le_abs_self _) (abs_nonneg _)
  have hdet : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, W, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  refine ⟨P, W, _, l₀, inferInstance, hW, hl₀, hcond, hy, hx, hdet, fun lh hlh ↦ ?_⟩
  exact (tobit_consistent hW hl₀ hcond hy hx hdet).2.1 lh hlh

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of the Tobit maximum likelihood estimator (Hansen, §27.5, p. 858)

Hansen (p. 858) cites Amemiya (1973) for the asymptotic normality of Tobit ML. Here it is a
corollary of F6's Proposition 7.9 (`prop_7_9`, conditional ML), in Olsen's/Hayashi's parameter
`λ = (δ', γ)'` (`δ = β/σ`, `γ = 1/σ`), for the model `y = max(x'β₀ + e, 0)`, `e ~ N(0, σ₀²)`
independent of `x`, with every condition of Proposition 7.9 verified:

* the score `tanScore` and Hessian `tanHess` of the log density (8.3.10)
  (`tan_hasFDerivAt_logFt`, `tan_hasFDerivAt_score`), Hessian entries continuous in `λ` and
  measurable in the data (`tan_hess_continuousOn`, `tan_hess_measurable`);
* local dominance of the Hessian (`tan_hess_abs_le`, `|λ'| ≤ 1`) with an integrable envelope;
* the score has mean zero and the information matrix equality `E[ss'] = −E[H]` holds
  (`tan_score_mean`, `tan_info_zero`): conditional on `x` both reduce to five identities for the
  partial moments `∫_{−a}^∞ tᵏφ(t) dt`, `k ≤ 4` (`tan_S1`, `tan_S2`, `tan_G1`–`tan_G3`, with the
  new third and fourth partial moments `tan_integral_Ioi_cube`, `tan_integral_Ioi_four`), and
  Fubini under the independence of `x` and `e` (`tan_integral_eq_zero`);
* square integrability of the score when `E‖x‖⁴ < ∞` (`tan_score_memLp`);
* nonsingularity of the information matrix when `E(xx')` is nonsingular (`tan_info_det_ne_zero`);
* consistency on the parameter set (F6 Proposition 7.6, as in `tobit_consistent`).

Main results:

* `tan_memLp_y`: `E y² < ∞` follows from the model and `E‖x‖² < ∞`; `tobit_consistent_model`:
  `tobit_consistent` with that hypothesis (and the conditional density) derived from the model.
* `tobit_asymptotic_normality`: for a measurable Tobit ML estimator over a convex `Θ ⊆ {γ > 0}`
  containing a ball around `λ₀`, `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)` with `𝓘 = E[ss'] = −E[H]`
  nonsingular.
* `tobit_asymptotic_normality_instance`: non-vacuity (intercept-only design, `Θ = B̄(λ₀, 1/2)`, a
  measurable estimator from F6 Lemma 7.1).

Departures: the estimator maximises over a convex `Θ ⊆ {γ > 0}` (in the instance a compact ball,
so that a maximiser exists for every sample, as Proposition 7.9 requires); `E‖x‖⁴ < ∞` is assumed
(for the square integrability of the score, as in Hansen's Theorem 25.4 for probit).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators Miao.StructuralEstimation
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §27.5: the padded regressor `(x', 0)'`, so that `x'δ = (x', 0)λ` for `λ = (δ', γ)'`. -/
noncomputable def tanXv {k : ℕ} (x : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.snoc x 0

/-- Hansen, §27.5: the last unit vector, `e'λ = γ`. -/
noncomputable def tanEv (k : ℕ) : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1

/-- Hansen, §27.5: the vector `(−x', y)'`, so that `γy − x'δ = (−x', y)λ`. -/
noncomputable def tanUv {k : ℕ} (w : ℝ × (Fin k → ℝ)) : Fin (k + 1) → ℝ := Fin.snoc (-w.2) w.1

/-- `(x', 0)λ = x'δ`. -/
theorem tan_xv_dot {k : ℕ} (x : Fin k → ℝ) (l : Fin (k + 1) → ℝ) :
    tanXv x ⬝ᵥ l = x ⬝ᵥ Fin.init l := by
  simp [tanXv, dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- `e'λ = γ`. -/
theorem tan_ev_dot {k : ℕ} (l : Fin (k + 1) → ℝ) : tanEv k ⬝ᵥ l = l (Fin.last k) := by
  simp [tanEv]

/-- `(−x', y)λ = γy − x'δ`. -/
theorem tan_uv_dot {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    tanUv w ⬝ᵥ l = l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l := by
  simp [tanUv, dotProduct, Fin.sum_univ_castSucc, Fin.init, Finset.sum_neg_distrib]
  ring

/-- The functional `v ↦ v'·` is linear in `v` (differences of multiples). -/
theorem tan_logitL_comb {p : ℕ} (c d : ℝ) (v u : Fin p → ℝ) :
    logitL (c • v - d • u) = c • logitL v - d • logitL u := by
  ext h
  simp [logitL_apply, sub_dotProduct, smul_dotProduct]

/-- The functional `v ↦ v'·` is linear in `v` (multiples). -/
theorem tan_logitL_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    logitL (c • v) = c • logitL v := by
  ext h
  simp [logitL_apply, smul_dotProduct]

/-- **Hansen, §27.5**, p. 858: the Tobit score `s(w; λ) = ∂ log f(y | x; λ)/∂λ` in Olsen's parameter
`λ = (δ', γ)'` (Hayashi (8.3.10)): `γ⁻¹e − (γy − x'δ)(−x', y)'` if `y > 0`, `−λ(−x'δ)(x', 0)'` if `y
= 0` (`λ = φ/Φ`). -/
noncomputable def tanScore {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  if 0 < w.1 then (l (Fin.last k))⁻¹ • tanEv k - (tanUv w ⬝ᵥ l) • tanUv w
  else (-millsLower (-(tanXv w.2 ⬝ᵥ l))) • tanXv w.2

/-- **Hansen, §27.5**, p. 858: row `i` of the Tobit Hessian `H(w; λ) = ∂²log f/∂λ∂λ'`: `−eᵢγ⁻²e −
uᵢu` with `u = (−x', y)'` if `y > 0`, `λ'(−x'δ)xᵢ(x', 0)'` if `y = 0` (the last block is Hansen's
`XX'λ'(−X'γ)`). -/
noncomputable def tanHess {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  if 0 < w.1 then (-(tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹)) • tanEv k - tanUv w i • tanUv w
  else (millsLowerDeriv (-(tanXv w.2 ⬝ᵥ l)) * tanXv w.2 i) • tanXv w.2

/-- The Tobit score as a continuous linear functional (the `Dm` of F6 Proposition 7.9). -/
noncomputable def tanDm {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  logitL (tanScore w l)

/-- The rows of the Tobit Hessian as continuous linear functionals (the `D2` of F6 Proposition 7.9).
-/
noncomputable def tanD2 {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  logitL (tanHess w l i)

/-- `λ ↦ v'λ` has derivative `v'·`. -/
theorem tan_hasFDerivAt_dot {p : ℕ} (v l : Fin p → ℝ) :
    HasFDerivAt (fun l ↦ v ⬝ᵥ l) (logitL v) l :=
  (logitL v).hasFDerivAt

/-- **Hansen, §27.5**, p. 858: on `γ > 0` the Tobit log density (8.3.10) has gradient `tanScore`
(condition (2) of Proposition 7.9). -/
theorem tan_hasFDerivAt_logFt {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) :
    HasFDerivAt (fun l ↦ tobitLogFt 0 w l) (tanDm w l) l := by
  by_cases hy : 0 < w.1
  · have e : (fun l ↦ tobitLogFt 0 w l) = fun l ↦ -(1 / 2) * Real.log (2 * Real.pi) +
        Real.log (tanEv k ⬝ᵥ l) - (1 / 2) * (tanUv w ⬝ᵥ l) ^ 2 := by
      funext l
      simp only [tobitLogFt, hy, ite_true, nrLogFt, tan_ev_dot, tan_uv_dot]
    rw [e]
    have h1 := (Real.hasDerivAt_log (by rw [tan_ev_dot]; exact hl.ne')).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanEv k) l)
    have h2 := ((hasDerivAt_pow 2 (tanUv w ⬝ᵥ l)).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanUv w) l)).const_mul (1 / 2)
    have h := ((hasFDerivAt_const (-(1 / 2) * Real.log (2 * Real.pi)) l).add h1).sub h2
    refine h.congr_fderiv ?_
    ext v
    simp [tanDm, tanScore, hy, logitL_apply, tan_ev_dot]
    ring
  · have e : (fun l ↦ tobitLogFt 0 w l) = fun l ↦ Real.log (normCDF (-(tanXv w.2 ⬝ᵥ l))) := by
      funext l
      simp only [tobitLogFt, hy, ite_false, mul_zero, zero_sub, tan_xv_dot]
    rw [e]
    have h := tobit_hasFDerivAt_logcdf (tanXv w.2) l
    convert h using 1
    simp only [tanDm, tanScore, hy, ite_false, tan_logitL_smul]

/-- **Hansen, §27.5**, p. 858: on `γ > 0` the Tobit score has derivative `tanHess` (condition (2) of
Proposition 7.9; the censored block is `tobit_hasFDerivAt_score`). -/
theorem tan_hasFDerivAt_score {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) (i : Fin (k + 1)) :
    HasFDerivAt (fun l ↦ tanDm w l (Pi.single i 1)) (tanD2 w l i) l := by
  simp only [tanDm, logitL_single]
  by_cases hy : 0 < w.1
  · have e : (fun l ↦ tanScore w l i) = fun l ↦
        (tanEv k ⬝ᵥ l)⁻¹ * tanEv k i - (tanUv w ⬝ᵥ l) * tanUv w i := by
      funext l
      simp [tanScore, hy, tan_ev_dot]
    rw [e]
    have h1 := ((hasDerivAt_inv (by rw [tan_ev_dot]; exact hl.ne')).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanEv k) l)).mul_const (tanEv k i)
    have h2 := (tan_hasFDerivAt_dot (tanUv w) l).mul_const (tanUv w i)
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp [tanD2, tanHess, hy, logitL_apply, tan_ev_dot]
    ring
  · have e : (fun l ↦ tanScore w l i) = fun l ↦ -millsLower (-(tanXv w.2 ⬝ᵥ l)) * tanXv w.2 i := by
      funext l
      simp [tanScore, hy]
    rw [e]
    have h := tobit_hasFDerivAt_score (tanXv w.2) l i
    convert h using 1
    simp only [tanD2, tanHess, hy, ite_false, tan_logitL_smul]

/-- The Jacobian entries of `tanD2` are the Hessian entries. -/
theorem tan_jac {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    gm_jacobian (tanD2 w l) i j = tanHess w l i j := by
  simp [gm_jacobian, tanD2, logitL_single]

/-! ### Gaussian partial moments -/

/-- The third partial moment: `∫_c^∞ x³φ(x) dx = (c² + 2)φ(c)`. -/
theorem tan_integral_Ioi_cube (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 3 * normPDF x = (c ^ 2 + 2) * normPDF c := by
  have hd' : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ (y ^ 2 + 2) * normPDF y)
      (-(x ^ 3 * normPDF x)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).add_const 2).mul (ncdf_hasDerivAt_pdf x)).congr_deriv ?_
    push_cast
    ring
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -((y ^ 2 + 2) * normPDF y))
      (x ^ 3 * normPDF x) x := fun x hx ↦ by
    refine (hd' x hx).neg.congr_deriv ?_
    ring
  have hint : Integrable (fun x ↦ (x ^ 2 + 2) * normPDF x) := by
    have := (ncdf_integrable_pow_mul_pdf 2).add (ncdf_integrable_pdf.const_mul 2)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hl : Tendsto (fun y ↦ (y ^ 2 + 2) * normPDF y) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c) hd'
      (ncdf_integrable_pow_mul_pdf 3).neg.integrableOn hint.integrableOn
  have hc : Continuous fun y ↦ -((y ^ 2 + 2) * normPDF y) := by
    have := ncdf_continuous_pdf
    fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    (ncdf_integrable_pow_mul_pdf 3).integrableOn (by simpa using hl.neg)]
  ring

/-- The fourth partial moment: `∫_c^∞ x⁴φ(x) dx = (c³ + 3c)φ(c) + 3(1 − Φ(c))`. -/
theorem tan_integral_Ioi_four (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 4 * normPDF x =
      (c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c) := by
  have hd' : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ (y ^ 3 + 3 * y) * normPDF y)
      (-(x ^ 4 * normPDF x - 3 * normPDF x)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 3 x).add ((hasDerivAt_id' x).const_mul 3)).mul
      (ncdf_hasDerivAt_pdf x)).congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -((y ^ 3 + 3 * y) * normPDF y))
      (x ^ 4 * normPDF x - 3 * normPDF x) x := fun x hx ↦ by
    refine (hd' x hx).neg.congr_deriv ?_
    ring
  have hint : Integrable (fun x ↦ (x ^ 3 + 3 * x) * normPDF x) := by
    have := (ncdf_integrable_pow_mul_pdf 3).add ((ncdf_integrable_pow_mul_pdf 1).const_mul 3)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hi4 : Integrable (fun x ↦ x ^ 4 * normPDF x - 3 * normPDF x) :=
    (ncdf_integrable_pow_mul_pdf 4).sub (ncdf_integrable_pdf.const_mul 3)
  have hl : Tendsto (fun y ↦ (y ^ 3 + 3 * y) * normPDF y) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c) hd' hi4.neg.integrableOn
      hint.integrableOn
  have hc : Continuous fun y ↦ -((y ^ 3 + 3 * y) * normPDF y) := by
    have := ncdf_continuous_pdf
    fun_prop
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi4.integrableOn
    (by simpa using hl.neg)
  rw [integral_sub (ncdf_integrable_pow_mul_pdf 4).integrableOn
    (ncdf_integrable_pdf.const_mul 3).integrableOn, integral_const_mul,
    ← ncdf_one_sub_eq_integral] at h
  linarith

/-- Polynomials are integrable under `N(0, 1)`. -/
theorem tan_intN_pow (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow hk.ne'
    refine h.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    simp [norm_pow]

/-- Splitting an integral against `N(0, 1)` at the censoring point `t = −a`. -/
theorem tan_split (a c : ℝ) {p : ℝ → ℝ} (hp : Integrable p (gaussianReal 0 1))
    (hpm : Measurable p) :
    ∫ t, (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      c * normCDF (-a) + ∫ t in Set.Ioi (-a), normPDF t * p t := by
  have hi : Integrable (fun t ↦ if 0 < a + t then p t else c) (gaussianReal 0 1) :=
    (hp.abs.add (integrable_const |c|)).mono' ((hpm.ite
      (measurableSet_lt measurable_const (by fun_prop)) measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        split_ifs
        · simp only [Real.norm_eq_abs, Pi.add_apply]
          linarith [abs_nonneg c]
        · simp only [Real.norm_eq_abs, Pi.add_apply]
          linarith [abs_nonneg (p t)])
  rw [← integral_add_compl (measurableSet_Ioi (a := -a)) hi, Set.compl_Ioi]
  have h1 : ∫ t in Set.Ioi (-a), (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      ∫ t in Set.Ioi (-a), p t ∂(gaussianReal 0 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [Set.mem_Ioi] at ht
      simp [show 0 < a + t by linarith]
  have h2 : ∫ t in Set.Iic (-a), (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      ∫ t in Set.Iic (-a), c ∂(gaussianReal 0 1) :=
    setIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      simp only [Set.mem_Iic] at ht
      simp [show ¬ 0 < a + t by linarith]
  rw [h1, h2, ncdf_setIntegral_eq measurableSet_Ioi, setIntegral_const,
    ← cdf_eq_real, ← normCDF, smul_eq_mul]
  ring

/-- The `δ`-factor of the Tobit score at the true value in standard units: `t` if `a + t > 0`,
`−λ(−a)` otherwise (`a = x'δ₀`, `t = γ₀e`). -/
noncomputable def tanS1 (a t : ℝ) : ℝ := if 0 < a + t then t else -millsLower (-a)

/-- The `γ`-factor (times `γ₀`) of the Tobit score at the true value: `1 − t(a + t)` if `a + t > 0`,
`0` otherwise. -/
noncomputable def tanS2 (a t : ℝ) : ℝ := if 0 < a + t then 1 - t * (a + t) else 0

/-- The `(x', 0)'(x', 0)` coefficient of `ss' + H` at the true value. -/
noncomputable def tanG1 (a t : ℝ) : ℝ :=
  if 0 < a + t then t ^ 2 - 1 else millsLower (-a) ^ 2 + millsLowerDeriv (-a)

/-- The cross coefficient (times `γ₀`) of `ss' + H` at the true value. -/
noncomputable def tanG2 (a t : ℝ) : ℝ := if 0 < a + t then t - (t ^ 2 - 1) * (a + t) else 0

/-- The `ee'` coefficient (times `γ₀²`) of `ss' + H` at the true value. -/
noncomputable def tanG3 (a t : ℝ) : ℝ :=
  if 0 < a + t then -2 * t * (a + t) + (t ^ 2 - 1) * (a + t) ^ 2 else 0

/-- The partial moments `∫_c^∞ xᵏφ(x) dx`, `k ≤ 4`. -/
theorem tan_M (c : ℝ) :
    ∫ x in Set.Ioi c, normPDF x = 1 - normCDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x = normPDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 2 = c * normPDF c + (1 - normCDF c) ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 3 = (c ^ 2 + 2) * normPDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 4 = (c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c) := by
  refine ⟨(ncdf_one_sub_eq_integral c).symm, ?_, ?_, ?_, ?_⟩
  · simpa [mul_comm] using ncdf_integral_Ioi_mul c
  · simpa [mul_comm] using ncdf_integral_Ioi_sq c
  · simpa [mul_comm] using tan_integral_Ioi_cube c
  · simpa [mul_comm] using tan_integral_Ioi_four c

/-- `xⁿφ(x)` is integrable on `(c, ∞)`. -/
theorem tan_iOn (n : ℕ) (c : ℝ) : IntegrableOn (fun x ↦ normPDF x * x ^ n) (Set.Ioi c) := by
  simpa [mul_comm] using (ncdf_integrable_pow_mul_pdf n).integrableOn

/-- Polynomials of degree at most four are integrable under `N(0, 1)`. -/
theorem tan_intN_poly (c0 c1 c2 c3 c4 : ℝ) : Integrable (fun t : ℝ ↦
    c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) (gaussianReal 0 1) := by
  have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by simpa using tan_intN_pow 1
  exact ((((integrable_const c0).add (h1.const_mul c1)).add ((tan_intN_pow 2).const_mul c2)).add
    ((tan_intN_pow 3).const_mul c3)).add ((tan_intN_pow 4).const_mul c4)

/-- `∫_c^∞ p(x)φ(x) dx` for a quartic `p`. -/
theorem tan_poly_Ioi (c c0 c1 c2 c3 c4 : ℝ) :
    ∫ t in Set.Ioi c, normPDF t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) =
      c0 * (1 - normCDF c) + c1 * normPDF c + c2 * (c * normPDF c + (1 - normCDF c)) +
        c3 * ((c ^ 2 + 2) * normPDF c) +
        c4 * ((c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c)) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := tan_M c
  have e : (fun t ↦ normPDF t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)) =
      fun t ↦ c0 * normPDF t + c1 * (normPDF t * t) + c2 * (normPDF t * t ^ 2) +
        c3 * (normPDF t * t ^ 3) + c4 * (normPDF t * t ^ 4) := by
    funext t
    ring
  have i0 : IntegrableOn (fun t ↦ normPDF t) (Set.Ioi c) := ncdf_integrable_pdf.integrableOn
  have i1 : IntegrableOn (fun t ↦ normPDF t * t) (Set.Ioi c) := by simpa using tan_iOn 1 c
  rw [e, integral_add, integral_add, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2, m3,
    m4]
  · exact i0.const_mul _
  · exact i1.const_mul _
  · exact (i0.const_mul _).add (i1.const_mul _)
  · exact (tan_iOn 2 c).const_mul _
  · exact ((i0.const_mul _).add (i1.const_mul _)).add ((tan_iOn 2 c).const_mul _)
  · exact (tan_iOn 3 c).const_mul _
  · exact (((i0.const_mul _).add (i1.const_mul _)).add ((tan_iOn 2 c).const_mul _)).add
      ((tan_iOn 3 c).const_mul _)
  · exact (tan_iOn 4 c).const_mul _

/-- `E[1{a + t > 0}p(t) + 1{a + t ≤ 0}c]` for a quartic `p` and `t ~ N(0, 1)`. -/
theorem tan_split_poly (a c c0 c1 c2 c3 c4 : ℝ) :
    ∫ t, (if 0 < a + t then c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 else c)
      ∂(gaussianReal 0 1) =
    c * normCDF (-a) + (c0 * normCDF a + c1 * normPDF a + c2 * (-a * normPDF a + normCDF a) +
      c3 * ((a ^ 2 + 2) * normPDF a) + c4 * ((-a ^ 3 - 3 * a) * normPDF a + 3 * normCDF a)) := by
  rw [tan_split a c (tan_intN_poly c0 c1 c2 c3 c4) (by fun_prop), tan_poly_Ioi, ncdf_pdf_neg,
    ← ncdf_neg, neg_neg]
  ring

/-- The `δ`-score has conditional mean zero: `E[S₁(a, t)] = 0` (`λ(−a)Φ(−a) = φ(a)`). -/
theorem tan_S1 (a : ℝ) : ∫ t, tanS1 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a (-millsLower (-a)) 0 1 0 0 0
  simp only [zero_add, one_mul, zero_mul, add_zero] at h
  have e : (fun t ↦ tanS1 a t) = fun t ↦ if 0 < a + t then t else -millsLower (-a) := by
    funext t; simp only [tanS1]
  rw [e, h]
  have hp := ncdf_pos (-a)
  rw [millsLower, ncdf_pdf_neg]
  field_simp
  ring

/-- The `γ`-score has conditional mean zero: `E[S₂(a, t)] = 0`. -/
theorem tan_S2 (a : ℝ) : ∫ t, tanS2 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 1 (-a) (-1) 0 0
  have e : (fun t ↦ tanS2 a t) = fun t ↦ if 0 < a + t then
      1 + -a * t + -1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 else 0 := by
    funext t; simp only [tanS2]; split_ifs <;> ring
  rw [e, h]
  ring

/-- Information matrix equality, `δδ` block, conditional on `x`: `E[G₁(a, t)] = 0`. -/
theorem tan_G1 (a : ℝ) : ∫ t, tanG1 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a (millsLower (-a) ^ 2 + millsLowerDeriv (-a)) (-1) 0 1 0 0
  have e : (fun t ↦ tanG1 a t) = fun t ↦ if 0 < a + t then
      -1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 else
        millsLower (-a) ^ 2 + millsLowerDeriv (-a) := by
    funext t; simp only [tanG1]; split_ifs <;> ring
  rw [e, h, millsLowerDeriv]
  have hp := ncdf_pos (-a)
  rw [millsLower, ncdf_pdf_neg]
  field_simp
  ring

/-- Information matrix equality, `δγ` block, conditional on `x`: `E[G₂(a, t)] = 0`. -/
theorem tan_G2 (a : ℝ) : ∫ t, tanG2 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 a 2 (-a) (-1) 0
  have e : (fun t ↦ tanG2 a t) = fun t ↦ if 0 < a + t then
      a + 2 * t + -a * t ^ 2 + -1 * t ^ 3 + 0 * t ^ 4 else 0 := by
    funext t; simp only [tanG2]; split_ifs <;> ring
  rw [e, h]
  ring

/-- Information matrix equality, `γγ` block, conditional on `x`: `E[G₃(a, t)] = 0`. -/
theorem tan_G3 (a : ℝ) : ∫ t, tanG3 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 (-a ^ 2) (-4 * a) (a ^ 2 - 3) (2 * a) 1
  have e : (fun t ↦ tanG3 a t) = fun t ↦ if 0 < a + t then
      -a ^ 2 + -4 * a * t + (a ^ 2 - 3) * t ^ 2 + 2 * a * t ^ 3 + 1 * t ^ 4 else 0 := by
    funext t; simp only [tanG3]; split_ifs <;> ring
  rw [e, h]
  ring

/-- A censored polynomial is integrable under `N(0, 1)`. -/
theorem tan_ite_integrable (a c : ℝ) {p : ℝ → ℝ} (hp : Integrable p (gaussianReal 0 1))
    (hpm : Measurable p) :
    Integrable (fun t ↦ if 0 < a + t then p t else c) (gaussianReal 0 1) :=
  (hp.abs.add (integrable_const |c|)).mono' ((hpm.ite
    (measurableSet_lt measurable_const (by fun_prop)) measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by
      split_ifs
      · simp only [Real.norm_eq_abs, Pi.add_apply]
        linarith [abs_nonneg c]
      · simp only [Real.norm_eq_abs, Pi.add_apply]
        linarith [abs_nonneg (p t)])

/-- `G₁`, `G₂`, `G₃` are integrable under `N(0, 1)`. -/
theorem tan_G_integrable (a : ℝ) :
    Integrable (tanG1 a) (gaussianReal 0 1) ∧ Integrable (tanG2 a) (gaussianReal 0 1) ∧
      Integrable (tanG3 a) (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := tan_ite_integrable a (millsLower (-a) ^ 2 + millsLowerDeriv (-a))
      (tan_intN_poly (-1) 0 1 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG1]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly a 2 (-a) (-1) 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG2]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly (-a ^ 2) (-4 * a) (a ^ 2 - 3) (2 * a) 1)
      (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG3]; split_ifs <;> ring

/-- `S₁`, `S₂` are integrable under `N(0, 1)`. -/
theorem tan_S_integrable (a : ℝ) :
    Integrable (tanS1 a) (gaussianReal 0 1) ∧ Integrable (tanS2 a) (gaussianReal 0 1) := by
  refine ⟨?_, ?_⟩
  · have h := tan_ite_integrable a (-millsLower (-a)) (tan_intN_poly 0 1 0 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanS1]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly 1 (-a) (-1) 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanS2]; split_ifs <;> ring

/-! ### The score and Hessian at the true value -/

/-- `(−x', y)' = ye − (x', 0)'`. -/
theorem tan_uv_eq {k : ℕ} (w : ℝ × (Fin k → ℝ)) : tanUv w = w.1 • tanEv k - tanXv w.2 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [tanUv, tanEv, tanXv]
  | cast j => simp [tanUv, tanEv, tanXv]

/-- The observation generated by `γ₀y* = x'δ₀ + t`: `w = (max((x'δ₀ + t)/γ₀, 0), x)`. -/
noncomputable def tanObs {k : ℕ} (l : Fin (k + 1) → ℝ) (x : Fin k → ℝ) (t : ℝ) :
    ℝ × (Fin k → ℝ) :=
  (max ((tanXv x ⬝ᵥ l + t) / l (Fin.last k)) 0, x)

/-- The observation is uncensored iff `x'δ₀ + t > 0`. -/
theorem tan_obs_pos {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) : 0 < (tanObs l x t).1 ↔ 0 < tanXv x ⬝ᵥ l + t := by
  simp only [tanObs, lt_max_iff, lt_irrefl, or_false]
  exact div_pos_iff_of_pos_right hl

/-- At the true value the score is `(x', 0)'S₁(a, t) + e S₂(a, t)/γ₀`. -/
theorem tan_score_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) (i : Fin (k + 1)) :
    tanScore (tanObs l x t) l i = tanXv x i * tanS1 (tanXv x ⬝ᵥ l) t +
      tanEv k i * (tanS2 (tanXv x ⬝ᵥ l) t / l (Fin.last k)) := by
  set a := tanXv x ⬝ᵥ l
  set g := l (Fin.last k)
  have hg : g ≠ 0 := hl.ne'
  by_cases h : 0 < a + t
  · have hp : 0 < (tanObs l x t).1 := (tan_obs_pos hl x t).2 h
    have hy : (tanObs l x t).1 = (a + t) / g := by
      simp only [tanObs]
      exact max_eq_left (div_pos h hl).le
    have hr : tanUv (tanObs l x t) ⬝ᵥ l = t := by
      rw [tan_uv_eq, sub_dotProduct, smul_dotProduct, tan_ev_dot, hy]
      simp only [tanObs, smul_eq_mul]
      field_simp
      ring
    simp only [tanScore, hp, ite_true]
    rw [hr]
    simp only [tanS1, tanS2, h, ite_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tan_uv_eq,
      hy]
    have hg2 : l (Fin.last k) ≠ 0 := hg
    simp only [tanObs]
    field_simp
    ring
  · have hp : ¬ 0 < (tanObs l x t).1 := fun hp ↦ h ((tan_obs_pos hl x t).1 hp)
    simp only [tanScore, hp, ite_false, tanS1, tanS2, h, Pi.smul_apply, smul_eq_mul]
    simp only [tanObs]
    ring

/-- At the true value `sᵢsⱼ + Hᵢⱼ = x̃ᵢx̃ⱼG₁ + (x̃ᵢeⱼ + eᵢx̃ⱼ)G₂/γ₀ + eᵢeⱼG₃/γ₀²` (`x̃ = (x', 0)'`).
-/
theorem tan_info_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) (i j : Fin (k + 1)) :
    tanScore (tanObs l x t) l i * tanScore (tanObs l x t) l j + tanHess (tanObs l x t) l i j =
      tanXv x i * tanXv x j * tanG1 (tanXv x ⬝ᵥ l) t +
        (tanXv x i * tanEv k j + tanEv k i * tanXv x j) *
          (tanG2 (tanXv x ⬝ᵥ l) t / l (Fin.last k)) +
        tanEv k i * tanEv k j * (tanG3 (tanXv x ⬝ᵥ l) t / l (Fin.last k) ^ 2) := by
  rw [tan_score_obs hl, tan_score_obs hl]
  set a := tanXv x ⬝ᵥ l
  set g := l (Fin.last k)
  have hg : g ≠ 0 := hl.ne'
  by_cases h : 0 < a + t
  · have hp : 0 < (tanObs l x t).1 := (tan_obs_pos hl x t).2 h
    have hy : (tanObs l x t).1 = (a + t) / g := by
      simp only [tanObs]
      exact max_eq_left (div_pos h hl).le
    simp only [tanHess, hp, ite_true]
    simp only [tanS1, tanS2, tanG1, tanG2, tanG3, h, ite_true, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, tan_uv_eq, hy]
    have hg2 : l (Fin.last k) ≠ 0 := hg
    simp only [tanObs]
    field_simp
    ring
  · have hp : ¬ 0 < (tanObs l x t).1 := fun hp ↦ h ((tan_obs_pos hl x t).1 hp)
    simp only [tanHess, hp, ite_false, tanS1, tanS2, tanG1, tanG2, tanG3, h, Pi.smul_apply,
      smul_eq_mul]
    simp only [tanObs]
    ring

/-- Fubini under independence: if `x ⊥ t`, `t ~ N(0, 1)`, and `∫ F(v, t) dN(t) = 0` for every
`v`, then `E F(x, t) = 0`. -/
theorem tan_integral_eq_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hlaw : HasLaw z (gaussianReal 0 1) P) (hind : IndepFun x z P)
    {F : (Fin k → ℝ) → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F (x ω) (z ω)) P)
    (h0 : ∀ v, ∫ t, F v t ∂(gaussianReal 0 1) = 0) : ∫ ω, F (x ω) (z ω) ∂P = 0 := by
  have hmap : P.map (fun ω ↦ (x ω, z ω)) = (P.map x).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable).1 hind,
      hlaw.map_eq]
  have hint' : Integrable (Function.uncurry F) ((P.map x).prod (gaussianReal 0 1)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable (hx.prodMk hz).aemeasurable).2 hint
  have e : ∫ ω, F (x ω) (z ω) ∂P =
      ∫ q, Function.uncurry F q ∂(P.map fun ω ↦ (x ω, z ω)) :=
    (integral_map (hx.prodMk hz).aemeasurable hF.aestronglyMeasurable).symm
  rw [e, hmap, integral_prod _ hint']
  simp [h0]

/-! ### Continuity, measurability, bounds -/

/-- `λ = φ/Φ` is continuous. -/
theorem tan_millsLower_continuous : Continuous millsLower :=
  continuous_iff_continuousAt.2 fun t ↦ (mills_hasDerivAt_lower t).continuousAt

/-- `λ'` is continuous. -/
theorem tan_millsLowerDeriv_continuous : Continuous millsLowerDeriv := by
  have := tan_millsLower_continuous
  unfold millsLowerDeriv
  fun_prop

/-- `|λ'(t)| ≤ 1` (F3 `mills_lower_factor`). -/
theorem tan_abs_millsLowerDeriv_le (t : ℝ) : |millsLowerDeriv t| ≤ 1 := by
  obtain ⟨h1, h2⟩ := mills_lower_factor t
  rw [millsLowerDeriv, abs_neg, abs_of_pos h1]
  exact h2.le

/-- `x ↦ (x', 0)'` is continuous. -/
theorem tan_xv_continuous {k : ℕ} : Continuous (tanXv : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [tanXv, Fin.snoc_last]; exact continuous_const
  | cast j => simp only [tanXv, Fin.snoc_castSucc]; exact continuous_apply j

/-- `w ↦ (−x', y)'` is continuous. -/
theorem tan_uv_continuous {k : ℕ} : Continuous (tanUv : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  have h : (tanUv : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ) =
      fun w ↦ w.1 • tanEv k - tanXv w.2 := funext tan_uv_eq
  rw [h]
  exact (continuous_fst.smul continuous_const).sub (tan_xv_continuous.comp continuous_snd)

/-- The score is measurable in the data. -/
theorem tan_score_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tanScore w l i := by
  have hu := tan_uv_continuous (k := k)
  have hx := tan_xv_continuous (k := k)
  have hm := tan_millsLower_continuous
  refine (measurable_pi_apply i).comp (f := fun w ↦ tanScore w l) ?_
  simp only [tanScore]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst :
    MeasurableSet {w : ℝ × (Fin k → ℝ) | (0 : ℝ) < w.1}) ?_ ?_
  · exact Continuous.measurable (by fun_prop)
  · exact Continuous.measurable (by fun_prop)

/-- The Hessian entries are measurable in the data (condition (2) of Proposition 7.9). -/
theorem tan_hess_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tanHess w l i j := by
  have hu := tan_uv_continuous (k := k)
  have hx := tan_xv_continuous (k := k)
  have hm := tan_millsLowerDeriv_continuous
  refine (measurable_pi_apply j).comp (f := fun w ↦ tanHess w l i) ?_
  simp only [tanHess]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst :
    MeasurableSet {w : ℝ × (Fin k → ℝ) | (0 : ℝ) < w.1}) ?_ ?_
  · exact Continuous.measurable (by fun_prop)
  · exact Continuous.measurable (by fun_prop)

/-- The Hessian entries are continuous in `λ` where `γ > 0` (condition (2) of Proposition 7.9). -/
theorem tan_hess_continuousOn {k : ℕ} (w : ℝ × (Fin k → ℝ)) {s : Set (Fin (k + 1) → ℝ)}
    (hs : ∀ l ∈ s, 0 < l (Fin.last k)) (i j : Fin (k + 1)) :
    ContinuousOn (fun l ↦ tanHess w l i j) s := by
  have hm := tan_millsLowerDeriv_continuous
  simp only [tanHess]
  split_ifs
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.neg (continuousOn_const.mul
      (ContinuousOn.inv₀ ((continuous_apply _).pow 2).continuousOn fun l hl ↦
        (pow_pos (hs l hl) 2).ne'))) continuousOn_const) continuousOn_const
  · exact Continuous.continuousOn (by fun_prop)

/-- The observation map `(x, t) ↦ w` is continuous. -/
theorem tan_obs_continuous {k : ℕ} (l : Fin (k + 1) → ℝ) :
    Continuous fun q : (Fin k → ℝ) × ℝ ↦ tanObs l q.1 q.2 := by
  have hx := tan_xv_continuous (k := k)
  simp only [tanObs]
  fun_prop

/-- The envelope `S(w) = Σⱼ|xⱼ| + |y|`. -/
noncomputable def tanEnv {k : ℕ} (w : ℝ × (Fin k → ℝ)) : ℝ := ∑ j, |w.2 j| + |w.1|

/-- `|(x', 0)ᵢ| ≤ Σⱼ|xⱼ|`. -/
theorem tan_xv_abs_le {k : ℕ} (x : Fin k → ℝ) (i : Fin (k + 1)) :
    |tanXv x i| ≤ ∑ j, |x j| := by
  induction i using Fin.lastCases with
  | last => simp only [tanXv, Fin.snoc_last, abs_zero]; positivity
  | cast j =>
    simp only [tanXv, Fin.snoc_castSucc]
    exact Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- `|(−x', y)ᵢ| ≤ S(w)`. -/
theorem tan_uv_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) (i : Fin (k + 1)) :
    |tanUv w i| ≤ tanEnv w := by
  induction i using Fin.lastCases with
  | last =>
    simp only [tanUv, Fin.snoc_last, tanEnv]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (w.2 j)]
  | cast j =>
    simp only [tanUv, Fin.snoc_castSucc, Pi.neg_apply, abs_neg, tanEnv]
    have := Finset.single_le_sum (f := fun j ↦ |w.2 j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    linarith [abs_nonneg w.1]

/-- `|eᵢ| ≤ 1`. -/
theorem tan_ev_abs_le {k : ℕ} (i : Fin (k + 1)) : |tanEv k i| ≤ 1 := by
  simp only [tanEv, Pi.single_apply]
  split_ifs <;> simp

/-- Local dominance of the Hessian on a set where `γ ≥ γ_min > 0`. -/
theorem tan_hess_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ} {gm : ℝ}
    (hgm : 0 < gm) (hl : gm ≤ l (Fin.last k)) (i j : Fin (k + 1)) :
    |tanHess w l i j| ≤ (gm ^ 2)⁻¹ + tanEnv w ^ 2 := by
  have hS : 0 ≤ tanEnv w := (abs_nonneg _).trans (tan_uv_abs_le w 0)
  have hxS : ∑ j, |w.2 j| ≤ tanEnv w := by
    simp only [tanEnv]; linarith [abs_nonneg w.1]
  simp only [tanHess]
  split_ifs
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹ * tanEv k j| ≤ (gm ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (pow_pos (hgm.trans_le hl) 2)]
      have hi := tan_ev_abs_le (k := k) i
      have hj := tan_ev_abs_le (k := k) j
      have hinv : ((l (Fin.last k)) ^ 2)⁻¹ ≤ (gm ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hgm 2) (pow_le_pow_left₀ hgm.le hl 2)
      have hp : 0 ≤ ((l (Fin.last k)) ^ 2)⁻¹ := by positivity
      calc |tanEv k i| * ((l (Fin.last k)) ^ 2)⁻¹ * |tanEv k j| ≤ 1 * (gm ^ 2)⁻¹ * 1 := by
            gcongr
        _ = (gm ^ 2)⁻¹ := by ring
    have h2 : |tanUv w i * tanUv w j| ≤ tanEnv w ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (tan_uv_abs_le w i) (tan_uv_abs_le w j) (abs_nonneg _) hS
    calc |-(tanEv k i * (l (Fin.last k) ^ 2)⁻¹) * tanEv k j - tanUv w i * tanUv w j|
        ≤ |tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹ * tanEv k j| + |tanUv w i * tanUv w j| := by
          rw [neg_mul]
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ _ := add_le_add h1 h2
  · simp only [Pi.smul_apply, smul_eq_mul]
    have h3 := tan_abs_millsLowerDeriv_le (-(tanXv w.2 ⬝ᵥ l))
    rw [abs_mul, abs_mul]
    have hi := (tan_xv_abs_le w.2 i).trans hxS
    have hj := (tan_xv_abs_le w.2 j).trans hxS
    have : |millsLowerDeriv (-(tanXv w.2 ⬝ᵥ l))| * |tanXv w.2 i| * |tanXv w.2 j| ≤
        1 * tanEnv w * tanEnv w := by gcongr
    nlinarith [inv_nonneg.2 (sq_nonneg gm)]

/-! ### Moment bounds under the Tobit model -/

/-- `|x'δ| ≤ (Σᵢ|λᵢ|)(1 + Σⱼ|xⱼ|)`. -/
theorem tan_a_abs_le {k : ℕ} (v : Fin k → ℝ) (l : Fin (k + 1) → ℝ) :
    |tanXv v ⬝ᵥ l| ≤ (∑ i, |l i|) * (1 + ∑ j, |v j|) := by
  have hv : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hL : 0 ≤ ∑ i, |l i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |tanXv v ⬝ᵥ l| ≤ ∑ i, |tanXv v i * l i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (∑ j, |v j|) * |l i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tan_xv_abs_le v i) (abs_nonneg _)
    _ = (∑ i, |l i|) * (∑ j, |v j|) := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL

/-- `|S₁(a, t)| ≤ |t| + 1 + |a|` (F3 `mills_lower_le`). -/
theorem tan_S1_abs_le (a t : ℝ) : |tanS1 a t| ≤ |t| + 1 + |a| := by
  simp only [tanS1]
  split_ifs
  · linarith [abs_nonneg a]
  · have h := mills_lower_le (-a)
    have hp := ncdf_millsLower_pos (-a)
    simp only [abs_neg] at h ⊢
    rw [abs_of_pos hp]
    linarith [abs_nonneg t]

/-- `|S₂(a, t)| ≤ 1 + |t||a| + t²`. -/
theorem tan_S2_abs_le (a t : ℝ) : |tanS2 a t| ≤ 1 + |t| * |a| + t ^ 2 := by
  simp only [tanS2]
  split_ifs
  · have h1 : |1 - t * (a + t)| ≤ 1 + |t * a| + |t ^ 2| := by
      have e : 1 - t * (a + t) = 1 - t * a - t ^ 2 := by ring
      rw [e]
      calc |1 - t * a - t ^ 2| ≤ |1 - t * a| + |t ^ 2| := abs_sub _ _
        _ ≤ |(1 : ℝ)| + |t * a| + |t ^ 2| := by gcongr; exact abs_sub _ _
        _ = 1 + |t * a| + |t ^ 2| := by rw [abs_one]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h1
    exact h1
  · simp only [abs_zero]; positivity

/-- The score at the true value is bounded by `C(1 + Σ|xⱼ|)²(1 + |t|)²`. -/
theorem tan_score_obs_abs_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) (i : Fin (k + 1)) :
    |tanScore (tanObs l v t) l i| ≤
      (2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) * (1 + ∑ j, |v j|) ^ 2 *
        (1 + |t|) ^ 2 := by
  rw [tan_score_obs hl]
  set L := ∑ i, |l i|
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  set g := l (Fin.last k)
  set a := tanXv v ⬝ᵥ l
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 1 ≤ X := by simp only [X]; linarith [Finset.sum_nonneg fun j (_ : j ∈
    Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ T := by simp only [T]; linarith [abs_nonneg t]
  have ha : |a| ≤ L * X := tan_a_abs_le v l
  have hxi : |tanXv v i| ≤ X := (tan_xv_abs_le v i).trans (by simp only [X]; linarith)
  have hei := tan_ev_abs_le (k := k) i
  have h1 := tan_S1_abs_le a t
  have h2 := tan_S2_abs_le a t
  have ht : |t| ≤ T := by simp only [T]; linarith
  have ht2 : t ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hXT : 1 ≤ X * T := one_le_mul_of_one_le_of_one_le hX hT
  have hX2T2 : X * T ≤ X ^ 2 * T ^ 2 := by nlinarith
  -- the two pieces
  have hA : |tanXv v i * tanS1 a t| ≤ (2 + L) * X ^ 2 * T ^ 2 := by
    rw [abs_mul]
    have hS1 : |tanS1 a t| ≤ (2 + L) * X * T := by nlinarith [abs_nonneg a]
    calc |tanXv v i| * |tanS1 a t| ≤ X * ((2 + L) * X * T) :=
          mul_le_mul hxi hS1 (abs_nonneg _) (by linarith)
      _ = (2 + L) * X * (X * T) := by ring
      _ ≤ (2 + L) * X * (X * T * T) := by
          apply mul_le_mul_of_nonneg_left _ (by nlinarith)
          nlinarith
      _ = (2 + L) * X ^ 2 * T ^ 2 := by ring
  have hB : |tanEv k i * (tanS2 a t / g)| ≤ (2 + L) / g * X ^ 2 * T ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hl]
    have hS2 : |tanS2 a t| ≤ (2 + L) * X ^ 2 * T ^ 2 := by
      have e1 : |t| * |a| ≤ L * X ^ 2 * T ^ 2 := by
        calc |t| * |a| ≤ T * (L * X) := mul_le_mul ht ha (abs_nonneg _) (by linarith)
          _ = L * (X * T) := by ring
          _ ≤ L * (X ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hX2T2 hL
          _ = L * X ^ 2 * T ^ 2 := by ring
      have e2 : t ^ 2 ≤ X ^ 2 * T ^ 2 :=
        ht2.trans (le_mul_of_one_le_left (sq_nonneg T) (one_le_pow₀ hX))
      have e3 : (1 : ℝ) ≤ X ^ 2 * T ^ 2 := hXT.trans hX2T2
      nlinarith
    calc |tanEv k i| * (|tanS2 a t| / g) ≤ 1 * ((2 + L) * X ^ 2 * T ^ 2 / g) := by
          gcongr
      _ = (2 + L) / g * X ^ 2 * T ^ 2 := by ring
  calc |tanXv v i * tanS1 a t + tanEv k i * (tanS2 a t / g)|
      ≤ |tanXv v i * tanS1 a t| + |tanEv k i * (tanS2 a t / g)| := abs_add_le _ _
    _ ≤ (2 + L) * X ^ 2 * T ^ 2 + (2 + L) / g * X ^ 2 * T ^ 2 := add_le_add hA hB
    _ = (2 + L + (2 + L) / g) * X ^ 2 * T ^ 2 := by ring

/-- The envelope of an observation is bounded by `c(1 + Σ|xⱼ|)(1 + |t|)`. -/
theorem tan_obs_env_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) :
    tanEnv (tanObs l v t) ≤ (1 + (∑ i, |l i| + 1) / l (Fin.last k)) *
      ((1 + ∑ j, |v j|) * (1 + |t|)) := by
  set L := ∑ i, |l i|
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  set g := l (Fin.last k)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 1 ≤ X := by simp only [X]; linarith [Finset.sum_nonneg fun j (_ : j ∈
    Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ T := by simp only [T]; linarith [abs_nonneg t]
  have ha : |tanXv v ⬝ᵥ l| ≤ L * X := tan_a_abs_le v l
  have hy : |(tanObs l v t).1| ≤ (L + 1) / g * (X * T) := by
    simp only [tanObs]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [div_le_iff₀ hl]
    have : tanXv v ⬝ᵥ l + t ≤ L * X + T := by
      linarith [le_abs_self (tanXv v ⬝ᵥ l), le_abs_self t]
    have e : (L + 1) / g * (X * T) * g = (L + 1) * (X * T) := by field_simp
    rw [e]
    have h1 : L * X ≤ L * X * T := le_mul_of_one_le_right (by positivity) hT
    have h2 : T ≤ X * T := le_mul_of_one_le_left (by linarith) hX
    linarith [show (L + 1) * (X * T) = L * X * T + X * T by ring]
  have e : tanEnv (tanObs l v t) = ∑ j, |v j| + |(tanObs l v t).1| := rfl
  rw [e]
  have hx : ∑ j, |v j| ≤ X * T :=
    (by simp only [X]; linarith : ∑ j, |v j| ≤ X).trans (le_mul_of_one_le_right (by linarith) hT)
  linarith [show (1 + (L + 1) / g) * (X * T) = X * T + (L + 1) / g * (X * T) by ring]

/-- With `E‖x‖⁴ < ∞` and `x ⊥ t ~ N(0, 1)`, `E[(1 + Σ|xⱼ|)⁴(1 + |t|)⁴] < ∞`. -/
theorem tan_prod_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) :
    Integrable (fun ω ↦ (1 + ∑ j, |x ω j|) ^ 4 * (1 + |z ω|) ^ 4) P := by
  have hS : MemLp (fun ω ↦ ∑ j, |x ω j|) 4 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin k)) fun j _ ↦ (hx4 j).abs
  have hX : MemLp (fun ω ↦ 1 + ∑ j, |x ω j|) 4 P := (memLp_const (1 : ℝ)).add hS
  have hzL : MemLp z 4 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 4
    rw [← hlaw.map_eq] at h
    exact (memLp_map_measure_iff (by rw [hlaw.map_eq]; exact aestronglyMeasurable_id)
      hz.aemeasurable).1 h
  have hZ : MemLp (fun ω ↦ 1 + |z ω|) 4 P := (memLp_const (1 : ℝ)).add hzL.abs
  have hX4 : Integrable (fun ω ↦ (1 + ∑ j, |x ω j|) ^ 4) P := by
    refine (hX.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hZ4 : Integrable (fun ω ↦ (1 + |z ω|) ^ 4) P := by
    refine (hZ.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hi := (hind.comp (φ := fun v : Fin k → ℝ ↦ (1 + ∑ j, |v j|) ^ 4)
    (ψ := fun t : ℝ ↦ (1 + |t|) ^ 4) (by fun_prop) (by fun_prop)).integrable_mul hX4 hZ4
  exact hi

/-- Anything bounded by `K(1 + Σ|xⱼ|)⁴(1 + |z|)⁴` is integrable. -/
theorem tan_dom_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (K : ℝ)
    (hb : ∀ ω, |f ω| ≤ K * ((1 + ∑ j, |x ω j|) ^ 4 * (1 + |z ω|) ^ 4)) : Integrable f P :=
  ((tan_prod_integrable hz hx4 hlaw hind).const_mul K).mono' hf
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

/-- `|sᵢsⱼ| ≤ C²(1 + Σ|xⱼ|)⁴(1 + |t|)⁴` at the true value. -/
theorem tan_score_sq_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) (i j : Fin (k + 1)) :
    |tanScore (tanObs l v t) l i * tanScore (tanObs l v t) l j| ≤
      (2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2 *
        ((1 + ∑ j, |v j|) ^ 4 * (1 + |t|) ^ 4) := by
  rw [abs_mul]
  have hi := tan_score_obs_abs_le hl v t i
  have hj := tan_score_obs_abs_le hl v t j
  calc |tanScore (tanObs l v t) l i| * |tanScore (tanObs l v t) l j| ≤
      ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) * (1 + ∑ j, |v j|) ^ 2 *
        (1 + |t|) ^ 2) * ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) *
          (1 + ∑ j, |v j|) ^ 2 * (1 + |t|) ^ 2) :=
        mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)
    _ = _ := by ring

/-- The dominating function at an observation is bounded by `K(1 + Σ|xⱼ|)⁴(1 + |t|)⁴`. -/
theorem tan_hess_obs_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) {gm : ℝ} (hgm : 0 < gm) :
    (gm ^ 2)⁻¹ + tanEnv (tanObs l v t) ^ 2 ≤
      ((gm ^ 2)⁻¹ + (1 + (∑ i, |l i| + 1) / l (Fin.last k)) ^ 2) *
        ((1 + ∑ j, |v j|) ^ 4 * (1 + |t|) ^ 4) := by
  have hX : 1 ≤ 1 + ∑ j, |v j| := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  set c := 1 + (∑ i, |l i| + 1) / l (Fin.last k)
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  have hc : 0 ≤ c := by
    have : 0 ≤ (∑ i, |l i| + 1) / l (Fin.last k) := div_nonneg (by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (l i)]) hl.le
    linarith
  have he := tan_obs_env_le hl v t
  have hS : 0 ≤ tanEnv (tanObs l v t) := (abs_nonneg _).trans (tan_uv_abs_le _ 0)
  have h1 : 1 ≤ X ^ 4 * T ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX)
    (one_le_pow₀ hT)
  have h2 : tanEnv (tanObs l v t) ^ 2 ≤ c ^ 2 * (X ^ 4 * T ^ 4) := by
    have : tanEnv (tanObs l v t) ^ 2 ≤ (c * (X * T)) ^ 2 := pow_le_pow_left₀ hS he 2
    have h3 : (X * T) ^ 2 ≤ X ^ 4 * T ^ 4 := by
      have : (X * T) ^ 2 ≤ ((X * T) ^ 2) ^ 2 :=
        le_self_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hX hT)) (by norm_num)
      calc (X * T) ^ 2 ≤ ((X * T) ^ 2) ^ 2 := this
        _ = X ^ 4 * T ^ 4 := by ring
    calc tanEnv (tanObs l v t) ^ 2 ≤ (c * (X * T)) ^ 2 := this
      _ = c ^ 2 * (X * T) ^ 2 := by ring
      _ ≤ c ^ 2 * (X ^ 4 * T ^ 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h4 : (gm ^ 2)⁻¹ ≤ (gm ^ 2)⁻¹ * (X ^ 4 * T ^ 4) :=
    le_mul_of_one_le_right (by positivity) h1
  nlinarith

/-! ### Score, information matrix equality under the Tobit model -/

/-- The observation is a measurable function of `(x, t)`. -/
theorem tan_obs_measurable {k : ℕ} {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x)
    (hz : Measurable z) (l : Fin (k + 1) → ℝ) :
    Measurable fun ω ↦ tanObs l (x ω) (z ω) :=
  Measurable.comp (g := fun q : (Fin k → ℝ) × ℝ ↦ tanObs l q.1 q.2)
    (f := fun ω ↦ (x ω, z ω)) (tan_obs_continuous l).measurable (hx.prodMk hz)

/-- The score at the true value is square integrable when `E‖x‖⁴ < ∞` (condition (3) of Proposition
7.9). -/
theorem tan_score_memLp {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i : Fin (k + 1)) :
    MemLp (fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i) 2 P := by
  have hm : Measurable fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i :=
    (tan_score_measurable l i).comp (tan_obs_measurable hx hz l)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine tan_dom_integrable hz hx4 hlaw hind (hm.pow_const 2).aestronglyMeasurable
    ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2) fun ω ↦ ?_
  have h := tan_score_sq_le hl (x ω) (z ω) i i
  rw [← sq] at h
  exact h

/-- The Hessian at the true value is integrable. -/
theorem tan_hess_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i j : Fin (k + 1)) :
    Integrable (fun ω ↦ tanHess (tanObs l (x ω) (z ω)) l i j) P := by
  have hm : Measurable fun ω ↦ tanHess (tanObs l (x ω) (z ω)) l i j :=
    (tan_hess_measurable l i j).comp (tan_obs_measurable hx hz l)
  refine tan_dom_integrable hz hx4 hlaw hind hm.aestronglyMeasurable
    (((l (Fin.last k)) ^ 2)⁻¹ + (1 + (∑ i, |l i| + 1) / l (Fin.last k)) ^ 2) fun ω ↦ ?_
  exact (tan_hess_abs_le _ hl le_rfl i j).trans (tan_hess_obs_le hl (x ω) (z ω) hl)

/-- **The score has mean zero** at the true value: `E s(w; λ₀) = 0` (condition (3) of Proposition
7.9). -/
theorem tan_score_mean {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i : Fin (k + 1)) :
    ∫ ω, tanScore (tanObs l (x ω) (z ω)) l i ∂P = 0 := by
  refine tan_integral_eq_zero hx hz hlaw hind (F := fun v t ↦ tanScore (tanObs l v t) l i)
    ((tan_score_measurable l i).comp (tan_obs_continuous l).measurable)
    ((tan_score_memLp hx hz hx4 hlaw hind hl i).integrable one_le_two) fun v ↦ ?_
  simp only [tan_score_obs hl]
  obtain ⟨h1, h2⟩ := tan_S_integrable (tanXv v ⬝ᵥ l)
  rw [integral_add (h1.const_mul _) ((h2.div_const _).const_mul _), integral_const_mul,
    integral_const_mul, integral_div, tan_S1, tan_S2]
  simp

/-- **The information matrix equality** for Tobit: `E[sᵢsⱼ] + E[Hᵢⱼ] = 0` at the true value
(condition (3) of Proposition 7.9), from `tan_G1`–`tan_G3` and Fubini. -/
theorem tan_info_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i j : Fin (k + 1)) :
    ∫ ω, tanScore (tanObs l (x ω) (z ω)) l i * tanScore (tanObs l (x ω) (z ω)) l j ∂P +
      ∫ ω, tanHess (tanObs l (x ω) (z ω)) l i j ∂P = 0 := by
  have hss : Integrable (fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i *
      tanScore (tanObs l (x ω) (z ω)) l j) P :=
    tan_dom_integrable hz hx4 hlaw hind (((tan_score_measurable l i).comp
      (tan_obs_measurable hx hz l)).mul ((tan_score_measurable l j).comp
        (tan_obs_measurable hx hz l))).aestronglyMeasurable
      ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2)
      fun ω ↦ tan_score_sq_le hl (x ω) (z ω) i j
  have hH := tan_hess_integrable hx hz hx4 hlaw hind hl i j
  rw [← integral_add hss hH]
  refine tan_integral_eq_zero hx hz hlaw hind (F := fun v t ↦
    tanScore (tanObs l v t) l i * tanScore (tanObs l v t) l j + tanHess (tanObs l v t) l i j)
    ((((tan_score_measurable l i).mul (tan_score_measurable l j)).add
      (tan_hess_measurable l i j)).comp (tan_obs_continuous l).measurable) (hss.add hH)
    fun v ↦ ?_
  simp only [tan_info_obs hl]
  obtain ⟨g1, g2, g3⟩ := tan_G_integrable (tanXv v ⬝ᵥ l)
  set a := tanXv v ⬝ᵥ l
  set g := l (Fin.last k)
  set A := tanXv v i * tanXv v j
  set B := tanXv v i * tanEv k j + tanEv k i * tanXv v j
  set C := tanEv k i * tanEv k j
  rw [integral_add (f := fun t ↦ A * tanG1 a t + B * (tanG2 a t / g))
    (g := fun t ↦ C * (tanG3 a t / g ^ 2)) ((g1.const_mul A).add ((g2.div_const g).const_mul B))
    ((g3.div_const _).const_mul C), integral_add (f := fun t ↦ A * tanG1 a t)
    (g := fun t ↦ B * (tanG2 a t / g)) (g1.const_mul A) ((g2.div_const g).const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_div, integral_div,
    tan_G1, tan_G2, tan_G3]
  simp

/-- `t's = (t'(x', 0)')S₁ + t_γS₂/γ₀` at the true value. -/
theorem tan_score_comb {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (t : Fin (k + 1) → ℝ) (v : Fin k → ℝ) (τ : ℝ) :
    ∑ i, t i * tanScore (tanObs l v τ) l i = (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ +
      t (Fin.last k) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) := by
  simp only [tan_score_obs hl, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i, t i * (tanXv v i * tanS1 (tanXv v ⬝ᵥ l) τ) =
      (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, t i * (tanEv k i * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k))) =
      (tanEv k ⬝ᵥ t) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2, tan_ev_dot]

/-- **Nonsingularity of the Tobit information matrix**: if `E(xx')` is nonsingular then
`E[s s']` (the information matrix at the true value) is nonsingular. -/
theorem tan_info_det_ne_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (hdet : (ebasMxx P x).det ≠ 0) {W : ℕ → Ω → ℝ × (Fin k → ℝ)}
    (hW0 : W 0 = fun ω ↦ tanObs l (x ω) (z ω)) :
    (gm_covMat P W fun w i ↦ tanScore w l i).det ≠ 0 := by
  intro hdet0
  obtain ⟨t, ht0, hMt⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hL2 : ∀ i, MemLp (fun ω ↦ tanScore (W 0 ω) l i) 2 P := fun i ↦ by
    rw [hW0]; exact tan_score_memLp hx hz hx4 hlaw hind hl i
  have hq := gm_covMat_quad (X := W) (u := fun w i ↦ tanScore w l i) hL2 t
  rw [hMt, dotProduct_zero, hW0] at hq
  simp only [tan_score_comb hl] at hq
  set Q : (Fin k → ℝ) → ℝ → ℝ := fun v τ ↦ (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ +
    t (Fin.last k) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) with hQ
  have hQm : Measurable (Function.uncurry Q) := by
    have h : Function.uncurry Q = fun q : (Fin k → ℝ) × ℝ ↦
        ∑ i, t i * tanScore (tanObs l q.1 q.2) l i := by
      funext q
      simp only [Function.uncurry, hQ, tan_score_comb hl]
    rw [h]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      ((tan_score_measurable l i).comp (tan_obs_continuous l).measurable)
  have hQ2 : Integrable (fun ω ↦ Q (x ω) (z ω) ^ 2) P := by
    have h := fun i ↦ tan_score_memLp hx hz hx4 hlaw hind hl i
    have hs : MemLp (fun ω ↦ ∑ i, t i * tanScore (tanObs l (x ω) (z ω)) l i) 2 P :=
      memLp_finsetSum _ fun i _ ↦ (h i).const_mul (t i)
    refine (hs.integrable_sq).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [hQ, tan_score_comb hl]
  have hae : ∀ᵐ ω ∂P, Q (x ω) (z ω) = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hQ2).1 hq.symm
    filter_upwards [h0] with ω hω
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hω
  set B : Set ((Fin k → ℝ) × ℝ) := {q | Q q.1 q.2 ≠ 0} with hBdef
  have hB : MeasurableSet B := (measurableSet_eq_fun hQm measurable_const).compl
  have hPB : (P.map fun ω ↦ (x ω, z ω)) B = 0 := by
    rw [Measure.map_apply (hx.prodMk hz) hB]
    exact (ae_iff.1 hae)
  have hmap : P.map (fun ω ↦ (x ω, z ω)) = (P.map x).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable).1 hind,
      hlaw.map_eq]
  rw [hmap, Measure.measure_prod_null hB] at hPB
  -- for almost every `v`, the polynomial in `τ` on `(−a, ∞)` vanishes
  have hpt : ∀ᵐ v ∂(P.map x), t (Fin.last k) = 0 ∧ t ⬝ᵥ tanXv v = 0 := by
    filter_upwards [hPB] with v hv
    set a := tanXv v ⬝ᵥ l
    set c1 := t ⬝ᵥ tanXv v
    set c2 := t (Fin.last k) / l (Fin.last k)
    set U : Set ℝ := {τ | -a < τ ∧ c1 * τ + c2 * (1 - τ * (a + τ)) ≠ 0} with hUdef
    have hUo : IsOpen U := isOpen_Ioi.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    have hUsub : U ⊆ Prod.mk v ⁻¹' B := fun τ hτ ↦ by
      obtain ⟨h1, h2⟩ := hτ
      have hp : 0 < tanXv v ⬝ᵥ l + τ := by simp only [a] at h1; linarith
      simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq]
      have e : Q v τ = c1 * τ + c2 * (1 - τ * (a + τ)) := by
        simp only [hQ, tanS1, tanS2, hp, ite_true, c1, c2, a]
        ring
      rw [e]
      exact h2
    have hNU : gaussianReal 0 1 U = 0 := measure_mono_null hUsub hv
    have hVU : volume U = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hNU
    have hUe : U = ∅ := (hUo.measure_eq_zero_iff volume).1 hVU
    have hzero : ∀ τ, -a < τ → c1 * τ + c2 * (1 - τ * (a + τ)) = 0 := fun τ hτ ↦ by
      by_contra hne
      have : τ ∈ U := ⟨hτ, hne⟩
      rw [hUe] at this
      exact this
    have hm : ∀ m : ℝ, 0 < m → -a < |a| + m := fun m hm ↦ by
      linarith [neg_abs_le a]
    have f1 := hzero _ (hm 1 one_pos)
    have f2 := hzero _ (hm 2 two_pos)
    have f3 := hzero _ (hm 3 (by norm_num))
    have hc2 : c2 = 0 := by linear_combination (-(1 : ℝ) / 2) * (f1 - 2 * f2 + f3)
    have hc1 : c1 = 0 := by
      rw [hc2] at f1
      have : c1 * (|a| + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; linarith [abs_nonneg a]
    refine ⟨?_, hc1⟩
    have : t (Fin.last k) / l (Fin.last k) = 0 := hc2
    rwa [div_eq_zero_iff, or_iff_left hl.ne'] at this
  obtain ⟨v₀, hlast, -⟩ := hpt.exists
  have hx2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ (hx4 i).mono_exponent (by norm_num)
  have hxa : ∀ᵐ ω ∂P, x ω ⬝ᵥ Fin.init t = x ω ⬝ᵥ 0 := by
    filter_upwards [ae_of_ae_map hx.aemeasurable hpt] with ω hω
    rw [dotProduct_zero, ← tan_xv_dot, dotProduct_comm]
    exact hω.2
  by_cases hinit : Fin.init t = 0
  · apply ht0
    rw [← Fin.snoc_init_self t, hinit, hlast]
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  · exact (eq_8_1_10 (x := x) (y := fun _ ↦ true) hx2 hdet hinit).1 (ae_iff.1 hxa)

/-! ### The Tobit model -/

/-- The model `y = max(x'β₀ + e, 0)` at `(β₀, σ₀²) = τ⁻¹(λ₀)` in standard units `t = γ₀e`. -/
theorem tan_model_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (v : Fin k → ℝ)
    (e : ℝ) : (max (v ⬝ᵥ (nrTauInv l).1 + e) 0, v) = tanObs l v (l (Fin.last k) * e) := by
  simp only [tanObs, tan_xv_dot, nrTauInv]
  congr 2
  have hd : v ⬝ᵥ (fun i ↦ l (Fin.castSucc i) / l (Fin.last k)) =
      (v ⬝ᵥ Fin.init l) / l (Fin.last k) := by
    simp only [dotProduct, Fin.init, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  field_simp

/-- If `e ~ N(0, σ₀²)` with `σ₀² = 1/γ₀²`, then `γ₀e ~ N(0, 1)`. -/
theorem tan_z_law {k : ℕ} {P : Measure Ω} {e : Ω → ℝ} (hem : Measurable e)
    {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l).2.toNNReal) P) :
    HasLaw (fun ω ↦ l (Fin.last k) * e ω) (gaussianReal 0 1) P := by
  refine ⟨(measurable_const.mul hem).aemeasurable, ?_⟩
  have hc : (fun ω ↦ l (Fin.last k) * e ω) = (fun s ↦ l (Fin.last k) * s) ∘ e := rfl
  rw [hc, ← Measure.map_map (measurable_const_mul _) hem, hlaw.map_eq,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [nrTauInv, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp

/-- **Hansen, §27.5** (the hypothesis `E y² < ∞` of `tobit_consistent` holds in the model): if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` and `E‖x‖² < ∞`, then `E y² < ∞`. -/
theorem tan_memLp_y {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    {x : Ω → Fin k → ℝ} (hem : Measurable e) (hxm : Measurable x) {β : Fin k → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw e (gaussianReal 0 v) P) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    MemLp (fun ω ↦ max (x ω ⬝ᵥ β + e ω) 0) 2 P := by
  have he : MemLp e 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
    rw [← hlaw.map_eq] at h
    exact (memLp_map_measure_iff (by rw [hlaw.map_eq]; exact aestronglyMeasurable_id)
      hem.aemeasurable).1 h
  have hd := ebas_memLp_dot (x := x) hx β
  have hs : MemLp (fun ω ↦ |x ω ⬝ᵥ β| + |e ω|) 2 P := hd.abs.add he.abs
  refine hs.mono (((((continuous_id.dotProduct continuous_const).measurable.comp hxm)).add
    hem).max
    measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ |x ω ⬝ᵥ β| + |e ω|), abs_le]
  constructor
  · linarith [le_max_right (x ω ⬝ᵥ β + e ω) 0, abs_nonneg (x ω ⬝ᵥ β), abs_nonneg (e ω)]
  · exact max_le (add_le_add (le_abs_self _) (le_abs_self _)) (by positivity)

/-- **Hansen, §27.5**, p. 858 (consistency of Tobit ML) stated for the model: if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`, `(β₀, σ₀²) = τ⁻¹(λ₀)`,
`E‖x‖² < ∞` and `E(xx')` nonsingular, then the conclusions of `tobit_consistent` hold
(`E y² < ∞` is derived, `tan_memLp_y`, and the conditional density comes from
`tobit_isCondDensity`). -/
theorem tobit_consistent_model {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {e : Ω → ℝ} {x : Ω → Fin k → ℝ}
    (hem : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P)
    (hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω))
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) :
    Tendsto (fun n ↦ P {ω | ¬ ∃ l ∈ tobitParams k,
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l}) atTop
        (𝓝 0) ∧
    (∀ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams k,
        IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l) →
        lh n ω ∈ tobitParams k ∧
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) (lh n ω)) →
      TendstoInMeasure P lh atTop (fun _ ↦ l₀)) ∧
    ∃ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n, Measurable (lh n)) ∧
      (∀ n ω, lh n ω ∈ tobitParams k) ∧
      Tendsto (fun n ↦ P {ω | ¬ IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω)
        (tobitParams k) (lh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  have hcond := tobit_isCondDensity hem hxm hl₀ hlaw hind
  rw [← hW0] at hcond
  have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
    rw [hW0]; exact tan_memLp_y hem hxm hlaw hx
  have hx' : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun i ↦ by rw [hW0]; exact hx i
  have hdet' : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by rw [hW0]; exact hdet
  exact tobit_consistent hW hl₀ hcond hy hx' hdet'

/-- **Hansen, §27.5**, p. 858 (asymptotic normality of Tobit ML, Amemiya 1973), via F6's
Proposition 7.9. Let `y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`,
`(β₀, σ₀²) = τ⁻¹(λ₀)` (Olsen's `λ₀ = (δ₀', γ₀)'`, `γ₀ > 0`), `E‖x‖⁴ < ∞`, `E(xx')` nonsingular,
and let `λ̂` be a measurable maximiser of Hansen's (27.5)`/n` over a convex set `Θ ⊆ {γ > 0}`
containing a ball around `λ₀`. Then `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)`, where `𝓘 = E[s s']` is the
information matrix (`s` the Tobit score `tanScore`), the information matrix equality
`𝓘 = −E[H]` holds (`H` the Hessian `tanHess`), and `𝓘` is nonsingular. -/
theorem tobit_asymptotic_normality {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {e : Ω → ℝ} {x : Ω → Fin k → ℝ}
    (hem : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P)
    (hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω))
    (hx4 : ∀ i, MemLp (fun ω ↦ x ω i) 4 P) (hdet : (ebasMxx P x).det ≠ 0)
    {Θ : Set (Fin (k + 1) → ℝ)} (hΘv : Convex ℝ Θ) (hΘ : Θ ⊆ tobitParams k) {r : ℝ}
    (hr : 0 < r) (hball : ball l₀ r ⊆ Θ) {lh : ℕ → Ω → (Fin (k + 1) → ℝ)}
    (hlh : IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh)
    (hlm : ∀ n, Measurable (lh n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Real.sqrt n • (lh n ω - l₀))) atTop
      id (fun _ ↦ P) (multivariateGaussian 0 (gm_covMat P W fun w i ↦ tanScore w l₀ i)⁻¹) ∧
    -gm_popJac P W tanD2 l₀ = gm_covMat P W (fun w i ↦ tanScore w l₀ i) ∧
    (gm_covMat P W fun w i ↦ tanScore w l₀ i).det ≠ 0 := by
  set g := l₀ (Fin.last k) with hgdef
  set z : Ω → ℝ := fun ω ↦ g * e ω with hzdef
  have hz : Measurable z := measurable_const.mul hem
  have hzl : HasLaw z (gaussianReal 0 1) P := tan_z_law hem hl₀ hlaw
  have hxz : IndepFun x z P := hind.symm.comp measurable_id (measurable_const_mul g)
  have hW0' : W 0 = fun ω ↦ tanObs l₀ (x ω) (z ω) := by
    rw [hW0]
    funext ω
    exact tan_model_obs hl₀ (x ω) (e ω)
  have hx2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ (hx4 i).mono_exponent (by norm_num)
  -- consistency (F6 Proposition 7.6 on `Θ`)
  have hcons : TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
    obtain ⟨hst, herg⟩ := erg_randomSample hW
    have hcond := tobit_isCondDensity hem hxm hl₀ hlaw hind
    rw [← hW0] at hcond
    have hcond' : IsCondDensity P (W 0) (P.map x) (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
        fun w ↦ Real.exp (tobitLogFt 0 w l₀) := by
      have e : (fun w ↦ tobitDens 0 w (nrTauInv l₀)) = fun w ↦ Real.exp (tobitLogFt 0 w l₀) :=
        funext fun w ↦ tcons_dens_eq_exp w hl₀
      rwa [e] at hcond
    have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
      rw [hW0]; exact tan_memLp_y hem hxm hlaw hx2
    have hx' : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun i ↦ by rw [hW0]; exact hx2 i
    have hdet' : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by rw [hW0]; exact hdet
    have hθ₀ : l₀ ∈ interior Θ := by
      refine interior_mono hball ?_
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self hr
    have h := prop_7_6 (f := fun w l ↦ Real.exp (tobitLogFt 0 w l)) (Θ := Θ)
      hW.measurable hst herg hcond' (fun _ _ _ ↦ Real.exp_pos _)
      (fun _ hl x ↦ tcons_density (hΘ hl) x) hΘv hθ₀
      (fun w ↦ by simp only [Real.log_exp]; exact (tobit_concave 0 w).subset hΘ hΘv)
      (fun l _ ↦ Real.measurable_exp.comp (tcons_logFt_measurable l))
      (fun _ hl hne ↦ tcons_ident (hW.measurable 0) hl₀ hcond' hx' hdet' (hΘ hl) hne)
      (fun l _ ↦ by simpa only [Real.log_exp] using
        tcons_integrable (hW.measurable 0) hy hx' l)
    simp only [Real.log_exp] at h
    exact h.2.1 lh fun n ω _ ↦ hlh n ω
  -- the ingredients of Proposition 7.9
  set ρ := min r g / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hr hl₀)
  have hρr : ρ < r := by
    have := min_le_left r g
    linarith
  have hρg : ρ < g := by
    have := min_le_right r g
    linarith
  have hgm : 0 < g - ρ := by linarith
  have hlast : ∀ l ∈ closedBall l₀ ρ, g - ρ ≤ l (Fin.last k) := fun l hl ↦ by
    have h1 := (dist_le_pi_dist l l₀ (Fin.last k)).trans (mem_closedBall.1 hl)
    rw [Real.dist_eq] at h1
    linarith [neg_abs_le (l (Fin.last k) - l₀ (Fin.last k))]
  have hsc : ∀ w, ∀ i, tanDm w l₀ (Pi.single i 1) = tanScore w l₀ i := fun w i ↦ by
    simp only [tanDm, logitL_single]
  have hcov : (gm_covMat P W fun w i ↦ tanDm w l₀ (Pi.single i 1)) =
      gm_covMat P W fun w i ↦ tanScore w l₀ i := by
    simp only [hsc]
  have hime : -gm_popJac P W tanD2 l₀ = gm_covMat P W fun w i ↦ tanScore w l₀ i := by
    ext i j
    have h := tan_info_zero hxm hz hx4 hzl hxz hl₀ i j
    simp only [gm_popJac, gm_covMat, Matrix.neg_apply, Matrix.of_apply, tan_jac, hW0']
    linarith
  have hdetI : (gm_covMat P W fun w i ↦ tanScore w l₀ i).det ≠ 0 :=
    tan_info_det_ne_zero hxm hz hx4 hzl hxz hl₀ hdet hW0'
  have hΨ : (gm_popJac P W tanD2 l₀).det ≠ 0 := by
    have e : gm_popJac P W tanD2 l₀ = -gm_covMat P W fun w i ↦ tanScore w l₀ i := by
      rw [← hime, neg_neg]
    rw [e, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetI
  have hdi : Integrable (fun ω ↦ ((g - ρ) ^ 2)⁻¹ + tanEnv (W 0 ω) ^ 2) P := by
    rw [hW0']
    have hm : Measurable fun w : ℝ × (Fin k → ℝ) ↦ ((g - ρ) ^ 2)⁻¹ + tanEnv w ^ 2 :=
      Continuous.measurable (by unfold tanEnv; fun_prop)
    refine tan_dom_integrable hz hx4 hzl hxz
      ((hm.comp (tan_obs_measurable hxm hz l₀)).aestronglyMeasurable)
      (((g - ρ) ^ 2)⁻¹ + (1 + (∑ i, |l₀ i| + 1) / g) ^ 2) fun ω ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    exact tan_hess_obs_le hl₀ (x ω) (z ω) hgm
  have h := prop_7_9 hW hlh hlm hcons hball (Dm := tanDm) (D2 := tanD2)
    (fun w l hl ↦ tan_hasFDerivAt_logFt w (hΘ (hball hl)))
    (fun w l hl i ↦ tan_hasFDerivAt_score w (hΘ (hball hl)) i) hρ hρr
    (fun w i j ↦ by
      simp only [tan_jac]
      exact tan_hess_continuousOn w (fun l hl ↦ hgm.trans_le (hlast l hl)) i j)
    (fun l _ i j ↦ by simp only [tan_jac]; exact tan_hess_measurable l i j)
    (measurable_pi_iff.2 fun i ↦ by simp only [hsc]; exact tan_score_measurable l₀ i)
    (fun i ↦ by simp only [hsc, hW0']; exact tan_score_memLp hxm hz hx4 hzl hxz hl₀ i)
    (fun i ↦ by simp only [hsc, hW0']; exact tan_score_mean hxm hz hx4 hzl hxz hl₀ i)
    (by rw [hcov]; exact hime) hdi
    (fun w l hl i j ↦ by rw [tan_jac]; exact tan_hess_abs_le w hgm (hlast l hl) i j) hΨ
  rw [hcov] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2] at h1
  exact ⟨h1, hime, hdetI⟩

/-- The Tobit log density is continuous in `λ` on `γ > 0`. -/
theorem tan_logFt_continuousOn {k : ℕ} (w : ℝ × (Fin k → ℝ)) :
    ContinuousOn (fun l ↦ tobitLogFt 0 w l) (tobitParams k) := fun _ hl ↦
  (tan_hasFDerivAt_logFt w hl).continuousAt.continuousWithinAt

/-- **Hansen, §27.5**, p. 858 (non-vacuity of `tobit_asymptotic_normality`): the intercept-only
design `y = max(1 + ε, 0)`, `ε ~ N(0, 1)` i.i.d. (`λ₀ = (1, 1)`), with `Θ = B̄(λ₀, 1/2)` and a
measurable Tobit ML estimator on `Θ` (F6 Lemma 7.1), satisfies every hypothesis of
`tobit_asymptotic_normality`, so `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)` there. -/
theorem tobit_asymptotic_normality_instance :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ))
      (e : (ℕ → ℝ) → ℝ) (x : (ℕ → ℝ) → Fin 1 → ℝ) (l₀ : Fin (1 + 1) → ℝ)
      (Θ : Set (Fin (1 + 1) → ℝ)) (lh : ℕ → (ℕ → ℝ) → (Fin (1 + 1) → ℝ)),
      RandomSample P W ∧ Measurable e ∧ Measurable x ∧
      0 < l₀ (Fin.last 1) ∧ HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P ∧
      IndepFun e x P ∧ W 0 = (fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω)) ∧
      (∀ i, MemLp (fun ω ↦ x ω i) 4 P) ∧ (ebasMxx P x).det ≠ 0 ∧ Convex ℝ Θ ∧
      Θ ⊆ tobitParams 1 ∧ ball l₀ (1 / 2) ⊆ Θ ∧
      IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh ∧
      (∀ n, Measurable (lh n)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Real.sqrt n • (lh n ω - l₀))) atTop
        id (fun _ ↦ P) (multivariateGaussian 0 (gm_covMat P W fun w i ↦ tanScore w l₀ i)⁻¹) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  set l₀ : Fin (1 + 1) → ℝ := fun _ ↦ 1
  have hl₀ : 0 < l₀ (Fin.last 1) := one_pos
  have hg : Measurable fun b : ℝ ↦ (max (1 + b) 0, (fun _ ↦ 1 : Fin 1 → ℝ)) :=
    ((measurable_const_add 1).max measurable_const).prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω ↦ (max (1 + ω t) 0, fun _ ↦ 1)
  have hW : RandomSample P W := hrs.comp hg
  have hβ : (fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 = 1 := by
    simp [nrTauInv, l₀, dotProduct]
  have hv : (nrTauInv l₀).2.toNNReal = 1 := by
    simp [nrTauInv, l₀]
  set e : (ℕ → ℝ) → ℝ := fun ω ↦ ω 0
  set x : (ℕ → ℝ) → Fin 1 → ℝ := fun _ ↦ fun _ ↦ 1
  have hem : Measurable e := measurable_pi_apply 0
  have hxm : Measurable x := measurable_const
  have hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P := by
    rw [hv]; exact hsf 0
  have hind : IndepFun e x P := indepFun_const_right _ _
  have hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω) := by
    funext ω
    simp only [W, x, e, hβ]
  have hx4 : ∀ i, MemLp (fun ω ↦ x ω i) 4 P := fun _ ↦ memLp_const 1
  have hdet : (ebasMxx P x).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, x, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  set Θ : Set (Fin (1 + 1) → ℝ) := closedBall l₀ (1 / 2)
  have hΘc : IsCompact Θ := isCompact_closedBall _ _
  have hΘv : Convex ℝ Θ := convex_closedBall _ _
  have hΘ : Θ ⊆ tobitParams 1 := fun l hl ↦ by
    have h1 := (dist_le_pi_dist l l₀ (Fin.last 1)).trans (mem_closedBall.1 hl)
    rw [Real.dist_eq] at h1
    simp only [tobitParams, Set.mem_ofPred_eq]
    have : l₀ (Fin.last 1) = 1 := rfl
    linarith [neg_abs_le (l (Fin.last 1) - l₀ (Fin.last 1))]
  have hball : ball l₀ (1 / 2) ⊆ Θ := ball_subset_closedBall
  have hex : ∀ n, ∃ θh : (ℕ → ℝ) → (Fin (1 + 1) → ℝ), Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) Θ (θh ω) := fun n ↦
    lemma_7_1 hΘc ⟨l₀, mem_closedBall_self (by norm_num)⟩
      (fun ω ↦ continuousOn_const.mul (continuousOn_finsetSum _ fun t _ ↦
        (tan_logFt_continuousOn (W t ω)).mono hΘ))
      (fun l _ ↦ measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
        (tcons_logFt_measurable l).comp (hW.measurable t)))
  choose lh hlm hlh using hex
  have hlh' : IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh :=
    fun n ω ↦ hlh n ω
  refine ⟨P, inferInstance, W, e, x, l₀, Θ, lh, hW, hem, hxm, hl₀, hlaw, hind, hW0, hx4, hdet,
    hΘv, hΘ, hball, hlh', hlm, ?_⟩
  exact (tobit_asymptotic_normality hW hem hxm hl₀ hlaw hind hW0 hx4 hdet hΘv hΘ
    (by norm_num) hball hlh' hlm).1

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Identification in Tobit regression; CLAD and CQR (Hansen, §§27.6–27.7, pp. 858–861)

**Nonparametric censored regression.** `Y* = m(X) + e`, `E e = 0`, `e ~ F` independent of `X`,
`Y = max(Y*, 0)`. Given `X = x` the observed variable has law `map (e ↦ max(m(x) + e, 0)) F`.

* `ident_obs_cdf`: `P[Y ≤ y | X = x] = F(y − m(x))` for `y ≥ 0`, in particular the censoring
  probability `P[Y = 0 | X = x] = F(−m(x))`.
* `ident_np`: if `m` is unbounded above ("`m(X)` has full support") and `F` is strictly increasing,
  then `(m, F)` is identified from the conditional laws of `Y` given `X`.
* `ident_np_needs_strictMono` (corrections): without a strictly increasing `F`, `m` is not
  identified even when `m(x) = x` has full support: with `e = ±1` (probability ½ each),
  `m₁(x) = x` and `m₂(x) = x − 1{x < −2}` give the same conditional laws. Hansen's step "as the
  censoring probability `F(−m(x))` is globally identified the function `m(x)` is globally
  identified" needs `F` invertible.
* `ident_intercept_not_identified`: if `m(x) ≤ m̄` and `F(−m̄) > 0` (a positive mass below `−m̄`,
  Hansen's condition `P[e < −m̄] > 0`), then for any such model there is another, with mean-zero
  error and regression function `m + δ`, `δ ≠ 0`, giving the same conditional law of `Y` for
  every `x`: the intercept of `m` is not identified.

**Censored quantiles** (Powell 1984, 1986).
* `censored_quantile`: `Q_τ[max(Y*, 0) | X = x] = max(q_τ(x), 0)` (Hansen Ch 24 equivariance
  `condQuantile_comp`); `censored_quantile_identified`: `q_τ(x)` is recovered where it is positive,
  and `censored_quantile_not_identified`: all values `q_τ(x) ≤ 0` give the same observed quantile.
* `clad_median`: `med[Y | X] = max(X'β, 0)` in the censored median regression model.
* `cladCrit`, `cqrCrit`: the CLAD and CQR criteria; `cqr_isMinOn`: Powell's identification, the
  true `β` minimises `b ↦ E ρ_τ(Y − max(X'b, 0))` when `Q_τ[Y | X] = max(X'β, 0)`.
* `cqr_not_convex`, `cqr_not_concave`: the CQR criterion (CLAD at `τ = 1/2`) is neither convex nor
  concave. The text (p. 861) says "not globally concave"; the property relevant to minimisation is
  convexity (as stated for CLAD on p. 860) (corrections).

The asymptotic distribution theory of CLAD and CQR (Powell) is deferred (proposal decision 6).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Hansen.QuantileRegression
open Hansen.MEstimators (checkFn)
open scoped ENNReal

/-! ### Nonparametric identification -/

/-- The observed (censored) law of `Y` given `X = x` when `Y* = a + e`, `a = m(x)`, `e ~ F`. -/
noncomputable def obsLaw (μ : Measure ℝ) (a : ℝ) : Measure ℝ := μ.map fun t ↦ max (a + t) 0

/-- **Hansen, §27.6**, p. 859: the conditional distribution function of the censored variable,
`P[Y ≤ y | X = x] = F(y − m(x))` for `y ≥ 0`; at `y = 0` this is the censoring probability
`P[Y = 0 | X = x] = F(−m(x))`. -/
theorem ident_obs_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    cdf (obsLaw μ a) y = cdf μ (y - a) := by
  have hm : Measurable fun t : ℝ ↦ max (a + t) 0 := (measurable_const_add a).max measurable_const
  have : IsProbabilityMeasure (obsLaw μ a) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [cdf_eq_real, cdf_eq_real, obsLaw, map_measureReal_apply hm measurableSet_Iic]
  congr 1
  ext t
  simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, hy, and_true]
  constructor <;> intro h <;> linarith

/-- **Hansen, §27.6**, p. 859: nonparametric identification of the censored regression model.
If the regression function `m` is unbounded above (`m(X)` with full support) and the error
distribution function `F` is strictly increasing, then two models `(m₁, F₁)`, `(m₂, F₂)` with
mean-zero errors that give the same conditional law of `Y` for every `x` coincide. (The strict
monotonicity of `F` is needed: `ident_np_needs_strictMono`.) -/
theorem ident_np {E : Type*} (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (hi₂ : Integrable id μ₂)
    (h0₁ : ∫ t, t ∂μ₁ = 0) (h0₂ : ∫ t, t ∂μ₂ = 0) (hF : StrictMono (cdf μ₂))
    (m₁ m₂ : E → ℝ) (hunb : ∀ c, ∃ x, c < m₁ x)
    (hobs : ∀ x, obsLaw μ₁ (m₁ x) = obsLaw μ₂ (m₂ x)) : m₁ = m₂ ∧ μ₁ = μ₂ := by
  -- `F₁(t) = F₂(t + m₁(x) − m₂(x))` for `t ≥ −m₁(x)`
  have key : ∀ x t, -m₁ x ≤ t → cdf μ₁ t = cdf μ₂ (t + (m₁ x - m₂ x)) := by
    intro x t ht
    have h1 := ident_obs_cdf μ₁ (m₁ x) (y := t + m₁ x) (by linarith)
    have h2 := ident_obs_cdf μ₂ (m₂ x) (y := t + m₁ x) (by linarith)
    rw [hobs x] at h1
    rw [h1] at h2
    rw [show t + m₁ x - m₁ x = t by ring] at h2
    rw [h2, add_sub_assoc]
  -- the shift `d(x) = m₁(x) − m₂(x)` is constant
  have hconst : ∀ x x', m₁ x - m₂ x = m₁ x' - m₂ x' := by
    intro x x'
    set t := max (-m₁ x) (-m₁ x')
    have h1 := key x t (le_max_left _ _)
    have h2 := key x' t (le_max_right _ _)
    rw [h1] at h2
    have := hF.injective h2
    linarith
  obtain ⟨x₀, -⟩ := hunb 0
  set d := m₁ x₀ - m₂ x₀
  have hall : ∀ t, cdf μ₁ t = cdf μ₂ (t + d) := by
    intro t
    obtain ⟨x, hx⟩ := hunb (-t)
    rw [key x t (by linarith), hconst x x₀]
  -- `μ₁` is `μ₂` shifted by `−d`
  have hshift : μ₁ = μ₂.map (fun t ↦ t - d) := by
    have hm : Measurable fun t : ℝ ↦ t - d := measurable_sub_const d
    have : IsProbabilityMeasure (μ₂.map fun t ↦ t - d) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.eq_of_cdf μ₁ _ ?_
    ext t
    rw [hall t, cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    congr 1
    ext s
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hd : d = 0 := by
    have h := h0₁
    rw [hshift, integral_map (f := fun t : ℝ ↦ t) (measurable_sub_const d).aemeasurable
      measurable_id.aestronglyMeasurable, integral_sub (f := fun t : ℝ ↦ t) hi₂
      (integrable_const d), h0₂,
      integral_const, probReal_univ, one_smul] at h
    linarith
  refine ⟨funext fun x ↦ ?_, ?_⟩
  · have := hconst x x₀
    linarith
  · rw [hshift, hd]
    simp only [sub_zero, Measure.map_id']

/-- The two-point law `e = ±1` with probability `½` each. -/
noncomputable def identPM : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- `obsLaw` of a two-point law. -/
theorem ident_obsLaw_pm (a : ℝ) :
    obsLaw identPM a = (1 / 2 : ℝ≥0∞) • Measure.dirac (max (a + -1) 0) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (max (a + 1) 0) := by
  have hm : Measurable fun t : ℝ ↦ max (a + t) 0 := (measurable_const_add a).max measurable_const
  rw [obsLaw, identPM, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  all_goals exact hm.aemeasurable

/-- **Hansen, §27.6**, p. 859, the identification claim needs `F` strictly increasing: with the
mean-zero error `e = ±1` (probability `½` each), `m₁(x) = x` (unbounded, full support) and
`m₂(x) = x − 1{x < −2}` give the same conditional law of `Y` for every `x` (for `x < −2` both
censor every observation), yet `m₁ ≠ m₂`. -/
theorem ident_np_needs_strictMono :
    ∫ t, t ∂identPM = 0 ∧ (∀ c, ∃ x : ℝ, c < x) ∧
      (∀ x : ℝ, obsLaw identPM x = obsLaw identPM (if x < -2 then x - 1 else x)) ∧
      (fun x : ℝ ↦ x) ≠ fun x ↦ if x < -2 then x - 1 else x := by
  refine ⟨?_, fun c ↦ ⟨c + 1, by linarith⟩, fun x ↦ ?_, fun h ↦ ?_⟩
  · rw [identPM, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · norm_num
    · exact (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  · split_ifs with hx
    · rw [ident_obsLaw_pm, ident_obsLaw_pm]
      rw [max_eq_right (by linarith : x + -1 ≤ 0), max_eq_right (by linarith : x + 1 ≤ 0),
        max_eq_right (by linarith : x - 1 + -1 ≤ 0), max_eq_right (by linarith : x - 1 + 1 ≤ 0)]
    · rfl
  · have := congrFun h (-3)
    norm_num at this

/-- **Hansen, §27.6**, p. 859: if the regression function is bounded, `m(x) ≤ m̄`, and the error
puts positive probability below `−m̄`, the intercept is not identified: for any such model there is
a mean-zero error law `F'` and a shift `δ ≠ 0` such that `(m + δ, F')` gives the same conditional
law of `Y` as `(m, F)` at every `x`. -/
theorem ident_intercept_not_identified {E : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) (m : E → ℝ) {mb : ℝ} (hm : ∀ x, m x ≤ mb)
    (hpos : μ (Set.Iio (-mb)) ≠ 0) :
    ∃ (μ' : Measure ℝ) (δ : ℝ), IsProbabilityMeasure μ' ∧ Integrable id μ' ∧
      ∫ t, t ∂μ' = 0 ∧ δ ≠ 0 ∧ ∀ x, obsLaw μ' (m x + δ) = obsLaw μ (m x) := by
  set s : Set ℝ := Set.Iio (-mb) with hs
  have hsm : MeasurableSet s := measurableSet_Iio
  set A : ℝ := ∫ t in sᶜ, t ∂μ
  set p : ℝ := μ.real s
  have hp : 0 < p := by
    change 0 < μ.real s
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos (measure_ne_top μ s)
  -- the replacement mass point `c < −m̄`, chosen so that the new mean `A + pc` is nonzero
  set c : ℝ := if A + p * (-mb - 1) ≠ 0 then -mb - 1 else -mb - 2 with hc
  have hcm : c ≤ -mb - 1 := by rw [hc]; split_ifs <;> linarith
  have hM : A + p * c ≠ 0 := by
    rw [hc]
    split_ifs with h
    · exact h
    · push Not at h
      intro h'
      have : p * 1 = 0 := by linarith
      linarith
  set ν : Measure ℝ := μ.restrict sᶜ + μ s • Measure.dirac c with hν
  set δ : ℝ := A + p * c
  have hνi : Integrable id ν := by
    refine (hi.restrict).add_measure ((integrable_dirac enorm_lt_top).smul_measure
      (measure_ne_top μ s))
  have hνuniv : ν Set.univ = 1 := by
    rw [hν, Measure.add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, add_comm,
      measure_add_measure_compl hsm, measure_univ]
  have hνP : IsProbabilityMeasure ν := ⟨hνuniv⟩
  have hνmean : ∫ t, t ∂ν = δ := by
    rw [hν, integral_add_measure (f := fun t : ℝ ↦ t) hi.restrict
      ((integrable_dirac enorm_lt_top).smul_measure
      (measure_ne_top μ s)), integral_smul_measure, integral_dirac]
    rfl
  have hsh : Measurable fun t : ℝ ↦ t - δ := measurable_sub_const δ
  refine ⟨ν.map fun t ↦ t - δ, δ, (Measure.isProbabilityMeasure_map_iff
    hsh.aemeasurable).2 hνP, ?_, ?_, hM, fun x ↦ ?_⟩
  · exact (integrable_map_measure aestronglyMeasurable_id hsh.aemeasurable).2
      (hνi.sub (integrable_const δ))
  · rw [integral_map (f := fun t : ℝ ↦ t) hsh.aemeasurable measurable_id.aestronglyMeasurable,
      integral_sub (f := fun t : ℝ ↦ t) hνi (integrable_const δ), hνmean, integral_const,
      probReal_univ, one_smul, sub_self]
  · set g : ℝ → ℝ := fun t ↦ max (m x + t) 0 with hg
    have hgm : Measurable g := (measurable_const_add _).max measurable_const
    have hgs : ∀ t ∈ s, g t = 0 := fun t ht ↦ by
      have : t < -mb := ht
      simp only [hg]
      exact max_eq_right (by linarith [hm x])
    have hl : obsLaw (ν.map fun t ↦ t - δ) (m x + δ) = ν.map g := by
      rw [obsLaw, Measure.map_map ((measurable_const_add _).max measurable_const) hsh]
      congr 1
      funext t
      simp only [Function.comp_apply, hg]
      ring_nf
    rw [hl, obsLaw, hν, Measure.map_add _ _ hgm, Measure.map_smul, Measure.map_dirac' hgm,
      hgs c (show c < -mb by linarith)]
    · conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hsm]
      rw [Measure.map_add _ _ hgm, add_comm]
      congr 1
      have hc0 : (μ.restrict s).map g = (μ.restrict s).map fun _ ↦ (0 : ℝ) :=
        Measure.map_congr ((ae_restrict_iff' hsm).2 (Filter.Eventually.of_forall hgs))
      rw [hc0, Measure.map_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    · exact hgm.aemeasurable

/-! ### Censored quantiles -/

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Hansen, §27.6**, p. 859 (Powell): quantiles are equivariant to the monotone censoring map,
`Q_τ[max(Y*, 0) | X = x] = max(q_τ(x), 0)` for `P_X`-almost every `x`, where
`q_τ(x) = Q_τ[Y* | X = x]` (Hansen Ch 24 `condQuantile_comp`). No independence of the error and
no distributional assumption is used. -/
theorem censored_quantile {X : Ω → E} {Ys : Ω → ℝ} (hX : Measurable X) (hYs : Measurable Ys)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω ↦ max (Ys ω) 0) X P τ x =
      max (condQuantile Ys X P τ x) 0 :=
  condQuantile_comp hX hYs (φ := fun t ↦ max t 0) (measurable_id.max measurable_const)
    (fun _ _ h ↦ max_le_max h le_rfl)
    (fun _ ↦ (continuous_id.max continuous_const).continuousWithinAt)
    hτ0 hτ1

/-- **Hansen, §27.6**, p. 859: "the function `q_τ(x)` is identified for any `x` such that
`q_τ(x) > 0`": the observed quantile `max(q_τ(x), 0)` determines `q_τ(x)` when it is positive. -/
theorem censored_quantile_identified {q₁ q₂ : ℝ} (h₁ : 0 < q₁) (h : max q₁ 0 = max q₂ 0) :
    q₁ = q₂ := by
  rw [max_eq_left h₁.le] at h
  rcases le_total q₂ 0 with h₂ | h₂
  · rw [max_eq_right h₂] at h
    linarith
  · rw [max_eq_left h₂] at h
    exact h

/-- **Hansen, §27.6**, p. 859: "there is no nonparametric information about the distribution of
`Y*` below the censoring point": all latent quantiles `q_τ(x) ≤ 0` give the observed quantile
`0`. -/
theorem censored_quantile_not_identified {q₁ q₂ : ℝ} (h₁ : q₁ ≤ 0) (h₂ : q₂ ≤ 0) :
    max q₁ 0 = max q₂ 0 := by
  rw [max_eq_right h₁, max_eq_right h₂]

/-- **Hansen, §27.7**, p. 860: in the censored median regression model `med[Y* | X] = X'β`,
`Y = max(Y*, 0)`, the conditional median of `Y` is `med[Y | X] = max(X'β, 0)`. -/
theorem clad_median {k : ℕ} {X : Ω → Fin k → ℝ} {Ys : Ω → ℝ} (hX : Measurable X)
    (hYs : Measurable Ys) {β : Fin k → ℝ}
    (hmed : ∀ᵐ x ∂(P.map X), condQuantile Ys X P (1 / 2) x = x ⬝ᵥ β) :
    ∀ᵐ x ∂(P.map X), condQuantile (fun ω ↦ max (Ys ω) 0) X P (1 / 2) x = max (x ⬝ᵥ β) 0 := by
  filter_upwards [censored_quantile hX hYs (P := P) (τ := 1 / 2) (by norm_num) (by norm_num),
    hmed] with x h1 h2
  rw [h1, h2]

/-- **Hansen, §27.7**, p. 860: the CLAD criterion `Mₙ(β) = n⁻¹ Σ |Yᵢ − max(Xᵢ'β, 0)|`. -/
noncomputable def cladCrit {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |Y i - max (X i ⬝ᵥ β) 0|

/-- **Hansen, §27.7**, p. 861: the CQR criterion `Mₙ(β; τ) = n⁻¹ Σ ρ_τ(Yᵢ − max(Xᵢ'β, 0))`. -/
noncomputable def cqrCrit {k : ℕ} (τ : ℝ) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ)
    (β : Fin k → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, checkFn τ (Y i - max (X i ⬝ᵥ β) 0)

/-- Hansen, p. 861: CLAD is CQR at `τ = 1/2` up to the factor `2` (`|u| = 2ρ_{1/2}(u)`, Hansen
Ch 22 `example_lad`). -/
theorem clad_eq_cqr {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ) :
    cladCrit Y X n β = 2 * cqrCrit (1 / 2) Y X n β := by
  unfold cladCrit cqrCrit
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Hansen.MEstimators.example_lad]
  ring

/-- The one-observation design used for the shape of the criterion: `Y₀ = 1`, `X₀ = 1`. -/
theorem cqr_one_obs (τ b : ℝ) :
    cqrCrit τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1 (fun _ : Fin 1 ↦ b) =
      checkFn τ (1 - max b 0) := by
  simp [cqrCrit, dotProduct]

/-- **Hansen, §27.7**, pp. 860–861: the CQR criterion is not globally convex (for every
`τ ∈ (0, 1)`; at `τ = 1/2` this is CLAD), so minimisation algorithms may stop at a local minimum.
The text (p. 861) says "not globally concave"; the relevant property is convexity, as stated for
CLAD on p. 860 (corrections). -/
theorem cqr_not_convex {τ : ℝ} (hτ0 : 0 < τ) :
    ¬ ConvexOn ℝ Set.univ (cqrCrit (k := 1) τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1) := by
  intro h
  have := h.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ))) (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) =
      fun _ ↦ 0 := by
    funext; simp
  rw [e, cqr_one_obs, cqr_one_obs, cqr_one_obs] at this
  simp only [Hansen.MEstimators.checkFn, smul_eq_mul] at this
  norm_num at this
  linarith

/-- **Hansen, §27.7**, p. 861: the CQR criterion is not concave either (the literal printed
statement is true, but it is not the property that matters for minimisation). -/
theorem cqr_not_concave {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ¬ ConcaveOn ℝ Set.univ (cqrCrit (k := 1) τ (fun _ ↦ 1) (fun _ _ ↦ (1 : ℝ)) 1) := by
  intro h
  have := h.2 (Set.mem_univ (fun _ : Fin 1 ↦ (-1 : ℝ))) (Set.mem_univ (fun _ : Fin 1 ↦ (3 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-1 : ℝ)) + (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (3 : ℝ)) =
      fun _ ↦ 1 := by
    funext; simp; norm_num
  rw [e, cqr_one_obs, cqr_one_obs, cqr_one_obs] at this
  simp only [Hansen.MEstimators.checkFn, smul_eq_mul] at this
  norm_num at this
  linarith

omit [IsProbabilityMeasure P] in
/-- `ρ_τ(Y − max(X'b, 0))` is integrable when `E|Y| < ∞` and `E‖X‖ < ∞`. -/
theorem cqr_integrable {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω ↦ X ω j) P)
    (τ : ℝ) (b : Fin k → ℝ) :
    Integrable (fun ω ↦ checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0)) P := by
  have hlin : Integrable (fun ω ↦ X ω ⬝ᵥ b) P := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun j _ ↦ (hXi j).mul_const (b j)
  have hdm : Measurable fun ω ↦ X ω ⬝ᵥ b :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j |>.comp hX).mul_const _
  have hm : Measurable fun ω ↦ Y ω - max (X ω ⬝ᵥ b) 0 := hY.sub (hdm.max measurable_const)
  refine Integrable.mono' ((hint.norm.add hlin.norm).const_mul (|τ| + 1))
    ((continuous_checkFn τ).measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 := abs_checkFn_le τ (Y ω - max (X ω ⬝ᵥ b) 0)
  have h2 : |Y ω - max (X ω ⬝ᵥ b) 0| ≤ |Y ω| + |X ω ⬝ᵥ b| :=
    (abs_sub _ _).trans (add_le_add le_rfl (cens_abs_le _))
  simp only [Real.norm_eq_abs]
  calc |checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0)| ≤ (|τ| + 1) * |Y ω - max (X ω ⬝ᵥ b) 0| := h1
    _ ≤ (|τ| + 1) * (|Y ω| + |X ω ⬝ᵥ b|) := by gcongr

/-- **Hansen, §27.7**, pp. 860–861 (Powell's identification of CQR): if
`Q_τ[Y | X] = max(X'β, 0)` (for `P_X`-almost every `x`), `E|Y| < ∞` and `E‖X‖ < ∞`, then `β`
minimises the population CQR criterion `b ↦ E ρ_τ(Y − max(X'b, 0))` (CLAD at `τ = 1/2`). -/
theorem cqr_isMinOn {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω ↦ X ω j) P)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {β : Fin k → ℝ}
    (hq : ∀ᵐ x ∂(P.map X), condQuantile Y X P τ x = max (x ⬝ᵥ β) 0) :
    IsMinOn (fun b ↦ ∫ ω, checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0) ∂P) Set.univ β := by
  have hfm : ∀ b : Fin k → ℝ, Measurable fun p : (Fin k → ℝ) × ℝ ↦
      checkFn τ (p.2 - max (p.1 ⬝ᵥ b) 0) := fun b ↦
    (continuous_checkFn τ).measurable.comp (measurable_snd.sub ((Finset.measurable_sum _
      fun j _ ↦ ((measurable_pi_apply j).comp measurable_fst).mul_const _).max measurable_const))
  have hi : ∀ b : Fin k → ℝ, Integrable (fun p : (Fin k → ℝ) × ℝ ↦
      checkFn τ (p.2 - max (p.1 ⬝ᵥ b) 0)) (P.map fun ω ↦ (X ω, Y ω)) := fun b ↦
    (integrable_map_measure (hfm b).aestronglyMeasurable (hX.prodMk hY).aemeasurable).2
      (cqr_integrable hX hY hint hXi τ b)
  have hiter : ∀ b : Fin k → ℝ, ∫ ω, checkFn τ (Y ω - max (X ω ⬝ᵥ b) 0) ∂P =
      ∫ x, ∫ y, checkFn τ (y - max (x ⬝ᵥ b) 0) ∂(condDistrib Y X P x) ∂(P.map X) := by
    intro b
    have h := hi b
    rw [← integral_map (hX.prodMk hY).aemeasurable (hfm b).aestronglyMeasurable,
      ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
    rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable] at h
    exact Measure.integral_compProd h
  have hint' : ∀ b : Fin k → ℝ, Integrable
      (fun x ↦ ∫ y, checkFn τ (y - max (x ⬝ᵥ b) 0) ∂(condDistrib Y X P x)) (P.map X) := fun b ↦
    (hi b).integral_condDistrib_map hX.aemeasurable hY.aemeasurable
  intro b _
  simp only [Set.mem_ofPred_eq]
  rw [hiter, hiter]
  refine integral_mono_ae (hint' β) (hint' b) ?_
  filter_upwards [hq, theorem_24_2_eq_24_14 hX hY hint hτ0 hτ1] with x hx hmin
  rw [hx] at hmin
  exact hmin (Set.mem_univ (max (x ⬝ᵥ b) 0))

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sample selection bias and nonparametric selection (Hansen, §§27.9, 27.11, pp. 862–866)

Selection `S = 1{X'γ + u > 0}`, outcome `Y = X'β + e`. The regressors are held fixed at `X = x`
(the conditioning on `X`; the errors are independent of `X`), and the selected-sample mean is the
mean under Mathlib's conditional measure `P[|S = 1]`, `S = 1` being the event `u > −x'γ`.

* `sel_cef`: `E[Y | X, S = 1] = X'β + E[e | u > −X'γ]` (p. 862).
* `sel_projection`: with `e = ρu + ε`, `ε` independent of `u`, `E ε = 0`:
  `E[e | u > −v] = ρE[u | u > −v] = ρg(v)` (p. 863).
* `sel_mills`: for `u ~ N(0, 1)`, `g(v) = E[u | u > −v] = φ(v)/Φ(v) = λ(v)`;
  `eq_27_6`: `E[Y | X, S = 1] = X'β + ρλ(X'γ)`.
* `sel_eq_27_3`: (27.6) with `ρ = σ`, `γ = β/σ` is the truncated mean (27.3).
* `sel_no_bias_iff`: under normality, the selection term vanishes iff `ρ = 0` ("sample selection
  bias arises if (and only if) selection is correlated with the equation error");
  `sel_intercept_shift`: with `X'γ = γ₀` constant, selection shifts only the intercept.
* `exercise_27_7`: for jointly normal `(e, u)` with `var u = 1`, `cov(e, u) = σ₂₁`,
  `E[Y | X, S = 1] = X'β + σ₂₁λ(X'γ)` (F3 `gc_biv_indep`).
* §27.11: `sel_propensity` (`p(Z) = P[S = 1 | Z] = Φ(Z'γ)`), `sel_propensity_identifies`
  (`Φ` injective, so `g(Z) = Z'γ` is identified from `p`), `eq_27_8`, and the representations
  `eq_27_9` (`h₂ = h₁ ∘ Φ⁻¹`) and `eq_27_10` (`h₃ = h₁ ∘ λ⁻¹`, `λ` strictly decreasing); in the
  normal case `h₁ = σ₂₁λ` so `h₃(t) = σ₂₁t` is linear (`sel_h3_normal`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §27.9**, p. 862: with `Y = x'β + e` and selection event `A = {S = 1}` of positive
probability, `E[Y | X = x, S = 1] = x'β + E[e | X = x, S = 1]`. -/
theorem sel_cef {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} (hei : Integrable e P)
    {A : Set Ω} (hPA : P A ≠ 0) (a : ℝ) :
    ∫ ω, a + e ω ∂(P[|A]) = a + ∫ ω, e ω ∂(P[|A]) := by
  have := cond_isProbabilityMeasure hPA
  have hi : Integrable e (P[|A]) := by
    rw [ProbabilityTheory.cond]
    exact (hei.restrict).smul_measure (ENNReal.inv_ne_top.2 hPA)
  rw [integral_add (integrable_const a) hi, integral_const, probReal_univ, one_smul]

/-- **Hansen, §27.9**, p. 863: if `e = ρu + ε` with `ε` independent of `u` and `E ε = 0`, then
`E[e | u > −v] = ρE[u | u > −v]`. -/
theorem sel_projection {P : Measure Ω} [IsProbabilityMeasure P] {u ε : Ω → ℝ}
    (hu : Measurable u) (hε : Measurable ε) (hui : Integrable u P) (hεi : Integrable ε P)
    (hind : IndepFun u ε P) (hε0 : ∫ ω, ε ω ∂P = 0) (ρ v : ℝ) :
    ∫ ω, ρ * u ω + ε ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) = ρ * ∫ ω, u ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) := by
  set A := u ⁻¹' Set.Ioi (-v)
  have hA : MeasurableSet A := hu measurableSet_Ioi
  have hε0' : ∫ ω in A, ε ω ∂P = 0 := by
    rw [← integral_indicator hA]
    have e1 : A.indicator ε =
        fun ω ↦ (Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ)) (u ω) * ε ω := by
      funext ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ω ∈ Set.Ioi (-v) from h),
          one_mul]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show u ω ∉ Set.Ioi (-v) from h), zero_mul]
    have hgm : Measurable ((Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioi
    have hi2 : IndepFun (fun ω ↦ (Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ)) (u ω)) ε P :=
      hind.comp hgm measurable_id
    rw [e1, hi2.integral_fun_mul_eq_mul_integral (hgm.comp hu).aestronglyMeasurable
      hε.aestronglyMeasurable, hε0, mul_zero]
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
    integral_add ((hui.restrict).const_mul ρ) hεi.restrict, integral_const_mul, hε0', add_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Hansen, §27.9**, p. 863: for `u ~ N(0, 1)`, `g(v) = E[u | u > −v] = φ(v)/Φ(v) = λ(v)`
(F3 `tn_mean_Ioi`). -/
theorem sel_mills {P : Measure Ω} {u : Ω → ℝ} (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (v : ℝ) :
    ∫ ω, u ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) = millsLower v := by
  have h := tn_hasLaw_cond hu hum (measurableSet_Ioi (a := -v))
  rw [h.integral_eq, tn_mean_Ioi 0 one_ne_zero (-v), ncdf_millsUpper_eq]
  simp

/-- **Hansen, (27.6)**, p. 863: with `e = ρu + ε`, `ε` independent of `u`, `E ε = 0` and
`u ~ N(0, 1)`, the selected-sample CEF is `E[Y | X = x, S = 1] = x'β + ρλ(x'γ)`. -/
theorem eq_27_6 {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {u ε : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hε : Measurable ε)
    (hεi : Integrable ε P) (hind : IndepFun u ε P) (hε0 : ∫ ω, ε ω ∂P = 0) (ρ : ℝ)
    (x β γ : Fin k → ℝ) :
    ∫ ω, x ⬝ᵥ β + (ρ * u ω + ε ω) ∂(P[|u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))]) =
      x ⬝ᵥ β + ρ * millsLower (x ⬝ᵥ γ) := by
  have hui : Integrable u P := hu.hasGaussianLaw.integrable
  have hPA : P (u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [sel_cef (e := fun ω ↦ ρ * u ω + ε ω) ((hui.const_mul ρ).add hεi) hPA,
    sel_projection hum hε hui hεi hind hε0 ρ _, sel_mills hu hum]

/-- **Hansen, §27.9**, p. 863: (27.6) with `ρ = σ` and `γ = β/σ` is the truncated mean (27.3):
`x'β + σλ(x'(β/σ)) = m#(x)`. -/
theorem sel_eq_27_3 {k : ℕ} (x β : Fin k → ℝ) (σ : ℝ) :
    x ⬝ᵥ β + σ * millsLower (x ⬝ᵥ (σ⁻¹ • β)) = truncMean σ (x ⬝ᵥ β) := by
  rw [truncMean, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]

/-- **Hansen, §27.9**, p. 863: "sample selection bias arises if (and only if) selection is
correlated with the equation error": the selection term `ρλ(x'γ)` of (27.6) vanishes iff `ρ = 0`
(since `λ > 0`). -/
theorem sel_no_bias_iff (ρ v : ℝ) : ρ * millsLower v = 0 ↔ ρ = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (ncdf_millsLower_pos v).ne'
  · intro h
    rw [h, zero_mul]

/-- **Hansen, §27.9**, p. 863: if `X'γ = γ₀` is constant, (27.6) is `X'β + ρλ(γ₀)`: selection
only shifts the intercept, and the slope (marginal effect) of the selected-sample CEF in any
direction `h` is that of `X'β`. -/
theorem sel_intercept_shift {k : ℕ} (β : Fin k → ℝ) (ρ γ₀ : ℝ) (x h : Fin k → ℝ) (t : ℝ) :
    ((x + t • h) ⬝ᵥ β + ρ * millsLower γ₀) - (x ⬝ᵥ β + ρ * millsLower γ₀) = t * (h ⬝ᵥ β) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-! ### §27.11 Nonparametric selection -/

/-- **Hansen, §27.11**, p. 865: with `u ~ N(0, 1)` the propensity score is
`p(z) = P[S = 1 | Z = z] = P[u > −z'γ] = Φ(z'γ)`. -/
theorem sel_propensity {P : Measure Ω} {u : Ω → ℝ} (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (v : ℝ) : P.real (u ⁻¹' Set.Ioi (-v)) = normCDF v := by
  rw [← map_measureReal_apply hum measurableSet_Ioi, hu.map_eq, tn_prob_Ioi 0 one_ne_zero,
    sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, ncdf_neg, sub_sub_cancel]

/-- **Hansen, §27.11**, p. 865: the propensity score identifies `g(Z) = Z'γ`: since `Φ` is strictly
increasing, `Φ(g₁(z)) = Φ(g₂(z))` for all `z` forces `g₁ = g₂`, i.e. `g = Φ⁻¹ ∘ p`. -/
theorem sel_propensity_identifies {Z : Type*} {g₁ g₂ : Z → ℝ}
    (h : ∀ z, normCDF (g₁ z) = normCDF (g₂ z)) : g₁ = g₂ :=
  funext fun z ↦ ncdf_strictMono.injective (h z)

/-- Hansen, p. 865: `h₁(v) = E[e | u > −v]`, the selection correction of (27.8). -/
noncomputable def selH1 (P : Measure Ω) (e u : Ω → ℝ) (v : ℝ) : ℝ :=
  ∫ ω, e ω ∂(P[|u ⁻¹' Set.Ioi (-v)])

/-- **Hansen, (27.8)**, p. 865: with `(e, u)` independent of `(X, Z)` (held fixed at `(x, z)`),
`E[Y | X = x, Z = z, S = 1] = x'β + h₁(z'γ)`. -/
theorem eq_27_8 {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hei : Integrable e P) (hPA : ∀ v, P (u ⁻¹' Set.Ioi (-v)) ≠ 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))]) = x ⬝ᵥ β + selH1 P e u (z ⬝ᵥ γ) :=
  sel_cef hei (hPA _) _

/-- **Hansen, (27.9)**, p. 865: since `g(Z) = Φ⁻¹(p(Z))`, `h₁(z'γ) = h₂(p(z))` with
`h₂ = h₁ ∘ Φ⁻¹` (`Φ` is injective). -/
theorem eq_27_9 (h₁ : ℝ → ℝ) : ∃ h₂ : ℝ → ℝ, ∀ v, h₁ v = h₂ (normCDF v) :=
  ⟨h₁ ∘ Function.invFun normCDF, fun v ↦ by
    rw [Function.comp_apply, Function.leftInverse_invFun ncdf_strictMono.injective v]⟩

/-- **Hansen, (27.10)**, p. 866: because `λ` is invertible (strictly decreasing, F3
`mills_lower_strictAnti`), `h₁(z'γ) = h₃(λ(z'γ))` with `h₃ = h₁ ∘ λ⁻¹`. -/
theorem eq_27_10 (h₁ : ℝ → ℝ) : ∃ h₃ : ℝ → ℝ, ∀ v, h₁ v = h₃ (millsLower v) :=
  ⟨h₁ ∘ Function.invFun millsLower, fun v ↦ by
    rw [Function.comp_apply, Function.leftInverse_invFun mills_lower_strictAnti.injective v]⟩

/-- The jointly normal case of the selection correction: for `(e, u)` jointly normal with mean
zero, `var u = 1` and `cov(e, u) = σ₂₁`, `h₁(v) = E[e | u > −v] = σ₂₁λ(v)` (projection
`e = σ₂₁u + ε` with `ε` independent of `u`, F3 `gc_biv_indep`, then `sel_projection`,
`sel_mills`). -/
theorem sel_h1_normal {P : Measure Ω} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (v : ℝ) :
    selH1 P e u v = cov[e, u; P] * millsLower v := by
  have hP := hJ.isProbabilityMeasure
  have hvu : Var[u; P] = 1 := by rw [hu.variance_eq, variance_id_gaussianReal]; rfl
  have hind : IndepFun u (fun ω ↦ e ω - cov[e, u; P] / Var[u; P] * u ω) P :=
    gc_biv_indep hJ (by rw [hvu]; exact one_ne_zero)
  rw [hvu, div_one] at hind
  set ε : Ω → ℝ := fun ω ↦ e ω - cov[e, u; P] * u ω
  have hεm : Measurable ε := hem.sub (measurable_const.mul hum)
  have hei : Integrable e P := hJ.snd.integrable
  have hui : Integrable u P := hJ.fst.integrable
  have hεi : Integrable ε P := hei.sub (hui.const_mul _)
  have hu0 : ∫ ω, u ω ∂P = 0 := by rw [hu.integral_eq, integral_id_gaussianReal]
  have hε0 : ∫ ω, ε ω ∂P = 0 := by
    simp only [ε]
    rw [integral_sub hei (hui.const_mul _), integral_const_mul, he0, hu0, mul_zero, sub_zero]
  have e1 : e = fun ω ↦ cov[e, u; P] * u ω + ε ω := by
    funext ω
    simp only [ε]
    ring
  rw [selH1]
  conv_lhs => rw [e1]
  rw [sel_projection hum hεm hui hεi hind hε0, sel_mills hu hum]

/-- **Hansen, Exercise 27.7**, p. 868: with `S = 1{X'γ + u > 0}`, `Y = X'β + e` observed when
`S = 1`, and `(e, u)` jointly normal with mean zero, `var u = 1` and `cov(e, u) = σ₂₁`,
`E[Y | X = x, S = 1] = x'β + σ₂₁λ(x'γ)`. -/
theorem exercise_27_7 {P : Measure Ω} {k : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β γ : Fin k → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (x ⬝ᵥ γ) := by
  have hP := hJ.isProbabilityMeasure
  have hPA : P (u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [sel_cef hJ.snd.integrable hPA, ← sel_h1_normal hJ hu hum hem he0]
  rfl

/-- **Hansen, §27.11**, pp. 865–866: in the jointly normal case `h₁ = σ₂₁λ`, so in (27.10) one can
take `h₃(t) = σ₂₁t`, linear ("first-order accurate in the leading case of the normal
distribution"). -/
theorem sel_h3_normal {P : Measure Ω} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) :
    ∀ v, selH1 P e u v = (fun t ↦ cov[e, u; P] * t) (millsLower v) :=
  sel_h1_normal hJ hu hum hem he0

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Heckman's model (Hansen, §27.10, pp. 863–865)

`Y* = X'β + e`, `S* = Z'γ + u`, `S = 1{S* > 0}`, `Y = Y*` if `S = 1` (missing otherwise), with
`(e, u)` jointly normal, mean zero, `var e = σ²`, `var u = 1`, `cov(e, u) = σ₂₁`. The regressors
are held fixed at `(X, Z) = (x, z)`.

* `eq_27_7` (Exercise 27.8): `E[Y | X, Z, S = 1] = X'β + σ₂₁λ(Z'γ)` (`Selection`'s
  `sel_h1_normal`).
* `heck_selection_prob`: `P[S = 1 | x, z] = Φ(z'γ)` and `P[S = 0 | x, z] = 1 − Φ(z'γ)`. The text
  calls `P[S = 0 | x, z]` "the selection probability"; it is the non-selection probability
  (corrections).
* `heck_condDistrib`: the conditional law of `S*` given `Y* = y` is
  `N(z'γ + σ₂₁σ⁻²(y − x'β), 1 − σ₂₁²/σ²)` (F3 `gc_biv_indep`, `gc_biv_resid_law`,
  `gc_condDistrib_add`). The text prints the variance `1 − σ₂₁/σ²` (in the display, the joint
  density and the log likelihood); `heck_var_printed_false` refutes it (`e = 2u`: the true
  conditional variance is `0`, the printed one `1/2`) (corrections).
* `heck_joint`: the joint mixed density, corrected. The text's
  `f(y, S = 1 | x, z) = ∫₀^∞ f(s* | y)f(y) ds* = (1 − F(s* | y, x, z))f(y | x, z)` should read
  `(1 − F(0 | y, x, z))f(y | x, z)`: `P[Y* ∈ A, S = 1] = ∫_A (1 − F(0 | y))dN(x'β, σ²)(y)` with
  `1 − F(0 | y) = Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))` (`heck_cond_prob`; corrections).
* `heckDens`, `heckLogLik`, `heck_loglik`: the joint density and the log likelihood with the
  corrected variance.
* `heckit_moment`: the population moment of the second Heckit step: at the true `γ`,
  `E[S(Y − X'β − σ₂₁λ(Z'γ)) | X, Z] = 0`, so the regression of `Y` on `(X, λ(Z'γ))` in the
  selected sample identifies `(β, σ₂₁)`; `heckitW` is the generated regressor
  `(X', λ(Z'γ̂))'` of step 3.
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Econometrics.SamplingDistributions Hansen.BinaryChoice Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, (27.7)**, p. 864 (Exercise 27.8): in Heckman's model,
`E[Y | X = x, Z = z, S = 1] = x'β + σ₂₁λ(z'γ)`, `σ₂₁ = cov(e, u)`. -/
theorem eq_27_7 {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ) := by
  have hP := hJ.isProbabilityMeasure
  have hset : (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0 = u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hPA : P (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [hset, sel_cef hJ.snd.integrable hPA, ← sel_h1_normal hJ hu hum hem he0]
  rfl

/-- **Hansen, Exercise 27.8**, p. 868: show (27.7). -/
theorem exercise_27_8 {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ) :=
  eq_27_7 hJ hu hum hem he0 x β z γ

/-- **Hansen, §27.10**, p. 864, corrected wording: the selection probability is
`P[S = 1 | x, z] = P[z'γ + u > 0] = Φ(z'γ)`; the probability the text names,
`P[S = 0 | x, z] = 1 − Φ(z'γ)`, is the non-selection probability. -/
theorem heck_selection_prob {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ} {u : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (z γ : Fin l → ℝ) :
    P.real {ω | 0 < z ⬝ᵥ γ + u ω} = normCDF (z ⬝ᵥ γ) ∧
      P.real {ω | ¬ 0 < z ⬝ᵥ γ + u ω} = 1 - normCDF (z ⬝ᵥ γ) := by
  have hset : {ω | 0 < z ⬝ᵥ γ + u ω} = u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have h1 : P.real {ω | 0 < z ⬝ᵥ γ + u ω} = normCDF (z ⬝ᵥ γ) := by
    rw [hset, sel_propensity hu hum]
  refine ⟨h1, ?_⟩
  have hc : {ω | ¬ 0 < z ⬝ᵥ γ + u ω} = {ω | 0 < z ⬝ᵥ γ + u ω}ᶜ := rfl
  rw [hc, probReal_compl_eq_one_sub (by rw [hset]; exact hum measurableSet_Ioi), h1]

/-- **Hansen, §27.10**, p. 864, corrected: in Heckman's model the conditional law of
`S* = z'γ + u` given `Y* = x'β + e = y` is `N(z'γ + σ₂₁σ⁻²(y − x'β), 1 − σ₂₁²/σ²)` for almost
every `y` (`σ² = var e`, `σ₂₁ = cov(u, e)`, `var u = 1`). The text prints the variance
`1 − σ₂₁/σ²`. -/
theorem heck_condDistrib {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) :
    ∀ᵐ y ∂(P.map fun ω ↦ x ⬝ᵥ β + e ω),
      condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y =
        gaussianReal (z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β))
          (1 - cov[u, e; P] ^ 2 / Var[e; P]).toNNReal := by
  set ρ := cov[u, e; P] / Var[e; P]
  set Ys : Ω → ℝ := fun ω ↦ x ⬝ᵥ β + e ω with hYs
  set ε : Ω → ℝ := fun ω ↦ u ω - ρ * e ω with hε
  have hind : IndepFun e ε P := gc_biv_indep hJ hve
  have hlaw := gc_biv_resid_law hJ hve
  rw [he0, hu0, hvu, mul_zero, sub_zero, covariance_comm e u] at hlaw
  have hYsm : Measurable Ys := measurable_const.add hem
  have hεm : Measurable ε := hum.sub (measurable_const.mul hem)
  have hind' : IndepFun Ys ε P := hind.comp (measurable_const_add _) measurable_id
  have key := gc_condDistrib_add hYsm hεm hind' (f := fun y ↦ z ⬝ᵥ γ + ρ * (y - x ⬝ᵥ β))
    (by fun_prop)
  have e1 : (fun ω ↦ ε ω + (z ⬝ᵥ γ + ρ * (Ys ω - x ⬝ᵥ β))) = fun ω ↦ z ⬝ᵥ γ + u ω := by
    funext ω
    simp only [hε, hYs]
    ring
  rw [e1] at key
  filter_upwards [key] with y hy
  rw [hy, hlaw.map_eq, gaussianReal_map_add_const, zero_add]

/-- **Hansen, §27.10**, p. 864, corrected: `P[S = 1 | Y* = y] = 1 − F(0 | y, x, z)
= Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))` for almost every `y` (the text's
`1 − F(s* | y, x, z)` should read `1 − F(0 | y, x, z)`). -/
theorem heck_cond_prob {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    {sv : ℝ} (hs : 0 < sv) (hsv : sv ^ 2 = 1 - cov[u, e; P] ^ 2 / Var[e; P])
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) :
    ∀ᵐ y ∂(P.map fun ω ↦ x ⬝ᵥ β + e ω),
      (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y).real (Set.Ioi 0) =
          1 - cdf (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y) 0 ∧
        (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y).real (Set.Ioi 0) =
          normCDF ((z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β)) / sv) := by
  filter_upwards [heck_condDistrib hem hum hJ hve he0 hu0 hvu x β z γ] with y hy
  refine ⟨?_, ?_⟩
  · rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  · rw [hy]
    refine ivp_gauss_pos _ hs ?_
    rw [Real.coe_toNNReal _ (by rw [← hsv]; positivity), hsv]

/-- **Hansen, §27.10**, p. 864, the joint mixed density, corrected: for every Borel set `A`,
`P[Y* ∈ A, S = 1] = ∫_A Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²)) dN(x'β, σ²)(y)`, i.e.
`f(y, S = 1 | x, z) = (1 − F(0 | y, x, z))σ⁻¹φ((y − x'β)/σ)`. -/
theorem heck_joint {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    {sv : ℝ} (hs : 0 < sv) (hsv : sv ^ 2 = 1 - cov[u, e; P] ^ 2 / Var[e; P])
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    P ((fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' A ∩ (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0) =
      ∫⁻ y in A, ENNReal.ofReal
        (normCDF ((z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β)) / sv))
        ∂(gaussianReal (x ⬝ᵥ β) (Var[e; P]).toNNReal) := by
  have hYsm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hSsm : Measurable fun ω ↦ z ⬝ᵥ γ + u ω := measurable_const.add hum
  have hlawY : P.map (fun ω ↦ x ⬝ᵥ β + e ω) = gaussianReal (x ⬝ᵥ β) (Var[e; P]).toNNReal := by
    have hG : HasGaussianLaw (fun ω ↦ x ⬝ᵥ β + e ω) P := by
      have h1 := hJ.fst.map_fun (ContinuousLinearMap.id ℝ ℝ)
      have h2 : HasLaw (fun t : ℝ ↦ x ⬝ᵥ β + t) (gaussianReal (x ⬝ᵥ β + P[e]) (Var[e; P]).toNNReal)
          (P.map e) := by
        refine ⟨(measurable_const_add _).aemeasurable, ?_⟩
        rw [hJ.fst.map_eq_gaussianReal, show (fun t : ℝ ↦ x ⬝ᵥ β + t) = (fun t ↦ t + x ⬝ᵥ β)
          from funext fun t ↦ add_comm _ _, gaussianReal_map_add_const, add_comm]
      exact (h2.comp ⟨hem.aemeasurable, rfl⟩).hasGaussianLaw
    rw [hG.map_eq_gaussianReal, integral_add (integrable_const _) hJ.fst.integrable,
      integral_const, probReal_univ, one_smul, he0, add_zero]
    congr 1
    rw [variance_const_add hem.aestronglyMeasurable]
  have hpre : (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' A ∩ (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0 =
      (fun ω ↦ (x ⬝ᵥ β + e ω, z ⬝ᵥ γ + u ω)) ⁻¹' (A ×ˢ Set.Ioi 0) := rfl
  rw [hpre, ← Measure.map_apply (hYsm.prodMk hSsm) (hA.prod measurableSet_Ioi),
    ← compProd_map_condDistrib hYsm.aemeasurable hSsm.aemeasurable,
    Measure.compProd_apply_prod hA measurableSet_Ioi, ← hlawY]
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [heck_cond_prob hem hum hJ hve he0 hu0 hvu hs hsv x β z γ] with y hy _
  rw [← hy.2, ofReal_measureReal]

/-- **Hansen, §27.10**, pp. 864–865, the printed conditional variance `1 − σ₂₁/σ²` is false.
Take `u ~ N(0, 1)` and `e = 2u` (so `σ² = 4`, `σ₂₁ = 2`, `x'β = z'γ = 0`): the conditional law of
`S* = u` given `Y* = e = y` is `N(y/2, 0)` (`heck_condDistrib`: `1 − σ₂₁²/σ² = 0`), not the
printed `N(y/2, 1 − σ₂₁/σ²) = N(y/2, 1/2)`. -/
theorem heck_var_printed_false :
    ¬ ∀ᵐ y ∂((gaussianReal 0 1).map fun ω : ℝ ↦ 2 * ω),
      condDistrib (fun ω : ℝ ↦ ω) (fun ω ↦ 2 * ω) (gaussianReal 0 1) y =
        gaussianReal (2 / 4 * y) (1 - 2 / 4 : ℝ).toNNReal := by
  intro hpr
  have hJ : HasGaussianLaw (fun ω : ℝ ↦ (2 * ω, ω)) (gaussianReal 0 1) := by
    have := (IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1)).map_fun
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
    simpa using this
  have hv1 : Var[fun ω : ℝ ↦ ω; gaussianReal 0 1] = 1 := by
    have := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    exact this
  have hve : Var[fun ω : ℝ ↦ 2 * ω; gaussianReal 0 1] = 4 := by
    rw [variance_const_mul, hv1]
    norm_num
  have hcov : cov[fun ω : ℝ ↦ ω, fun ω ↦ 2 * ω; gaussianReal 0 1] = 2 := by
    rw [covariance_const_mul_right, covariance_self (X := fun ω : ℝ ↦ ω) aemeasurable_id', hv1]
    norm_num
  have hm2 : (gaussianReal 0 1)[fun ω : ℝ ↦ 2 * ω] = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hm1 : (gaussianReal 0 1)[fun ω : ℝ ↦ ω] = 0 := integral_id_gaussianReal
  have h := heck_condDistrib (k := 0) (l := 0) (P := gaussianReal 0 1) (e := fun ω ↦ 2 * ω)
    (u := fun ω ↦ ω) (by fun_prop) measurable_id hJ (by rw [hve]; norm_num) hm2 hm1 hv1
    0 0 0 0
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, zero_add, sub_zero, hcov,
    hve] at h
  have hb : (ae ((gaussianReal 0 1).map fun ω : ℝ ↦ 2 * ω)).NeBot :=
    ae_neBot.2 (Measure.map_ne_zero_iff (by fun_prop : Measurable fun ω : ℝ ↦ 2 * ω).aemeasurable
      |>.2 (IsProbabilityMeasure.ne_zero _))
  obtain ⟨y, hy1, hy2⟩ := (h.and hpr).exists
  rw [hy1] at hy2
  have hvar := congrArg (fun μ ↦ Var[id; μ]) hy2
  simp only [variance_id_gaussianReal] at hvar
  norm_num at hvar

/-- **Hansen, §27.10**, p. 864, the joint mixed density of `(S, Y)` (corrected variance):
`f(s, y | x, z) = (1 − Φ(z'γ))^{1−s}[Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))σ⁻¹φ((y − x'β)/σ)]^s`,
with `θ = (β, σ²)` and `s ∈ {false, true}`. -/
noncomputable def heckDens {k l : ℕ} (γ : Fin l → ℝ) (σ21 : ℝ) (s : Bool) (y : ℝ)
    (x : Fin k → ℝ) (z : Fin l → ℝ) (θ : (Fin k → ℝ) × ℝ) : ℝ :=
  if s then normCDF ((z ⬝ᵥ γ + σ21 / θ.2 * (y - x ⬝ᵥ θ.1)) / √(1 - σ21 ^ 2 / θ.2)) *
      ((√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2))
  else 1 - normCDF (z ⬝ᵥ γ)

/-- **Hansen, §27.10**, p. 865, the log likelihood (corrected variance):
`ℓₙ = Σ_{Sᵢ=0} log(1 − Φ(Zᵢ'γ)) + Σ_{Sᵢ=1}[log Φ((Zᵢ'γ + σ₂₁σ⁻²(Yᵢ − Xᵢ'β))/√(1 − σ₂₁²/σ²))
− ½log(2πσ²) − (Yᵢ − Xᵢ'β)²/(2σ²)]`. -/
noncomputable def heckLogLik {k l : ℕ} (S : ℕ → Bool) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ)
    (Z : ℕ → Fin l → ℝ) (n : ℕ) (β : Fin k → ℝ) (γ : Fin l → ℝ) (σ2 σ21 : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ S i = false), Real.log (1 - normCDF (Z i ⬝ᵥ γ)) +
    ∑ i ∈ (Finset.range n).filter (fun i ↦ S i = true),
      (Real.log (normCDF ((Z i ⬝ᵥ γ + σ21 / σ2 * (Y i - X i ⬝ᵥ β)) / √(1 - σ21 ^ 2 / σ2))) -
        (1 / 2) * Real.log (2 * Real.pi * σ2) - (Y i - X i ⬝ᵥ β) ^ 2 / (2 * σ2))

/-- **Hansen, §27.10**, p. 865: the log likelihood is the sum of the log joint densities. -/
theorem heck_loglik {k l : ℕ} (S : ℕ → Bool) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ)
    (Z : ℕ → Fin l → ℝ) (n : ℕ) (β : Fin k → ℝ) (γ : Fin l → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (σ21 : ℝ) :
    ∑ i ∈ Finset.range n, Real.log (heckDens γ σ21 (S i) (Y i) (X i) (Z i) (β, σ2)) =
      heckLogLik S Y X Z n β γ σ2 σ21 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ S i = false)]
  unfold heckLogLik
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [heckDens, (Finset.mem_filter.1 hi).2]
  · have hf : (Finset.range n).filter (fun i ↦ ¬ S i = false) =
        (Finset.range n).filter (fun i ↦ S i = true) := by
      ext i
      simp
    rw [hf]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hS : S i = true := (Finset.mem_filter.1 hi).2
    simp only [heckDens, hS, ↓reduceIte]
    rw [Real.log_mul (ncdf_pos _).ne' (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hσ))
      (ncdf_pdf_pos _)).ne', tobit_log_pdf (Y i, X i) (θ := (β, σ2)) hσ, nrLogF]
    simp only
    rw [Real.log_mul (by positivity) hσ.ne']
    ring

/-- **Hansen, §27.10**, p. 864, step 3: the generated regressor vector `(X', λ(Z'γ))'` of the
second Heckit step. -/
noncomputable def heckitW {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc x (millsLower (z ⬝ᵥ γ))

/-- Hansen, p. 864: `(X', λ(Z'γ))'(β', σ₂₁)' = X'β + σ₂₁λ(Z'γ)`. -/
theorem heckitW_dot {k l : ℕ} (x β : Fin k → ℝ) (z γ : Fin l → ℝ) (σ21 : ℝ) :
    heckitW x z γ ⬝ᵥ Fin.snoc β σ21 = x ⬝ᵥ β + σ21 * millsLower (z ⬝ᵥ γ) := by
  simp only [heckitW, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **Hansen, §27.10**, p. 864, the population moment behind the two-step estimator: at the true
`γ`, `E[S(Y − (X', λ(Z'γ))(β', σ₂₁)') | X = x, Z = z] = 0` (with `S = 1{z'γ + u > 0}`), since
`E[Se] = σ₂₁φ(z'γ) = σ₂₁λ(z'γ)P[S = 1]`. So least squares of `Y` on `(X, λ(Z'γ))` in the selected
sample identifies `(β, σ₂₁)`. -/
theorem heckit_moment {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))).indicator (fun ω ↦ x ⬝ᵥ β + e ω -
      heckitW x z γ ⬝ᵥ Fin.snoc β (cov[e, u; P])) ω ∂P = 0 := by
  have hP := hJ.isProbabilityMeasure
  set A := u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))
  have hA : MeasurableSet A := hum measurableSet_Ioi
  have hPA : P A ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  have hei : Integrable e P := hJ.snd.integrable
  simp only [heckitW_dot]
  have e1 : (fun ω ↦ x ⬝ᵥ β + e ω - (x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ))) =
      fun ω ↦ e ω - cov[e, u; P] * millsLower (z ⬝ᵥ γ) := by
    funext ω
    ring
  rw [e1, integral_indicator hA, integral_sub hei.integrableOn (integrable_const _).integrableOn,
    setIntegral_const]
  -- `∫_A e = P(A) E[e | A] = P(A) σ₂₁λ(z'γ)`
  have hcond := sel_h1_normal hJ hu hum hem he0 (z ⬝ᵥ γ)
  rw [selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
  have hPr : P.real A ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top P A⟩
  have hinv : (P A)⁻¹.toReal = (P.real A)⁻¹ := by rw [ENNReal.toReal_inv, measureReal_def]
  rw [hinv] at hcond
  field_simp at hcond
  rw [smul_eq_mul, hcond]
  ring

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Heckit two-step estimator as a generated-regressor GMM estimator
(Hansen, §27.10, p. 864, with §12.26 and §13.25)

The two-step estimator (probit `γ̂`, then least squares of `Y` on `(X, λ(Z'γ̂))` over the selected
sample) solves the stacked, just-identified moment equations
`ḡₙ(γ, b) = (probit score; S·W(γ)(Y − W(γ)'b)) = 0`, so it is a GMM estimator (Hansen Ch 13,
`prop_13_1`), and its asymptotic variance is the sandwich `Q⁻¹ΩQ⁻¹'` with a block lower-triangular
`Q` (the probit score does not involve `b`). This module proves the algebra that turns that
sandwich into the generated-regressor variance:

* `heckit_sandwich_just`: for a square nonsingular Jacobian, the GMM sandwich
  `(Q'WQ)⁻¹Q'WΩWQ(Q'WQ)⁻¹` (Hayashi's `sandwich`) equals `Q⁻¹ΩQ⁻¹'` for every nonsingular weight.
* `heckit_avar_block`: with `Q = [[A, 0], [C, D]]`, the `b`-block of `Q⁻¹ΩQ⁻¹'` is
  `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'`, `G = −CA⁻¹`: the first-step estimation error enters
  through `G` (the generated regressor, Hansen §12.26), so the conventional least squares variance
  `D⁻¹Ω₂₂D⁻¹'` is in general wrong.
* `heckit_avar_exog`: if `C = 0` the generated-regressor terms vanish.
* `heckit_exog_moment`: under exogenous selection (`σ₂₁ = 0`), `E[Se | X, Z] = 0`, the property
  that makes the cross-derivative block `C` vanish at `σ₂₁ = 0`, so the `t`-statistic for
  `σ̂₂₁` can be computed with the conventional variance under the null (Hansen, p. 864).

The regularity conditions of `prop_13_1` (consistency, dominance of the Jacobian, CLT) for the
Heckman moment function, i.e. Heckman's consistency and asymptotic normality theorem itself, are
verified in `HeckitAsymptotics`.
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.SamplingDistributions

/-- **Hansen, §13.25 and §27.10**: for a just-identified GMM problem (square, nonsingular
Jacobian `Q`) the sandwich `(Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` equals `Q⁻¹ΩQ⁻¹'` for every nonsingular
weight `W`. -/
theorem heckit_sandwich_just {p : ℕ} (Q W Om : Matrix (Fin p) (Fin p) ℝ) (hQ : IsUnit Q.det)
    (hW : IsUnit W.det) :
    Hayashi.SingleEquationGMM.sandwich Q W Om = Q⁻¹ * Om * Q⁻¹ᵀ := by
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  unfold Hayashi.SingleEquationGMM.sandwich
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv]
  have h1 : Q⁻¹ * (W⁻¹ * Qᵀ⁻¹) * (Qᵀ * W * Om * W * Q) * (Q⁻¹ * (W⁻¹ * Qᵀ⁻¹)) =
      Q⁻¹ * (W⁻¹ * (Qᵀ⁻¹ * Qᵀ) * W) * Om * (W * (Q * Q⁻¹) * W⁻¹) * Qᵀ⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h1, nonsing_inv_mul _ hQt, mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.mul_one,
    nonsing_inv_mul _ hW, mul_nonsing_inv _ hW, Matrix.mul_one, Matrix.mul_one]

/-- **Hansen, §27.10 with §12.26**, the generated-regressor variance: if the Jacobian of the
stacked moments is block lower-triangular, `Q = [[A, 0], [C, D]]` (first step `γ`, second step
`b`), then the `b`-block of `Q⁻¹ΩQ⁻¹'` is `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'` with
`G = −CA⁻¹`. -/
theorem heckit_avar_block {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) (hA : IsUnit A)
    (hD : IsUnit D) (O₁₁ : Matrix (Fin p) (Fin p) ℝ) (O₁₂ : Matrix (Fin p) (Fin q) ℝ)
    (O₂₁ : Matrix (Fin q) (Fin p) ℝ) (O₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    ((fromBlocks A 0 C D)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * (fromBlocks A 0 C D)⁻¹ᵀ).toBlocks₂₂ =
      D⁻¹ * (O₂₂ + (-(C * A⁻¹)) * O₁₂ + O₂₁ * (-(C * A⁻¹))ᵀ +
        (-(C * A⁻¹)) * O₁₁ * (-(C * A⁻¹))ᵀ) * D⁻¹ᵀ := by
  rw [inv_fromBlocks_zero₁₂_of_isUnit_iff A C D ⟨fun _ ↦ hD, fun _ ↦ hA⟩, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  simp only [transpose_neg, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **Hansen, §27.10**, p. 864: if the cross-derivative block vanishes (`C = 0`), the
generated-regressor terms drop out and the `b`-block of the variance is the conventional
`D⁻¹Ω₂₂D⁻¹'`. -/
theorem heckit_avar_exog {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (D : Matrix (Fin q) (Fin q) ℝ) (hA : IsUnit A) (hD : IsUnit D)
    (O₁₁ : Matrix (Fin p) (Fin p) ℝ) (O₁₂ : Matrix (Fin p) (Fin q) ℝ)
    (O₂₁ : Matrix (Fin q) (Fin p) ℝ) (O₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    ((fromBlocks A 0 0 D)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * (fromBlocks A 0 0 D)⁻¹ᵀ).toBlocks₂₂ =
      D⁻¹ * O₂₂ * D⁻¹ᵀ := by
  rw [heckit_avar_block A 0 D hA hD]
  simp

/-- **Hansen, §27.10**, p. 864: under exogenous selection (`σ₂₁ = cov(e, u) = 0`),
`E[Se | X = x, Z = z] = 0` with `S = 1{z'γ + u > 0}`: the selection term `σ₂₁λ(z'γ)` is zero and
the derivative of the second-step moment with respect to `γ` has mean zero at `σ₂₁ = 0`. -/
theorem heckit_exog_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : ℕ}
    {e u : Ω → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hexo : cov[e, u; P] = 0) (z γ : Fin l → ℝ) :
    ∫ ω, (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))).indicator e ω ∂P = 0 := by
  have h := sel_h1_normal hJ hu hum hem he0 (z ⬝ᵥ γ)
  rw [hexo, zero_mul, selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at h
  have hP := hJ.isProbabilityMeasure
  have hPA : P (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [integral_indicator (hum measurableSet_Ioi)]
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top _ _),
      ENNReal.inv_ne_top.2 hPA⟩)
  · exact h1

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency and asymptotic normality of the Heckit two-step estimator (Hansen, §27.10, p. 864)

Hansen (p. 864) cites Heckman (1979) for the consistency and asymptotic normality of the two-step
estimator: probit of `S` on `Z` gives `γ̂`, then least squares of `Y` on `(X, λ(Z'γ̂))` in the
selected sample gives `b̂ = (β̂', σ̂₂₁)'`. Here both steps are one just-identified GMM estimator of
the stacked moment `g(w; θ) = (z(sλ(z'γ) − (1 − s)λ(−z'γ)); s·W(γ)(y − W(γ)'b))`,
`θ = (γ', b')'`, `W(γ) = (x', λ(z'γ))'` (`hkaG`; `hka_twoStep_isMax`: a solution of `ḡₙ(θ) = 0`
maximises the GMM objective), and the regularity conditions of F6's Proposition 13.1 are verified
for Heckman's model `S = 1{z'γ₀ + u > 0}`, `y = S(x'β₀ + e)`, `(u, e)` jointly Gaussian with
`u ~ N(0, 1)`, `E e = 0`, independent of `(x, z)`:

* conditional moments given `(x, z)` by Fubini under independence (`hka_integral_indep`,
  `hka_cond`): `E[S | x, z] = Φ(z'γ₀)`, `E[Se | x, z] = σ₂₁φ(z'γ₀)` (`hka_inner`, from
  `sel_h1_normal`);
* identification (`hka_ident`): the probit moment has conditional mean `z h(z'γ, z'γ₀)` with
  `(a₀ − a)h(a, a₀) > 0` for `a ≠ a₀` (`hka_H_sign`), so `E zz'` nonsingular identifies `γ₀`; the
  least squares moment at `γ₀` has mean `M(b₀ − b)`, `M = E[Φ(z'γ₀)W₀W₀']` (`hkaM`);
* dominance of the moments and of their Jacobian by `K(θ)R(w)²` with
  `R(w) = (1 + |s|)(1 + Σ|zᵢ| + Σ|xⱼ| + |y|)` (`hka_G_abs_le`, `hka_row_abs_le`), integrable
  when `E|xⱼ|⁴, E|zᵢ|⁴ < ∞` (`hka_env_memLp`);
* the rank condition (`hka_rank`): the population Jacobian is block lower-triangular, with probit
  block `A = E[zz'(Sλ'(a₀) + (1 − S)λ'(−a₀))]` negative definite and least squares block `−M`.

Main results:

* `heckit_consistent`: `θ̂ →p θ₀ = (γ₀', β₀', σ₂₁)'` (F6 `prop_13_1_consistency`).
* `heckit_asymptotic_normality`: `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹')`, `Q` nonsingular (F6
  `prop_13_1` with identity weight, then `heckit_sandwich_just`).
* `heckit_avar_generated`: `Q = [[A, 0], [C, −M]]` and the `b`-block of `Q⁻¹ΩQ⁻¹'` is the
  generated-regressor variance `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'`, `D = −M`, `G = −CA⁻¹`
  (`heckit_avar_block`).
* `heckit_asymptotic_normality_instance`: non-vacuity (intercept, a Rademacher instrument, `e = u`,
  a measurable estimator from F6 Lemma 7.1).

Departures: the estimator is any measurable maximiser of the GMM objective (identity weight) over a
compact `B` containing a ball around `θ₀`; it coincides with the two-step estimator whenever the
latter lies in `B` (`hka_twoStep_isMax`). `E|xⱼ|⁴, E|zᵢ|⁴ < ∞` and the nonsingularity of `E zz'`
and of `M = E[Φ(z'γ₀)W₀W₀']` are assumed (Heckman's regularity conditions are not stated in the
text). The selection indicator is carried as a real `s ∈ {0, 1}` and `y = s·Y*` (the value of `y`
for `s = 0` is immaterial: every moment multiplies it by `s`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators Miao.StructuralEstimation
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The stacked moment function and its derivative -/

/-- The selection indicator `1{t > 0}` as a real number (`S = 1{Z'γ + u > 0}`). -/
noncomputable def hkaSel (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- The first-step block `γ` of the stacked parameter `θ = (γ', b')'`. -/
def hkaGam {l k : ℕ} (θ : Fin (l + (k + 1)) → ℝ) : Fin l → ℝ := fun i ↦ θ (Fin.castAdd (k + 1) i)

/-- The second-step block `b = (β', σ₂₁)'` of the stacked parameter `θ = (γ', b')'`. -/
def hkaB {l k : ℕ} (θ : Fin (l + (k + 1)) → ℝ) : Fin (k + 1) → ℝ := fun j ↦ θ (Fin.natAdd l j)

/-- **Hansen, §27.10**, p. 864 (first step): the probit score `z(sλ(z'γ) − (1 − s)λ(−z'γ))`, the
derivative of `s log Φ(z'γ) + (1 − s) log Φ(−z'γ)`, at an observation `w = (s, y, x, z)`. -/
noncomputable def hkaProbit {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ) :
    Fin l → ℝ := fun i ↦
  w.2.2.2 i * (w.1 * millsLower (w.2.2.2 ⬝ᵥ γ) - (1 - w.1) * millsLower (-(w.2.2.2 ⬝ᵥ γ)))

/-- **Hansen, §27.10**, p. 864 (second step): the least squares moment `s·W(γ)(y − W(γ)'b)` of the
selected sample, `W(γ) = (x', λ(z'γ))'` (`heckitW`). -/
noncomputable def hkaLS {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ)
    (b : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := fun j ↦
  w.1 * heckitW w.2.2.1 w.2.2.2 γ j * (w.2.1 - heckitW w.2.2.1 w.2.2.2 γ ⬝ᵥ b)

/-- **Hansen, §27.10**, p. 864: the stacked just-identified moment `g(w; θ) = (probit score;
s·W(γ)(y − W(γ)'b))` whose sample mean the two-step estimator sets to zero. -/
noncomputable def hkaG {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) : Fin (l + (k + 1)) → ℝ :=
  Fin.append (hkaProbit w (hkaGam θ)) (hkaLS w (hkaGam θ) (hkaB θ))

/-- The padded vector `(z', 0)'`, so that `z'γ = (z', 0)θ`. -/
def hkaZv {k l : ℕ} (z : Fin l → ℝ) : Fin (l + (k + 1)) → ℝ := Fin.append z 0

/-- The padded vector `(0, v')'`, so that `v'b = (0, v')θ`. -/
def hkaPad {k l : ℕ} (v : Fin (k + 1) → ℝ) : Fin (l + (k + 1)) → ℝ := Fin.append 0 v

/-- Row `i` of the Jacobian `∂g(w; θ)/∂θ'`: probit rows `zᵢ(sλ'(z'γ) + (1 − s)λ'(−z'γ))(z', 0)`;
least squares row `j`: `s((eⱼλ'(z'γ)(y − W'b) − Wⱼb_lastλ'(z'γ))(z', 0) − Wⱼ(0, W'))`. -/
noncomputable def hkaRow {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) : Fin (l + (k + 1)) → Fin (l + (k + 1)) → ℝ :=
  Fin.append
    (fun i ↦ (w.2.2.2 i * (w.1 * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) +
      (1 - w.1) * millsLowerDeriv (-(w.2.2.2 ⬝ᵥ hkaGam θ)))) • hkaZv (k := k) w.2.2.2)
    (fun j ↦ (w.1 * (tanEv k j * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) *
        (w.2.1 - heckitW w.2.2.1 w.2.2.2 (hkaGam θ) ⬝ᵥ hkaB θ) -
      heckitW w.2.2.1 w.2.2.2 (hkaGam θ) j * hkaB θ (Fin.last k) *
        millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ))) • hkaZv (k := k) w.2.2.2 -
      (w.1 * heckitW w.2.2.1 w.2.2.2 (hkaGam θ) j) •
        hkaPad (l := l) (heckitW w.2.2.1 w.2.2.2 (hkaGam θ)))

/-- The Jacobian rows as continuous linear functionals (the `Dg` of F6 Proposition 13.1). -/
noncomputable def hkaDg {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) : (Fin (l + (k + 1)) → ℝ) →L[ℝ] ℝ :=
  logitL (hkaRow w θ i)

/-- `(u', v')θ = u'γ + v'b`. -/
theorem hka_append_dot {k l : ℕ} (u : Fin l → ℝ) (v : Fin (k + 1) → ℝ)
    (θ : Fin (l + (k + 1)) → ℝ) : Fin.append u v ⬝ᵥ θ = u ⬝ᵥ hkaGam θ + v ⬝ᵥ hkaB θ := by
  simp [dotProduct, Fin.sum_univ_add, hkaGam, hkaB]

/-- `(z', 0)θ = z'γ`. -/
theorem hka_zv_dot {k l : ℕ} (z : Fin l → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    hkaZv (k := k) z ⬝ᵥ θ = z ⬝ᵥ hkaGam θ := by
  simp [hkaZv, hka_append_dot]

/-- `(0, v')θ = v'b`. -/
theorem hka_pad_dot {k l : ℕ} (v : Fin (k + 1) → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    hkaPad (l := l) v ⬝ᵥ θ = v ⬝ᵥ hkaB θ := by
  simp [hkaPad, hka_append_dot]

/-- `W(γ) = (x', 0)' + λ(z'γ)e_last`. -/
theorem hka_heckitW_eq {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) :
    heckitW x z γ = tanXv x + millsLower (z ⬝ᵥ γ) • tanEv k := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [heckitW, tanXv, tanEv]
  | cast j => simp [heckitW, tanXv, tanEv]

/-- `W(γ)'b = (0, x', 0)θ + b_last λ(z'γ)` in terms of `θ`. -/
theorem hka_W_dot {k l : ℕ} (x : Fin k → ℝ) (z : Fin l → ℝ) (θ : Fin (l + (k + 1)) → ℝ) :
    heckitW x z (hkaGam θ) ⬝ᵥ hkaB θ = hkaPad (l := l) (tanXv x) ⬝ᵥ θ +
      (hkaPad (l := l) (tanEv k) ⬝ᵥ θ) * millsLower (hkaZv (k := k) z ⬝ᵥ θ) := by
  rw [hka_heckitW_eq, add_dotProduct, smul_dotProduct, hka_pad_dot, hka_pad_dot, hka_zv_dot,
    smul_eq_mul]
  ring

/-- The stacked moment is differentiable everywhere with derivative `hkaDg` (condition of F6
Proposition 13.1). -/
theorem hka_hasFDerivAt {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    HasFDerivAt (fun θ' ↦ hkaG w θ' i) (hkaDg w θ i) θ := by
  obtain ⟨s, y, x, z⟩ := w
  have hzv := tan_hasFDerivAt_dot (hkaZv (k := k) z) θ
  have hA := (mills_hasDerivAt_lower (hkaZv (k := k) z ⬝ᵥ θ)).comp_hasFDerivAt θ hzv
  have hA' := (mills_hasDerivAt_lower (-(hkaZv (k := k) z ⬝ᵥ θ))).comp_hasFDerivAt θ hzv.neg
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · have e : (fun θ' ↦ hkaG (s, y, x, z) θ' (Fin.castAdd (k + 1) i)) = fun θ' ↦
        z i * (s * millsLower (hkaZv (k := k) z ⬝ᵥ θ') -
          (1 - s) * millsLower (-(hkaZv (k := k) z ⬝ᵥ θ'))) := by
      funext θ'
      simp [hkaG, hkaProbit, hka_zv_dot]
    rw [e]
    refine (((hA.const_mul s).sub (hA'.const_mul (1 - s))).const_mul (z i)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [hkaDg, hkaRow, logitL_apply, hka_zv_dot, millsLowerDeriv]
    ring
  · have e : (fun θ' ↦ hkaG (s, y, x, z) θ' (Fin.natAdd l j)) = fun θ' ↦
        s * (tanXv x j + tanEv k j * millsLower (hkaZv (k := k) z ⬝ᵥ θ')) *
          (y - (hkaPad (l := l) (tanXv x) ⬝ᵥ θ' +
            (hkaPad (l := l) (tanEv k) ⬝ᵥ θ') * millsLower (hkaZv (k := k) z ⬝ᵥ θ'))) := by
      funext θ'
      simp only [hkaG, Fin.append_right, hkaLS, hka_W_dot]
      rw [hka_heckitW_eq, hka_zv_dot]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have hX := tan_hasFDerivAt_dot (hkaPad (l := l) (tanXv x)) θ
    have hE := tan_hasFDerivAt_dot (hkaPad (l := l) (tanEv k)) θ
    have hW := (hA.const_mul (tanEv k j)).const_add (tanXv x j)
    have hR := (hasFDerivAt_const y θ).sub (hX.add (hE.mul hA))
    refine ((hW.const_mul s).mul hR).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h ↦ ?_
    simp [hkaDg, hkaRow, logitL_apply, hka_zv_dot, hka_pad_dot, millsLowerDeriv,
      hka_heckitW_eq, add_dotProduct, smul_dotProduct, tan_ev_dot]
    ring

/-! ### Conditional expectations given the regressors -/

/-- Fubini under independence with a general inner value: if `c ⊥ ε` then `E F(c, ε) = E[∫ F(c,
ε(ω')) dP(ω')]`. -/
theorem hka_integral_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → α} {ε : Ω → β} (hc : Measurable c)
    (hε : Measurable ε) (hind : IndepFun c ε P) {F : α → β → ℝ}
    (hF : Measurable (Function.uncurry F)) (hint : Integrable (fun ω ↦ F (c ω) (ε ω)) P) :
    ∫ ω, F (c ω) (ε ω) ∂P = ∫ ω, (∫ ω', F (c ω) (ε ω') ∂P) ∂P := by
  have hmap : P.map (fun ω ↦ (c ω, ε ω)) = (P.map c).prod (P.map ε) :=
    (indepFun_iff_map_prod_eq_prod_map_map hc.aemeasurable hε.aemeasurable).1 hind
  have hint' : Integrable (Function.uncurry F) ((P.map c).prod (P.map ε)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable (hc.prodMk hε).aemeasurable).2 hint
  have e : ∫ ω, F (c ω) (ε ω) ∂P = ∫ q, Function.uncurry F q ∂(P.map fun ω ↦ (c ω, ε ω)) :=
    (integral_map (hc.prodMk hε).aemeasurable hF.aestronglyMeasurable).symm
  have hin : ∀ v, ∫ q, F v q ∂(P.map ε) = ∫ ω', F v (ε ω') ∂P := fun v ↦
    integral_map hε.aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable
  have hG : StronglyMeasurable fun v ↦ ∫ ω', F v (ε ω') ∂P :=
    StronglyMeasurable.integral_prod_right (f := fun v ω' ↦ F v (ε ω'))
      (hF.comp (measurable_fst.prodMk (hε.comp measurable_snd))).stronglyMeasurable
  rw [e, hmap, integral_prod _ hint']
  simp only [Function.uncurry_apply_pair, hin]
  exact integral_map hc.aemeasurable hG.aestronglyMeasurable

/-- The selection indicator takes the values `0` and `1`. -/
theorem hka_sel_mem (t : ℝ) : hkaSel t = 0 ∨ hkaSel t = 1 := by
  unfold hkaSel; split_ifs <;> simp

/-- The selection indicator is measurable. -/
theorem hka_sel_measurable : Measurable hkaSel :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The two conditional moments of Heckman's model given the regressors: `E[A + B·S + C·Se] = A +
BΦ(a) + Cσ₂₁φ(a)` with `S = 1{a + u > 0}` (`E[S] = Φ(a)`, `E[Se] = σ₂₁φ(a)` by `sel_h1_normal`). -/
theorem hka_inner {P : Measure Ω} {e u : Ω → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (a A B C : ℝ) :
    ∫ ω, (A + B * hkaSel (a + u ω) + C * (hkaSel (a + u ω) * e ω)) ∂P =
      A + B * normCDF a + C * (cov[e, u; P] * normPDF a) := by
  have hP := hJ.isProbabilityMeasure
  set S := u ⁻¹' Set.Ioi (-a) with hSdef
  have hS : MeasurableSet S := hum measurableSet_Ioi
  have hsel : ∀ ω, hkaSel (a + u ω) = S.indicator 1 ω := fun ω ↦ by
    by_cases h : 0 < a + u ω
    · rw [Set.indicator_of_mem (show ω ∈ S by
        simp only [hSdef, Set.mem_preimage, Set.mem_Ioi]; linarith)]
      simp [hkaSel, h]
    · rw [Set.indicator_of_notMem (show ω ∉ S by
        simp only [hSdef, Set.mem_preimage, Set.mem_Ioi]; linarith)]
      simp [hkaSel, h]
  have hsele : ∀ ω, hkaSel (a + u ω) * e ω = S.indicator e ω := fun ω ↦ by
    rw [hsel]
    by_cases h : ω ∈ S
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  have hei : Integrable e P := hJ.snd.integrable
  have i1 : Integrable (fun ω ↦ hkaSel (a + u ω)) P := by
    simp only [hsel]; exact (integrable_const (1 : ℝ)).indicator hS
  have i2 : Integrable (fun ω ↦ hkaSel (a + u ω) * e ω) P := by
    simp only [hsele]; exact hei.indicator hS
  rw [integral_add (f := fun ω ↦ A + B * hkaSel (a + u ω))
    (g := fun ω ↦ C * (hkaSel (a + u ω) * e ω)) ((integrable_const A).add (i1.const_mul B))
    (i2.const_mul C), integral_add (f := fun _ ↦ A) (g := fun ω ↦ B * hkaSel (a + u ω))
    (integrable_const A) (i1.const_mul B), integral_const_mul, integral_const_mul,
    integral_const]
  simp only [hsele]
  simp only [hsel, integral_indicator hS, probReal_univ, one_smul]
  have hPS : P.real S = normCDF a := by
    rw [hSdef, ← map_measureReal_apply hum measurableSet_Ioi, hu.map_eq, ← Set.compl_Iic,
      probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, ← normCDF, ncdf_neg]
    ring
  have h1 : ∫ ω in S, (1 : Ω → ℝ) ω ∂P = normCDF a := by
    simp [hPS]
  -- `∫_S e = P(S) E[e | S] = Φ(a) σ₂₁ λ(a)`
  have hcond := sel_h1_normal hJ hu hum hem he0 a
  rw [selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
  have hPA : P S ≠ 0 := by
    rw [hSdef, ← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  have hPr : P.real S ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top P S⟩
  have hinv : (P S)⁻¹.toReal = (P.real S)⁻¹ := by rw [ENNReal.toReal_inv, measureReal_def]
  rw [hinv, hPS] at hcond
  have hp := ncdf_pos a
  have h2 : ∫ ω in S, e ω ∂P = cov[e, u; P] * normPDF a := by
    field_simp at hcond
    rw [hcond, millsLower]
    field_simp
  rw [h1, h2]

/-- **Hansen, §27.10**, p. 863: the observation generated by Heckman's model, `w = (S, S(x'β₀ + e),
x, z)` with `S = 1{z'γ₀ + u > 0}`, from regressors `c = (x, z)` and errors `q = (u, e)`. -/
noncomputable def hkaObs {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (c : (Fin k → ℝ) × (Fin l → ℝ)) (q : ℝ × ℝ) : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ) :=
  (hkaSel (c.2 ⬝ᵥ γ₀ + q.1), hkaSel (c.2 ⬝ᵥ γ₀ + q.1) * (c.1 ⬝ᵥ β₀ + q.2), c.1, c.2)

/-- The observation map is measurable. -/
theorem hka_obs_measurable {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Measurable (Function.uncurry (hkaObs γ₀ β₀)) := by
  have hs : Measurable fun p : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦
      hkaSel (p.1.2 ⬝ᵥ γ₀ + p.2.1) :=
    hka_sel_measurable.comp (Continuous.measurable (by fun_prop))
  have hd : Measurable fun p : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ p.1.1 ⬝ᵥ β₀ + p.2.2 :=
    Continuous.measurable (by fun_prop)
  exact hs.prodMk ((hs.mul hd).prodMk (measurable_fst.fst.prodMk measurable_fst.snd))

/-- Conditional expectations given `(x, z)`: if `F(c, q) = A(c) + B(c)S + C(c)Se`, then `E F = E[A +
BΦ(z'γ₀) + Cσ₂₁φ(z'γ₀)]` (`hka_integral_indep` and `hka_inner`). -/
theorem hka_cond {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) (γ₀ : Fin l → ℝ)
    {F : (Fin k → ℝ) × (Fin l → ℝ) → ℝ × ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F (x ω, z ω) (u ω, e ω)) P)
    (A B C : (Fin k → ℝ) × (Fin l → ℝ) → ℝ)
    (hABC : ∀ c q, F c q = A c + B c * hkaSel (c.2 ⬝ᵥ γ₀ + q.1) +
      C c * (hkaSel (c.2 ⬝ᵥ γ₀ + q.1) * q.2)) :
    ∫ ω, F (x ω, z ω) (u ω, e ω) ∂P = ∫ ω, (A (x ω, z ω) + B (x ω, z ω) * normCDF (z ω ⬝ᵥ γ₀) +
      C (x ω, z ω) * (cov[e, u; P] * normPDF (z ω ⬝ᵥ γ₀))) ∂P := by
  rw [hka_integral_indep (c := fun ω ↦ (x ω, z ω)) (ε := fun ω ↦ (u ω, e ω))
    (hxm.prodMk hzm) (hum.prodMk hem) hind.symm hF hint]
  congr 1
  funext ω
  simp only [hABC]
  exact hka_inner hJ hu hum hem he0 _ _ _ _

/-! ### Bounds: the moments and their derivatives are dominated by `K(θ)R(w)²` -/

/-- The envelope `R(w) = (1 + |s|)(1 + Σ|zᵢ| + Σ|xⱼ| + |y|)`. -/
noncomputable def hkaEnv {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) : ℝ :=
  (1 + |w.1|) * (1 + ∑ i, |w.2.2.2 i| + ∑ j, |w.2.2.1 j| + |w.2.1|)

/-- The constant `K(θ) = 3(1 + Σ|θᵢ|)³` of the dominating function `K(θ)R(w)²`. -/
noncomputable def hkaK {n : ℕ} (θ : Fin n → ℝ) : ℝ := 3 * (1 + ∑ i, |θ i|) ^ 3

/-- `|v'h| ≤ M Σ|hᵢ|` when every `|vᵢ| ≤ M`. -/
theorem hka_dot_abs_le {n : ℕ} {v : Fin n → ℝ} {M : ℝ} (hv : ∀ i, |v i| ≤ M)
    (h : Fin n → ℝ) : |v ⬝ᵥ h| ≤ M * ∑ i, |h i| := by
  calc |v ⬝ᵥ h| ≤ ∑ i, |v i * h i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * |h i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
    _ = M * ∑ i, |h i| := by rw [Finset.mul_sum]

/-- `Σ|γᵢ| ≤ Σ|θᵢ|` and `Σ|bⱼ| ≤ Σ|θᵢ|`. -/
theorem hka_sum_le {k l : ℕ} (θ : Fin (l + (k + 1)) → ℝ) :
    ∑ i, |hkaGam θ i| ≤ ∑ i, |θ i| ∧ ∑ j, |hkaB θ j| ≤ ∑ i, |θ i| := by
  rw [Fin.sum_univ_add]
  have h1 : 0 ≤ ∑ i : Fin l, |θ (Fin.castAdd (k + 1) i)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ j : Fin (k + 1), |θ (Fin.natAdd l j)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  simp only [hkaGam, hkaB]
  constructor <;> linarith

/-- Each regressor, `|y|` and `1` are at most `R₀ = 1 + Σ|zᵢ| + Σ|xⱼ| + |y|`. -/
theorem hka_R0 {k l : ℕ} (y : ℝ) (x : Fin k → ℝ) (z : Fin l → ℝ) :
    1 ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y| ∧
    (∀ i, |z i| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ∧
    (∀ j, |x j| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ∧
    |y| ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |y| := by
  have hz : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy := abs_nonneg y
  refine ⟨by linarith, fun i ↦ ?_, fun j ↦ ?_, by linarith⟩
  · have := Finset.single_le_sum (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)
    linarith
  · have := Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    linarith

/-- `|(z', 0)ₘ| ≤ M` when every `|zᵢ| ≤ M`. -/
theorem hka_zv_abs_le {k l : ℕ} (z : Fin l → ℝ) {M : ℝ} (hM : 0 ≤ M) (hz : ∀ i, |z i| ≤ M)
    (m : Fin (l + (k + 1))) : |hkaZv (k := k) z m| ≤ M := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simpa [hkaZv] using hz i
  · simpa [hkaZv] using hM

/-- `|(0, v')ₘ| ≤ M` when every `|vⱼ| ≤ M`. -/
theorem hka_pad_abs_le {k l : ℕ} (v : Fin (k + 1) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, |v j| ≤ M) (m : Fin (l + (k + 1))) : |hkaPad (l := l) v m| ≤ M := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simpa [hkaPad] using hM
  · simpa [hkaPad] using hv j

/-- `0 < λ(t) ≤ 1 + M` when `|t| ≤ M` (F3 `mills_lower_le`). -/
theorem hka_mills_le {t M : ℝ} (h : |t| ≤ M) : 0 < millsLower t ∧ millsLower t ≤ 1 + M :=
  ⟨ncdf_millsLower_pos t, (mills_lower_le t).trans (by linarith)⟩

/-- `|W(γ)ⱼ| ≤ (1 + L)R₀` when `|z'γ| ≤ LR₀`. -/
theorem hka_W_le {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) {R0 L : ℝ} (hR0 : 1 ≤ R0)
    (hL : 0 ≤ L) (hx : ∀ j, |x j| ≤ R0) (ha : |z ⬝ᵥ γ| ≤ L * R0) (j : Fin (k + 1)) :
    |heckitW x z γ j| ≤ (1 + L) * R0 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [heckitW, Fin.snoc_last]
    obtain ⟨h1, h2⟩ := hka_mills_le ha
    rw [abs_of_pos h1]
    nlinarith
  | cast j =>
    simp only [heckitW, Fin.snoc_castSucc]
    nlinarith [hx j]

/-- The residual bound `|y − W(γ)'b| ≤ (1 + L)²R₀`. -/
theorem hka_res_le {k l : ℕ} (y : ℝ) (x : Fin k → ℝ) (z γ : Fin l → ℝ) (b : Fin (k + 1) → ℝ)
    {R0 L : ℝ} (hR0 : 1 ≤ R0) (hL : 0 ≤ L) (hx : ∀ j, |x j| ≤ R0) (hy : |y| ≤ R0)
    (ha : |z ⬝ᵥ γ| ≤ L * R0) (hb : ∑ j, |b j| ≤ L) :
    |y - heckitW x z γ ⬝ᵥ b| ≤ (1 + L) ^ 2 * R0 := by
  have h1 := hka_dot_abs_le (hka_W_le x z γ hR0 hL hx ha) b
  have h2 : (1 + L) * R0 * ∑ j, |b j| ≤ (1 + L) * R0 * L :=
    mul_le_mul_of_nonneg_left hb (by nlinarith)
  calc |y - heckitW x z γ ⬝ᵥ b| ≤ |y| + |heckitW x z γ ⬝ᵥ b| := abs_sub _ _
    _ ≤ R0 + (1 + L) * R0 * L := by linarith
    _ ≤ (1 + L) ^ 2 * R0 := by nlinarith

/-- The bound for a probit score component. -/
theorem hka_probit_le {s zi a R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hz : |zi| ≤ R0)
    (ha : |a| ≤ L * R0) :
    |zi * (s * millsLower a - (1 - s) * millsLower (-a))| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  obtain ⟨p1, p2⟩ := hka_mills_le ha
  obtain ⟨q1, q2⟩ := hka_mills_le (show |-a| ≤ L * R0 by rwa [abs_neg])
  have e1 : millsLower a ≤ (1 + L) * R0 := by linarith
  have e2 : millsLower (-a) ≤ (1 + L) * R0 := by linarith
  have h1s : |1 - s| ≤ 1 + |s| := (abs_sub _ _).trans (by rw [abs_one])
  have hm : |s * millsLower a - (1 - s) * millsLower (-a)| ≤ (1 + 2 * |s|) * ((1 + L) * R0) := by
    calc _ ≤ |s * millsLower a| + |(1 - s) * millsLower (-a)| := abs_sub _ _
      _ = |s| * millsLower a + |1 - s| * millsLower (-a) := by
          rw [abs_mul, abs_mul, abs_of_pos p1, abs_of_pos q1]
      _ ≤ |s| * ((1 + L) * R0) + (1 + |s|) * ((1 + L) * R0) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hS) (mul_le_mul h1s e2 q1.le (by linarith))
      _ = (1 + 2 * |s|) * ((1 + L) * R0) := by ring
  have hL3 : 1 + L ≤ (1 + L) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hc : 1 + 2 * |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul]
  calc |zi| * |s * millsLower a - (1 - s) * millsLower (-a)|
      ≤ R0 * ((1 + 2 * |s|) * ((1 + L) * R0)) := mul_le_mul hz hm (abs_nonneg _) (by linarith)
    _ = (1 + 2 * |s|) * (1 + L) * R0 ^ 2 := by ring
    _ ≤ (3 * (1 + |s|) ^ 2) * (1 + L) ^ 3 * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc hL3 (by linarith) (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- The bound for a least squares moment component. -/
theorem hka_ls_le {s Wj r R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hW : |Wj| ≤ (1 + L) * R0)
    (hr : |r| ≤ (1 + L) ^ 2 * R0) :
    |s * Wj * r| ≤ 3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have hc : |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul, abs_mul]
  calc |s| * |Wj| * |r| ≤ |s| * ((1 + L) * R0) * ((1 + L) ^ 2 * R0) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hW hS) hr (abs_nonneg _) (by positivity)
    _ = |s| * (1 + L) ^ 3 * R0 ^ 2 := by ring
    _ ≤ (3 * (1 + |s|) ^ 2) * (1 + L) ^ 3 * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- **Dominance of the moments**: `|g(w; θ)ᵢ| ≤ K(θ)R(w)²`. -/
theorem hka_G_abs_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    |hkaG w θ i| ≤ hkaK θ * hkaEnv w ^ 2 := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, hy⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |θ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hgL, hbL⟩ := hka_sum_le θ
  have ha : |z ⬝ᵥ hkaGam θ| ≤ (∑ i, |θ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    have := hka_dot_abs_le hz (hkaGam θ)
    have := mul_le_mul_of_nonneg_left hgL (by linarith : (0 : ℝ) ≤ 1 + ∑ i, |z i| +
      ∑ j, |x j| + |y|)
    linarith
  have hKE : hkaK θ * hkaEnv (s, y, x, z) ^ 2 = 3 * (1 + ∑ i, |θ i|) ^ 3 *
      ((1 + |s|) ^ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ^ 2) := by
    simp only [hkaK, hkaEnv]
    ring
  rw [hKE]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaG, Fin.append_left, hkaProbit]
    exact hka_probit_le hR1 hL (hz i) ha
  · simp only [hkaG, Fin.append_right, hkaLS]
    exact hka_ls_le hR1 hL (hka_W_le x z (hkaGam θ) hR1 hL hx ha j)
      (hka_res_le y x z (hkaGam θ) (hkaB θ) hR1 hL hx hy ha hbL)

/-- The bound for a probit Jacobian entry. -/
theorem hka_rowP_le {s zi a zm R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (hz : |zi| ≤ R0)
    (hzm : |zm| ≤ R0) :
    |zi * (s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)) * zm| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have h1s : |1 - s| ≤ 1 + |s| := (abs_sub _ _).trans (by rw [abs_one])
  have d1 := tan_abs_millsLowerDeriv_le a
  have d2 := tan_abs_millsLowerDeriv_le (-a)
  have hm : |s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)| ≤ 1 + 2 * |s| := by
    calc _ ≤ |s * millsLowerDeriv a| + |(1 - s) * millsLowerDeriv (-a)| := abs_add_le _ _
      _ = |s| * |millsLowerDeriv a| + |1 - s| * |millsLowerDeriv (-a)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |s| * 1 + (1 + |s|) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left d1 hS) (mul_le_mul h1s d2 (abs_nonneg _)
            (by linarith))
      _ = 1 + 2 * |s| := by ring
  have hL3 : 1 ≤ (1 + L) ^ 3 := one_le_pow₀ (by linarith)
  have hc : 1 + 2 * |s| ≤ 3 * (1 + |s|) ^ 2 := by nlinarith
  rw [abs_mul, abs_mul]
  calc |zi| * |s * millsLowerDeriv a + (1 - s) * millsLowerDeriv (-a)| * |zm|
      ≤ R0 * (1 + 2 * |s|) * R0 :=
        mul_le_mul (mul_le_mul hz hm (abs_nonneg _) (by linarith)) hzm (abs_nonneg _)
          (by positivity)
    _ = 1 * (1 + 2 * |s|) * R0 ^ 2 := by ring
    _ ≤ (1 + L) ^ 3 * (3 * (1 + |s|) ^ 2) * R0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hL3 hc (by positivity) (by positivity))
          (sq_nonneg R0)
    _ = _ := by ring

/-- The bound for a least squares Jacobian entry. -/
theorem hka_rowL_le {s e d Wj bl r zm pm R0 L : ℝ} (hR : 1 ≤ R0) (hL : 0 ≤ L) (he : |e| ≤ 1)
    (hd : |d| ≤ 1) (hW : |Wj| ≤ (1 + L) * R0) (hbl : |bl| ≤ L) (hr : |r| ≤ (1 + L) ^ 2 * R0)
    (hzm : |zm| ≤ R0) (hpm : |pm| ≤ (1 + L) * R0) :
    |s * (e * d * r - Wj * bl * d) * zm - (s * Wj) * pm| ≤
      3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) := by
  have hS := abs_nonneg s
  have hR0 : 0 ≤ R0 := by linarith
  have hLR : 0 ≤ (1 + L) * R0 := by positivity
  have t1 : |e * d * r| ≤ (1 + L) ^ 2 * R0 := by
    rw [abs_mul, abs_mul]
    calc |e| * |d| * |r| ≤ 1 * 1 * ((1 + L) ^ 2 * R0) :=
          mul_le_mul (mul_le_mul he hd (abs_nonneg _) zero_le_one) hr (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have t2 : |Wj * bl * d| ≤ (1 + L) ^ 2 * R0 := by
    rw [abs_mul, abs_mul]
    calc |Wj| * |bl| * |d| ≤ ((1 + L) * R0) * (1 + L) * 1 :=
          mul_le_mul (mul_le_mul hW (by linarith) (abs_nonneg _) hLR) hd (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have t3 : |e * d * r - Wj * bl * d| ≤ 2 * ((1 + L) ^ 2 * R0) :=
    (abs_sub _ _).trans (by linarith)
  have t4 : |s * (e * d * r - Wj * bl * d) * zm| ≤ |s| * (2 * ((1 + L) ^ 2 * R0)) * R0 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left t3 hS) hzm (abs_nonneg _) (by positivity)
  have t5 : |(s * Wj) * pm| ≤ |s| * ((1 + L) * R0) * ((1 + L) * R0) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hW hS) hpm (abs_nonneg _) (by positivity)
  have hL3 : (1 + L) ^ 2 ≤ (1 + L) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hc : |s| ≤ (1 + |s|) ^ 2 := by nlinarith
  calc _ ≤ |s * (e * d * r - Wj * bl * d) * zm| + |(s * Wj) * pm| := abs_sub _ _
    _ ≤ |s| * (2 * ((1 + L) ^ 2 * R0)) * R0 + |s| * ((1 + L) * R0) * ((1 + L) * R0) :=
        add_le_add t4 t5
    _ = 3 * (1 + L) ^ 2 * (|s| * R0 ^ 2) := by ring
    _ ≤ 3 * (1 + L) ^ 3 * ((1 + |s|) ^ 2 * R0 ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hc (sq_nonneg R0))
          (by positivity) (by positivity)

/-- **Dominance of the Jacobian**: `|∂gᵢ(w; θ)/∂θₘ| ≤ K(θ)R(w)²`. -/
theorem hka_row_abs_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    |hkaRow w θ i m| ≤ hkaK θ * hkaEnv w ^ 2 := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, hy⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |θ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨hgL, hbL⟩ := hka_sum_le θ
  have ha : |z ⬝ᵥ hkaGam θ| ≤ (∑ i, |θ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    have := hka_dot_abs_le hz (hkaGam θ)
    have := mul_le_mul_of_nonneg_left hgL (by linarith : (0 : ℝ) ≤ 1 + ∑ i, |z i| +
      ∑ j, |x j| + |y|)
    linarith
  have hKE : hkaK θ * hkaEnv (s, y, x, z) ^ 2 = 3 * (1 + ∑ i, |θ i|) ^ 3 *
      ((1 + |s|) ^ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ^ 2) := by
    simp only [hkaK, hkaEnv]
    ring
  have hzm := hka_zv_abs_le (k := k) z (by linarith) hz m
  rw [hKE]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaRow, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact hka_rowP_le hR1 hL (hz i) hzm
  · simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hW := hka_W_le x z (hkaGam θ) hR1 hL hx ha
    have hbl : |hkaB θ (Fin.last k)| ≤ ∑ i, |θ i| :=
      (Finset.single_le_sum (f := fun j ↦ |hkaB θ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)).trans hbL
    exact hka_rowL_le hR1 hL (tan_ev_abs_le j) (tan_abs_millsLowerDeriv_le _) (hW j) hbl
      (hka_res_le y x z (hkaGam θ) (hkaB θ) hR1 hL hx hy ha hbL) hzm
      (hka_pad_abs_le _ (by positivity) hW m)

/-! ### Continuity and measurability -/

/-- `θ ↦ γ` is continuous. -/
theorem hka_gam_continuous {k l : ℕ} :
    Continuous (hkaGam : (Fin (l + (k + 1)) → ℝ) → Fin l → ℝ) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- `θ ↦ b` is continuous. -/
theorem hka_b_continuous {k l : ℕ} :
    Continuous (hkaB : (Fin (l + (k + 1)) → ℝ) → Fin (k + 1) → ℝ) :=
  continuous_pi fun _ ↦ continuous_apply _

/-- `z ↦ (z', 0)'` is continuous. -/
theorem hka_zv_continuous {k l : ℕ} :
    Continuous (hkaZv (k := k) : (Fin l → ℝ) → Fin (l + (k + 1)) → ℝ) := by
  refine continuous_pi fun m ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp only [hkaZv, Fin.append_left]; exact continuous_apply i
  · simp only [hkaZv, Fin.append_right]; exact continuous_const

/-- `v ↦ (0, v')'` is continuous. -/
theorem hka_pad_continuous {k l : ℕ} :
    Continuous (hkaPad (l := l) : (Fin (k + 1) → ℝ) → Fin (l + (k + 1)) → ℝ) := by
  refine continuous_pi fun m ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp only [hkaPad, Fin.append_left]; exact continuous_const
  · simp only [hkaPad, Fin.append_right]; exact continuous_apply j

/-- The generated regressor `W(γ) = (x', λ(z'γ))'` is jointly continuous. -/
theorem hka_heckitW_continuous {k l : ℕ} {X : Type*} [TopologicalSpace X] {fx : X → Fin k → ℝ}
    {fz fγ : X → Fin l → ℝ} (hx : Continuous fx) (hz : Continuous fz) (hγ : Continuous fγ) :
    Continuous fun p ↦ heckitW (fx p) (fz p) (fγ p) := by
  have hm := tan_millsLower_continuous
  have hxv := tan_xv_continuous (k := k)
  simp only [hka_heckitW_eq]
  fun_prop

/-- The stacked moment is jointly continuous in the observation and the parameter. -/
theorem hka_G_continuous {k l : ℕ} (i : Fin (l + (k + 1))) :
    Continuous fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦
      hkaG p.1 p.2 i := by
  have hm := tan_millsLower_continuous
  have hg := hka_gam_continuous (k := k) (l := l)
  have hb := hka_b_continuous (k := k) (l := l)
  have hW' := hka_heckitW_continuous
    (fx := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦ p.1.2.2.1)
    (fz := fun p ↦ p.1.2.2.2) (fγ := fun p ↦ hkaGam p.2) (by fun_prop) (by fun_prop)
    (hg.comp continuous_snd)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaG, Fin.append_left, hkaProbit]
    fun_prop
  · simp only [hkaG, Fin.append_right, hkaLS]
    fun_prop

/-- The Jacobian entries are jointly continuous in the observation and the parameter. -/
theorem hka_row_continuous {k l : ℕ} (i m : Fin (l + (k + 1))) :
    Continuous fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦
      hkaRow p.1 p.2 i m := by
  have hm := tan_millsLowerDeriv_continuous
  have hg := hka_gam_continuous (k := k) (l := l)
  have hb := hka_b_continuous (k := k) (l := l)
  have hz := hka_zv_continuous (k := k) (l := l)
  have hp := hka_pad_continuous (k := k) (l := l)
  have hW' := hka_heckitW_continuous
    (fx := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) × (Fin (l + (k + 1)) → ℝ) ↦ p.1.2.2.1)
    (fz := fun p ↦ p.1.2.2.2) (fγ := fun p ↦ hkaGam p.2) (by fun_prop) (by fun_prop)
    (hg.comp continuous_snd)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
  · simp only [hkaRow, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

/-- The envelope is continuous. -/
theorem hka_env_continuous {k l : ℕ} :
    Continuous (hkaEnv : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ) → ℝ) := by
  unfold hkaEnv
  fun_prop

/-- The observation `W₀` is measurable. -/
theorem hka_obs_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Measurable fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω) :=
  (hka_obs_measurable γ₀ β₀).comp ((hxm.prodMk hzm).prodMk (hum.prodMk hem))

/-- The envelope is nonnegative. -/
theorem hka_env_nonneg {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) : 0 ≤ hkaEnv w := by
  unfold hkaEnv; positivity

/-- At an observation of the model `R(w) ≤ 2(1 + Σ|zᵢ| + Σ|xⱼ| + |x'β₀| + |e|)` (`S ∈ {0, 1}`). -/
theorem hka_env_obs_le {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (x : Fin k → ℝ)
    (z : Fin l → ℝ) (u e : ℝ) :
    hkaEnv (hkaObs γ₀ β₀ (x, z) (u, e)) ≤
      2 * (1 + ∑ i, |z i| + ∑ j, |x j| + (|x ⬝ᵥ β₀| + |e|)) := by
  have hS0 : 0 ≤ hkaSel (z ⬝ᵥ γ₀ + u) := by
    rcases hka_sel_mem (z ⬝ᵥ γ₀ + u) with h | h <;> simp [h]
  have hS1 : hkaSel (z ⬝ᵥ γ₀ + u) ≤ 1 := by
    rcases hka_sel_mem (z ⬝ᵥ γ₀ + u) with h | h <;> simp [h]
  have hz : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ ∑ j, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hy : |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)| ≤ |x ⬝ᵥ β₀| + |e| := by
    rw [abs_mul, abs_of_nonneg hS0]
    calc hkaSel (z ⬝ᵥ γ₀ + u) * |x ⬝ᵥ β₀ + e| ≤ 1 * |x ⬝ᵥ β₀ + e| :=
          mul_le_mul_of_nonneg_right hS1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact abs_add_le _ _
  have e1 : hkaEnv (hkaObs γ₀ β₀ (x, z) (u, e)) = (1 + hkaSel (z ⬝ᵥ γ₀ + u)) *
      (1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)|) := by
    simp only [hkaEnv, hkaObs, abs_of_nonneg hS0]
  rw [e1]
  have h2 : 0 ≤ 1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)| := by
    positivity
  calc _ ≤ 2 * (1 + ∑ i, |z i| + ∑ j, |x j| + |hkaSel (z ⬝ᵥ γ₀ + u) * (x ⬝ᵥ β₀ + e)|) :=
        mul_le_mul_of_nonneg_right (by linarith) h2
    _ ≤ _ := by linarith

/-- `R(W₀)` has four moments when `x` and `z` do (and `e` is Gaussian). -/
theorem hka_env_memLp {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u) (hem : Measurable e)
    (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    MemLp (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) 4 P := by
  have hd : MemLp (fun ω ↦ x ω ⬝ᵥ β₀) 4 P := by
    have h : (fun ω ↦ x ω ⬝ᵥ β₀) = fun ω ↦ ∑ j, x ω j * β₀ j := by
      funext ω; simp only [dotProduct]
    rw [h]
    exact memLp_finsetSum _ fun j _ ↦ (hx4 j).mul_const (β₀ j)
  have hZ : MemLp (fun ω ↦ ∑ i, |z ω i|) 4 P := memLp_finsetSum _ fun i _ ↦ (hz4 i).abs
  have hX : MemLp (fun ω ↦ ∑ j, |x ω j|) 4 P := memLp_finsetSum _ fun j _ ↦ (hx4 j).abs
  have h1 : MemLp (fun ω ↦ 1 + ∑ i, |z ω i|) 4 P := (memLp_const (1 : ℝ)).add hZ
  have h2 : MemLp (fun ω ↦ 1 + ∑ i, |z ω i| + ∑ j, |x ω j|) 4 P := h1.add hX
  have h3 : MemLp (fun ω ↦ |x ω ⬝ᵥ β₀| + |e ω|) 4 P := hd.abs.add he4.abs
  have hG : MemLp (fun ω ↦ 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + (|x ω ⬝ᵥ β₀| + |e ω|)) 4 P :=
    h2.add h3
  have hm : Measurable fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) :=
    hka_env_continuous.measurable.comp (hka_obs_meas hum hem hxm hzm γ₀ β₀)
  refine (hG.const_mul 2).mono hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 := hka_env_obs_le γ₀ β₀ (x ω) (z ω) (u ω) (e ω)
  have h0 := hka_env_nonneg (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
  have h3 : 0 ≤ 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + (|x ω ⬝ᵥ β₀| + |e ω|) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
  exact h1

/-- `R(W₀)²` and `R(W₀)⁴` are integrable. -/
theorem hka_env_pow_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) :
    Integrable (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) P ∧
      Integrable (fun ω ↦ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 4) P := by
  have h := hka_env_memLp hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
  have hpos : ∀ ω, 0 ≤ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) := fun ω ↦
    hka_env_nonneg _
  refine ⟨(h.mono_exponent (by norm_num)).integrable_sq, ?_⟩
  refine (h.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hpos ω)]

/-- Anything bounded by `K·R(W₀)²` is integrable. -/
theorem hka_dom_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (K : ℝ)
    (hb : ∀ ω, |f ω| ≤ K * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) :
    Integrable f P :=
  (((hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1).const_mul K).mono' hf
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

/-! ### The population moments and identification -/

/-- The conditional mean of the probit score factor: `E[sλ(a) − (1 − s)λ(−a) | x, z] = h(a, a₀) =
(λ(a) + λ(−a))Φ(a₀) − λ(−a)`, `a₀ = z'γ₀`. -/
noncomputable def hkaH (a a₀ : ℝ) : ℝ :=
  (millsLower a + millsLower (-a)) * normCDF a₀ - millsLower (-a)

/-- `h(a, a) = 0` (`λ(a)Φ(a) = φ(a) = λ(−a)Φ(−a)`): the probit score has conditional mean zero at
the truth. -/
theorem hka_H_self (a : ℝ) : hkaH a a = 0 := by
  have h1 := ncdf_pos a
  have h2 := ncdf_pos (-a)
  have e : normCDF a = 1 - normCDF (-a) := by rw [ncdf_neg]; ring
  simp only [hkaH, millsLower]
  rw [ncdf_pdf_neg]
  field_simp
  rw [e]
  ring

/-- `h(a, a₀) = (λ(a) + λ(−a))(Φ(a₀) − Φ(a))`. -/
theorem hka_H_eq (a a₀ : ℝ) :
    hkaH a a₀ = (millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a) := by
  have h := hka_H_self a
  simp only [hkaH] at h ⊢
  linarith

/-- `(a₀ − a)h(a, a₀) ≥ 0`, with equality only at `a = a₀`. -/
theorem hka_H_sign (a a₀ : ℝ) : 0 ≤ (a₀ - a) * hkaH a a₀ ∧
    ((a₀ - a) * hkaH a a₀ = 0 → a = a₀) := by
  rw [hka_H_eq]
  have hc : 0 < millsLower a + millsLower (-a) :=
    add_pos (ncdf_millsLower_pos a) (ncdf_millsLower_pos (-a))
  rcases lt_trichotomy a a₀ with h | h | h
  · have hp : 0 < normCDF a₀ - normCDF a := sub_pos.2 (ncdf_strictMono h)
    have : 0 < (a₀ - a) * ((millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a)) :=
      mul_pos (sub_pos.2 h) (mul_pos hc hp)
    exact ⟨this.le, fun h0 ↦ absurd h0 this.ne'⟩
  · subst h; simp
  · have hp : normCDF a₀ - normCDF a < 0 := sub_neg.2 (ncdf_strictMono h)
    have : 0 < (a₀ - a) * ((millsLower a + millsLower (-a)) * (normCDF a₀ - normCDF a)) :=
      mul_pos_of_neg_of_neg (sub_neg.2 h) (mul_neg_of_pos_of_neg hc hp)
    exact ⟨this.le, fun h0 ↦ absurd h0 this.ne'⟩

/-- `γ(Fin.append γ b) = γ`. -/
theorem hka_gam_append {k l : ℕ} (g : Fin l → ℝ) (b : Fin (k + 1) → ℝ) :
    hkaGam (Fin.append g b) = g := by
  funext i; simp [hkaGam]

/-- `b(Fin.append γ b) = b`. -/
theorem hka_b_append {k l : ℕ} (g : Fin l → ℝ) (b : Fin (k + 1) → ℝ) :
    hkaB (Fin.append g b) = b := by
  funext j; simp [hkaB]

/-- `θ = (γ(θ)', b(θ)')'`. -/
theorem hka_append_gam_b {k l : ℕ} (θ : Fin (l + (k + 1)) → ℝ) :
    Fin.append (hkaGam θ) (hkaB θ) = θ := by
  funext m
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp [hkaGam]
  · simp [hkaB]

/-- The moment at the observation is measurable. -/
theorem hka_G_data_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i : Fin (l + (k + 1))) :
    Measurable fun ω ↦ hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ i :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i)
    (f := fun ω ↦ (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω), θ)) (hka_G_continuous i).measurable
    ((hka_obs_meas hum hem hxm hzm γ₀ β₀).prodMk measurable_const)

/-- The Jacobian entry at the observation is measurable. -/
theorem hka_row_data_meas {k l : ℕ} {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hum : Measurable u) (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    Measurable fun ω ↦ hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ i m :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaRow p.1 p.2 i m)
    (f := fun ω ↦ (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω), θ)) (hka_row_continuous i m).measurable
    ((hka_obs_meas hum hem hxm hzm γ₀ β₀).prodMk measurable_const)

/-- The moment is a measurable function of `(regressors, errors)`. -/
theorem hka_G_unc_meas {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ)
    (i : Fin (l + (k + 1))) :
    Measurable (Function.uncurry fun c q ↦ hkaG (hkaObs γ₀ β₀ c q) θ i) :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i)
    (f := fun cq : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ (hkaObs γ₀ β₀ cq.1 cq.2, θ))
    (hka_G_continuous i).measurable ((hka_obs_measurable γ₀ β₀).prodMk measurable_const)

/-- The Jacobian entry is a measurable function of `(regressors, errors)`. -/
theorem hka_row_unc_meas {k l : ℕ} (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    Measurable (Function.uncurry fun c q ↦ hkaRow (hkaObs γ₀ β₀ c q) θ i m) :=
  Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
    (Fin (l + (k + 1)) → ℝ) ↦ hkaRow p.1 p.2 i m)
    (f := fun cq : ((Fin k → ℝ) × (Fin l → ℝ)) × (ℝ × ℝ) ↦ (hkaObs γ₀ β₀ cq.1 cq.2, θ))
    (hka_row_continuous i m).measurable ((hka_obs_measurable γ₀ β₀).prodMk measurable_const)

/-- **Hansen, §27.10**: the population probit moment `E[g_probit(θ)ᵢ] = E[zᵢh(z'γ, z'γ₀)]` (`E[S |
x, z] = Φ(z'γ₀)`). -/
theorem hka_mom_probit {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (θ : Fin (l + (k + 1)) → ℝ) (i : Fin l) :
    ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ (Fin.castAdd (k + 1) i) ∂P =
      ∫ ω, z ω i * hkaH (z ω ⬝ᵥ hkaGam θ) (z ω ⬝ᵥ γ₀) ∂P := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_G_data_meas hum hem hxm hzm γ₀ β₀ θ (Fin.castAdd (k + 1) i)).aestronglyMeasurable
    (hkaK θ) fun ω ↦ hka_G_abs_le _ θ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_G_unc_meas γ₀ β₀ θ _) hint
    (fun c ↦ -(c.2 i * millsLower (-(c.2 ⬝ᵥ hkaGam θ))))
    (fun c ↦ c.2 i * (millsLower (c.2 ⬝ᵥ hkaGam θ) + millsLower (-(c.2 ⬝ᵥ hkaGam θ))))
    (fun _ ↦ 0) fun c q ↦ ?_]
  · congr 1
    funext ω
    simp only [hkaH]
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    rcases hka_sel_mem (zz ⬝ᵥ γ₀ + uu) with h | h <;>
      simp only [hkaG, Fin.append_left, hkaProbit, hkaObs, h] <;> ring

/-- **Hansen, §27.10**: at `γ = γ₀` the population least squares moment is `E[Φ(z'γ₀)Wⱼ W'(b₀ −
b)]`, `b₀ = (β₀', σ₂₁)'` (`E[Se | x, z] = σ₂₁φ(z'γ₀)`, Hansen's (27.7)). -/
theorem hka_mom_ls {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (b : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j) ∂P =
      ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        (heckitW (x ω) (z ω) γ₀ ⬝ᵥ (Fin.snoc β₀ (cov[e, u; P]) - b)) ∂P := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_G_data_meas hum hem hxm hzm γ₀ β₀ (Fin.append γ₀ b) (Fin.natAdd l j)).aestronglyMeasurable
    (hkaK (Fin.append γ₀ b)) fun ω ↦ hka_G_abs_le _ _ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_G_unc_meas γ₀ β₀ _ _) hint
    (fun _ ↦ 0)
    (fun c ↦ heckitW c.1 c.2 γ₀ j * (c.1 ⬝ᵥ β₀ - heckitW c.1 c.2 γ₀ ⬝ᵥ b))
    (fun c ↦ heckitW c.1 c.2 γ₀ j) fun c q ↦ ?_]
  · congr 1
    funext ω
    have hp := ncdf_pos (z ω ⬝ᵥ γ₀)
    rw [dotProduct_sub, heckitW_dot, millsLower]
    field_simp
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    rcases hka_sel_mem (zz ⬝ᵥ γ₀ + uu) with h | h <;>
      simp only [hkaG, Fin.append_right, hkaLS, hkaObs, h, hka_gam_append, hka_b_append] <;>
      ring

/-- **Hansen, §27.10**: the matrix `M = E[Φ(z'γ₀)W₀W₀'] = E[S W₀W₀']`, `W₀ = (x', λ(z'γ₀))'`, whose
nonsingularity identifies `b` (the second-step rank condition). -/
noncomputable def hkaM {k l : ℕ} (P : Measure Ω) (x : Ω → Fin k → ℝ) (z : Ω → Fin l → ℝ)
    (γ₀ : Fin l → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j m ↦ ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
    heckitW (x ω) (z ω) γ₀ m ∂P

/-- `|W(γ)ⱼ| ≤ (1 + Σ|γᵢ|)R(w)`. -/
theorem hka_W_env_le {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (γ : Fin l → ℝ)
    (j : Fin (k + 1)) : |heckitW w.2.2.1 w.2.2.2 γ j| ≤ (1 + ∑ i, |γ i|) * hkaEnv w := by
  obtain ⟨s, y, x, z⟩ := w
  obtain ⟨hR1, hz, hx, -⟩ := hka_R0 y x z
  have hL : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha : |z ⬝ᵥ γ| ≤ (∑ i, |γ i|) * (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) := by
    rw [mul_comm]; exact hka_dot_abs_le hz γ
  have h := hka_W_le x z γ hR1 hL hx ha j
  have hE : (1 + ∑ i, |z i| + ∑ j, |x j| + |y|) ≤ hkaEnv (s, y, x, z) := by
    simp only [hkaEnv]
    exact le_mul_of_one_le_left (by linarith) (by linarith [abs_nonneg s])
  exact h.trans (mul_le_mul_of_nonneg_left hE (by linarith))

/-- `Wⱼ(γ₀)` at the regressors is measurable. -/
theorem hka_W_data_meas {k l : ℕ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}
    (hxm : Measurable x) (hzm : Measurable z) (γ₀ : Fin l → ℝ) (j : Fin (k + 1)) :
    Measurable fun ω ↦ heckitW (x ω) (z ω) γ₀ j :=
  Measurable.comp (g := fun c : (Fin k → ℝ) × (Fin l → ℝ) ↦ heckitW c.1 c.2 γ₀ j)
    (f := fun ω ↦ (x ω, z ω)) ((continuous_apply j).comp (hka_heckitW_continuous
      continuous_fst continuous_snd continuous_const)).measurable (hxm.prodMk hzm)

/-- `Φ(z'γ₀)WⱼWₘ` is integrable. -/
theorem hka_WW_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (j m : Fin (k + 1)) :
    Integrable (fun ω ↦ normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
      heckitW (x ω) (z ω) γ₀ m) P := by
  have hΦ : Measurable fun ω ↦ normCDF (z ω ⬝ᵥ γ₀) :=
    ncdf_continuous.measurable.comp ((continuous_id.dotProduct continuous_const).measurable.comp
      hzm)
  refine hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    ((hΦ.mul (hka_W_data_meas hxm hzm γ₀ j)).mul
      (hka_W_data_meas hxm hzm γ₀ m)).aestronglyMeasurable
    ((1 + ∑ i, |γ₀ i|) ^ 2) fun ω ↦ ?_
  have h1 := hka_W_env_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) γ₀ j
  have h2 := hka_W_env_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) γ₀ m
  simp only [hkaObs] at h1 h2
  have hΦ1 : |normCDF (z ω ⬝ᵥ γ₀)| ≤ 1 := by
    rw [abs_of_pos (ncdf_pos _)]; exact (ncdf_lt_one _).le
  rw [abs_mul, abs_mul]
  calc |normCDF (z ω ⬝ᵥ γ₀)| * |heckitW (x ω) (z ω) γ₀ j| * |heckitW (x ω) (z ω) γ₀ m|
      ≤ 1 * ((1 + ∑ i, |γ₀ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) *
        ((1 + ∑ i, |γ₀ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))) :=
        mul_le_mul (mul_le_mul hΦ1 h1 (abs_nonneg _) zero_le_one) h2 (abs_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (by positivity) (hka_env_nonneg _)))
    _ = _ := by ring

/-- `(Md)ⱼ = E[Φ(z'γ₀)Wⱼ W'd]`. -/
theorem hka_M_mulVec {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (d : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (hkaM P x z γ₀).mulVec d j = ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
      (heckitW (x ω) (z ω) γ₀ ⬝ᵥ d) ∂P := by
  have hi := fun m ↦ ((hka_WW_integrable (u := u) (e := e) hum hem hxm hzm he4 hx4 hz4 γ₀ β₀ j
    m).mul_const (d m))
  calc (hkaM P x z γ₀).mulVec d j = ∑ m, (∫ ω, normCDF (z ω ⬝ᵥ γ₀) *
        heckitW (x ω) (z ω) γ₀ j * heckitW (x ω) (z ω) γ₀ m ∂P) * d m := rfl
    _ = ∑ m, ∫ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        heckitW (x ω) (z ω) γ₀ m * d m ∂P := by simp only [integral_mul_const]
    _ = ∫ ω, ∑ m, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j *
        heckitW (x ω) (z ω) γ₀ m * d m ∂P := (integral_finsetSum _ fun m _ ↦ hi m).symm
    _ = _ := by
        congr 1
        funext ω
        rw [show heckitW (x ω) (z ω) γ₀ ⬝ᵥ d = ∑ m, heckitW (x ω) (z ω) γ₀ m * d m from rfl,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- `|h(a, a₀)| ≤ 3(1 + |a|)`. -/
theorem hka_H_abs_le (a a₀ : ℝ) : |hkaH a a₀| ≤ 3 * (1 + |a|) := by
  have p1 := ncdf_millsLower_pos a
  have p2 := ncdf_millsLower_pos (-a)
  have q1 := mills_lower_le a
  have q2 := mills_lower_le (-a)
  rw [abs_neg] at q2
  have c0 := ncdf_pos a₀
  have c1 := ncdf_lt_one a₀
  simp only [hkaH]
  rw [abs_le]
  constructor <;> nlinarith

/-- `zᵢh(z'γ, z'γ₀)` is integrable. -/
theorem hka_zH_integrable {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {e u : Ω → ℝ} {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hum : Measurable u)
    (hem : Measurable e) (hxm : Measurable x) (hzm : Measurable z) (he4 : MemLp e 4 P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (γ : Fin l → ℝ) (i : Fin l) :
    Integrable (fun ω ↦ z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) P := by
  have hc : Continuous fun v : Fin l → ℝ ↦ v i * hkaH (v ⬝ᵥ γ) (v ⬝ᵥ γ₀) := by
    have := tan_millsLower_continuous
    have := ncdf_continuous
    unfold hkaH
    fun_prop
  refine hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hc.measurable.comp hzm).aestronglyMeasurable (3 * (1 + ∑ i, |γ i|)) fun ω ↦ ?_
  obtain ⟨hR1, hz, -, -⟩ := hka_R0 (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).2.1 (x ω) (z ω)
  set R0 := 1 + ∑ i, |z ω i| + ∑ j, |x ω j| + |(hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).2.1|
  have hL : 0 ≤ ∑ i, |γ i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha : |z ω ⬝ᵥ γ| ≤ (∑ i, |γ i|) * R0 := by
    rw [mul_comm]; exact hka_dot_abs_le hz γ
  have hs := abs_nonneg (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)).1
  have hE : R0 ≤ hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) := by
    simp only [R0, hkaEnv]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hH := hka_H_abs_le (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)
  have h1 : |hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)| ≤ 3 * (1 + ∑ i, |γ i|) * R0 := by nlinarith
  rw [abs_mul]
  calc |z ω i| * |hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)| ≤ R0 * (3 * (1 + ∑ i, |γ i|) * R0) :=
        mul_le_mul (hz i) h1 (abs_nonneg _) (by linarith)
    _ = 3 * (1 + ∑ i, |γ i|) * R0 ^ 2 := by ring
    _ ≤ 3 * (1 + ∑ i, |γ i|) * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hE 2) (by positivity)

/-- **Identification** (Hansen, §27.10): if `E zz'` and `M` are nonsingular, the population moment
`E g(w; θ)` vanishes iff `θ = θ₀ = (γ₀', β₀', σ₂₁)'`: `(γ₀ − γ)'E g_probit = E[(a₀ − a)h(a, a₀)] =
0` forces `z'γ = z'γ₀` a.s., so `γ = γ₀` (Hayashi (8.1.10)); then `E g_LS = M(b₀ − b) = 0`. -/
theorem hka_ident {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (hM : (hkaM P x z γ₀).det ≠ 0) (θ : Fin (l + (k + 1)) → ℝ) :
    (fun m ↦ ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ m ∂P) = 0 ↔
      θ = Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hls : ∀ b : Fin (k + 1) → ℝ, ∀ j,
      ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j) ∂P =
        (hkaM P x z γ₀).mulVec (Fin.snoc β₀ (cov[e, u; P]) - b) j := fun b j ↦ by
    rw [hka_mom_ls hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ b j,
      hka_M_mulVec hum hem hxm hzm he4 hx4 hz4 γ₀ β₀]
  constructor
  · intro h
    have hm : ∀ m, ∫ ω, hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ m ∂P = 0 :=
      fun m ↦ congrFun h m
    -- Step 1: the probit block identifies `γ`
    have hp : ∀ i, ∫ ω, z ω i * hkaH (z ω ⬝ᵥ hkaGam θ) (z ω ⬝ᵥ γ₀) ∂P = 0 := fun i ↦ by
      rw [← hka_mom_probit hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ θ i]
      exact hm _
    set γ := hkaGam θ with hγdef
    have hzi := fun i ↦ hka_zH_integrable (u := u) (e := e) hum hem hxm hzm he4 hx4 hz4 γ₀ β₀ γ i
    have hsum : ∫ ω, (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀) ∂P = 0 := by
      have e1 : (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) =
          fun ω ↦ ∑ i, (γ₀ i - γ i) * (z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) := by
        funext ω
        rw [← dotProduct_sub, show z ω ⬝ᵥ (γ₀ - γ) = ∑ i, z ω i * (γ₀ - γ) i from rfl,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
      rw [e1, integral_finsetSum _ fun i _ ↦ (hzi i).const_mul _]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hp i, mul_zero]
    have hint : Integrable (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) *
        hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) P := by
      have e1 : (fun ω ↦ (z ω ⬝ᵥ γ₀ - z ω ⬝ᵥ γ) * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) =
          fun ω ↦ ∑ i, (γ₀ i - γ i) * (z ω i * hkaH (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)) := by
        funext ω
        rw [← dotProduct_sub, show z ω ⬝ᵥ (γ₀ - γ) = ∑ i, z ω i * (γ₀ - γ) i from rfl,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
      rw [e1]
      exact integrable_finsetSum _ fun i _ ↦ (hzi i).const_mul _
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ (hka_H_sign (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)).1) hint).1 hsum
    have hγ : γ = γ₀ := by
      by_contra hne
      have hz2 : ∀ i, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦ (hz4 i).mono_exponent (by norm_num)
      refine (eq_8_1_10 (x := z) (y := fun _ ↦ true) hz2 hdetz hne).1 ?_
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
      simp only [Set.mem_ofPred_eq, ne_eq] at hω ⊢
      intro h0
      exact hω ((hka_H_sign (z ω ⬝ᵥ γ) (z ω ⬝ᵥ γ₀)).2 h0)
    -- Step 2: the least squares block identifies `b`
    have hθ : θ = Fin.append γ₀ (hkaB θ) := by
      rw [← hγ, hγdef, hka_append_gam_b]
    have hMv : (hkaM P x z γ₀).mulVec (Fin.snoc β₀ (cov[e, u; P]) - hkaB θ) = 0 := by
      funext j
      rw [← hls, ← hθ]
      exact hm _
    have hb := Matrix.eq_zero_of_mulVec_eq_zero hM hMv
    rw [sub_eq_zero] at hb
    rw [hθ, ← hb]
  · intro h
    funext m
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
    · rw [hka_mom_probit hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ θ i, h, hka_gam_append]
      simp [hka_H_self]
    · rw [h, hls]
      simp

/-! ### Consistency -/

/-- `v'Iv ≥ 0`. -/
theorem hka_quadForm_one_nonneg {K : ℕ} (v : Fin K → ℝ) :
    0 ≤ gm_quadForm (1 : Matrix (Fin K) (Fin K) ℝ) v := by
  have e : gm_quadForm (1 : Matrix (Fin K) (Fin K) ℝ) v = ∑ i, v i ^ 2 := by
    simp only [gm_quadForm, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  positivity

omit [MeasurableSpace Ω] in
/-- **Hansen, §27.10**: the two-step estimator is a GMM estimator: any `θ` solving the stacked
sample moment equations `ḡₙ(θ) = 0` (probit first step, least squares of `y` on `(x, λ(z'γ̂))` in
the selected sample) maximises the GMM objective (identity weight) over any set. -/
theorem hka_twoStep_isMax {k l : ℕ} (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (n : ℕ)
    (ω : Ω) (B : Set (Fin (l + (k + 1)) → ℝ)) {θ : Fin (l + (k + 1)) → ℝ}
    (h0 : gm_sampleMoment W hkaG n ω θ = 0) :
    IsMaxOn (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) B θ := by
  intro θ' _
  simp only [Set.mem_ofPred_eq, gmmObjective, h0]
  have h1 := hka_quadForm_one_nonneg (gm_sampleMoment W hkaG n ω θ')
  have h2 : gm_quadForm (1 : Matrix (Fin (l + (k + 1))) (Fin (l + (k + 1))) ℝ) 0 = 0 := by
    simp [gm_quadForm]
  rw [h2]
  linarith

/-- **Hansen, §27.10**, p. 864 (consistency of the two-step estimator, which the text cites): in
Heckman's model with `(u, e)` jointly Gaussian, `u ~ N(0, 1)`, `E e = 0`, `(u, e)` independent of
`(x, z)`, `E|xⱼ|⁴, E|zᵢ|⁴ < ∞`, `E zz'` and `M` nonsingular, every GMM estimator `θ̂` of the stacked
moments over a compact `B ∋ θ₀` satisfies `θ̂ →p θ₀ = (γ₀', β₀', σ₂₁)'` (Hansen's Proposition 13.1,
`prop_13_1_consistency`). -/
theorem heckit_consistent {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : RandomSample P W) {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0)
    {B : Set (Fin (l + (k + 1)) → ℝ)} (hB : IsCompact B)
    (hθ₀ : Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) ∈ B)
    {θh : ℕ → Ω → (Fin (l + (k + 1)) → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh) :
    TendstoInMeasure P θh atTop (fun _ ↦ Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hKc : Continuous (hkaK : (Fin (l + (k + 1)) → ℝ) → ℝ) := by
    unfold hkaK; fun_prop
  obtain ⟨C, hC⟩ := (hB.image_of_continuousOn hKc.continuousOn).bddAbove
  have hKC : ∀ θ ∈ B, hkaK θ ≤ C := fun θ hθ ↦ hC ⟨θ, hθ, rfl⟩
  have hC0 : 0 ≤ C := (by unfold hkaK; positivity : 0 ≤ hkaK (Fin.append γ₀
    (Fin.snoc β₀ (cov[e, u; P])))).trans (hKC _ hθ₀)
  refine prop_13_1_consistency (g := hkaG) (Wh := fun _ _ ↦ 1) hW Matrix.PosDef.one
    (an_plimMat_const 1) hθ₀ hB
    (fun w ↦ (continuous_pi fun i ↦ (hka_G_continuous i).comp
      (continuous_const.prodMk continuous_id)).continuousOn)
    (fun θ _ ↦ measurable_pi_iff.2 fun i ↦ (hka_G_continuous i).measurable.comp
      (measurable_id.prodMk measurable_const))
    (fun θ _ ↦ by
      have h := hka_ident hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM θ
      rw [show gm_popMoment P W hkaG θ = fun m ↦ ∫ ω, hkaG (W 0 ω) θ m ∂P from rfl, hW0]
      exact h)
    ⟨fun w ↦ C * hkaEnv w ^ 2, measurable_const.mul (hka_env_continuous.measurable.pow_const 2),
      by rw [hW0]; exact (hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1.const_mul C,
      fun w θ hθ ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
        rw [Real.norm_eq_abs]
        exact (hka_G_abs_le w θ i).trans (mul_le_mul_of_nonneg_right (hKC θ hθ)
          (sq_nonneg _))⟩
    fun n ω ↦ ⟨(hθh n ω).1, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro θ _
    simp [hansenJ]
  · exact (hansenJ_isMinOn_iff W hkaG _ hn ω B _).2 (hθh n ω).2

/-! ### The population Jacobian and asymptotic normality -/

/-- The Jacobian entries of `hkaDg` are the entries of `hkaRow`. -/
theorem hka_jac {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i m : Fin (l + (k + 1))) :
    gm_jacobian (hkaDg w θ) i m = hkaRow w θ i m := by
  simp [gm_jacobian, hkaDg, logitL_single]

/-- The probit rows do not involve `b`: the upper right block of the Jacobian is zero. -/
theorem hka_row12 {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i : Fin l) (j : Fin (k + 1)) :
    hkaRow w θ (Fin.castAdd (k + 1) i) (Fin.natAdd l j) = 0 := by
  simp [hkaRow, hkaZv]

/-- The probit block of the Jacobian: `zᵢ(sλ'(z'γ) + (1 − s)λ'(−z'γ))zₘ`. -/
theorem hka_row11 {k l : ℕ} (w : ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ))
    (θ : Fin (l + (k + 1)) → ℝ) (i i' : Fin l) :
    hkaRow w θ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') =
      w.2.2.2 i * (w.1 * millsLowerDeriv (w.2.2.2 ⬝ᵥ hkaGam θ) +
        (1 - w.1) * millsLowerDeriv (-(w.2.2.2 ⬝ᵥ hkaGam θ))) * w.2.2.2 i' := by
  simp [hkaRow, hkaZv]

/-- The least squares block of the population Jacobian is `D = −E[S W₀W₀'] = −M`. -/
theorem hka_Q22 {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ) (b : Fin (k + 1) → ℝ) (j m : Fin (k + 1)) :
    ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) (Fin.append γ₀ b) (Fin.natAdd l j)
      (Fin.natAdd l m) ∂P = -hkaM P x z γ₀ j m := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hint := hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
    (hka_row_data_meas hum hem hxm hzm γ₀ β₀ (Fin.append γ₀ b) (Fin.natAdd l j)
      (Fin.natAdd l m)).aestronglyMeasurable
    (hkaK (Fin.append γ₀ b)) fun ω ↦ hka_row_abs_le _ _ _ _
  rw [hka_cond hJ hu hum hem he0 hxm hzm hind γ₀ (hka_row_unc_meas γ₀ β₀ _ _ _) hint
    (fun _ ↦ 0) (fun c ↦ -(heckitW c.1 c.2 γ₀ j * heckitW c.1 c.2 γ₀ m))
    (fun _ ↦ 0) fun c q ↦ ?_]
  · simp only [hkaM, Matrix.of_apply, zero_add, zero_mul, add_zero]
    rw [← integral_neg]
    congr 1
    funext ω
    ring
  · obtain ⟨xx, zz⟩ := c
    obtain ⟨uu, ee⟩ := q
    simp only [hkaRow, Fin.append_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hkaZv,
      hkaPad, hkaObs, hka_gam_append, Pi.zero_apply, mul_zero, zero_sub, zero_add, zero_mul,
      add_zero]
    ring

/-- **The rank condition**: the population Jacobian at `θ₀` is nonsingular (block lower-triangular
with `A = E[zz'(Sλ'(a₀) + (1 − S)λ'(−a₀))]` negative definite since `λ' < 0`, and `D = −M`). -/
theorem hka_rank {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (γ₀ : Fin l → ℝ) (β₀ : Fin k → ℝ)
    (hM : (hkaM P x z γ₀).det ≠ 0) (b₀ : Fin (k + 1) → ℝ) :
    Function.Injective (Matrix.of fun i m ↦ ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      (Fin.append γ₀ b₀) i m ∂P).mulVec := by
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  set θ₀ : Fin (l + (k + 1)) → ℝ := Fin.append γ₀ b₀ with hθ₀
  set Q : Matrix (Fin (l + (k + 1))) (Fin (l + (k + 1))) ℝ := Matrix.of fun i m ↦
    ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P with hQdef
  have hfi : ∀ i m, Integrable (fun ω ↦ hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m) P :=
    fun i m ↦ hka_dom_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀
      (hka_row_data_meas hum hem hxm hzm γ₀ β₀ θ₀ i m).aestronglyMeasurable (hkaK θ₀)
      fun ω ↦ hka_row_abs_le _ _ _ _
  have h12 : ∀ i j, Q (Fin.castAdd (k + 1) i) (Fin.natAdd l j) = 0 := fun i j ↦ by
    simp [hQdef, hka_row12]
  have h22 : ∀ j m, Q (Fin.natAdd l j) (Fin.natAdd l m) = -hkaM P x z γ₀ j m := fun j m ↦
    hka_Q22 hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ b₀ j m
  suffices hQ : ∀ t, Q.mulVec t = 0 → t = 0 by
    intro v w h
    exact sub_eq_zero.1 (hQ (v - w) (by rw [Matrix.mulVec_sub, h, sub_self]))
  intro t ht
  have hrow : ∀ m, ∑ i, Q m (Fin.castAdd (k + 1) i) * hkaGam t i +
      ∑ j, Q m (Fin.natAdd l j) * hkaB t j = 0 := fun m ↦ by
    have h := congrFun ht m
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add] at h
    exact h
  set t₁ := hkaGam t with ht₁
  set t₂ := hkaB t with ht₂
  -- the probit block: `t₁'At₁ = E[q (z't₁)²]` with `q < 0`
  have hA : ∀ i, ∑ i', Q (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' = 0 :=
    fun i ↦ by
      have h := hrow (Fin.castAdd (k + 1) i)
      simp only [h12, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact h
  set q : Ω → ℝ := fun ω ↦ hkaSel (z ω ⬝ᵥ γ₀ + u ω) * millsLowerDeriv (z ω ⬝ᵥ γ₀) +
    (1 - hkaSel (z ω ⬝ᵥ γ₀ + u ω)) * millsLowerDeriv (-(z ω ⬝ᵥ γ₀)) with hqdef
  have hq : ∀ ω, q ω < 0 := fun ω ↦ by
    rcases hka_sel_mem (z ω ⬝ᵥ γ₀ + u ω) with h | h
    · simp only [hqdef, h, zero_mul, sub_zero, one_mul, zero_add]
      exact tobit_millsLowerDeriv_neg _
    · simp only [hqdef, h, one_mul, sub_self, zero_mul, add_zero]
      exact tobit_millsLowerDeriv_neg _
  have hpt : ∀ ω, ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀
      (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' = q ω * (z ω ⬝ᵥ t₁) ^ 2 :=
    fun ω ↦ by
      simp only [hka_row11, hkaObs, hθ₀, hka_gam_append]
      rw [sq, show z ω ⬝ᵥ t₁ = ∑ i, z ω i * t₁ i from rfl, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i' _ ↦ by simp only [hqdef]; ring
  have hint : Integrable (fun ω ↦ ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      θ₀ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i') P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦
      ((hfi _ _).const_mul _).mul_const _
  have hzero : ∫ ω, ∑ i, ∑ i', t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
      θ₀ (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun i' _ ↦
      ((hfi _ _).const_mul _).mul_const _]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun i' _ ↦ ((hfi _ _).const_mul _).mul_const _]
    have h := hA i
    have e1 : ∀ i', ∫ ω, t₁ i * hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀
        (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i' ∂P =
        t₁ i * (Q (Fin.castAdd (k + 1) i) (Fin.castAdd (k + 1) i') * t₁ i') := fun i' ↦ by
      rw [integral_mul_const, integral_const_mul]
      simp only [hQdef, Matrix.of_apply]
      ring
    simp only [e1, ← Finset.mul_sum, h, mul_zero]
  simp only [hpt] at hzero hint
  have hneg : ∫ ω, -(q ω * (z ω ⬝ᵥ t₁) ^ 2) ∂P = 0 := by rw [integral_neg, hzero, neg_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ by
    have := hq ω
    have := sq_nonneg (z ω ⬝ᵥ t₁)
    simp only [Pi.zero_apply, Pi.neg_apply]
    nlinarith) hint.neg).1 hneg
  have ht1 : t₁ = 0 := by
    by_contra hne
    have hz2 : ∀ i, MemLp (fun ω ↦ z ω i) 2 P := fun i ↦ (hz4 i).mono_exponent (by norm_num)
    refine (eq_8_1_10 (x := z) (y := fun _ ↦ true) hz2 hdetz hne).1 ?_
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    simp only [Set.mem_ofPred_eq, ne_eq, dotProduct_zero] at hω ⊢
    intro h0
    simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero, mul_eq_zero, (hq ω).ne, false_or,
      pow_eq_zero_iff (two_ne_zero)] at h0
    exact hω h0
  -- the least squares block: `D = −M`
  have hD : (hkaM P x z γ₀).mulVec t₂ = 0 := by
    funext j
    have h := hrow (Fin.natAdd l j)
    simp only [ht1, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, h22,
      neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at h
    exact h
  have ht2 := Matrix.eq_zero_of_mulVec_eq_zero hM hD
  rw [← hka_append_gam_b t, ← ht₁, ← ht₂, ht1, ht2]
  funext m
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m <;> simp

/-- **Hansen, §27.10**, p. 864 (asymptotic normality of the two-step estimator, which the text
cites): under the assumptions of `heckit_consistent`, if `B` contains a ball around `θ₀` and `θ̂` is
measurable, `√n(θ̂ − θ₀) →d N(0, Q⁻¹ΩQ⁻¹')` with `Q = E ∂g(w; θ₀)/∂θ'` (nonsingular) and `Ω = E[g(w;
θ₀)g(w; θ₀)']` (F6 Proposition 13.1 with identity weight, simplified by `heckit_sandwich_just`). -/
theorem heckit_asymptotic_normality {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : RandomSample P W) {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0)
    {B : Set (Fin (l + (k + 1)) → ℝ)} (hB : IsCompact B) {r : ℝ} (hr : 0 < r)
    (hball : ball (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) r ⊆ B)
    {θh : ℕ → Ω → (Fin (l + (k + 1)) → ℝ)}
    (hθh : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2
      (Real.sqrt n • (θh n ω - Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))) atTop id
      (fun _ ↦ P) (multivariateGaussian 0
        ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
          gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
          (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)) ∧
    (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).det ≠ 0 := by
  set θ₀ := Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) with hθ₀def
  have he4 : MemLp e 4 P := hJ.snd.memLp (by norm_num)
  have hθ₀B : θ₀ ∈ B := hball (mem_ball_self hr)
  have hcons := heckit_consistent hW hJ hu hum hem he0 hxm hzm hind hW0 hx4 hz4 hdetz hM hB
    hθ₀B hθh
  set ρ := r / 2 with hρdef
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  have hKc : Continuous (hkaK : (Fin (l + (k + 1)) → ℝ) → ℝ) := by
    unfold hkaK; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall θ₀ ρ).image_of_continuousOn hKc.continuousOn).bddAbove
  have hKC : ∀ θ ∈ closedBall θ₀ ρ, hkaK θ ≤ C := fun θ hθ ↦ hC ⟨θ, hθ, rfl⟩
  have hQ : gm_popJac P W hkaDg θ₀ = Matrix.of fun i m ↦
      ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P := by
    ext i m
    simp only [gm_popJac, Matrix.of_apply, hka_jac, hW0]
  have hrank : Function.Injective (gm_popJac P W hkaDg θ₀).mulVec := by
    rw [hQ]
    exact hka_rank hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM _
  have hQu : IsUnit (gm_popJac P W hkaDg θ₀) := Matrix.mulVec_injective_iff_isUnit.1 hrank
  have hQd : IsUnit (gm_popJac P W hkaDg θ₀).det := (Matrix.isUnit_iff_isUnit_det _).1 hQu
  have hL2 : ∀ i, MemLp (fun ω ↦ hkaG (W 0 ω) θ₀ i) 2 P := fun i ↦ by
    rw [hW0]
    have hm := hka_G_data_meas hum hem hxm hzm γ₀ β₀ θ₀ i
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
    refine (((hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).2).const_mul
      (hkaK θ₀ ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h := hka_G_abs_le (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i
    rw [Real.norm_eq_abs, abs_pow]
    calc |hkaG (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i| ^ 2 ≤
        (hkaK θ₀ * hkaEnv (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  have hmean : ∀ i, ∫ ω, hkaG (W 0 ω) θ₀ i ∂P = 0 := fun i ↦ by
    rw [hW0]
    exact congrFun ((hka_ident hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM θ₀).2 rfl) i
  have h := prop_13_1 hW (fun _ _ ↦ Matrix.isSymm_one) Matrix.PosDef.one (an_plimMat_const 1)
    hθh hθm hcons hball (Dg := hkaDg) (fun w θ _ i ↦ hka_hasFDerivAt w θ i) hρ hρr
    (fun w i j ↦ by
      simp only [hka_jac]
      exact ((hka_row_continuous i j).comp (continuous_const.prodMk continuous_id)).continuousOn)
    (fun θ _ i j ↦ by
      simp only [hka_jac]
      exact (hka_row_continuous i j).measurable.comp (measurable_id.prodMk measurable_const))
    (measurable_pi_iff.2 fun i ↦ (hka_G_continuous i).measurable.comp
      (measurable_id.prodMk measurable_const)) hL2 hmean (d := fun w ↦ C * hkaEnv w ^ 2)
    (by rw [hW0]; exact (hka_env_pow_integrable hum hem hxm hzm he4 hx4 hz4 γ₀ β₀).1.const_mul C)
    (fun w θ hθ i j ↦ by
      rw [hka_jac]
      exact (hka_row_abs_le w θ i j).trans (mul_le_mul_of_nonneg_right (hKC θ hθ)
        (sq_nonneg _)))
    hrank
  have hs := heckit_sandwich_just (gm_popJac P W hkaDg θ₀) 1
    (gm_covMat P W fun w ↦ hkaG w θ₀) hQd (by simp)
  unfold Hayashi.SingleEquationGMM.sandwich at hs
  rw [hs] at h
  exact ⟨h, hQd.ne_zero⟩

/-! ### The generated-regressor variance -/

omit [MeasurableSpace Ω] in
/-- Reindexing commutes with the sandwich `Q⁻¹ΩQ⁻¹'`. -/
theorem hka_reindex_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (Q Om : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.reindex e.symm e.symm (Q⁻¹ * Om * Q⁻¹ᵀ) =
      (Matrix.reindex e.symm e.symm Q)⁻¹ * Matrix.reindex e.symm e.symm Om *
        (Matrix.reindex e.symm e.symm Q)⁻¹ᵀ := by
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.inv_submatrix_equiv, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]

/-- The population Jacobian with rows and columns split into the `γ` and `b` blocks. -/
noncomputable def hkaQ {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin l ⊕ Fin (k + 1)) (Fin l ⊕ Fin (k + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (gm_popJac P W hkaDg θ)

/-- The covariance of the moments with rows and columns split into the `γ` and `b` blocks. -/
noncomputable def hkaOm {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin l ⊕ Fin (k + 1)) (Fin l ⊕ Fin (k + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (gm_covMat P W fun w ↦ hkaG w θ)

/-- The generated-regressor coefficient `G = −CA⁻¹` (Hansen §12.26). -/
noncomputable def hkaGen {k l : ℕ} (P : Measure Ω)
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (θ : Fin (l + (k + 1)) → ℝ) :
    Matrix (Fin (k + 1)) (Fin l) ℝ :=
  -((hkaQ P W θ).toBlocks₂₁ * (hkaQ P W θ).toBlocks₁₁⁻¹)

/-- **Hansen, §27.10 with §12.26** (the generated-regressor variance of the second step): the
population Jacobian is block lower-triangular, `Q = [[A, 0], [C, D]]` with `D = −M` and `A`
nonsingular, and the `b`-block of the asymptotic variance `Q⁻¹ΩQ⁻¹'` is `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' +
GΩ₁₁G')D⁻¹'`, `G = −CA⁻¹` (`heckit_avar_block`). -/
theorem heckit_avar_generated {k l : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} {e u : Ω → ℝ}
    {x : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hxm : Measurable x) (hzm : Measurable z)
    (hind : IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P) {γ₀ : Fin l → ℝ}
    {β₀ : Fin k → ℝ} (hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω))
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P)
    (hdetz : (ebasMxx P z).det ≠ 0) (hM : (hkaM P x z γ₀).det ≠ 0) :
    (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₂ = 0 ∧
    (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₂ = -hkaM P x z γ₀ ∧
    IsUnit (hkaQ P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₁ ∧
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
        gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
        (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)).toBlocks₂₂ =
      (-hkaM P x z γ₀)⁻¹ *
        ((hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₂ +
          hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) *
            (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₂ +
          (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₂₁ *
            (hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))ᵀ +
          hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) *
            (hkaOm P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))).toBlocks₁₁ *
            (hkaGen P W (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))ᵀ) *
        (-hkaM P x z γ₀)⁻¹ᵀ := by
  set θ₀ := Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])) with hθ₀def
  set Q := gm_popJac P W hkaDg θ₀ with hQdef
  have hQ : Q = Matrix.of fun i m ↦
      ∫ ω, hkaRow (hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) θ₀ i m ∂P := by
    ext i m
    simp only [hQdef, gm_popJac, Matrix.of_apply, hka_jac, hW0]
  have hQd : Q.det ≠ 0 := by
    have hrank := hka_rank hJ hu hum hem he0 hxm hzm hind hx4 hz4 hdetz γ₀ β₀ hM
      (Fin.snoc β₀ (cov[e, u; P]))
    rw [← hQ] at hrank
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hrank)).ne_zero
  have h12 : (hkaQ P W θ₀).toBlocks₁₂ = 0 := by
    ext i j
    simp only [hkaQ, Matrix.toBlocks₁₂, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, ← hQdef, hQ, hka_row12, integral_zero, Matrix.zero_apply]
  have h22 : (hkaQ P W θ₀).toBlocks₂₂ = -hkaM P x z γ₀ := by
    ext j m
    simp only [hkaQ, Matrix.toBlocks₂₂, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_right, ← hQdef, hQ,
      Matrix.neg_apply]
    exact hka_Q22 hJ hu hum hem he0 hxm hzm hind hx4 hz4 γ₀ β₀ _ j m
  have hfb : hkaQ P W θ₀ = Matrix.fromBlocks (hkaQ P W θ₀).toBlocks₁₁ 0
      (hkaQ P W θ₀).toBlocks₂₁ (-hkaM P x z γ₀) := by
    rw [← h12, ← h22, Matrix.fromBlocks_toBlocks]
  have hdetQ : (hkaQ P W θ₀).det ≠ 0 := by
    rw [hkaQ, Matrix.det_reindex_self]; exact hQd
  have hD : IsUnit (-hkaM P x z γ₀) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM
  have hA : IsUnit (hkaQ P W θ₀).toBlocks₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    apply hdetQ
    rw [hfb, Matrix.det_fromBlocks_zero₁₂, h0, zero_mul]
  refine ⟨h12, h22, hA, ?_⟩
  have hs := hka_reindex_sandwich finSumFinEquiv Q (gm_covMat P W fun w ↦ hkaG w θ₀)
  rw [hs, ← hkaQ, ← hkaOm, hfb, ← Matrix.fromBlocks_toBlocks (hkaOm P W θ₀)]
  exact heckit_avar_block _ _ _ hA hD _ _ _ _

/-! ### Non-vacuity -/

/-- `P(v > 0) = 1/2` for `v ~ N(0, 1)`. -/
theorem hka_sel_integral {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → ℝ}
    (hv : HasLaw v (gaussianReal 0 1) P) (hvm : Measurable v) :
    ∫ ω, hkaSel (v ω) ∂P = 1 / 2 := by
  set S := v ⁻¹' Set.Ioi 0 with hSdef
  have hS : MeasurableSet S := hvm measurableSet_Ioi
  have hsel : (fun ω ↦ hkaSel (v ω)) = S.indicator 1 := by
    funext ω
    by_cases h : 0 < v ω
    · rw [Set.indicator_of_mem (show ω ∈ S from h)]; simp [hkaSel, h]
    · rw [Set.indicator_of_notMem (show ω ∉ S from h)]; simp [hkaSel, h]
  rw [hsel, integral_indicator_one hS, hSdef, ← map_measureReal_apply hvm measurableSet_Ioi,
    hv.map_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    ← normCDF, ncdf_zero]
  norm_num

/-- `ζ = 2·1{v > 0} − 1` is a Rademacher sign: `E F(ζ) = (F(1) + F(−1))/2`. -/
theorem hka_rad_integral {P : Measure Ω} [IsProbabilityMeasure P] {v : Ω → ℝ}
    (hv : HasLaw v (gaussianReal 0 1) P) (hvm : Measurable v) (F : ℝ → ℝ) :
    ∫ ω, F (2 * hkaSel (v ω) - 1) ∂P = (F 1 + F (-1)) / 2 := by
  have e : (fun ω ↦ F (2 * hkaSel (v ω) - 1)) =
      fun ω ↦ F (-1) + (F 1 - F (-1)) * hkaSel (v ω) := by
    funext ω
    rcases hka_sel_mem (v ω) with h | h <;> rw [h] <;> norm_num
  have hi : Integrable (fun ω ↦ hkaSel (v ω)) P := by
    refine (integrable_const (1 : ℝ)).mono' (hka_sel_measurable.comp hvm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rcases hka_sel_mem (v ω) with h | h <;> simp [h]
  rw [e, integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul,
    hka_sel_integral hv hvm, probReal_univ, one_smul]
  ring

omit [MeasurableSpace Ω] in
/-- The GMM objective of the stacked moments is continuous in `θ`. -/
theorem hka_gmmObjective_continuous {k l : ℕ}
    (W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) (n : ℕ) (ω : Ω) :
    Continuous (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) := by
  have hG : ∀ t i, Continuous fun θ : Fin (l + (k + 1)) → ℝ ↦ hkaG (W t ω) θ i := fun t i ↦
    (hka_G_continuous i).comp (continuous_const.prodMk continuous_id)
  unfold gmmObjective gm_quadForm gm_sampleMoment
  fun_prop

/-- The GMM objective of the stacked moments is measurable in the sample. -/
theorem hka_gmmObjective_measurable {k l : ℕ}
    {W : ℕ → Ω → ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)} (hW : ∀ t, Measurable (W t)) (n : ℕ)
    (θ : Fin (l + (k + 1)) → ℝ) :
    Measurable fun ω ↦ gmmObjective W hkaG (fun _ _ ↦ 1) n ω θ := by
  have hG : ∀ t i, Measurable fun ω ↦ hkaG (W t ω) θ i := fun t i ↦
    Measurable.comp (g := fun p : (ℝ × ℝ × (Fin k → ℝ) × (Fin l → ℝ)) ×
      (Fin (l + (k + 1)) → ℝ) ↦ hkaG p.1 p.2 i) (f := fun ω ↦ (W t ω, θ))
      (hka_G_continuous i).measurable ((hW t).prodMk measurable_const)
  unfold gmmObjective gm_quadForm gm_sampleMoment
  fun_prop

/-- **Hansen, §27.10** (non-vacuity of `heckit_asymptotic_normality`): an intercept `x = 1`, `z =
(1, ζ)` with a Rademacher sign `ζ`, `u ~ N(0, 1)`, `e = u` (`σ₂₁ = 1`), `γ₀ = (0, 1)`, `β₀ = 1`,
i.i.d. sampling, `B = B̄(θ₀, 1)` and a measurable GMM estimator from F6 Lemma 7.1 satisfy every
hypothesis (`E zz' = I`; `det M = Φ(1)Φ(−1)(λ(1) − λ(−1))²/4 ≠ 0`), so `√n(θ̂ − θ₀) →d N(0,
Q⁻¹ΩQ⁻¹')` there. -/
theorem heckit_asymptotic_normality_instance :
    ∃ (P : Measure (ℕ → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (W : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ)) (e u : (ℕ → ℝ × ℝ) → ℝ)
      (x : (ℕ → ℝ × ℝ) → Fin 1 → ℝ) (z : (ℕ → ℝ × ℝ) → Fin 2 → ℝ) (γ₀ : Fin 2 → ℝ)
      (β₀ : Fin 1 → ℝ) (B : Set (Fin (2 + (1 + 1)) → ℝ))
      (θh : ℕ → (ℕ → ℝ × ℝ) → Fin (2 + (1 + 1)) → ℝ),
      RandomSample P W ∧ HasGaussianLaw (fun ω ↦ (u ω, e ω)) P ∧
      HasLaw u (gaussianReal 0 1) P ∧ Measurable u ∧ Measurable e ∧ ∫ ω, e ω ∂P = 0 ∧
      Measurable x ∧ Measurable z ∧ IndepFun (fun ω ↦ (u ω, e ω)) (fun ω ↦ (x ω, z ω)) P ∧
      W 0 = (fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, e ω)) ∧
      (∀ j, MemLp (fun ω ↦ x ω j) 4 P) ∧ (∀ i, MemLp (fun ω ↦ z ω i) 4 P) ∧
      (ebasMxx P z).det ≠ 0 ∧ (hkaM P x z γ₀).det ≠ 0 ∧ IsCompact B ∧
      ball (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))) 1 ⊆ B ∧
      IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh ∧
      (∀ n, Measurable (θh n)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2
        (Real.sqrt n • (θh n ω - Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))) atTop id
        (fun _ ↦ P) (multivariateGaussian 0
          ((gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ *
            gm_covMat P W (fun w ↦ hkaG w (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P])))) *
            (gm_popJac P W hkaDg (Fin.append γ₀ (Fin.snoc β₀ (cov[e, u; P]))))⁻¹ᵀ)) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord ((gaussianReal 0 1).prod (gaussianReal 0 1))
  set P := Measure.infinitePi fun _ : ℕ ↦ (gaussianReal 0 1).prod (gaussianReal 0 1) with hPdef
  set γ₀ : Fin 2 → ℝ := ![0, 1] with hγ₀
  set β₀ : Fin 1 → ℝ := fun _ ↦ 1 with hβ₀
  have hζm : Measurable fun t : ℝ ↦ 2 * hkaSel t - 1 :=
    (measurable_const.mul hka_sel_measurable).sub measurable_const
  have hzf : Measurable fun t : ℝ ↦ (![1, 2 * hkaSel t - 1] : Fin 2 → ℝ) :=
    measurable_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact measurable_const
      · exact hζm
  set G : ℝ × ℝ → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun q ↦
    hkaObs γ₀ β₀ ((fun _ ↦ 1), ![1, 2 * hkaSel q.2 - 1]) (q.1, q.1) with hGdef
  have hG : Measurable G :=
    Measurable.comp (g := Function.uncurry (hkaObs γ₀ β₀))
      (f := fun q : ℝ × ℝ ↦ (((fun _ ↦ 1 : Fin 1 → ℝ), (![1, 2 * hkaSel q.2 - 1] : Fin 2 → ℝ)),
        (q.1, q.1))) (hka_obs_measurable γ₀ β₀)
      ((measurable_const.prodMk (hzf.comp measurable_snd)).prodMk
        (measurable_fst.prodMk measurable_fst))
  set W : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ × (Fin 1 → ℝ) × (Fin 2 → ℝ) := fun t ω ↦ G (ω t) with hWdef
  have hW : RandomSample P W := hrs.comp hG
  set u : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).1 with hudef
  set v : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ (ω 0).2 with hvdef
  set x : (ℕ → ℝ × ℝ) → Fin 1 → ℝ := fun _ ↦ fun _ ↦ 1 with hxdef
  set z : (ℕ → ℝ × ℝ) → Fin 2 → ℝ := fun ω ↦ ![1, 2 * hkaSel (v ω) - 1] with hzdef
  have hum : Measurable u := (measurable_pi_apply 0).fst
  have hvm : Measurable v := (measurable_pi_apply 0).snd
  have hxm : Measurable x := measurable_const
  have hzm : Measurable z := hzf.comp hvm
  have hcoord : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      P := hsf 0
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨measurable_fst.aemeasurable, by simp⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨measurable_snd.aemeasurable, by simp⟩
  have hu : HasLaw u (gaussianReal 0 1) P := hfst.comp hcoord
  have hv : HasLaw v (gaussianReal 0 1) P := hsnd.comp hcoord
  have huv : IndepFun u v P := (indepFun_iff_hasLaw_prodMk_prod hu hv).2 hcoord
  have hind : IndepFun (fun ω ↦ (u ω, u ω)) (fun ω ↦ (x ω, z ω)) P :=
    huv.comp (φ := fun a ↦ (a, a))
      (ψ := fun b ↦ ((fun _ ↦ 1 : Fin 1 → ℝ), (![1, 2 * hkaSel b - 1] : Fin 2 → ℝ)))
      (measurable_id.prodMk measurable_id) (measurable_const.prodMk hzf)
  have hJ : HasGaussianLaw (fun ω ↦ (u ω, u ω)) P :=
    hu.hasGaussianLaw.map_fun ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have he0 : ∫ ω, u ω ∂P = 0 := by
    rw [hu.integral_eq, integral_id_gaussianReal]
  have hW0 : W 0 = fun ω ↦ hkaObs γ₀ β₀ (x ω, z ω) (u ω, u ω) := rfl
  have hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P := fun _ ↦ memLp_const 1
  have hz4 : ∀ i, MemLp (fun ω ↦ z ω i) 4 P := fun i ↦ by
    refine MemLp.of_bound ((measurable_pi_apply i).comp hzm).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    fin_cases i
    · simp [hzdef]
    · rcases hka_sel_mem (v ω) with h | h <;> norm_num [hzdef, h]
  have hdetz : (ebasMxx P z).det ≠ 0 := by
    have h1 := hka_rad_integral hv hvm (fun t ↦ t)
    have h2 := hka_rad_integral hv hvm (fun t ↦ t * t)
    rw [Matrix.det_fin_two]
    simp only [ebasMxx, Matrix.of_apply, hzdef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_one]
    rw [h1, h2]
    simp
  have hdot : ∀ ω, z ω ⬝ᵥ γ₀ = 2 * hkaSel (v ω) - 1 := fun ω ↦ by
    simp [hzdef, hγ₀, dotProduct, Fin.sum_univ_two]
  have hw0 : ∀ ω, heckitW (x ω) (z ω) γ₀ 0 = 1 := fun ω ↦ by
    simp [heckitW, Fin.snoc, hxdef]
  have hw1 : ∀ ω, heckitW (x ω) (z ω) γ₀ 1 = millsLower (2 * hkaSel (v ω) - 1) := fun ω ↦ by
    rw [← hdot ω]
    exact Fin.snoc_last (α := fun _ ↦ ℝ) _ _
  have hentry : ∀ (F : ℝ → ℝ) (j m : Fin 2),
      (∀ ω, normCDF (z ω ⬝ᵥ γ₀) * heckitW (x ω) (z ω) γ₀ j * heckitW (x ω) (z ω) γ₀ m =
        F (2 * hkaSel (v ω) - 1)) → hkaM P x z γ₀ j m = (F 1 + F (-1)) / 2 := by
    intro F j m hF
    rw [← hka_rad_integral hv hvm F]
    simp only [hkaM, Matrix.of_apply]
    exact congrArg (fun f ↦ ∫ ω, f ω ∂P) (funext hF)
  have e00 := hentry (fun t ↦ normCDF t) 0 0 fun ω ↦ by rw [hdot, hw0]; ring
  have e01 := hentry (fun t ↦ normCDF t * millsLower t) 0 1 fun ω ↦ by rw [hdot, hw0, hw1]; ring
  have e10 := hentry (fun t ↦ normCDF t * millsLower t) 1 0 fun ω ↦ by rw [hdot, hw0, hw1]; ring
  have e11 := hentry (fun t ↦ normCDF t * millsLower t ^ 2) 1 1 fun ω ↦ by
    rw [hdot, hw1]; ring
  have hM : (hkaM P x z γ₀).det ≠ 0 := by
    rw [Matrix.det_fin_two, e00, e01, e10, e11]
    have hp := ncdf_pos 1
    have hq := ncdf_pos (-1)
    have hrs : millsLower 1 ≠ millsLower (-1) := by
      intro h
      simp only [millsLower, ncdf_pdf_neg] at h
      have hφ := ncdf_pdf_pos 1
      have hlt : normCDF (-1) < normCDF 1 := ncdf_strictMono (by norm_num)
      rw [div_eq_div_iff hp.ne' hq.ne'] at h
      have : normPDF 1 * (normCDF (-1) - normCDF 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · linarith
    have e : (normCDF 1 + normCDF (-1)) / 2 *
        ((normCDF 1 * millsLower 1 ^ 2 + normCDF (-1) * millsLower (-1) ^ 2) / 2) -
        (normCDF 1 * millsLower 1 + normCDF (-1) * millsLower (-1)) / 2 *
        ((normCDF 1 * millsLower 1 + normCDF (-1) * millsLower (-1)) / 2) =
        normCDF 1 * normCDF (-1) * (millsLower 1 - millsLower (-1)) ^ 2 / 4 := by ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp.ne' hq.ne')
      (pow_ne_zero 2 (sub_ne_zero.2 hrs))) (by norm_num)
  set θ₀ : Fin (2 + (1 + 1)) → ℝ := Fin.append γ₀ (Fin.snoc β₀ (cov[u, u; P])) with hθ₀
  set B : Set (Fin (2 + (1 + 1)) → ℝ) := closedBall θ₀ 1 with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  have hball : ball θ₀ 1 ⊆ B := ball_subset_closedBall
  have hex : ∀ n, ∃ θh : (ℕ → ℝ × ℝ) → (Fin (2 + (1 + 1)) → ℝ), Measurable θh ∧ ∀ ω,
      θh ω ∈ B ∧ IsMaxOn (gmmObjective W hkaG (fun _ _ ↦ 1) n ω) B (θh ω) := fun n ↦
    lemma_7_1 hB ⟨θ₀, mem_closedBall_self zero_le_one⟩
      (fun ω ↦ (hka_gmmObjective_continuous W n ω).continuousOn)
      (fun θ _ ↦ hka_gmmObjective_measurable hW.measurable n θ)
  choose θh hθm hθh using hex
  have hθh' : IsExtremumEstimator (gmmObjective W hkaG fun _ _ ↦ 1) B θh := fun n ω ↦ hθh n ω
  refine ⟨P, inferInstance, W, u, u, x, z, γ₀, β₀, B, θh, hW, hJ, hu, hum, hum, he0, hxm, hzm,
    hind, hW0, hx4, hz4, hdetz, hM, hB, hball, hθh', hθm, ?_⟩
  exact (heckit_asymptotic_normality hW hJ hu hum hum he0 hxm hzm hind hW0 hx4 hz4 hdetz hM hB
    one_pos hball hθh' hθm).1

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Panel censored regression: Honoré's symmetry (Hansen, §27.12, pp. 866–867)

`Y*ₜ = Xₜ'β + u + eₜ`, `t = 1, 2`. Conditional on `(X₁, X₂, u)` the latent pair is
`(a₁ + e₁, a₂ + e₂)`, `aₜ = Xₜ'β + u`, so its law is the image of the law `ν` of `(e₁, e₂)` under
`p ↦ (a₁ + p₁, a₂ + p₂)`.

* `honore_symmetry`: if `(e₁, e₂)` is exchangeable (`ν` invariant under swapping the
  coordinates), the law of `(Y₁*, Y₂*)` is invariant under the reflection in the 45° line
  `y₂ − y₁ = ΔX'β`, `ΔX = X₂ − X₁`, and this line does not involve the fixed effect `u`.
* `honore_needs_exchangeable` (corrections): independence of `(e₁, e₂)` from `(X, u)` is not
  enough, as the text states; with non-exchangeable errors (`e₁ = 0`, `e₂ = 1`) the symmetry
  fails.
* `honore_point_printed`: the text places the line through `(ΔX'β, 0)`; with `ΔX = X₂ − X₁` the
  line `y₂ − y₁ = ΔX'β` passes through `(−ΔX'β, 0)`, and the reflection in the line through
  `(ΔX'β, 0)` is not a symmetry when `ΔX'β ≠ 0` (corrections).

The moment conditions, the GMM estimator and its distribution theory (Honoré 1992), the random
effects Tobit and Kyriazidou's panel selection estimator are cited in the text and not
formalised.
-/

namespace Hansen.CensoringSelection

open MeasureTheory

/-- The latent pair `(a₁ + e₁, a₂ + e₂)`. -/
def honoreShift (a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (a₁ + p.1, a₂ + p.2)

/-- The reflection in the 45° line `y₂ = y₁ − c` (through `(c, 0)`):
`(y₁, y₂) ↦ (y₂ + c, y₁ − c)`. -/
def honoreRefl (c : ℝ) (y : ℝ × ℝ) : ℝ × ℝ := (y.2 + c, y.1 - c)

/-- The shift is measurable. -/
theorem honore_measurable_shift (a₁ a₂ : ℝ) : Measurable (honoreShift a₁ a₂) := by
  unfold honoreShift
  fun_prop

/-- The reflection is measurable. -/
theorem honore_measurable_refl (c : ℝ) : Measurable (honoreRefl c) := by
  unfold honoreRefl
  fun_prop

/-- **Hansen, §27.12**, p. 866 (Honoré 1992), with the exchangeability the text omits: if the law
`ν` of `(e₁, e₂)` is exchangeable, then given `(X₁, X₂, u)` the law of `(Y₁*, Y₂*)` is symmetric
about the 45° line `y₂ − y₁ = (X₂ − X₁)'β`, i.e. invariant under the reflection
`(y₁, y₂) ↦ (y₂ + c, y₁ − c)` with `c = (X₁ − X₂)'β`; the line does not depend on `u`. -/
theorem honore_symmetry {k : ℕ} (ν : Measure (ℝ × ℝ)) (hex : ν.map Prod.swap = ν)
    (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    (ν.map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u))).map (honoreRefl ((x₁ - x₂) ⬝ᵥ β)) =
      ν.map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u)) := by
  rw [Measure.map_map (honore_measurable_refl _) (honore_measurable_shift _ _)]
  have hc : honoreRefl ((x₁ - x₂) ⬝ᵥ β) ∘ honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) =
      honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) ∘ Prod.swap := by
    funext p
    simp only [Function.comp_apply, honoreRefl, honoreShift, Prod.fst_swap, Prod.snd_swap,
      sub_dotProduct, Prod.mk.injEq]
    constructor <;> ring
  rw [hc, ← Measure.map_map (honore_measurable_shift _ _) measurable_swap, hex]

/-- **Hansen, §27.12**, p. 866: independence of the errors from `(X, u)` is not enough for
Honoré's symmetry; exchangeability of `(e₁, e₂)` is needed. With the (degenerate, independent)
errors `e₁ = 0`, `e₂ = 1` the law `δ_{(a₁, a₂ + 1)}` is not invariant under the reflection. -/
theorem honore_needs_exchangeable :
    ¬ ∀ (ν : Measure (ℝ × ℝ)) (a₁ a₂ : ℝ),
      (ν.map (honoreShift a₁ a₂)).map (honoreRefl (a₁ - a₂)) = ν.map (honoreShift a₁ a₂) := by
  intro h
  have := h (Measure.dirac (0, 1)) 0 0
  rw [Measure.map_dirac' (honore_measurable_shift 0 0),
    Measure.map_dirac' (honore_measurable_refl _)] at this
  have h2 := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {((0 : ℝ), (1 : ℝ))}) this
  simp only [honoreShift, honoreRefl] at h2
  norm_num [Measure.dirac_apply_of_mem] at h2

/-- **Hansen, §27.12**, p. 866: the axis of symmetry. With `ΔX = X₂ − X₁` the line
`y₂ − y₁ = ΔX'β` passes through `(−ΔX'β, 0)`; the reflection in the 45° line through the printed
point `(ΔX'β, 0)` is not a symmetry when `ΔX'β ≠ 0`: for exchangeable errors `e = 0` the law is
`δ_{(a₁, a₂)}` and its reflection is a different point mass. -/
theorem honore_point_printed {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ)
    (hΔ : (x₂ - x₁) ⬝ᵥ β ≠ 0) :
    (Measure.dirac ((0 : ℝ), (0 : ℝ))).map Prod.swap = Measure.dirac ((0 : ℝ), (0 : ℝ)) ∧
      ((Measure.dirac ((0 : ℝ), (0 : ℝ))).map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u))).map
          (honoreRefl ((x₂ - x₁) ⬝ᵥ β)) ≠
        (Measure.dirac ((0 : ℝ), (0 : ℝ))).map (honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u)) := by
  refine ⟨by rw [Measure.map_dirac' measurable_swap]; rfl, fun h ↦ hΔ ?_⟩
  rw [Measure.map_dirac' (honore_measurable_shift _ _),
    Measure.map_dirac' (honore_measurable_refl _)] at h
  have h2 := congrArg (fun μ : Measure (ℝ × ℝ) ↦
    μ {honoreShift (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) ((0 : ℝ), (0 : ℝ))}) h
  simp only [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h2
  by_contra hne
  rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h2
  simp only [Set.indicator, Set.mem_singleton_iff, honoreRefl, honoreShift, Prod.mk.injEq] at h2
  split_ifs at h2 with hh
  · apply hne
    have := hh.1
    simp only [sub_dotProduct] at this ⊢
    linarith
  · exact zero_ne_one h2

end Hansen.CensoringSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen, §27.13, pp. 867–869)

* Exercise 27.1: `exercise_27_1` ((27.2) and (27.3)).
* Exercise 27.2 (truncation from above at `τ`; the text says "capped" and "mis-measured", but
  observations with `Y* > τ` are missing, which is truncation; corrections):
  `exercise_27_2_a` (`E[Y | X = x] = x'β − σλ((τ − x'β)/σ)`, F3 `tn_mean_Iic`),
  `exercise_27_2_b` (slope factor `1 − λ(a)(a + λ(a)) ∈ (0, 1)`: attenuation),
  `exercise_27_2_c` (the CEF lies strictly below `x'β`, so least squares is inconsistent).
* Exercise 27.3: (a) `exercise_27_3_a` (selection on `X₁ > 0` is exogenous: the selected-sample
  least squares coefficient is `β`); (b) `exercise_27_3_b_moments` (`E[S | x] = Φ(x'β/σ)`,
  `E[SY | x] = Φ(x'β/σ)m#(x)`, so the probability limit is
  `E[XX'Φ(X'β/σ)]⁻¹E[XΦ(X'β/σ)(X'β + σλ(X'β/σ))]`) and `exercise_27_3_b` (with only an intercept
  the limit is `β + σλ(β/σ) > β`: inconsistent). (The text asks "consistent for `β̂`?";
  it means `β`.)
* Exercises 27.4–27.5: `exercise_27_4`, `exercise_27_5` (the NLLS criteria; at each `x` the true
  parameter minimises `E[(Y − m(x; θ))² | X = x]`, since `m(x; θ₀)` is the conditional mean).
* Exercise 27.6: `exercise_27_6` (the heteroskedastic Tobit log likelihood with
  `σ²(X) = γ₀ + X²γ₁`).
* Exercises 27.7–27.8: `exercise_27_7` (`Selection`), `exercise_27_8` (`Heckman`).
* Exercises 27.9–27.11 are empirical (not formalised).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, Exercise 27.1**, p. 867: derive (27.2) and (27.3). -/
theorem exercise_27_1 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    ∫ ω, censY (x ⬝ᵥ β + e ω) ∂P = censMean √(v : ℝ) (x ⬝ᵥ β) ∧
      ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) =
        truncMean √(v : ℝ) (x ⬝ᵥ β) :=
  ⟨eq_27_2 hv he hem x β, eq_27_3 hv he hem x β⟩

/-- The mean of the normal regression truncated from above at `τ`:
`μ ↦ μ − σλ((τ − μ)/σ)`. -/
noncomputable def truncAboveMean (σ τ μ : ℝ) : ℝ := μ - σ * millsLower ((τ - μ) / σ)

/-- **Hansen, Exercise 27.2**, p. 867: with `Y = Y*` observed only when `Y* ≤ τ` (truncation from
above), `E[Y | X = x] = E[Y* | Y* ≤ τ, X = x] = x'β − σλ((τ − x'β)/σ)` (F3 `tn_mean_Iic`). -/
theorem exercise_27_2_a {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) (τ : ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Iic τ]) =
      truncAboveMean √(v : ℝ) τ (x ⬝ᵥ β) := by
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have h := tn_hasLaw_cond (cens_hasLaw_latent he x β) hYm (measurableSet_Iic (a := τ))
  rw [h.integral_eq, tn_mean_Iic _ hv]
  rfl

/-- **Hansen, Exercise 27.2**, p. 867: the truncated regression function has slope
`1 − λ(a)(a + λ(a)) ∈ (0, 1)`, `a = (τ − x'β)/σ`: truncation attenuates the regression. -/
theorem exercise_27_2_b {σ : ℝ} (hσ : 0 < σ) (τ μ : ℝ) :
    HasDerivAt (truncAboveMean σ τ)
        (1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ))) μ ∧
      0 < 1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ)) ∧
      1 - millsLower ((τ - μ) / σ) * ((τ - μ) / σ + millsLower ((τ - μ) / σ)) < 1 := by
  refine ⟨?_, (cens_factor_bounds _).2⟩
  have hd : HasDerivAt (fun t ↦ (τ - t) / σ) (-1 / σ) μ :=
    ((hasDerivAt_id μ).const_sub τ).div_const σ |>.congr_deriv (by ring)
  have h := (hasDerivAt_id μ).sub (((mills_hasDerivAt_lower ((τ - μ) / σ)).comp μ hd).const_mul σ)
  have ef : truncAboveMean σ τ = fun t ↦ id t - σ * (millsLower ∘ fun t ↦ (τ - t) / σ) t := rfl
  rw [ef]
  convert h using 1
  field_simp

/-- **Hansen, Exercise 27.2**, p. 867: the truncated CEF lies strictly below `x'β` at every `x`
(`λ > 0`), so least squares on the observed sample does not estimate `β` consistently. -/
theorem exercise_27_2_c {σ : ℝ} (hσ : 0 < σ) (τ μ : ℝ) : truncAboveMean σ τ μ < μ := by
  unfold truncAboveMean
  have := mul_pos hσ (ncdf_millsLower_pos ((τ - μ) / σ))
  linarith

/-- **Hansen, Exercise 27.3(a)**, p. 867: if the sample is selected on `X₁ > 0` (a function of the
regressors) and `e` is independent of `X` with mean zero, then `E[S X (Y − X'β)] = 0`,
`S = 1{X₁ > 0}`; hence the selected-sample least squares coefficient
`E[SXX']⁻¹E[SXY]` equals `β` and OLS is consistent. -/
theorem exercise_27_3_a {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ}
    {e : Ω → ℝ} (hXm : Measurable X) (hind : IndepFun X e P)
    (hX2 : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (he2 : MemLp e 2 P) (he0 : ∫ ω, e ω ∂P = 0)
    (β : Fin k → ℝ) (j₁ : Fin k)
    (hQ : (Matrix.of fun i l ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * X ω l) ∂P).det ≠ 0) :
    (∀ i, ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * e ω) ∂P = 0) ∧
      (Matrix.of fun i l ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * X ω l) ∂P)⁻¹ *ᵥ
        (fun i ↦ ∫ ω, (if 0 < X ω j₁ then 1 else 0) * (X ω i * (X ω ⬝ᵥ β + e ω)) ∂P) = β := by
  set S : Ω → ℝ := fun ω ↦ if 0 < X ω j₁ then 1 else 0 with hS
  have hSm : ∀ i, Measurable fun ω ↦ S ω * X ω i := fun i ↦
    (Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply j₁).comp hXm))
      measurable_const measurable_const).mul ((measurable_pi_apply i).comp hXm)
  have hSb : ∀ ω, |S ω| ≤ 1 := fun ω ↦ by simp only [hS]; split_ifs <;> norm_num
  have hSX2 : ∀ i, MemLp (fun ω ↦ S ω * X ω i) 2 P := fun i ↦
    (hX2 i).of_le (hSm i).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hSb ω))
  have h0 : ∀ i, ∫ ω, S ω * (X ω i * e ω) ∂P = 0 := by
    intro i
    have hi : IndepFun (fun ω ↦ S ω * X ω i) e P :=
      hind.comp (φ := fun x : Fin k → ℝ ↦ (if 0 < x j₁ then (1 : ℝ) else 0) * x i) (ψ := id)
        ((Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j₁))
          measurable_const measurable_const).mul (measurable_pi_apply i)) measurable_id
    have e1 : (fun ω ↦ S ω * (X ω i * e ω)) = fun ω ↦ (S ω * X ω i) * e ω := by
      funext ω; ring
    rw [e1, hi.integral_fun_mul_eq_mul_integral (hSX2 i).aestronglyMeasurable
      he2.aestronglyMeasurable, he0, mul_zero]
  refine ⟨h0, ?_⟩
  set Q := Matrix.of fun i l ↦ ∫ ω, S ω * (X ω i * X ω l) ∂P
  have hv : (fun i ↦ ∫ ω, S ω * (X ω i * (X ω ⬝ᵥ β + e ω)) ∂P) = Q *ᵥ β := by
    funext i
    have hint : ∀ l, Integrable (fun ω ↦ S ω * (X ω i * X ω l) * β l) P := fun l ↦ by
      have h := ((hSX2 i).integrable_mul (hX2 l)).mul_const (β l)
      have e : (fun ω ↦ S ω * (X ω i * X ω l) * β l) = fun ω ↦ S ω * X ω i * X ω l * β l := by
        funext ω; ring
      rw [e]
      exact h
    have e1 : (fun ω ↦ S ω * (X ω i * (X ω ⬝ᵥ β + e ω))) =
        fun ω ↦ ∑ l, S ω * (X ω i * X ω l) * β l + S ω * (X ω i * e ω) := by
      funext ω
      simp only [dotProduct]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hie : Integrable (fun ω ↦ S ω * (X ω i * e ω)) P := by
      have h := (hSX2 i).integrable_mul he2
      have e : (fun ω ↦ S ω * (X ω i * e ω)) = fun ω ↦ S ω * X ω i * e ω := by
        funext ω; ring
      rw [e]
      exact h
    rw [e1, integral_add (integrable_finsetSum _ fun l _ ↦ hint l) hie, h0 i, add_zero,
      integral_finsetSum _ fun l _ ↦ hint l]
    simp only [mulVec, dotProduct, Q, Matrix.of_apply, integral_mul_const]
  rw [hv, mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hQ), one_mulVec]

/-- **Hansen, Exercise 27.3(b)**, p. 867, the conditional moments behind the probability limit:
with selection on `Y > 0`, `S = 1{x'β + e > 0}`, `e ~ N(0, σ²)`, at each `x`:
`E[S | X = x] = Φ(x'β/σ)` and `E[SY | X = x] = Φ(x'β/σ)m#(x) = x'βΦ(x'β/σ) + σφ(x'β/σ)`. So
`plim β̂ = E[XX'Φ(X'β/σ)]⁻¹E[XΦ(X'β/σ)(X'β + σλ(X'β/σ))]`. -/
theorem exercise_27_3_b_moments {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β : Fin k → ℝ) :
    P.real {ω | 0 < x ⬝ᵥ β + e ω} = normCDF (x ⬝ᵥ β / √(v : ℝ)) ∧
      ∫ ω, censY (x ⬝ᵥ β + e ω) ∂P =
        normCDF (x ⬝ᵥ β / √(v : ℝ)) * truncMean √(v : ℝ) (x ⬝ᵥ β) := by
  have hP := he.isProbabilityMeasure
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  refine ⟨?_, ?_⟩
  · have h := (cens_prob hv he hem x β).2
    have hc : {ω | 0 < x ⬝ᵥ β + e ω} = {ω | censY (x ⬝ᵥ β + e ω) = 0}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, cens_eq_zero_iff, not_le]
    have hm : MeasurableSet {ω | censY (x ⬝ᵥ β + e ω) = 0} :=
      measurableSet_eq_fun ((measurable_const.add hem).max measurable_const) measurable_const
    rw [hc, probReal_compl_eq_one_sub hm, h, neg_div, ncdf_neg, sub_sub_cancel]
  · rw [eq_27_2 hv he hem x β, censMean, truncMean, millsLower]
    have := (ncdf_pos (x ⬝ᵥ β / √(v : ℝ))).ne'
    field_simp

/-- **Hansen, Exercise 27.3(b)**, p. 867: OLS on the sample with `Y > 0` is inconsistent. With an
intercept only (`X = 1`, `Y = β + e`) the selected-sample least squares coefficient is
`E[SY]/E[S] = β + σλ(β/σ) > β`. -/
theorem exercise_27_3_b {P : Measure Ω} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (β : ℝ) :
    (∫ ω, censY (β + e ω) ∂P) / P.real {ω | 0 < β + e ω} = β + √(v : ℝ) * millsLower (β / √(v : ℝ))
      ∧ β < β + √(v : ℝ) * millsLower (β / √(v : ℝ)) := by
  have h := exercise_27_3_b_moments (k := 1) hv he hem (fun _ ↦ 1) (fun _ ↦ β)
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    one_mul] at h
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  refine ⟨?_, by linarith [mul_pos hσ (ncdf_millsLower_pos (β / √(v : ℝ)))]⟩
  rw [h.1, h.2, truncMean]
  have := (ncdf_pos (β / √(v : ℝ))).ne'
  field_simp

/-- Hansen, Exercise 27.4, p. 867: the NLLS criterion for the censored mean (27.2),
`n⁻¹ Σ (Yᵢ − m(Xᵢ; β, σ))²`, `m(x; β, σ) = x'βΦ(x'β/σ) + σφ(x'β/σ)`. -/
noncomputable def nllsCens {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i - censMean σ (X i ⬝ᵥ β)) ^ 2

/-- Hansen, Exercise 27.5, p. 867: the NLLS criterion for the truncated mean (27.3),
`n⁻¹ Σ_{Yᵢ>0} (Yᵢ − m#(Xᵢ; β, σ))²`, `m#(x; β, σ) = x'β + σλ(x'β/σ)`. -/
noncomputable def nllsTrunc {k : ℕ} (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ) (n : ℕ) (β : Fin k → ℝ)
    (σ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
    (Y i - truncMean σ (X i ⬝ᵥ β)) ^ 2

/-- If `E[W] = m₀` (and `E W² < ∞`) then `E(W − c)² = E(W − m₀)² + (m₀ − c)²`. -/
theorem ex_sq_decomp {Q : Measure Ω} [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : MemLp W 2 Q)
    {m₀ : ℝ} (hm : ∫ ω, W ω ∂Q = m₀) (c : ℝ) :
    ∫ ω, (W ω - c) ^ 2 ∂Q = ∫ ω, (W ω - m₀) ^ 2 ∂Q + (m₀ - c) ^ 2 := by
  have hWi : Integrable W Q := hW.integrable one_le_two
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) Q := hW.integrable_sq
  have e1 : ∀ d : ℝ, (fun ω ↦ (W ω - d) ^ 2) = fun ω ↦ W ω ^ 2 - 2 * d * W ω + d ^ 2 :=
    fun d ↦ funext fun ω ↦ by ring
  have key : ∀ d : ℝ, ∫ ω, (W ω - d) ^ 2 ∂Q = ∫ ω, W ω ^ 2 ∂Q - 2 * d * m₀ + d ^ 2 := by
    intro d
    rw [e1 d, integral_add (f := fun ω ↦ W ω ^ 2 - 2 * d * W ω) (g := fun _ ↦ d ^ 2)
      (hW2.sub (hWi.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ W ω ^ 2) (g := fun ω ↦ 2 * d * W ω) hW2 (hWi.const_mul _),
      integral_const_mul, integral_const, hm, probReal_univ, one_smul]
  rw [key c, key m₀]
  ring

/-- **Hansen, Exercise 27.4**, p. 867: the NLLS estimator based on (27.2) is identified pointwise:
at each `x`, the true `(β, σ)` minimises `E[(Y − m(x; b, s))² | X = x]` over all `(b, s)`,
because `m(x; β, σ) = E[Y | X = x]` (`eq_27_2`). -/
theorem exercise_27_4 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β b : Fin k → ℝ) (s : ℝ) :
    ∫ ω, (censY (x ⬝ᵥ β + e ω) - censMean √(v : ℝ) (x ⬝ᵥ β)) ^ 2 ∂P ≤
      ∫ ω, (censY (x ⬝ᵥ β + e ω) - censMean s (x ⬝ᵥ b)) ^ 2 ∂P := by
  have hP := he.isProbabilityMeasure
  have hY2 : MemLp (fun ω ↦ censY (x ⬝ᵥ β + e ω)) 2 P := by
    have h2 : MemLp (fun ω ↦ x ⬝ᵥ β + e ω) 2 P :=
      (cens_hasLaw_latent he x β).hasGaussianLaw.memLp_two
    have hm : Measurable fun ω ↦ censY (x ⬝ᵥ β + e ω) :=
      (measurable_const.add hem).max measurable_const
    refine h2.of_le hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact cens_abs_le _
  rw [ex_sq_decomp hY2 (eq_27_2 hv he hem x β) (censMean s (x ⬝ᵥ b))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Hansen, Exercise 27.5**, p. 867: the NLLS estimator based on (27.3) is identified pointwise:
at each `x`, the true `(β, σ)` minimises `E[(Y − m#(x; b, s))² | X = x, Y > 0]`, because
`m#(x; β, σ) = E[Y | X = x, Y > 0]` (`eq_27_3`). -/
theorem exercise_27_5 {P : Measure Ω} {k : ℕ} {e : Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (he : HasLaw e (gaussianReal 0 v) P) (hem : Measurable e) (x β b : Fin k → ℝ) (s : ℝ) :
    ∫ ω, (x ⬝ᵥ β + e ω - truncMean √(v : ℝ) (x ⬝ᵥ β)) ^ 2
        ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) ≤
      ∫ ω, (x ⬝ᵥ β + e ω - truncMean s (x ⬝ᵥ b)) ^ 2
        ∂(P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) := by
  have hP := he.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hlaw := cens_hasLaw_latent he x β
  have hne : P ((fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0) ≠ 0 := by
    rw [← Measure.map_apply hYm measurableSet_Ioi, hlaw.map_eq]
    exact tn_measure_Ioi_ne_zero _ hv 0
  have := cond_isProbabilityMeasure hne
  have hc := tn_hasLaw_cond hlaw hYm (measurableSet_Ioi (a := (0 : ℝ)))
  have hY2 : MemLp (fun ω ↦ x ⬝ᵥ β + e ω) 2 (P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]) := by
    have h := tn_memLp_cond (x ⬝ᵥ β) v (s := Set.Ioi 0) (by
      exact tn_measure_Ioi_ne_zero _ hv 0)
    have h' : MemLp id 2 ((P[|(fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' Set.Ioi 0]).map
        fun ω ↦ x ⬝ᵥ β + e ω) := by
      rw [hc.map_eq]
      exact h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hc.aemeasurable).1 h'
  rw [ex_sq_decomp hY2 (eq_27_3 hv he hem x β) (truncMean s (x ⬝ᵥ b))]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Hansen, Exercise 27.6**, p. 868: the heteroskedastic Tobit model
`Y* = β₀ + Xβ₁ + e`, `e | X ~ N(0, σ²(X))`, `σ²(X) = γ₀ + X²γ₁`, `γ₀, γ₁ > 0`, `Y = max(Y*, 0)`.
The conditional density of `Y` given `X` is the Tobit density at `(β₀ + Xβ₁, σ²(X))`, and the
log likelihood is
`Σ_{Yᵢ=0} log Φ(−(β₀ + Xᵢβ₁)/σ(Xᵢ)) − ½ Σ_{Yᵢ>0}(log(2πσ²(Xᵢ)) + (Yᵢ − β₀ − Xᵢβ₁)²/σ²(Xᵢ))`. -/
theorem exercise_27_6 (Y X : ℕ → ℝ) (n : ℕ) (hY : ∀ i, 0 ≤ Y i) (β₀ β₁ : ℝ) {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    ∑ i ∈ Finset.range n,
        Real.log (hansenTobitDens √(γ₀ + X i ^ 2 * γ₁) (β₀ + X i * β₁) (Y i)) =
      ∑ i ∈ (Finset.range n).filter (fun i ↦ Y i = 0),
          Real.log (normCDF (-(β₀ + X i * β₁) / √(γ₀ + X i ^ 2 * γ₁))) -
        (1 / 2) * ∑ i ∈ (Finset.range n).filter (fun i ↦ 0 < Y i),
          (Real.log (2 * Real.pi * (γ₀ + X i ^ 2 * γ₁)) +
            (Y i - (β₀ + X i * β₁)) ^ 2 / (γ₀ + X i ^ 2 * γ₁)) := by
  have hpos : ∀ i, 0 < γ₀ + X i ^ 2 * γ₁ := fun i ↦ by positivity
  -- each term is the homoskedastic Tobit log density at `σ²(Xᵢ)`
  have h1 : ∀ i, Real.log (hansenTobitDens √(γ₀ + X i ^ 2 * γ₁) (β₀ + X i * β₁) (Y i)) =
      tobitLik (fun _ ↦ Y i) (fun _ ↦ ![1, X i]) 1 ![β₀, β₁] (γ₀ + X i ^ 2 * γ₁) := by
    intro i
    have h := tobit_loglik (fun _ ↦ Y i) (fun _ ↦ ![1, X i]) 1 (fun _ ↦ hY i) ![β₀, β₁]
      (hpos i)
    simp only [Finset.sum_range_one] at h
    rw [← h]
    simp [dotProduct, Fin.sum_univ_two]
  simp_rw [h1]
  unfold tobitLik
  simp only [Finset.sum_filter, Finset.sum_range_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]

end Hansen.CensoringSelection

set_option linter.style.longLine false
#print axioms Hansen.CensoringSelection.censY
#print axioms Hansen.CensoringSelection.eq_27_1
#print axioms Hansen.CensoringSelection.cens_le
#print axioms Hansen.CensoringSelection.cens_abs_le
#print axioms Hansen.CensoringSelection.cens_eq_zero_iff
#print axioms Hansen.CensoringSelection.cens_hasLaw_latent
#print axioms Hansen.CensoringSelection.cens_prob
#print axioms Hansen.CensoringSelection.censMean
#print axioms Hansen.CensoringSelection.truncMean
#print axioms Hansen.CensoringSelection.eq_27_2
#print axioms Hansen.CensoringSelection.eq_27_3
#print axioms Hansen.CensoringSelection.cens_mean_order
#print axioms Hansen.CensoringSelection.cens_hasDerivAt_censMean
#print axioms Hansen.CensoringSelection.cens_hasDerivAt_truncMean
#print axioms Hansen.CensoringSelection.cens_factor_bounds
#print axioms Hansen.CensoringSelection.cens_hasFDerivAt_censored
#print axioms Hansen.CensoringSelection.cens_hasFDerivAt_truncated
#print axioms Hansen.CensoringSelection.greene_partial
#print axioms Hansen.CensoringSelection.greene_goldberger
#print axioms Hansen.CensoringSelection.greene_shift
#print axioms Hansen.CensoringSelection.greene_pair
#print axioms Hansen.CensoringSelection.greene_pair_coord
#print axioms Hansen.CensoringSelection.greene_index_gauss
#print axioms Hansen.CensoringSelection.greene_mean
#print axioms Hansen.CensoringSelection.greene_latent_law
#print axioms Hansen.CensoringSelection.greene_var_eq
#print axioms Hansen.CensoringSelection.greene_cross
#print axioms Hansen.CensoringSelection.eq_27_4
#print axioms Hansen.CensoringSelection.greeneP
#print axioms Hansen.CensoringSelection.greene_coord_laws
#print axioms Hansen.CensoringSelection.greene_instance
#print axioms Hansen.CensoringSelection.tobitCdf
#print axioms Hansen.CensoringSelection.tobit_cdf
#print axioms Hansen.CensoringSelection.hansenTobitDens
#print axioms Hansen.CensoringSelection.tobit_dens_eq
#print axioms Hansen.CensoringSelection.tobit_density
#print axioms Hansen.CensoringSelection.tobitLik
#print axioms Hansen.CensoringSelection.tobit_loglik
#print axioms Hansen.CensoringSelection.olsenLik
#print axioms Hansen.CensoringSelection.eq_27_5
#print axioms Hansen.CensoringSelection.tobit_olsen_eq_hayashi
#print axioms Hansen.CensoringSelection.tobit_olsen_concave
#print axioms Hansen.CensoringSelection.millsLowerDeriv
#print axioms Hansen.CensoringSelection.tobit_millsLowerDeriv_neg
#print axioms Hansen.CensoringSelection.tobit_hasFDerivAt_logcdf
#print axioms Hansen.CensoringSelection.tobit_hasFDerivAt_score
#print axioms Hansen.CensoringSelection.tobitHess
#print axioms Hansen.CensoringSelection.tobit_hess_quad
#print axioms Hansen.CensoringSelection.tobit_hess_nsd
#print axioms Hansen.CensoringSelection.tobit_hess_nd
#print axioms Hansen.CensoringSelection.tobit_hess_nd_printed_false
#print axioms Hansen.CensoringSelection.tobitParams
#print axioms Hansen.CensoringSelection.tcons_params_open
#print axioms Hansen.CensoringSelection.tcons_params_convex
#print axioms Hansen.CensoringSelection.tcons_dens_pos
#print axioms Hansen.CensoringSelection.tcons_var_pos
#print axioms Hansen.CensoringSelection.tcons_dens_eq_exp
#print axioms Hansen.CensoringSelection.tcons_density
#print axioms Hansen.CensoringSelection.tcons_logFt_measurable
#print axioms Hansen.CensoringSelection.tcons_abs_le
#print axioms Hansen.CensoringSelection.tcons_integrable
#print axioms Hansen.CensoringSelection.tcons_ident_pointwise
#print axioms Hansen.CensoringSelection.tcons_ident
#print axioms Hansen.CensoringSelection.tobit_consistent
#print axioms Hansen.CensoringSelection.tobit_isCondDensity
#print axioms Hansen.CensoringSelection.tobit_consistent_instance
#print axioms Hansen.CensoringSelection.tanXv
#print axioms Hansen.CensoringSelection.tanEv
#print axioms Hansen.CensoringSelection.tanUv
#print axioms Hansen.CensoringSelection.tan_xv_dot
#print axioms Hansen.CensoringSelection.tan_ev_dot
#print axioms Hansen.CensoringSelection.tan_uv_dot
#print axioms Hansen.CensoringSelection.tan_logitL_comb
#print axioms Hansen.CensoringSelection.tan_logitL_smul
#print axioms Hansen.CensoringSelection.tanScore
#print axioms Hansen.CensoringSelection.tanHess
#print axioms Hansen.CensoringSelection.tanDm
#print axioms Hansen.CensoringSelection.tanD2
#print axioms Hansen.CensoringSelection.tan_hasFDerivAt_dot
#print axioms Hansen.CensoringSelection.tan_hasFDerivAt_logFt
#print axioms Hansen.CensoringSelection.tan_hasFDerivAt_score
#print axioms Hansen.CensoringSelection.tan_jac
#print axioms Hansen.CensoringSelection.tan_integral_Ioi_cube
#print axioms Hansen.CensoringSelection.tan_integral_Ioi_four
#print axioms Hansen.CensoringSelection.tan_intN_pow
#print axioms Hansen.CensoringSelection.tan_split
#print axioms Hansen.CensoringSelection.tanS1
#print axioms Hansen.CensoringSelection.tanS2
#print axioms Hansen.CensoringSelection.tanG1
#print axioms Hansen.CensoringSelection.tanG2
#print axioms Hansen.CensoringSelection.tanG3
#print axioms Hansen.CensoringSelection.tan_M
#print axioms Hansen.CensoringSelection.tan_iOn
#print axioms Hansen.CensoringSelection.tan_intN_poly
#print axioms Hansen.CensoringSelection.tan_poly_Ioi
#print axioms Hansen.CensoringSelection.tan_split_poly
#print axioms Hansen.CensoringSelection.tan_S1
#print axioms Hansen.CensoringSelection.tan_S2
#print axioms Hansen.CensoringSelection.tan_G1
#print axioms Hansen.CensoringSelection.tan_G2
#print axioms Hansen.CensoringSelection.tan_G3
#print axioms Hansen.CensoringSelection.tan_ite_integrable
#print axioms Hansen.CensoringSelection.tan_G_integrable
#print axioms Hansen.CensoringSelection.tan_S_integrable
#print axioms Hansen.CensoringSelection.tan_uv_eq
#print axioms Hansen.CensoringSelection.tanObs
#print axioms Hansen.CensoringSelection.tan_obs_pos
#print axioms Hansen.CensoringSelection.tan_score_obs
#print axioms Hansen.CensoringSelection.tan_info_obs
#print axioms Hansen.CensoringSelection.tan_integral_eq_zero
#print axioms Hansen.CensoringSelection.tan_millsLower_continuous
#print axioms Hansen.CensoringSelection.tan_millsLowerDeriv_continuous
#print axioms Hansen.CensoringSelection.tan_abs_millsLowerDeriv_le
#print axioms Hansen.CensoringSelection.tan_xv_continuous
#print axioms Hansen.CensoringSelection.tan_uv_continuous
#print axioms Hansen.CensoringSelection.tan_score_measurable
#print axioms Hansen.CensoringSelection.tan_hess_measurable
#print axioms Hansen.CensoringSelection.tan_hess_continuousOn
#print axioms Hansen.CensoringSelection.tan_obs_continuous
#print axioms Hansen.CensoringSelection.tanEnv
#print axioms Hansen.CensoringSelection.tan_xv_abs_le
#print axioms Hansen.CensoringSelection.tan_uv_abs_le
#print axioms Hansen.CensoringSelection.tan_ev_abs_le
#print axioms Hansen.CensoringSelection.tan_hess_abs_le
#print axioms Hansen.CensoringSelection.tan_a_abs_le
#print axioms Hansen.CensoringSelection.tan_S1_abs_le
#print axioms Hansen.CensoringSelection.tan_S2_abs_le
#print axioms Hansen.CensoringSelection.tan_score_obs_abs_le
#print axioms Hansen.CensoringSelection.tan_obs_env_le
#print axioms Hansen.CensoringSelection.tan_prod_integrable
#print axioms Hansen.CensoringSelection.tan_dom_integrable
#print axioms Hansen.CensoringSelection.tan_score_sq_le
#print axioms Hansen.CensoringSelection.tan_hess_obs_le
#print axioms Hansen.CensoringSelection.tan_obs_measurable
#print axioms Hansen.CensoringSelection.tan_score_memLp
#print axioms Hansen.CensoringSelection.tan_hess_integrable
#print axioms Hansen.CensoringSelection.tan_score_mean
#print axioms Hansen.CensoringSelection.tan_info_zero
#print axioms Hansen.CensoringSelection.tan_score_comb
#print axioms Hansen.CensoringSelection.tan_info_det_ne_zero
#print axioms Hansen.CensoringSelection.tan_model_obs
#print axioms Hansen.CensoringSelection.tan_z_law
#print axioms Hansen.CensoringSelection.tan_memLp_y
#print axioms Hansen.CensoringSelection.tobit_consistent_model
#print axioms Hansen.CensoringSelection.tobit_asymptotic_normality
#print axioms Hansen.CensoringSelection.tan_logFt_continuousOn
#print axioms Hansen.CensoringSelection.tobit_asymptotic_normality_instance
#print axioms Hansen.CensoringSelection.obsLaw
#print axioms Hansen.CensoringSelection.ident_obs_cdf
#print axioms Hansen.CensoringSelection.ident_np
#print axioms Hansen.CensoringSelection.identPM
#print axioms Hansen.CensoringSelection.ident_obsLaw_pm
#print axioms Hansen.CensoringSelection.ident_np_needs_strictMono
#print axioms Hansen.CensoringSelection.ident_intercept_not_identified
#print axioms Hansen.CensoringSelection.censored_quantile
#print axioms Hansen.CensoringSelection.censored_quantile_identified
#print axioms Hansen.CensoringSelection.censored_quantile_not_identified
#print axioms Hansen.CensoringSelection.clad_median
#print axioms Hansen.CensoringSelection.cladCrit
#print axioms Hansen.CensoringSelection.cqrCrit
#print axioms Hansen.CensoringSelection.clad_eq_cqr
#print axioms Hansen.CensoringSelection.cqr_one_obs
#print axioms Hansen.CensoringSelection.cqr_not_convex
#print axioms Hansen.CensoringSelection.cqr_not_concave
#print axioms Hansen.CensoringSelection.cqr_integrable
#print axioms Hansen.CensoringSelection.cqr_isMinOn
#print axioms Hansen.CensoringSelection.sel_cef
#print axioms Hansen.CensoringSelection.sel_projection
#print axioms Hansen.CensoringSelection.sel_mills
#print axioms Hansen.CensoringSelection.eq_27_6
#print axioms Hansen.CensoringSelection.sel_eq_27_3
#print axioms Hansen.CensoringSelection.sel_no_bias_iff
#print axioms Hansen.CensoringSelection.sel_intercept_shift
#print axioms Hansen.CensoringSelection.sel_propensity
#print axioms Hansen.CensoringSelection.sel_propensity_identifies
#print axioms Hansen.CensoringSelection.selH1
#print axioms Hansen.CensoringSelection.eq_27_8
#print axioms Hansen.CensoringSelection.eq_27_9
#print axioms Hansen.CensoringSelection.eq_27_10
#print axioms Hansen.CensoringSelection.sel_h1_normal
#print axioms Hansen.CensoringSelection.exercise_27_7
#print axioms Hansen.CensoringSelection.sel_h3_normal
#print axioms Hansen.CensoringSelection.eq_27_7
#print axioms Hansen.CensoringSelection.exercise_27_8
#print axioms Hansen.CensoringSelection.heck_selection_prob
#print axioms Hansen.CensoringSelection.heck_condDistrib
#print axioms Hansen.CensoringSelection.heck_cond_prob
#print axioms Hansen.CensoringSelection.heck_joint
#print axioms Hansen.CensoringSelection.heck_var_printed_false
#print axioms Hansen.CensoringSelection.heckDens
#print axioms Hansen.CensoringSelection.heckLogLik
#print axioms Hansen.CensoringSelection.heck_loglik
#print axioms Hansen.CensoringSelection.heckitW
#print axioms Hansen.CensoringSelection.heckitW_dot
#print axioms Hansen.CensoringSelection.heckit_moment
#print axioms Hansen.CensoringSelection.heckit_sandwich_just
#print axioms Hansen.CensoringSelection.heckit_avar_block
#print axioms Hansen.CensoringSelection.heckit_avar_exog
#print axioms Hansen.CensoringSelection.heckit_exog_moment
#print axioms Hansen.CensoringSelection.hkaSel
#print axioms Hansen.CensoringSelection.hkaGam
#print axioms Hansen.CensoringSelection.hkaB
#print axioms Hansen.CensoringSelection.hkaProbit
#print axioms Hansen.CensoringSelection.hkaLS
#print axioms Hansen.CensoringSelection.hkaG
#print axioms Hansen.CensoringSelection.hkaZv
#print axioms Hansen.CensoringSelection.hkaPad
#print axioms Hansen.CensoringSelection.hkaRow
#print axioms Hansen.CensoringSelection.hkaDg
#print axioms Hansen.CensoringSelection.hka_append_dot
#print axioms Hansen.CensoringSelection.hka_zv_dot
#print axioms Hansen.CensoringSelection.hka_pad_dot
#print axioms Hansen.CensoringSelection.hka_heckitW_eq
#print axioms Hansen.CensoringSelection.hka_W_dot
#print axioms Hansen.CensoringSelection.hka_hasFDerivAt
#print axioms Hansen.CensoringSelection.hka_integral_indep
#print axioms Hansen.CensoringSelection.hka_sel_mem
#print axioms Hansen.CensoringSelection.hka_sel_measurable
#print axioms Hansen.CensoringSelection.hka_inner
#print axioms Hansen.CensoringSelection.hkaObs
#print axioms Hansen.CensoringSelection.hka_obs_measurable
#print axioms Hansen.CensoringSelection.hka_cond
#print axioms Hansen.CensoringSelection.hkaEnv
#print axioms Hansen.CensoringSelection.hkaK
#print axioms Hansen.CensoringSelection.hka_dot_abs_le
#print axioms Hansen.CensoringSelection.hka_sum_le
#print axioms Hansen.CensoringSelection.hka_R0
#print axioms Hansen.CensoringSelection.hka_zv_abs_le
#print axioms Hansen.CensoringSelection.hka_pad_abs_le
#print axioms Hansen.CensoringSelection.hka_mills_le
#print axioms Hansen.CensoringSelection.hka_W_le
#print axioms Hansen.CensoringSelection.hka_res_le
#print axioms Hansen.CensoringSelection.hka_probit_le
#print axioms Hansen.CensoringSelection.hka_ls_le
#print axioms Hansen.CensoringSelection.hka_G_abs_le
#print axioms Hansen.CensoringSelection.hka_rowP_le
#print axioms Hansen.CensoringSelection.hka_rowL_le
#print axioms Hansen.CensoringSelection.hka_row_abs_le
#print axioms Hansen.CensoringSelection.hka_gam_continuous
#print axioms Hansen.CensoringSelection.hka_b_continuous
#print axioms Hansen.CensoringSelection.hka_zv_continuous
#print axioms Hansen.CensoringSelection.hka_pad_continuous
#print axioms Hansen.CensoringSelection.hka_heckitW_continuous
#print axioms Hansen.CensoringSelection.hka_G_continuous
#print axioms Hansen.CensoringSelection.hka_row_continuous
#print axioms Hansen.CensoringSelection.hka_env_continuous
#print axioms Hansen.CensoringSelection.hka_obs_meas
#print axioms Hansen.CensoringSelection.hka_env_nonneg
#print axioms Hansen.CensoringSelection.hka_env_obs_le
#print axioms Hansen.CensoringSelection.hka_env_memLp
#print axioms Hansen.CensoringSelection.hka_env_pow_integrable
#print axioms Hansen.CensoringSelection.hka_dom_integrable
#print axioms Hansen.CensoringSelection.hkaH
#print axioms Hansen.CensoringSelection.hka_H_self
#print axioms Hansen.CensoringSelection.hka_H_eq
#print axioms Hansen.CensoringSelection.hka_H_sign
#print axioms Hansen.CensoringSelection.hka_gam_append
#print axioms Hansen.CensoringSelection.hka_b_append
#print axioms Hansen.CensoringSelection.hka_append_gam_b
#print axioms Hansen.CensoringSelection.hka_G_data_meas
#print axioms Hansen.CensoringSelection.hka_row_data_meas
#print axioms Hansen.CensoringSelection.hka_G_unc_meas
#print axioms Hansen.CensoringSelection.hka_row_unc_meas
#print axioms Hansen.CensoringSelection.hka_mom_probit
#print axioms Hansen.CensoringSelection.hka_mom_ls
#print axioms Hansen.CensoringSelection.hkaM
#print axioms Hansen.CensoringSelection.hka_W_env_le
#print axioms Hansen.CensoringSelection.hka_W_data_meas
#print axioms Hansen.CensoringSelection.hka_WW_integrable
#print axioms Hansen.CensoringSelection.hka_M_mulVec
#print axioms Hansen.CensoringSelection.hka_H_abs_le
#print axioms Hansen.CensoringSelection.hka_zH_integrable
#print axioms Hansen.CensoringSelection.hka_ident
#print axioms Hansen.CensoringSelection.hka_quadForm_one_nonneg
#print axioms Hansen.CensoringSelection.hka_twoStep_isMax
#print axioms Hansen.CensoringSelection.heckit_consistent
#print axioms Hansen.CensoringSelection.hka_jac
#print axioms Hansen.CensoringSelection.hka_row12
#print axioms Hansen.CensoringSelection.hka_row11
#print axioms Hansen.CensoringSelection.hka_Q22
#print axioms Hansen.CensoringSelection.hka_rank
#print axioms Hansen.CensoringSelection.heckit_asymptotic_normality
#print axioms Hansen.CensoringSelection.hka_reindex_sandwich
#print axioms Hansen.CensoringSelection.hkaQ
#print axioms Hansen.CensoringSelection.hkaOm
#print axioms Hansen.CensoringSelection.hkaGen
#print axioms Hansen.CensoringSelection.heckit_avar_generated
#print axioms Hansen.CensoringSelection.hka_sel_integral
#print axioms Hansen.CensoringSelection.hka_rad_integral
#print axioms Hansen.CensoringSelection.hka_gmmObjective_continuous
#print axioms Hansen.CensoringSelection.hka_gmmObjective_measurable
#print axioms Hansen.CensoringSelection.heckit_asymptotic_normality_instance
#print axioms Hansen.CensoringSelection.honoreShift
#print axioms Hansen.CensoringSelection.honoreRefl
#print axioms Hansen.CensoringSelection.honore_measurable_shift
#print axioms Hansen.CensoringSelection.honore_measurable_refl
#print axioms Hansen.CensoringSelection.honore_symmetry
#print axioms Hansen.CensoringSelection.honore_needs_exchangeable
#print axioms Hansen.CensoringSelection.honore_point_printed
#print axioms Hansen.CensoringSelection.exercise_27_1
#print axioms Hansen.CensoringSelection.truncAboveMean
#print axioms Hansen.CensoringSelection.exercise_27_2_a
#print axioms Hansen.CensoringSelection.exercise_27_2_b
#print axioms Hansen.CensoringSelection.exercise_27_2_c
#print axioms Hansen.CensoringSelection.exercise_27_3_a
#print axioms Hansen.CensoringSelection.exercise_27_3_b_moments
#print axioms Hansen.CensoringSelection.exercise_27_3_b
#print axioms Hansen.CensoringSelection.nllsCens
#print axioms Hansen.CensoringSelection.nllsTrunc
#print axioms Hansen.CensoringSelection.ex_sq_decomp
#print axioms Hansen.CensoringSelection.exercise_27_4
#print axioms Hansen.CensoringSelection.exercise_27_5
#print axioms Hansen.CensoringSelection.exercise_27_6
