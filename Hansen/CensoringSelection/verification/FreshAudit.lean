import EMFSamplingDistributions.TruncatedNormal
import EMFSamplingDistributions.MillsRatio
import HAYMaximumLikelihoodExamples.Tobit
import EMFSamplingDistributions.GaussianConditioning
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import EMFExtremumEstimators.MaximumLikelihood
import EMFErgodicStationary.Ergodic
import HANQuantileRegression.Conditional
import Mathlib.Probability.CDF
import HANBinaryChoice.IVProbit
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import HAYSingleEquationGMM.Setup
import Mathlib.LinearAlgebra.Matrix.SchurComplement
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

Not formalised (open item): verifying the regularity conditions of `prop_13_1` (consistency,
dominance of the Jacobian, CLT) for the Heckman moment function, i.e. Heckman's consistency and
asymptotic normality theorem itself, which the text cites.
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
