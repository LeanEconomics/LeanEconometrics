/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.TruncatedNormal
import EMFSamplingDistributions.MillsRatio
import HAYMaximumLikelihoodExamples.Tobit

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
