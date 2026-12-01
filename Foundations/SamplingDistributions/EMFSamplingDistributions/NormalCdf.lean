/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.Quantile
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The standard normal density and distribution function

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §5.2, p. 138, Chapters
25 and 27, and Hayashi, *Econometrics* (2000), §§8.1–8.3, pp. 507–521. Mathlib has the Gaussian
law `gaussianReal` and its density `gaussianPDFReal`, but no calculus of `Φ`; this module builds
it.

Defined: the standard normal density `φ` (`normPDF`), distribution function `Φ` (`normCDF`, the
`cdf` of `gaussianReal 0 1`), Hansen's inverse Mills ratio `λ(t) = φ(t)/Φ(t)` (`millsLower`,
Hansen (25.17) and (27.3)) and Hayashi's inverse Mills ratio (hazard function)
`λ(v) = φ(v)/(1 − Φ(v))` (`millsUpper`, Hayashi p. 512). The two are mirror images:
`millsUpper v = millsLower (−v)` (`ncdf_millsUpper_eq`).

Proved: the closed form, positivity, symmetry and derivative `φ' = −xφ` of `φ`; `Φ` as an
integral of `φ`, `Φ(−x) = 1 − Φ(x)`, `0 < Φ < 1`, `Φ' = φ`, strict monotonicity and the limits;
and the partial moments `∫_c^∞ xφ = φ(c)`, `∫_c^∞ x²φ = cφ(c) + 1 − Φ(c)` and their lower-tail
versions, from which the truncated-normal moments (`TruncatedNormal`) follow.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology

/-- The standard normal density `φ(x) = (2π)^{−1/2} exp(−x²/2)` (Hansen, §5.2, p. 138). -/
noncomputable def normPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal distribution function `Φ(x) = P(Z ≤ x)`, `Z ~ N(0, 1)` (Hansen, §5.2,
p. 138). -/
noncomputable def normCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Hansen's inverse Mills ratio `λ(t) = φ(t)/Φ(t)` (Hansen, (25.17), p. 826, and (27.3),
p. 856). -/
noncomputable def millsLower (t : ℝ) : ℝ := normPDF t / normCDF t

/-- Hayashi's inverse Mills ratio (hazard function) `λ(v) = φ(v)/(1 − Φ(v))` (Hayashi, p. 512,
below (8.2.4)). -/
noncomputable def millsUpper (v : ℝ) : ℝ := normPDF v / (1 - normCDF v)

/-- The closed form of `φ`. -/
theorem ncdf_pdf_eq (x : ℝ) :
    normPDF x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [normPDF, gaussianPDFReal_def]

/-- `φ > 0`. -/
theorem ncdf_pdf_pos (x : ℝ) : 0 < normPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- `φ` is even. -/
theorem ncdf_pdf_neg (x : ℝ) : normPDF (-x) = normPDF x := by
  simp only [ncdf_pdf_eq, neg_sq]

/-- `φ(x) ≤ φ(0) = (2π)^{−1/2}`. -/
theorem ncdf_pdf_le (x : ℝ) : normPDF x ≤ (√(2 * Real.pi))⁻¹ := by
  rw [ncdf_pdf_eq]
  have h1 : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have h2 : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  nlinarith

/-- `φ(0) < 1/2`, since `2π > 4`. -/
theorem ncdf_pdf_lt_half (x : ℝ) : normPDF x < 1 / 2 := by
  refine (ncdf_pdf_le x).trans_lt ?_
  have h4 : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hs : (2 : ℝ) < √(2 * Real.pi) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  linarith

/-- The derivative of the density: `φ'(x) = −xφ(x)`. -/
theorem ncdf_hasDerivAt_pdf (x : ℝ) : HasDerivAt normPDF (-x * normPDF x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / 2) (-x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (-1 / 2 : ℝ)
    convert h using 1
    · funext y; ring
    · push_cast; ring
  have he := h1.exp
  have hf : normPDF = fun y ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2) := by
    funext y; exact ncdf_pdf_eq y
  rw [hf]
  convert he.const_mul (√(2 * Real.pi))⁻¹ using 1
  ring

/-- `φ` is continuous. -/
theorem ncdf_continuous_pdf : Continuous normPDF :=
  continuous_iff_continuousAt.2 fun x ↦ (ncdf_hasDerivAt_pdf x).continuousAt

/-- Integrability of `xⁿ φ(x)` on the line. -/
theorem ncdf_integrable_pow_mul_pdf (n : ℕ) : Integrable (fun x ↦ x ^ n * normPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := (n : ℝ)) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h2 := h.const_mul (√(2 * Real.pi))⁻¹
  refine h2.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Real.rpow_natCast, ncdf_pdf_eq]
  ring_nf

/-- Integrability of `φ`. -/
theorem ncdf_integrable_pdf : Integrable normPDF := by
  simpa using ncdf_integrable_pow_mul_pdf 0

/-- Integrals against `N(0, 1)` are Lebesgue integrals against `φ`, on any measurable set. -/
theorem ncdf_setIntegral_eq {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂(gaussianReal 0 1) = ∫ x in s, normPDF x * f x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, restrict_withDensity hs,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF, normPDF]

/-- The probability of a measurable set under `N(0, 1)` is the integral of `φ` over it. -/
theorem ncdf_measureReal_eq {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal 0 1).real s = ∫ x in s, normPDF x := by
  have h := ncdf_setIntegral_eq hs (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul] at h
  rw [measureReal_restrict_apply_univ] at h
  exact h

/-- `Φ(x) = ∫_{−∞}^x φ`. -/
theorem ncdf_eq_integral (x : ℝ) : normCDF x = ∫ y in Set.Iic x, normPDF y := by
  rw [normCDF, cdf_eq_real, ncdf_measureReal_eq measurableSet_Iic]

/-- `1 − Φ(x) = ∫_x^∞ φ`. -/
theorem ncdf_one_sub_eq_integral (x : ℝ) : 1 - normCDF x = ∫ y in Set.Ioi x, normPDF y := by
  rw [normCDF, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic,
    ncdf_measureReal_eq measurableSet_Ioi]

/-- `N(0, 1)` has no atoms. -/
theorem ncdf_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton x

/-- Symmetry: `Φ(−x) = 1 − Φ(x)`. -/
theorem ncdf_neg (x : ℝ) : normCDF (-x) = 1 - normCDF x := by
  have hs : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  exact quantile_cdf_neg _ ncdf_singleton hs x

/-- `Φ` is continuous. -/
theorem ncdf_continuous : Continuous normCDF :=
  quantile_cdf_continuous _ ncdf_singleton

/-- `Φ(b) − Φ(a) = ∫_a^b φ`. -/
theorem ncdf_sub_eq_intervalIntegral (a b : ℝ) :
    normCDF b - normCDF a = ∫ y in a..b, normPDF y := by
  rw [ncdf_eq_integral, ncdf_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic ncdf_integrable_pdf.integrableOn
    ncdf_integrable_pdf.integrableOn

/-- `Φ' = φ`. -/
theorem ncdf_hasDerivAt (x : ℝ) : HasDerivAt normCDF (normPDF x) x := by
  have h : normCDF = fun y ↦ normCDF 0 + ∫ t in (0 : ℝ)..y, normPDF t := by
    funext y; rw [← ncdf_sub_eq_intervalIntegral]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right
    (ncdf_continuous_pdf.intervalIntegrable _ _)
    ncdf_continuous_pdf.aestronglyMeasurable.stronglyMeasurableAtFilter
    ncdf_continuous_pdf.continuousAt).const_add _

/-- `Φ` is strictly increasing. -/
theorem ncdf_strictMono : StrictMono normCDF :=
  strictMono_of_hasDerivAt_pos ncdf_hasDerivAt ncdf_pdf_pos

/-- `Φ(x) → 0` as `x → −∞`. -/
theorem ncdf_tendsto_atBot : Tendsto normCDF atBot (𝓝 0) := tendsto_cdf_atBot _

/-- `Φ(x) → 1` as `x → ∞`. -/
theorem ncdf_tendsto_atTop : Tendsto normCDF atTop (𝓝 1) := tendsto_cdf_atTop _

/-- `0 < Φ(x)`. -/
theorem ncdf_pos (x : ℝ) : 0 < normCDF x := by
  have h := ncdf_strictMono (show x - 1 < x by linarith)
  have h0 : 0 ≤ normCDF (x - 1) := cdf_nonneg _ _
  linarith

/-- `Φ(x) < 1`. -/
theorem ncdf_lt_one (x : ℝ) : normCDF x < 1 := by
  have h := ncdf_pos (-x)
  rw [ncdf_neg] at h
  linarith

/-- `Φ(0) = 1/2`. -/
theorem ncdf_zero : normCDF 0 = 1 / 2 := by
  have h := ncdf_neg 0
  rw [neg_zero] at h
  linarith

/-- Hayashi's ratio is the mirror image of Hansen's: `φ(v)/(1 − Φ(v)) = λ(−v)`. -/
theorem ncdf_millsUpper_eq (v : ℝ) : millsUpper v = millsLower (-v) := by
  rw [millsUpper, millsLower, ncdf_pdf_neg, ncdf_neg]

/-- `λ(t) = φ(t)/Φ(t) > 0`. -/
theorem ncdf_millsLower_pos (t : ℝ) : 0 < millsLower t :=
  div_pos (ncdf_pdf_pos t) (ncdf_pos t)

/-- `φ(v)/(1 − Φ(v)) > 0`. -/
theorem ncdf_millsUpper_pos (v : ℝ) : 0 < millsUpper v := by
  rw [ncdf_millsUpper_eq]; exact ncdf_millsLower_pos _

/-- The first partial moment on the upper tail: `∫_c^∞ xφ(x) dx = φ(c)`. -/
theorem ncdf_integral_Ioi_mul (c : ℝ) : ∫ x in Set.Ioi c, x * normPDF x = normPDF c := by
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -normPDF y) (x * normPDF x) x := fun x _ ↦ by
    convert (ncdf_hasDerivAt_pdf x).neg using 1
    ring
  have hlim : Tendsto (fun y ↦ -normPDF y) atTop (𝓝 0) := by
    have h := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c)
      (fun x _ ↦ ncdf_hasDerivAt_pdf x)
      (by simpa [neg_mul] using (ncdf_integrable_pow_mul_pdf 1).neg.integrableOn)
      ncdf_integrable_pdf.integrableOn
    simpa using h.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (ncdf_continuous_pdf.neg.continuousWithinAt) hd
    (by simpa using (ncdf_integrable_pow_mul_pdf 1).integrableOn) hlim]
  simp

/-- `xφ(x) → 0` as `x → ∞`. -/
theorem ncdf_tendsto_mul_pdf_atTop : Tendsto (fun x ↦ x * normPDF x) atTop (𝓝 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y ↦ y * normPDF y)
      (normPDF x - x ^ 2 * normPDF x) x := fun x _ ↦ by
    convert (hasDerivAt_id' x).mul (ncdf_hasDerivAt_pdf x) using 1
    ring
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd
    (ncdf_integrable_pdf.sub (ncdf_integrable_pow_mul_pdf 2)).integrableOn
    (by simpa using (ncdf_integrable_pow_mul_pdf 1).integrableOn)

/-- The second partial moment on the upper tail: `∫_c^∞ x²φ(x) dx = cφ(c) + 1 − Φ(c)`. -/
theorem ncdf_integral_Ioi_sq (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 2 * normPDF x = c * normPDF c + (1 - normCDF c) := by
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -(y * normPDF y))
      (x ^ 2 * normPDF x - normPDF x) x := fun x _ ↦ by
    convert ((hasDerivAt_id' x).mul (ncdf_hasDerivAt_pdf x)).neg using 1
    ring
  have hint : IntegrableOn (fun x ↦ x ^ 2 * normPDF x - normPDF x) (Set.Ioi c) :=
    ((ncdf_integrable_pow_mul_pdf 2).sub ncdf_integrable_pdf).integrableOn
  have hc : Continuous (fun y ↦ -(y * normPDF y)) := (continuous_id'.mul ncdf_continuous_pdf).neg
  have hl : Tendsto (fun y ↦ -(y * normPDF y)) atTop (𝓝 0) := by
    simpa using ncdf_tendsto_mul_pdf_atTop.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hint hl
  rw [integral_sub (ncdf_integrable_pow_mul_pdf 2).integrableOn
    ncdf_integrable_pdf.integrableOn, ← ncdf_one_sub_eq_integral] at h
  linarith

/-- The first partial moment on the lower tail: `∫_{−∞}^c xφ(x) dx = −φ(c)`. -/
theorem ncdf_integral_Iic_mul (c : ℝ) : ∫ x in Set.Iic c, x * normPDF x = -normPDF c := by
  have h := integral_comp_neg_Ioi (-c) (fun x ↦ x * normPDF x)
  simp only [neg_neg, neg_mul, ncdf_pdf_neg, integral_neg] at h
  rw [← h, ncdf_integral_Ioi_mul, ncdf_pdf_neg]

/-- The second partial moment on the lower tail: `∫_{−∞}^c x²φ(x) dx = Φ(c) − cφ(c)`. -/
theorem ncdf_integral_Iic_sq (c : ℝ) :
    ∫ x in Set.Iic c, x ^ 2 * normPDF x = normCDF c - c * normPDF c := by
  have h := integral_comp_neg_Ioi (-c) (fun x ↦ x ^ 2 * normPDF x)
  simp only [neg_neg, neg_sq, ncdf_pdf_neg] at h
  rw [← h, ncdf_integral_Ioi_sq, ncdf_pdf_neg, ncdf_neg]
  ring

end Econometrics.SamplingDistributions
