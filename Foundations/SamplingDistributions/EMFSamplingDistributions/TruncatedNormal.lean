/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.NormalCdf
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Variance

/-!
# Truncated normal distributions

Shared infrastructure (Foundations F3) for Hayashi, *Econometrics* (2000), §8.2, pp. 511–513
("Truncated Distributions", (8.2.2)–(8.2.4), Review Question 8.2.1, p. 517), and Hansen,
*Econometrics* (2022), §27.3, p. 856 ((27.2)–(27.3)) and Exercise 27.1. The truncated law of
`Y ~ N(μ, σ²)` given `Y > c` is Mathlib's conditional measure `N(μ, σ²)[|(c, ∞)]`; the results hold
for every random variable with that law (`tn_hasLaw_cond`).

Proved, with `σ = √v > 0`, `u = (c − μ)/σ` and the inverse Mills ratios of `NormalCdf`:
* the truncated density (8.2.2) (`tn_cond_eq_withDensity`) and `P(Y > c) = 1 − Φ(u)`
  (`tn_prob_Ioi`);
* the truncated mean and variance (8.2.3)–(8.2.4): `E(Y | Y > c) = μ + σλ(u)`,
  `Var(Y | Y > c) = σ²{1 − λ(u)[λ(u) − u]}` with `λ = φ/(1 − Φ)` (`tn_mean_Ioi`, `tn_var_Ioi`),
  and the second moment of Review Question 8.2.1 (`tn_second_moment_Ioi`);
* the lower tail: `E(Y | Y ≤ c) = μ − σλ(u)`, `Var(Y | Y ≤ c) = σ²{1 − λ(u)[u + λ(u)]}` with
  `λ = φ/Φ` (`tn_mean_Iic`, `tn_var_Iic`);
* positivity: the truncated mean lies beyond the truncation point and the truncated variance is
  positive, i.e. `λ(u) > u` and `0 < λ(u)[λ(u) − u] < 1` (`tn_millsUpper_gt`, `tn_var_factor`,
  and the lower-tail versions), which carry the Mills-ratio bounds of `MillsRatio`;
* Hansen's censored and truncated means (27.2)–(27.3) and `m* < m < m#`
  (`tn_censored_mean`, `tn_truncated_mean`, `tn_mean_order`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory Filter Topology NNReal

/-- `N(μ, v)` is the law of `μ + √v Z` for `Z ~ N(0, 1)`. -/
theorem tn_map_std (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z ↦ μ + √(v : ℝ) * z) = gaussianReal μ v := by
  have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
  have h1' : (gaussianReal 0 1).map (fun z ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [h1, mul_zero]; congr 1; ext; simp [Real.sq_sqrt v.coe_nonneg]
  have hc : (fun z ↦ μ + √(v : ℝ) * z) = (fun y ↦ μ + y) ∘ (fun z ↦ √(v : ℝ) * z) := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop), h1', gaussianReal_map_const_add,
    zero_add]

/-- The affine map `z ↦ μ + σz`, `σ > 0`, is a measurable embedding. -/
theorem tn_measurableEmbedding (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    MeasurableEmbedding (fun z ↦ μ + σ * z) :=
  ((Homeomorph.mulLeft₀ σ hσ.ne').trans (Homeomorph.addLeft μ)).measurableEmbedding

/-- Integrals of `N(μ, v)` over `(c, ∞)` in standard units. -/
theorem tn_setIntegral_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) (f : ℝ → ℝ) :
    ∫ y in Set.Ioi c, f y ∂(gaussianReal μ v) =
      ∫ z in Set.Ioi ((c - μ) / √(v : ℝ)), normPDF z * f (μ + √(v : ℝ) * z) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← tn_map_std, (tn_measurableEmbedding μ hσ).setIntegral_map]
  have hpre : (fun z ↦ μ + √(v : ℝ) * z) ⁻¹' Set.Ioi c = Set.Ioi ((c - μ) / √(v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, ncdf_setIntegral_eq measurableSet_Ioi]

/-- Integrals of `N(μ, v)` over `(−∞, c]` in standard units. -/
theorem tn_setIntegral_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) (f : ℝ → ℝ) :
    ∫ y in Set.Iic c, f y ∂(gaussianReal μ v) =
      ∫ z in Set.Iic ((c - μ) / √(v : ℝ)), normPDF z * f (μ + √(v : ℝ) * z) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [← tn_map_std, (tn_measurableEmbedding μ hσ).setIntegral_map]
  have hpre : (fun z ↦ μ + √(v : ℝ) * z) ⁻¹' Set.Iic c = Set.Iic ((c - μ) / √(v : ℝ)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [hpre, ncdf_setIntegral_eq measurableSet_Iic]

/-- Integrals against a conditional measure: `∫ f d(ν[|s]) = ν(s)⁻¹ ∫_s f dν`. -/
theorem tn_integral_cond (ν : Measure ℝ) (s : Set ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ν[|s]) = (ν.real s)⁻¹ * ∫ y in s, f y ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    measureReal_def]

/-- The truncation probability: `P(Y > c) = 1 − Φ((c − μ)/σ)`. -/
theorem tn_prob_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Ioi c) = 1 - normCDF ((c - μ) / √(v : ℝ)) := by
  have h := tn_setIntegral_Ioi μ hv c (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  rw [h, ncdf_one_sub_eq_integral]

/-- `P(Y ≤ c) = Φ((c − μ)/σ)`. -/
theorem tn_prob_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v).real (Set.Iic c) = normCDF ((c - μ) / √(v : ℝ)) := by
  have h := tn_setIntegral_Iic μ hv c (fun _ ↦ 1)
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  rw [h, ncdf_eq_integral]

/-- **Hayashi, (8.2.2)** (p. 512), the density of a truncated random variable: the law of
`Y ~ N(μ, σ²)` given `Y > c` has density `f(y)/P(Y > c)` on `(c, ∞)` and zero elsewhere. -/
theorem tn_cond_eq_withDensity (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v)[|Set.Ioi c] = volume.withDensity
      ((Set.Ioi c).indicator fun y ↦ (gaussianReal μ v (Set.Ioi c))⁻¹ * gaussianPDF μ v y) := by
  rw [ProbabilityTheory.cond, gaussianReal_of_var_ne_zero _ hv,
    restrict_withDensity measurableSet_Ioi,
    ← withDensity_smul _ (measurable_gaussianPDF _ _), ← withDensity_indicator measurableSet_Ioi]
  rfl

/-- The partial first moment: `∫_{(c,∞)} y dN(μ, σ²) = μ(1 − Φ(u)) + σφ(u)`. -/
theorem tn_partial_mean_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Ioi c, y ∂(gaussianReal μ v) =
      μ * (1 - normCDF ((c - μ) / √(v : ℝ))) + √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) := by
  set u := (c - μ) / √(v : ℝ)
  rw [tn_setIntegral_Ioi μ hv c (fun y ↦ y)]
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) = μ * normPDF z + √(v : ℝ) * (z * normPDF z) :=
    fun z ↦ by ring
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  rw [integral_add (ncdf_integrable_pdf.const_mul μ).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, ← ncdf_one_sub_eq_integral, ncdf_integral_Ioi_mul]

/-- The partial second moment: `∫_{(c,∞)} y² dN(μ, σ²) = μ²(1 − Φ) + 2μσφ + σ²(uφ + 1 − Φ)`. -/
theorem tn_partial_sq_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Ioi c, y ^ 2 ∂(gaussianReal μ v) =
      μ ^ 2 * (1 - normCDF ((c - μ) / √(v : ℝ))) +
        2 * μ * √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
        (v : ℝ) * ((c - μ) / √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
          (1 - normCDF ((c - μ) / √(v : ℝ)))) := by
  set u := (c - μ) / √(v : ℝ)
  rw [tn_setIntegral_Ioi μ hv c (fun y ↦ y ^ 2)]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) ^ 2 =
      μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z) + (v : ℝ) * (z ^ 2 * normPDF z) :=
    fun z ↦ by linear_combination (normPDF z * z ^ 2) * hσ2
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have j0 : IntegrableOn (fun z ↦ μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z))
      (Set.Ioi u) := ((ncdf_integrable_pdf.const_mul _).add (i1.const_mul _)).integrableOn
  rw [integral_add j0 ((ncdf_integrable_pow_mul_pdf 2).const_mul _).integrableOn,
    integral_add (ncdf_integrable_pdf.const_mul _).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul, ← ncdf_one_sub_eq_integral,
    ncdf_integral_Ioi_mul, ncdf_integral_Ioi_sq]

/-- `λ(u) > u` for Hayashi's ratio `λ = φ/(1 − Φ)`: the mean of the standard normal truncated
from below at `u` exceeds `u` (Hayashi, p. 513: "`λ(v)` ... asymptotes to `v`"). -/
theorem tn_millsUpper_gt (u : ℝ) : u < millsUpper u := by
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  have hint : IntegrableOn (fun z ↦ (z - u) * normPDF z) (Set.Ioi u) := by
    have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
    exact (i1.sub (ncdf_integrable_pdf.const_mul u)).integrableOn.congr_fun
      (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hpos : 0 < ∫ z in Set.Ioi u, (z - u) * normPDF z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hs : Function.support (fun z ↦ (z - u) * normPDF z) ∩ Set.Ioi u = Set.Ioi u := by
        ext z
        simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
        intro hz
        exact mul_ne_zero (by linarith) (ncdf_pdf_pos z).ne'
      rw [hs, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (by simp only [Set.mem_Ioi] at hz; linarith) (ncdf_pdf_pos z).le
  have e : ∫ z in Set.Ioi u, (z - u) * normPDF z = normPDF u - u * (1 - normCDF u) := by
    have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
    simp_rw [sub_mul]
    rw [integral_sub i1.integrableOn (ncdf_integrable_pdf.const_mul u).integrableOn,
      integral_const_mul, ncdf_integral_Ioi_mul, ← ncdf_one_sub_eq_integral]
  rw [e] at hpos
  rw [millsUpper, lt_div_iff₀ hQ]
  linarith

/-- The truncated variance is positive: `λ(u)[λ(u) − u] < 1` for `λ = φ/(1 − Φ)`, and the factor
is positive: `0 < λ(u)[λ(u) − u]` (Hayashi, p. 513: "`λ'(v)` is between 0 and 1"). -/
theorem tn_var_factor (u : ℝ) :
    0 < millsUpper u * (millsUpper u - u) ∧ millsUpper u * (millsUpper u - u) < 1 := by
  refine ⟨mul_pos (ncdf_millsUpper_pos u) (by linarith [tn_millsUpper_gt u]), ?_⟩
  set h := millsUpper u
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  have hφ : normPDF u = h * (1 - normCDF u) := by
    simp only [h, millsUpper]; field_simp
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have hint : IntegrableOn (fun z ↦ (z - h) ^ 2 * normPDF z) (Set.Ioi u) := by
    refine ((ncdf_integrable_pow_mul_pdf 2).sub ((i1.const_mul (2 * h)).sub
      (ncdf_integrable_pdf.const_mul (h ^ 2)))).integrableOn.congr_fun
      (fun z _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hpos : 0 < ∫ z in Set.Ioi u, (z - h) ^ 2 * normPDF z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
    · have hs : Function.support (fun z ↦ (z - h) ^ 2 * normPDF z) ∩ Set.Ioi u ⊇
          Set.Ioi u \ {h} := by
        intro z ⟨hz, hzh⟩
        refine ⟨mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hzh)) (ncdf_pdf_pos z).ne', hz⟩
      refine lt_of_lt_of_le ?_ (measure_mono hs)
      rw [measure_sdiff_null (measure_singleton h), Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg _) (ncdf_pdf_pos z).le
  have e : ∫ z in Set.Ioi u, (z - h) ^ 2 * normPDF z =
      (1 - normCDF u) * (1 - h * (h - u)) := by
    have e1 : ∀ z, (z - h) ^ 2 * normPDF z =
        z ^ 2 * normPDF z - (2 * h * (z * normPDF z) - h ^ 2 * normPDF z) := fun z ↦ by ring
    simp_rw [e1]
    have j1 : IntegrableOn (fun z ↦ 2 * h * (z * normPDF z) - h ^ 2 * normPDF z) (Set.Ioi u) :=
      ((i1.const_mul _).sub (ncdf_integrable_pdf.const_mul _)).integrableOn
    rw [integral_sub (ncdf_integrable_pow_mul_pdf 2).integrableOn j1,
      integral_sub (i1.const_mul _).integrableOn (ncdf_integrable_pdf.const_mul _).integrableOn,
      integral_const_mul, integral_const_mul, ncdf_integral_Ioi_sq, ncdf_integral_Ioi_mul,
      ← ncdf_one_sub_eq_integral, hφ]
    ring
  rw [e] at hpos
  have := (mul_pos_iff_of_pos_left hQ).1 hpos
  linarith

/-- **Hayashi, (8.2.3)** (p. 512), the mean of the truncated normal distribution: if
`Y ~ N(μ, σ²)` then `E(Y | Y > c) = μ + σλ(u)`, `u = (c − μ)/σ`, `λ = φ/(1 − Φ)`. -/
theorem tn_mean_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Ioi c]) =
      μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) := by
  rw [tn_integral_cond, tn_partial_mean_Ioi μ hv c, tn_prob_Ioi μ hv c, millsUpper]
  generalize (c - μ) / √(v : ℝ) = u
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  field_simp

/-- **Hayashi, Review Question 8.2.1** (p. 517), the second moment of the truncated normal:
`E(Y² | Y > c) = σ² + μ² + σλ(u)(c + μ)`, `u = (c − μ)/σ`, `λ = φ/(1 − Φ)` (the review question
states it in the reparameterisation `γ = 1/σ`, `δ = β/σ`, `μ = x'β`). -/
theorem tn_second_moment_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ^ 2 ∂((gaussianReal μ v)[|Set.Ioi c]) =
      (v : ℝ) + μ ^ 2 + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) * (c + μ) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hcμ : c + μ = 2 * μ + √(v : ℝ) * ((c - μ) / √(v : ℝ)) := by field_simp; ring
  rw [tn_integral_cond, tn_partial_sq_Ioi μ hv c, tn_prob_Ioi μ hv c, millsUpper, hcμ]
  generalize (c - μ) / √(v : ℝ) = u
  generalize √(v : ℝ) = σ at hσ hσ2 ⊢
  have hQ : 0 < 1 - normCDF u := by linarith [ncdf_lt_one u]
  rw [← hσ2]
  field_simp
  ring

/-- Square integrability under a conditioned normal law. -/
theorem tn_memLp_cond (μ : ℝ) (v : ℝ≥0) {s : Set ℝ} (hs : gaussianReal μ v s ≠ 0) :
    MemLp id 2 ((gaussianReal μ v)[|s]) := by
  rw [ProbabilityTheory.cond]
  exact ((memLp_id_gaussianReal 2).restrict s).smul_measure (ENNReal.inv_ne_top.2 hs)

/-- The truncation set `(c, ∞)` has positive `N(μ, σ²)` probability. -/
theorem tn_measure_Ioi_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal μ v (Set.Ioi c) ≠ 0 := by
  intro h
  have h1 := tn_prob_Ioi μ hv c
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  linarith [ncdf_lt_one ((c - μ) / √(v : ℝ))]

/-- The truncation set `(−∞, c]` has positive `N(μ, σ²)` probability. -/
theorem tn_measure_Iic_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    gaussianReal μ v (Set.Iic c) ≠ 0 := by
  intro h
  have h1 := tn_prob_Iic μ hv c
  rw [measureReal_def, h, ENNReal.toReal_zero] at h1
  linarith [ncdf_pos ((c - μ) / √(v : ℝ))]

/-- **Hayashi, (8.2.4)** (p. 512), the variance of the truncated normal distribution: if
`Y ~ N(μ, σ²)` then `Var(Y | Y > c) = σ²{1 − λ(u)[λ(u) − u]}`, `u = (c − μ)/σ`,
`λ = φ/(1 − Φ)`. -/
theorem tn_var_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[id; (gaussianReal μ v)[|Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
      (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) := by
  have := cond_isProbabilityMeasure (μ := gaussianReal μ v) (tn_measure_Ioi_ne_zero μ hv c)
  rw [variance_eq_sub (tn_memLp_cond μ v (tn_measure_Ioi_ne_zero μ hv c))]
  have h2 := tn_second_moment_Ioi μ hv c
  have h1 := tn_mean_Ioi μ hv c
  simp only [Pi.pow_apply, id] at h1 h2 ⊢
  rw [h1, h2]
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hc : c = μ + √(v : ℝ) * ((c - μ) / √(v : ℝ)) := by field_simp; ring
  generalize (c - μ) / √(v : ℝ) = u at hc ⊢
  subst hc
  generalize millsUpper u = h
  generalize √(v : ℝ) = σ at hσ hσ2 ⊢
  rw [← hσ2]
  ring

/-- The partial first moment on the lower tail: `∫_{(−∞,c]} y dN(μ, σ²) = μΦ(u) − σφ(u)`. -/
theorem tn_partial_mean_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Iic c, y ∂(gaussianReal μ v) =
      μ * normCDF ((c - μ) / √(v : ℝ)) - √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) := by
  rw [tn_setIntegral_Iic μ hv c (fun y ↦ y)]
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) = μ * normPDF z + √(v : ℝ) * (z * normPDF z) :=
    fun z ↦ by ring
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  rw [integral_add (ncdf_integrable_pdf.const_mul μ).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, ← ncdf_eq_integral, ncdf_integral_Iic_mul]
  ring

/-- The partial second moment on the lower tail. -/
theorem tn_partial_sq_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y in Set.Iic c, y ^ 2 ∂(gaussianReal μ v) =
      μ ^ 2 * normCDF ((c - μ) / √(v : ℝ)) - 2 * μ * √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ)) +
        (v : ℝ) * (normCDF ((c - μ) / √(v : ℝ)) -
          (c - μ) / √(v : ℝ) * normPDF ((c - μ) / √(v : ℝ))) := by
  rw [tn_setIntegral_Iic μ hv c (fun y ↦ y ^ 2)]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have e : ∀ z, normPDF z * (μ + √(v : ℝ) * z) ^ 2 =
      μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z) + (v : ℝ) * (z ^ 2 * normPDF z) :=
    fun z ↦ by linear_combination (normPDF z * z ^ 2) * hσ2
  simp_rw [e]
  have i1 : Integrable fun z ↦ z * normPDF z := by simpa using ncdf_integrable_pow_mul_pdf 1
  have j0 : IntegrableOn (fun z ↦ μ ^ 2 * normPDF z + 2 * μ * √(v : ℝ) * (z * normPDF z))
      (Set.Iic ((c - μ) / √(v : ℝ))) :=
    ((ncdf_integrable_pdf.const_mul _).add (i1.const_mul _)).integrableOn
  rw [integral_add j0 ((ncdf_integrable_pow_mul_pdf 2).const_mul _).integrableOn,
    integral_add (ncdf_integrable_pdf.const_mul _).integrableOn (i1.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, integral_const_mul, ← ncdf_eq_integral,
    ncdf_integral_Iic_mul, ncdf_integral_Iic_sq]
  ring

/-- The mean of the normal truncated from above (Hansen, §27.3 and Exercise 27.2; Hayashi's
"more general truncation rules", p. 511): `E(Y | Y ≤ c) = μ − σλ(u)`, `u = (c − μ)/σ`,
`λ = φ/Φ`. -/
theorem tn_mean_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Iic c]) =
      μ - √(v : ℝ) * millsLower ((c - μ) / √(v : ℝ)) := by
  rw [tn_integral_cond, tn_partial_mean_Iic μ hv c, tn_prob_Iic μ hv c, millsLower]
  generalize (c - μ) / √(v : ℝ) = u
  have hP : 0 < normCDF u := ncdf_pos u
  field_simp

/-- The variance of the normal truncated from above: `Var(Y | Y ≤ c) = σ²{1 − λ(u)[u + λ(u)]}`,
`u = (c − μ)/σ`, `λ = φ/Φ`. -/
theorem tn_var_Iic (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    Var[id; (gaussianReal μ v)[|Set.Iic c]] = (v : ℝ) * (1 - millsLower ((c - μ) / √(v : ℝ)) *
      ((c - μ) / √(v : ℝ) + millsLower ((c - μ) / √(v : ℝ)))) := by
  have := cond_isProbabilityMeasure (μ := gaussianReal μ v) (tn_measure_Iic_ne_zero μ hv c)
  rw [variance_eq_sub (tn_memLp_cond μ v (tn_measure_Iic_ne_zero μ hv c))]
  have h1 := tn_mean_Iic μ hv c
  simp only [Pi.pow_apply, id] at h1 ⊢
  rw [h1, tn_integral_cond, tn_partial_sq_Iic μ hv c, tn_prob_Iic μ hv c, millsLower]
  have hσ2 : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  generalize (c - μ) / √(v : ℝ) = u
  have hP : 0 < normCDF u := ncdf_pos u
  generalize √(v : ℝ) = σ at hσ2 ⊢
  rw [← hσ2]
  field_simp
  ring

/-- The lower-tail bounds `0 < λ(t)[t + λ(t)] < 1` for Hansen's `λ = φ/Φ`: the variance of the
standard normal truncated from above at `t` is `1 − λ(t)[t + λ(t)] ∈ (0, 1)` (Hansen, §25.5,
p. 816: `H_probit(x) = λ(x)(x + λ(x)) > 0`). -/
theorem tn_millsLower_factor (t : ℝ) :
    0 < millsLower t * (t + millsLower t) ∧ millsLower t * (t + millsLower t) < 1 := by
  have h := tn_var_factor (-t)
  rw [ncdf_millsUpper_eq, neg_neg, sub_neg_eq_add, add_comm] at h
  exact h

/-- `t + λ(t) > 0` for Hansen's `λ = φ/Φ`: the mean `−λ(t)` of the standard normal truncated
from above at `t` is below `t`. -/
theorem tn_millsLower_add_pos (t : ℝ) : 0 < t + millsLower t := by
  have h := tn_millsUpper_gt (-t)
  rw [ncdf_millsUpper_eq, neg_neg] at h
  linarith

/-- Random-variable form of (8.2.2)–(8.2.4): if `Y` has law `ν` then, given `Y ∈ s`, `Y` has
law `ν[|s]`. -/
theorem tn_hasLaw_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {ν : Measure ℝ} (hY : HasLaw Y ν P) (hYm : Measurable Y) {s : Set ℝ} (hs : MeasurableSet s) :
    HasLaw Y (ν[|s]) (P[|Y ⁻¹' s]) := by
  refine ⟨hYm.aemeasurable, ?_⟩
  ext t ht
  rw [Measure.map_apply hYm ht, ProbabilityTheory.cond_apply' (hYm ht),
    ProbabilityTheory.cond_apply' ht, ← hY.map_eq, Measure.map_apply hYm hs,
    Measure.map_apply hYm (hs.inter ht), Set.preimage_inter]

/-- **Hayashi, (8.2.3)–(8.2.4)** (p. 512) for a random variable `y ~ N(μ₀, σ₀²)`:
`E(y | y > c) = μ₀ + σ₀λ(v)` and `Var(y | y > c) = σ₀²{1 − λ(v)[λ(v) − v]}`,
`v = (c − μ₀)/σ₀`, `λ = φ/(1 − Φ)`. -/
theorem tn_hayashi_8_2_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {μ : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hY : HasLaw Y (gaussianReal μ v) P) (hYm : Measurable Y) (c : ℝ) :
    ∫ ω, Y ω ∂(P[|Y ⁻¹' Set.Ioi c]) = μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) ∧
      Var[Y; P[|Y ⁻¹' Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
        (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) := by
  have h := tn_hasLaw_cond hY hYm (measurableSet_Ioi (a := c))
  refine ⟨?_, ?_⟩
  · rw [← tn_mean_Ioi μ hv c]
    exact h.integral_eq
  · rw [h.variance_eq, tn_var_Ioi μ hv c]

/-- **Hansen, (27.3)** (p. 856), the truncated mean: if `Y* ~ N(μ, σ²)` then
`E(Y* | Y* > 0) = μ + σλ(μ/σ)` with Hansen's inverse Mills ratio `λ = φ/Φ`. -/
theorem tn_truncated_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, y ∂((gaussianReal μ v)[|Set.Ioi 0]) = μ + √(v : ℝ) * millsLower (μ / √(v : ℝ)) := by
  rw [tn_mean_Ioi μ hv 0, ncdf_millsUpper_eq, zero_sub, neg_div, neg_neg]

/-- **Hansen, (27.2)** (p. 856), the censored mean: if `Y* ~ N(μ, σ²)` then
`E[max(Y*, 0)] = μΦ(μ/σ) + σφ(μ/σ)`. -/
theorem tn_censored_mean (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y, max y 0 ∂(gaussianReal μ v) =
      μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) := by
  have e : (fun y : ℝ ↦ max y 0) = (Set.Ioi 0).indicator (fun y ↦ y) := by
    funext y
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ioi 0 from hy), max_eq_left hy.le]
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from hy), max_eq_right (not_lt.1 hy)]
  rw [e, integral_indicator measurableSet_Ioi, tn_partial_mean_Ioi μ hv 0, zero_sub, neg_div,
    ncdf_neg, ncdf_pdf_neg, sub_sub_cancel]

/-- **Hansen, §27.3** (p. 856), `m*(x) < m(x) < m#(x)`: the uncensored mean `μ` is strictly below
the censored mean (27.2), which is strictly below the truncated mean (27.3). (Hansen states the
weak inequalities, strict when the censoring probability is positive; for the normal it always
is.) -/
theorem tn_mean_order (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    μ < μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) ∧
      μ * normCDF (μ / √(v : ℝ)) + √(v : ℝ) * normPDF (μ / √(v : ℝ)) <
        μ + √(v : ℝ) * millsLower (μ / √(v : ℝ)) := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hμ : μ = √(v : ℝ) * (μ / √(v : ℝ)) := by field_simp
  generalize μ / √(v : ℝ) = a at hμ ⊢
  subst hμ
  have hP := ncdf_pos a
  have hP1 := ncdf_lt_one a
  have hf := ncdf_pdf_pos a
  -- `φ(a) > −aΦ(a)`, i.e. `a + λ(a) > 0`
  have h1 : 0 < a * normCDF a + normPDF a := by
    have := tn_millsLower_add_pos a
    rw [millsLower] at this
    have := mul_pos this hP
    rwa [add_mul, div_mul_cancel₀ _ hP.ne'] at this
  -- `φ(a) > a(1 − Φ(a))`, i.e. `λ_upper(−a) > −a` mirrored
  have h2 : a * (1 - normCDF a) < normPDF a := by
    have := tn_millsUpper_gt a
    rw [millsUpper, lt_div_iff₀ (by linarith)] at this
    exact this
  constructor
  · nlinarith
  · rw [millsLower]
    have e : √(v : ℝ) * a + √(v : ℝ) * (normPDF a / normCDF a) -
        (√(v : ℝ) * a * normCDF a + √(v : ℝ) * normPDF a) =
          √(v : ℝ) * (1 - normCDF a) * (a * normCDF a + normPDF a) / normCDF a := by
      field_simp
    have : 0 < √(v : ℝ) * (1 - normCDF a) * (a * normCDF a + normPDF a) / normCDF a := by
      apply div_pos _ hP
      exact mul_pos (mul_pos hσ (by linarith)) h1
    linarith

end Econometrics.SamplingDistributions
