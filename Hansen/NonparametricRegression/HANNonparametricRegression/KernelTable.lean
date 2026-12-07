/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.Kernels
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Table 19.1: the five common normalized kernels

Hansen, *Econometrics* (2022), §19.3, Table 19.1, p. 674. For each of the rectangular,
Gaussian, Epanechnikov, triangular and biweight kernels we prove Definitions 19.1 and 19.2
(`*_isNormalizedKernel`) and the roughness printed in the table (`*_roughness`):

| kernel | `R_K` |
| --- | --- |
| rectangular | `1/(2√3)` |
| Gaussian | `1/(2√π)` |
| Epanechnikov | `3√5/25` |
| triangular | `√6/9` |
| biweight | `5√7/49` |
-/

open MeasureTheory Real ProbabilityTheory

namespace Hansen.NonparametricRegression

/-- Table 19.1 (p. 674): the rectangular kernel `K(u) = 1/(2√3)` for `|u| < √3`. -/
noncomputable def rectKernel : ℝ → ℝ :=
  Set.indicator (Set.Ioo (-√3) √3) fun _ => 1 / (2 * √3)

/-- Table 19.1 (p. 674): the Gaussian kernel `K(u) = (2π)^{-1/2} exp(−u²/2)`, the standard
normal density. -/
noncomputable def gaussKernel : ℝ → ℝ := gaussianPDFReal 0 1

/-- Table 19.1 (p. 674): the Epanechnikov kernel `K(u) = (3/(4√5))(1 − u²/5)` for `|u| < √5`. -/
noncomputable def epanKernel : ℝ → ℝ :=
  Set.indicator (Set.Ioo (-√5) √5) fun u => 3 / (4 * √5) * (1 - u ^ 2 / 5)

/-- Table 19.1 (p. 674): the triangular kernel `K(u) = (1/√6)(1 − |u|/√6)` for `|u| < √6`. -/
noncomputable def triKernel : ℝ → ℝ :=
  Set.indicator (Set.Ioo (-√6) √6) fun u => 1 / √6 * (1 - |u| / √6)

/-- Table 19.1 (p. 674): the biweight kernel `K(u) = (15/(16√7))(1 − u²/7)²` for
`|u| < √7`. -/
noncomputable def biweightKernel : ℝ → ℝ :=
  Set.indicator (Set.Ioo (-√7) √7) fun u => 15 / (16 * √7) * (1 - u ^ 2 / 7) ^ 2

/-! ### Interval integrals of polynomials on `[−s, s]` -/

/-- `∫_{−s}^{s} uⁿ du` for even and odd powers. -/
theorem ktab_integral_pow (s : ℝ) (n : ℕ) :
    ∫ u in (-s)..s, u ^ n = (s ^ (n + 1) - (-s) ^ (n + 1)) / (n + 1) := by
  rw [integral_pow]

/-- `∫_{−s}^{s} (a + b u² + c u⁴ + d u⁶ + e u⁸) du`. -/
theorem ktab_integral_poly (s a b c d e : ℝ) :
    ∫ u in (-s)..s, (a + b * u ^ 2 + c * u ^ 4 + d * u ^ 6 + e * u ^ 8) =
      2 * s * (a + b * s ^ 2 / 3 + c * s ^ 4 / 5 + d * s ^ 6 / 7 + e * s ^ 8 / 9) := by
  have hi : ∀ n : ℕ, IntervalIntegrable (fun u : ℝ => u ^ n) volume (-s) s :=
    fun n => (continuous_pow n).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 8).const_mul e),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 6).const_mul d),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 4).const_mul c),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 2).const_mul b)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    ktab_integral_pow, smul_eq_mul]
  push_cast
  ring

theorem ktab_sqrt_sq (a : ℝ) (ha : 0 ≤ a) : √a ^ 2 = a := Real.sq_sqrt ha

/-! ### Rectangular -/

theorem rectKernel_isKernel : IsKernel rectKernel :=
  kern_indicator_isKernel (Real.sqrt_nonneg 3) continuous_const (fun _ => rfl)
    (fun _ _ => by positivity) (by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : (0 : ℝ) < √3 := by positivity
      field_simp; ring)

/-- Table 19.1: the rectangular kernel is a normalized kernel. -/
theorem rectKernel_isNormalizedKernel : IsNormalizedKernel rectKernel where
  isKernel := rectKernel_isKernel
  var_one := by
    rw [rectKernel, kern_indicator_mul, kern_integral_indicator (Real.sqrt_nonneg 3)]
    have h := ktab_integral_poly (√3) 0 (1 / (2 * √3)) 0 0 0
    have e : (fun u : ℝ => u ^ 2 * (1 / (2 * √3))) =
        fun u => 0 + 1 / (2 * √3) * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8 := by
      funext u; ring
    rw [e, h]
    have h3 : √3 ^ 2 = 3 := ktab_sqrt_sq 3 (by norm_num)
    have : (0 : ℝ) < √3 := by positivity
    rw [h3]; field_simp; ring

/-- Table 19.1: `R_K = 1/(2√3)` for the rectangular kernel. -/
theorem rectKernel_roughness : roughness rectKernel = 1 / (2 * √3) := by
  have e : (fun u => rectKernel u ^ 2) =
      Set.indicator (Set.Ioo (-√3) √3) fun _ => (1 / (2 * √3)) ^ 2 := by
    funext u; simp only [rectKernel]; by_cases hu : u ∈ Set.Ioo (-√3) √3 <;> simp [hu]
  rw [roughness, e, kern_integral_indicator (Real.sqrt_nonneg 3),
    intervalIntegral.integral_const, smul_eq_mul]
  have h3 : √3 ^ 2 = 3 := ktab_sqrt_sq 3 (by norm_num)
  have : (0 : ℝ) < √3 := by positivity
  rw [div_pow, mul_pow, h3]; field_simp; linarith [h3]

/-! ### Epanechnikov -/

theorem epanKernel_isKernel : IsKernel epanKernel := by
  have h5 : √5 ^ 2 = 5 := ktab_sqrt_sq 5 (by norm_num)
  have hp : (0 : ℝ) < √5 := by positivity
  refine kern_indicator_isKernel hp.le (by fun_prop) (fun u => by ring) (fun u hu => ?_) ?_
  · have hu2 : u ^ 2 < 5 := by
      rw [← h5]; exact sq_lt_sq' hu.1 hu.2
    have : 0 ≤ 1 - u ^ 2 / 5 := by linarith
    positivity
  · have e : (fun u : ℝ => 3 / (4 * √5) * (1 - u ^ 2 / 5)) =
        fun u => 3 / (4 * √5) + (-(3 / (4 * √5)) / 5) * u ^ 2 + 0 * u ^ 4 + 0 * u ^ 6 +
          0 * u ^ 8 := by
      funext u; ring
    rw [e, ktab_integral_poly]
    have h4 : √5 ^ 4 = 25 := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, h5]; norm_num
    rw [h4, h5]; field_simp; ring

/-- Table 19.1: the Epanechnikov kernel is a normalized kernel. -/
theorem epanKernel_isNormalizedKernel : IsNormalizedKernel epanKernel where
  isKernel := epanKernel_isKernel
  var_one := by
    have h5 : √5 ^ 2 = 5 := ktab_sqrt_sq 5 (by norm_num)
    have hp : (0 : ℝ) < √5 := by positivity
    rw [epanKernel, kern_indicator_mul, kern_integral_indicator hp.le]
    have e : (fun u : ℝ => u ^ 2 * (3 / (4 * √5) * (1 - u ^ 2 / 5))) =
        fun u => 0 + 3 / (4 * √5) * u ^ 2 + (-(3 / (4 * √5)) / 5) * u ^ 4 + 0 * u ^ 6 +
          0 * u ^ 8 := by
      funext u; ring
    rw [e, ktab_integral_poly]
    have h4 : √5 ^ 4 = 25 := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, h5]; norm_num
    rw [h4, h5]; field_simp; ring

/-- Table 19.1: `R_K = 3√5/25` for the Epanechnikov kernel. -/
theorem epanKernel_roughness : roughness epanKernel = 3 * √5 / 25 := by
  have h5 : √5 ^ 2 = 5 := ktab_sqrt_sq 5 (by norm_num)
  have hp : (0 : ℝ) < √5 := by positivity
  have e : (fun u => epanKernel u ^ 2) = Set.indicator (Set.Ioo (-√5) √5) fun u =>
      9 / (80) + (-(18 / 400)) * u ^ 2 + (9 / 2000) * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8 := by
    funext u; simp only [epanKernel]
    by_cases hu : u ∈ Set.Ioo (-√5) √5
    · simp only [Set.indicator_of_mem hu]
      field_simp; rw [h5]; ring
    · simp [hu]
  rw [roughness, e, kern_integral_indicator hp.le, ktab_integral_poly]
  have h4 : √5 ^ 4 = 25 := by rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring, h5]; norm_num
  rw [h4, h5]; ring

/-! ### Biweight -/

theorem biweightKernel_isKernel : IsKernel biweightKernel := by
  have h7 : √7 ^ 2 = 7 := ktab_sqrt_sq 7 (by norm_num)
  have hp : (0 : ℝ) < √7 := by positivity
  refine kern_indicator_isKernel hp.le (by fun_prop) (fun u => by ring) (fun u hu => by positivity)
    ?_
  have e : (fun u : ℝ => 15 / (16 * √7) * (1 - u ^ 2 / 7) ^ 2) =
      fun u => 15 / (16 * √7) + (-(2 * (15 / (16 * √7))) / 7) * u ^ 2 +
        (15 / (16 * √7) / 49) * u ^ 4 + 0 * u ^ 6 + 0 * u ^ 8 := by
    funext u; ring
  rw [e, ktab_integral_poly]
  have h4 : √7 ^ 4 = 49 := by rw [show √7 ^ 4 = (√7 ^ 2) ^ 2 by ring, h7]; norm_num
  rw [h4, h7]; field_simp; ring

/-- Table 19.1: the biweight kernel is a normalized kernel. -/
theorem biweightKernel_isNormalizedKernel : IsNormalizedKernel biweightKernel where
  isKernel := biweightKernel_isKernel
  var_one := by
    have h7 : √7 ^ 2 = 7 := ktab_sqrt_sq 7 (by norm_num)
    have hp : (0 : ℝ) < √7 := by positivity
    rw [biweightKernel, kern_indicator_mul, kern_integral_indicator hp.le]
    have e : (fun u : ℝ => u ^ 2 * (15 / (16 * √7) * (1 - u ^ 2 / 7) ^ 2)) =
        fun u => 0 + 15 / (16 * √7) * u ^ 2 + (-(2 * (15 / (16 * √7))) / 7) * u ^ 4 +
          (15 / (16 * √7) / 49) * u ^ 6 + 0 * u ^ 8 := by
      funext u; ring
    rw [e, ktab_integral_poly]
    have h4 : √7 ^ 4 = 49 := by rw [show √7 ^ 4 = (√7 ^ 2) ^ 2 by ring, h7]; norm_num
    have h6 : √7 ^ 6 = 343 := by rw [show √7 ^ 6 = (√7 ^ 2) ^ 3 by ring, h7]; norm_num
    rw [h6, h4, h7]; field_simp; ring

/-- Table 19.1: `R_K = 5√7/49` for the biweight kernel. -/
theorem biweightKernel_roughness : roughness biweightKernel = 5 * √7 / 49 := by
  have h7 : √7 ^ 2 = 7 := ktab_sqrt_sq 7 (by norm_num)
  have hp : (0 : ℝ) < √7 := by positivity
  have c2 : (15 / (16 * √7)) ^ 2 = 225 / 1792 := by
    rw [div_pow, mul_pow, h7]; norm_num
  have e : (fun u => biweightKernel u ^ 2) = Set.indicator (Set.Ioo (-√7) √7) fun u =>
      225 / 1792 + (-(4 * 225 / 1792) / 7) * u ^ 2 + (6 * 225 / 1792 / 49) * u ^ 4 +
        (-(4 * 225 / 1792) / 343) * u ^ 6 + (225 / 1792 / 2401) * u ^ 8 := by
    funext u; simp only [biweightKernel]
    by_cases hu : u ∈ Set.Ioo (-√7) √7
    · simp only [Set.indicator_of_mem hu]
      rw [mul_pow, c2]; ring
    · simp [hu]
  rw [roughness, e, kern_integral_indicator hp.le, ktab_integral_poly]
  have h4 : √7 ^ 4 = 49 := by rw [show √7 ^ 4 = (√7 ^ 2) ^ 2 by ring, h7]; norm_num
  have h6 : √7 ^ 6 = 343 := by rw [show √7 ^ 6 = (√7 ^ 2) ^ 3 by ring, h7]; norm_num
  have h8 : √7 ^ 8 = 2401 := by rw [show √7 ^ 8 = (√7 ^ 2) ^ 4 by ring, h7]; norm_num
  rw [h8, h6, h4, h7]; ring

/-! ### Triangular -/

/-- `∫_{−s}^{s} p(|u|) = 2 ∫_0^s p(u)` for the integrands of the triangular kernel. -/
theorem ktab_integral_abs (s : ℝ) (hs : 0 ≤ s) (p : ℝ → ℝ) (hp : Continuous p) :
    ∫ u in (-s)..s, p |u| = 2 * ∫ u in (0 : ℝ)..s, p u := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun u => p |u|) volume a b :=
    fun a b => (hp.comp continuous_abs).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-s) 0) (hi 0 s)]
  have h1 : ∫ u in (-s)..0, p |u| = ∫ u in (0 : ℝ)..s, p u := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := s) (fun u => p |u|)
    simp only [abs_neg, neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs] at hu
    simp [abs_of_nonneg hu.1]
  have h2 : ∫ u in (0 : ℝ)..s, p |u| = ∫ u in (0 : ℝ)..s, p u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs] at hu
    simp [abs_of_nonneg hu.1]
  rw [h1, h2]; ring

/-- `∫_0^s (a + b u + c u² + d u³ + e u⁴) du`. -/
theorem ktab_integral_poly0 (s a b c d e : ℝ) :
    ∫ u in (0 : ℝ)..s, (a + b * u ^ 1 + c * u ^ 2 + d * u ^ 3 + e * u ^ 4) =
      s * (a + b * s / 2 + c * s ^ 2 / 3 + d * s ^ 3 / 4 + e * s ^ 4 / 5) := by
  have hi : ∀ n : ℕ, IntervalIntegrable (fun u : ℝ => u ^ n) volume 0 s :=
    fun n => (continuous_pow n).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 4).const_mul e),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 3).const_mul d),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 2).const_mul c),
    intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop)) _ _)
      ((hi 1).const_mul b)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, smul_eq_mul]
  push_cast
  ring

theorem triKernel_isKernel : IsKernel triKernel := by
  have h6 : √6 ^ 2 = 6 := ktab_sqrt_sq 6 (by norm_num)
  have hp : (0 : ℝ) < √6 := by positivity
  refine kern_indicator_isKernel hp.le (by fun_prop) (fun u => by rw [abs_neg]) (fun u hu => ?_)
    ?_
  · have : |u| < √6 := abs_lt.2 hu
    have : 0 ≤ 1 - |u| / √6 := by rw [sub_nonneg, div_le_one hp]; exact this.le
    positivity
  · rw [ktab_integral_abs _ hp.le (fun u => 1 / √6 * (1 - u / √6)) (by fun_prop)]
    have e : (fun u : ℝ => 1 / √6 * (1 - u / √6)) =
        fun u => 1 / √6 + (-(1 / √6) / √6) * u ^ 1 + 0 * u ^ 2 + 0 * u ^ 3 + 0 * u ^ 4 := by
      funext u; ring
    rw [e, ktab_integral_poly0]
    field_simp; ring

/-- Table 19.1: the triangular kernel is a normalized kernel. -/
theorem triKernel_isNormalizedKernel : IsNormalizedKernel triKernel where
  isKernel := triKernel_isKernel
  var_one := by
    have h6 : √6 ^ 2 = 6 := ktab_sqrt_sq 6 (by norm_num)
    have hp : (0 : ℝ) < √6 := by positivity
    rw [triKernel, kern_indicator_mul, kern_integral_indicator hp.le]
    have e : (fun u : ℝ => u ^ 2 * (1 / √6 * (1 - |u| / √6))) =
        fun u => (fun v : ℝ => v ^ 2 * (1 / √6 * (1 - v / √6))) |u| := by
      funext u; simp only [sq_abs]
    rw [e, ktab_integral_abs _ hp.le (fun v : ℝ => v ^ 2 * (1 / √6 * (1 - v / √6)))
      (by fun_prop)]
    have e2 : (fun u : ℝ => u ^ 2 * (1 / √6 * (1 - u / √6))) =
        fun u => 0 + 0 * u ^ 1 + 1 / √6 * u ^ 2 + (-(1 / √6) / √6) * u ^ 3 + 0 * u ^ 4 := by
      funext u; ring
    rw [e2, ktab_integral_poly0]
    have h3 : √6 ^ 3 = 6 * √6 := by rw [pow_succ, h6]
    rw [h3, h6]; field_simp; ring

/-- Table 19.1: `R_K = √6/9` for the triangular kernel. -/
theorem triKernel_roughness : roughness triKernel = √6 / 9 := by
  have h6 : √6 ^ 2 = 6 := ktab_sqrt_sq 6 (by norm_num)
  have hp : (0 : ℝ) < √6 := by positivity
  have e : (fun u => triKernel u ^ 2) = Set.indicator (Set.Ioo (-√6) √6)
      fun u => (fun v : ℝ => (1 / √6 * (1 - v / √6)) ^ 2) |u| := by
    funext u; simp only [triKernel]
    by_cases hu : u ∈ Set.Ioo (-√6) √6 <;> simp [hu]
  rw [roughness, e, kern_integral_indicator hp.le,
    ktab_integral_abs _ hp.le (fun v : ℝ => (1 / √6 * (1 - v / √6)) ^ 2) (by fun_prop)]
  have e2 : (fun v : ℝ => (1 / √6 * (1 - v / √6)) ^ 2) =
      fun v => 1 / √6 ^ 2 + (-2 / √6 ^ 3) * v ^ 1 + (1 / √6 ^ 4) * v ^ 2 + 0 * v ^ 3 +
        0 * v ^ 4 := by
    funext v; field_simp; ring
  rw [e2, ktab_integral_poly0]
  field_simp
  ring_nf
  linarith [h6]

/-! ### Gaussian -/

theorem gaussKernel_apply (u : ℝ) : gaussKernel u = 1 / √(2 * π) * exp (-(u ^ 2 / 2)) := by
  simp only [gaussKernel, gaussianPDFReal]
  push_cast
  rw [one_div, mul_one, sub_zero]
  congr 2
  ring

theorem gaussKernel_isKernel : IsKernel gaussKernel where
  nonneg u := gaussianPDFReal_nonneg 0 1 u
  bdd := ⟨1 / √(2 * π), fun u => by
    rw [gaussKernel_apply]
    have : exp (-(u ^ 2 / 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
    have : 0 ≤ 1 / √(2 * π) := by positivity
    nlinarith⟩
  symm u := by rw [gaussKernel_apply, gaussKernel_apply, neg_sq]
  integral_one := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  moments r := by
    have h := ((integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := (r : ℝ)) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).abs).const_mul
      (1 / √(2 * π))
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [gaussKernel_apply, Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos (exp_pos _)]
    ring_nf

/-- Table 19.1: the Gaussian kernel is a normalized kernel (the standard normal has variance
one). -/
theorem gaussKernel_isNormalizedKernel : IsNormalizedKernel gaussKernel where
  isKernel := gaussKernel_isKernel
  var_one := by
    have h1 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
      aemeasurable_id (integral_id_gaussianReal)
    rw [variance_id_gaussianReal, integral_gaussianReal_eq_integral_smul one_ne_zero] at h1
    simp only [id, smul_eq_mul] at h1
    rw [show (fun u : ℝ => u ^ 2 * gaussKernel u) = fun u => gaussianPDFReal 0 1 u * u ^ 2 from
      funext fun u => mul_comm _ _]
    rw [← h1]; norm_num

/-- Table 19.1: `R_K = 1/(2√π)` for the Gaussian kernel. -/
theorem gaussKernel_roughness : roughness gaussKernel = 1 / (2 * √π) := by
  have e : (fun u => gaussKernel u ^ 2) = fun u => 1 / (2 * π) * exp (-1 * u ^ 2) := by
    funext u
    rw [gaussKernel_apply, mul_pow, div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    push_cast; ring_nf
  rw [roughness, e, integral_const_mul, integral_gaussian, div_one]
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : π = √π ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  rw [this, Real.sqrt_sq hp.le]
  field_simp

end Hansen.NonparametricRegression
