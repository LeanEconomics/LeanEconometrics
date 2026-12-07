import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Asymptotics.Defs
import ApproximationAndLearning.KernelAverager
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Probability.Moments.Covariance
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import EMFAsymptotics.Modes
import EMFAsymptotics.RandomSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import EMFAsymptotics.ContinuousMapping
import EMFAsymptotics.StochasticOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import EMFAsymptotics.Lindeberg
import EMFAsymptotics.Slutsky
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Kernel functions

Hansen, *Econometrics* (2022), §19.3, pp. 673–674.

* **Definition 19.1** (`IsKernel`): a (second-order) kernel is bounded, nonnegative, symmetric,
  integrates to one and has all absolute moments finite.
* **Definition 19.2** (`IsNormalizedKernel`): its variance `∫ u²K(u)du` equals one.
* The kernel constants: moments `kernMoment`, the roughness `R_K = ∫ K(u)² du` (`roughness`).
  Every odd moment of a kernel vanishes (`kern_odd_moment`, used in the proof of Theorem 19.1,
  p. 700); `K²` is integrable and `0 < R_K`.
* Rescaling `K_s(u) = s K(s u)` keeps Definition 19.1, multiplies the variance by `s⁻²` and the
  roughness by `s` (`kern_rescale_*`), so every kernel has a normalized version
  (`kern_normalize`): the normalization of Definition 19.2 is a choice of scale.
* Compactly supported kernels of the form `1{|u| < s} g(u)` (all the kernels of Table 19.1 but
  the Gaussian) satisfy Definition 19.1 as soon as `g` is continuous, even and nonnegative on
  `(-s, s)` and integrates to one (`kern_indicator_isKernel`).
-/

open MeasureTheory Real

namespace Hansen.NonparametricRegression

/-- **Definition 19.1** (Hansen, p. 673): a (second-order) kernel function `K` satisfies
`0 ≤ K(u) ≤ K̄ < ∞`, `K(u) = K(−u)`, `∫ K = 1` and `∫ |u|ʳ K(u) du < ∞` for all positive
integers `r` (also for `r = 0`, which is the integrability behind `∫ K = 1`). -/
structure IsKernel (K : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ K u
  bdd : ∃ C, ∀ u, K u ≤ C
  symm : ∀ u, K (-u) = K u
  integral_one : ∫ u, K u = 1
  moments : ∀ r : ℕ, Integrable (fun u => |u| ^ r * K u)

/-- The `j`-th moment `∫ uʲ K(u) du` of a kernel. -/
noncomputable def kernMoment (K : ℝ → ℝ) (j : ℕ) : ℝ := ∫ u, u ^ j * K u

/-- Hansen, Theorem 19.2, p. 679: the roughness `R_K = ∫ K(u)² du` of a kernel. -/
noncomputable def roughness (K : ℝ → ℝ) : ℝ := ∫ u, K u ^ 2

/-- **Definition 19.2** (Hansen, p. 673): a normalized kernel has `∫ u² K(u) du = 1`. -/
structure IsNormalizedKernel (K : ℝ → ℝ) : Prop where
  isKernel : IsKernel K
  var_one : ∫ u, u ^ 2 * K u = 1

variable {K : ℝ → ℝ}

/-- A kernel is integrable. -/
theorem IsKernel.integrable (hK : IsKernel K) : Integrable K := by
  simpa using hK.moments 0

/-- A kernel is measurable (almost everywhere). -/
theorem IsKernel.aesm (hK : IsKernel K) : AEStronglyMeasurable K volume :=
  hK.integrable.aestronglyMeasurable

/-- The moments `uʲ K(u)` of a kernel are integrable. -/
theorem IsKernel.integrable_pow (hK : IsKernel K) (j : ℕ) :
    Integrable (fun u => u ^ j * K u) := by
  refine (hK.moments j).mono' ((continuous_pow j).aestronglyMeasurable.mul hK.aesm) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hK.nonneg u)]

/-- `K²` is integrable: `K² ≤ K̄ K`. -/
theorem IsKernel.integrable_sq (hK : IsKernel K) : Integrable (fun u => K u ^ 2) := by
  obtain ⟨C, hC⟩ := hK.bdd
  refine (hK.integrable.const_mul C).mono' (hK.aesm.pow 2) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hC u) (hK.nonneg u)

/-- A normalized kernel is nonnegative. -/
theorem IsNormalizedKernel.nonneg (hK : IsNormalizedKernel K) (u : ℝ) : 0 ≤ K u :=
  hK.isKernel.nonneg u

/-- A normalized kernel integrates to one. -/
theorem IsNormalizedKernel.integral_one (hK : IsNormalizedKernel K) : ∫ u, K u = 1 :=
  hK.isKernel.integral_one

/-- A normalized kernel is integrable. -/
theorem IsNormalizedKernel.integrable (hK : IsNormalizedKernel K) : Integrable K :=
  hK.isKernel.integrable

/-- The moments of a normalized kernel are integrable. -/
theorem IsNormalizedKernel.integrable_pow (hK : IsNormalizedKernel K) (j : ℕ) :
    Integrable (fun u => u ^ j * K u) :=
  hK.isKernel.integrable_pow j

/-- The square of a normalized kernel is integrable. -/
theorem IsNormalizedKernel.integrable_sq (hK : IsNormalizedKernel K) :
    Integrable (fun u => K u ^ 2) :=
  hK.isKernel.integrable_sq

/-- `R_K ≤ K̄`. -/
theorem kern_roughness_le (hK : IsKernel K) {C : ℝ} (hC : ∀ u, K u ≤ C) : roughness K ≤ C := by
  have h : ∫ u, K u ^ 2 ≤ ∫ u, C * K u :=
    integral_mono hK.integrable_sq (hK.integrable.const_mul C) fun u => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hC u) (hK.nonneg u)
  rwa [integral_const_mul, hK.integral_one, mul_one] at h

/-- The odd moments of a kernel vanish: `∫ u^{2k+1} K(u) du = 0` (symmetry, Definition 19.1.2;
used in the proof of Theorem 19.1, p. 700). -/
theorem kern_odd_moment (hK : IsKernel K) (k : ℕ) : kernMoment K (2 * k + 1) = 0 := by
  have h := integral_neg_eq_self (fun u => u ^ (2 * k + 1) * K u) volume
  have h2 : (fun u : ℝ => (-u) ^ (2 * k + 1) * K (-u)) = fun u => -(u ^ (2 * k + 1) * K u) := by
    funext u; rw [hK.symm, Odd.neg_pow ⟨k, rfl⟩]; ring
  simp only [h2, integral_neg] at h
  unfold kernMoment; linarith

/-- The first moment of a kernel vanishes: `∫ u K(u) du = 0`. -/
theorem kern_moment_one (hK : IsKernel K) : ∫ u, u * K u = 0 := by
  simpa [kernMoment] using kern_odd_moment hK 0

/-- The third moment of a kernel vanishes (p. 700). -/
theorem kern_moment_three (hK : IsKernel K) : ∫ u, u ^ 3 * K u = 0 := by
  simpa [kernMoment] using kern_odd_moment hK 1

/-- The variance of a kernel is nonnegative. -/
theorem kern_var_nonneg (hK : IsKernel K) : 0 ≤ ∫ u, u ^ 2 * K u :=
  integral_nonneg fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u)

/-- The roughness of a kernel is positive (`K` is not almost everywhere zero). -/
theorem kern_roughness_pos (hK : IsKernel K) : 0 < roughness K := by
  have h0 : 0 ≤ roughness K := integral_nonneg fun u => sq_nonneg _
  refine lt_of_le_of_ne h0 fun h => ?_
  have hae : (fun u => K u ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hK.integrable_sq).1 h.symm
  have hK0 : K =ᵐ[volume] 0 := hae.mono fun u hu => by simpa using hu
  have := hK.integral_one
  rw [integral_congr_ae hK0] at this
  simp at this

/-- The variance of a kernel is positive. -/
theorem kern_var_pos (hK : IsKernel K) : 0 < ∫ u, u ^ 2 * K u := by
  refine lt_of_le_of_ne (kern_var_nonneg hK) fun h => ?_
  have hae : (fun u => u ^ 2 * K u) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u => mul_nonneg (sq_nonneg u) (hK.nonneg u))
      (hK.integrable_pow 2)).1 h.symm
  have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
    have : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun u hu => by simpa using hu
  have hK0 : K =ᵐ[volume] 0 := (hae.and hne).mono fun u ⟨hu, hu0⟩ => by
    have : u ^ 2 * K u = 0 := hu
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hu0
    · exact h
  have := hK.integral_one
  rw [integral_congr_ae hK0] at this
  simp at this

/-! ### Rescaling -/

/-- The rescaled kernel `K_s(u) = s K(s u)`. -/
noncomputable def kernRescale (K : ℝ → ℝ) (s : ℝ) (u : ℝ) : ℝ := s * K (s * u)

/-- Rescaling preserves Definition 19.1. -/
theorem kern_rescale_isKernel (hK : IsKernel K) {s : ℝ} (hs : 0 < s) :
    IsKernel (kernRescale K s) where
  nonneg u := mul_nonneg hs.le (hK.nonneg _)
  bdd := by
    obtain ⟨C, hC⟩ := hK.bdd
    exact ⟨s * C, fun u => mul_le_mul_of_nonneg_left (hC _) hs.le⟩
  symm u := by simp only [kernRescale, mul_neg, hK.symm]
  integral_one := by
    simp only [kernRescale]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => K u) s, hK.integral_one,
      abs_of_pos (inv_pos.2 hs), smul_eq_mul, mul_one, mul_inv_cancel₀ hs.ne']
  moments r := by
    have h := ((hK.moments r).comp_mul_left' hs.ne').const_mul (s * (s⁻¹) ^ r)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    have e : s⁻¹ ^ r * s ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]
    simp only [kernRescale, abs_mul, abs_of_pos hs, mul_pow]
    linear_combination (s * |u| ^ r * K (s * u)) * e

/-- Rescaling multiplies the variance by `s⁻²`. -/
theorem kern_rescale_var {s : ℝ} (hs : 0 < s) :
    ∫ u, u ^ 2 * kernRescale K s u = s⁻¹ ^ 2 * ∫ u, u ^ 2 * K u := by
  have h := Measure.integral_comp_mul_left (fun v => v ^ 2 * K v) s
  have e : (fun u => u ^ 2 * kernRescale K s u) =
      fun u => (s * (s⁻¹) ^ 2) * ((s * u) ^ 2 * K (s * u)) := by
    funext u; simp only [kernRescale]; field_simp
  rw [e, integral_const_mul, h, abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  field_simp

/-- Rescaling multiplies the roughness by `s`. -/
theorem kern_rescale_roughness {s : ℝ} (hs : 0 < s) :
    roughness (kernRescale K s) = s * roughness K := by
  have h := Measure.integral_comp_mul_left (fun v => K v ^ 2) s
  have e : (fun u => kernRescale K s u ^ 2) = fun u => s ^ 2 * (K (s * u) ^ 2) := by
    funext u; simp only [kernRescale]; ring
  unfold roughness
  rw [e, integral_const_mul, h, abs_of_pos (inv_pos.2 hs), smul_eq_mul]
  field_simp

/-- Every kernel has a normalized version (Definition 19.2): `K_s` with `s = σ_K`. -/
theorem kern_normalize (hK : IsKernel K) :
    IsNormalizedKernel (kernRescale K (√(∫ u, u ^ 2 * K u))) ∧
      roughness (kernRescale K (√(∫ u, u ^ 2 * K u))) =
        √(∫ u, u ^ 2 * K u) * roughness K := by
  have hv := kern_var_pos hK
  have hs : 0 < √(∫ u, u ^ 2 * K u) := Real.sqrt_pos.2 hv
  refine ⟨⟨kern_rescale_isKernel hK hs, ?_⟩, kern_rescale_roughness hs⟩
  rw [kern_rescale_var hs, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']

/-! ### Compactly supported kernels `1{|u| < s} g(u)` -/

/-- `∫ 1{−s < u < s} g(u) du = ∫_{−s}^{s} g`. -/
theorem kern_integral_indicator {s : ℝ} (hs : 0 ≤ s) (g : ℝ → ℝ) :
    ∫ u, Set.indicator (Set.Ioo (-s) s) g u = ∫ u in (-s)..s, g u := by
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]

/-- `uʲ 1{|u| < s} g(u) = 1{|u| < s} uʲ g(u)`. -/
theorem kern_indicator_mul (s : ℝ) (g : ℝ → ℝ) (p : ℝ → ℝ) :
    (fun u => p u * Set.indicator (Set.Ioo (-s) s) g u) =
      Set.indicator (Set.Ioo (-s) s) (fun u => p u * g u) := by
  funext u
  by_cases hu : u ∈ Set.Ioo (-s) s <;> simp [hu]

/-- A continuous function cut off to `(−s, s)` is integrable. -/
theorem kern_integrable_indicator {s : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (Set.indicator (Set.Ioo (-s) s) g) := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (hg.integrableOn_Icc (a := -s) (b := s)).mono_set Set.Ioo_subset_Icc_self

/-- A kernel of the form `1{|u| < s} g(u)` with `g` continuous, even, nonnegative on
`(−s, s)` and `∫_{−s}^{s} g = 1` satisfies Definition 19.1. -/
theorem kern_indicator_isKernel {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ u, g (-u) = g u) (hpos : ∀ u ∈ Set.Ioo (-s) s, 0 ≤ g u)
    (hint : ∫ u in (-s)..s, g u = 1) : IsKernel (Set.indicator (Set.Ioo (-s) s) g) where
  nonneg u := Set.indicator_nonneg hpos u
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -s) (b := s)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    by_cases hu : u ∈ Set.Ioo (-s) s
    · rw [Set.indicator_of_mem hu]
      exact ((le_abs_self _).trans (by simpa using hC u (Set.Ioo_subset_Icc_self hu))).trans
        (le_max_left _ _)
    · rw [Set.indicator_of_notMem hu]; exact le_max_right _ _
  symm u := by
    have hmem : -u ∈ Set.Ioo (-s) s ↔ u ∈ Set.Ioo (-s) s := by
      simp only [Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases hu : u ∈ Set.Ioo (-s) s
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.2 hu), heven]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hmem.1 h))]
  integral_one := by rw [kern_integral_indicator hs, hint]
  moments r := by
    rw [kern_indicator_mul]
    exact kern_integrable_indicator ((continuous_abs.pow r).mul hg)

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Optimality of the Epanechnikov kernel

Hansen, *Econometrics* (2022), §19.8, pp. 680–681. The AIMSE-optimal constant depends on the
kernel only through `R_K` (see `AIMSE`), so Theorem 19.4 rests on the fact that the
Epanechnikov kernel has the smallest roughness among normalized kernels (the book cites
Theorem 17.4 of *Probability and Statistics for Economists*). We prove it directly, without
the calculus of variations:

* with `φ(u) = (3/(4√5))(1 − u²/5)` we have `K_E = max(φ, 0)`, `∫ φ (K − K_E) = 0` for every
  normalized kernel `K` (both have mass and variance one), and `K_E (K − K_E) ≥ φ (K − K_E)`
  pointwise; hence `∫ K_E (K − K_E) ≥ 0` and
  `R_K = R_{K_E} + 2∫ K_E (K − K_E) + ∫ (K − K_E)² ≥ R_{K_E} + ∫ (K − K_E)²`
  (`epan_roughness_add_le`, `epan_roughness_le`);
* for a kernel of any scale, `R_{K_E} ≤ σ_K R_K` (`epan_roughness_le_scaled`), so the
  normalization of Definition 19.2 loses nothing;
* the relative efficiencies `(R_K/R_{K_E})^{2/5}` quoted on p. 681 ("1%, 2%, and 3%"):
  triangular `0.5%–0.6%`, Gaussian `2.0%–2.1%`, rectangular `2.9%–3.0%`
  (`epan_efficiency_tri`, `epan_efficiency_gauss`, `epan_efficiency_rect`).
-/

open MeasureTheory Real

namespace Hansen.NonparametricRegression

variable {K : ℝ → ℝ}

/-- The quadratic `φ(u) = (3/(4√5))(1 − u²/5)` whose positive part is the Epanechnikov
kernel. -/
noncomputable def epanQuad (u : ℝ) : ℝ := 3 / (4 * √5) * (1 - u ^ 2 / 5)

/-- A bounded nonnegative integrable function times an integrable function is integrable. -/
theorem epan_integrable_mul {A B : ℝ → ℝ} (hA : Integrable A) {C : ℝ} (hC : ∀ u, |A u| ≤ C)
    (hB : Integrable B) : Integrable (fun u => A u * B u) := by
  refine (hB.norm.const_mul C).mono' (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC u) (abs_nonneg _)

/-- A kernel is bounded in absolute value. -/
theorem epan_abs_bdd (hK : IsKernel K) : ∃ C, ∀ u, |K u| ≤ C := by
  obtain ⟨C, hC⟩ := hK.bdd
  exact ⟨C, fun u => by rw [abs_of_nonneg (hK.nonneg u)]; exact hC u⟩

/-- `K_E(u)(K(u) − K_E(u)) ≥ φ(u)(K(u) − K_E(u))` for every `u` and every kernel `K ≥ 0`. -/
theorem epan_pointwise (hK0 : ∀ u, 0 ≤ K u) (u : ℝ) :
    epanQuad u * (K u - epanKernel u) ≤ epanKernel u * (K u - epanKernel u) := by
  by_cases hu : u ∈ Set.Ioo (-√5) √5
  · simp only [epanKernel, Set.indicator_of_mem hu, epanQuad, le_refl]
  · simp only [epanKernel, Set.indicator_of_notMem hu, zero_mul, sub_zero]
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : (0 : ℝ) < √5 := by positivity
    have hu2 : 5 ≤ u ^ 2 := by
      rw [← h5]
      by_contra h
      replace h := lt_of_not_ge h
      exact hu ⟨by nlinarith [abs_lt.1 (abs_lt_of_sq_lt_sq h hp.le)],
        (abs_lt.1 (abs_lt_of_sq_lt_sq h hp.le)).2⟩
    have : epanQuad u ≤ 0 := by
      unfold epanQuad
      have : 1 - u ^ 2 / 5 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    exact mul_nonpos_of_nonpos_of_nonneg this (hK0 u)

/-- `∫ φ (K − K_E) = 0` for every normalized kernel `K`. -/
theorem epan_quad_orth (hK : IsNormalizedKernel K) :
    ∫ u, epanQuad u * (K u - epanKernel u) = 0 := by
  have hE := epanKernel_isNormalizedKernel
  have e : (fun u => epanQuad u * (K u - epanKernel u)) = fun u =>
      3 / (4 * √5) * (K u - epanKernel u) -
        3 / (4 * √5) / 5 * (u ^ 2 * K u - u ^ 2 * epanKernel u) := by
    funext u; unfold epanQuad; ring
  have i1 : Integrable (fun u => 3 / (4 * √5) * (K u - epanKernel u)) :=
    (hK.integrable.sub hE.integrable).const_mul _
  have i2 : Integrable (fun u => 3 / (4 * √5) / 5 * (u ^ 2 * K u - u ^ 2 * epanKernel u)) :=
    ((hK.integrable_pow 2).sub (hE.integrable_pow 2)).const_mul _
  rw [e, integral_sub i1 i2, integral_const_mul, integral_const_mul,
    integral_sub hK.integrable hE.integrable,
    integral_sub (hK.integrable_pow 2) (hE.integrable_pow 2), hK.integral_one,
    hE.integral_one, hK.var_one, hE.var_one]
  ring

/-- `∫ K_E (K − K_E) ≥ 0` for every normalized kernel `K`. -/
theorem epan_cross_nonneg (hK : IsNormalizedKernel K) :
    0 ≤ ∫ u, epanKernel u * (K u - epanKernel u) := by
  have hE := epanKernel_isNormalizedKernel
  obtain ⟨CE, hCE⟩ := epan_abs_bdd hE.isKernel
  have hdiff : Integrable (fun u => K u - epanKernel u) := hK.integrable.sub hE.integrable
  have hq : Integrable (fun u => epanQuad u * (K u - epanKernel u)) := by
    have e : (fun u => epanQuad u * (K u - epanKernel u)) = fun u =>
        3 / (4 * √5) * (K u - epanKernel u) -
          3 / (4 * √5) / 5 * (u ^ 2 * K u - u ^ 2 * epanKernel u) := by
      funext u; unfold epanQuad; ring
    rw [e]
    exact (hdiff.const_mul _).sub (((hK.integrable_pow 2).sub (hE.integrable_pow 2)).const_mul _)
  rw [← epan_quad_orth hK]
  exact integral_mono hq (epan_integrable_mul hE.integrable hCE hdiff)
    (epan_pointwise hK.nonneg)

/-- Hansen, Theorem 19.4 (p. 681), core step: for every normalized kernel `K`,
`R_{K_E} + ∫ (K − K_E)² ≤ R_K`. -/
theorem epan_roughness_add_le (hK : IsNormalizedKernel K) :
    roughness epanKernel + ∫ u, (K u - epanKernel u) ^ 2 ≤ roughness K := by
  have hE := epanKernel_isNormalizedKernel
  obtain ⟨CE, hCE⟩ := epan_abs_bdd hE.isKernel
  obtain ⟨CK, hCK⟩ := epan_abs_bdd hK.isKernel
  have hdiff : Integrable (fun u => K u - epanKernel u) := hK.integrable.sub hE.integrable
  have hcross := epan_integrable_mul hE.integrable hCE hdiff
  have hsq : Integrable (fun u => (K u - epanKernel u) ^ 2) := by
    have h := epan_integrable_mul (hK.integrable.sub hE.integrable)
      (C := CK + CE) (fun u => (abs_sub _ _).trans (add_le_add (hCK u) (hCE u))) hdiff
    simpa [sq] using h
  have e : (fun u => K u ^ 2) = fun u => (epanKernel u ^ 2 +
      2 * (epanKernel u * (K u - epanKernel u))) + (K u - epanKernel u) ^ 2 := by
    funext u; ring
  have h := epan_cross_nonneg hK
  have i1 : Integrable (fun u => epanKernel u ^ 2 + 2 * (epanKernel u * (K u - epanKernel u))) :=
    hE.integrable_sq.add (hcross.const_mul 2)
  have i2 : Integrable (fun u => 2 * (epanKernel u * (K u - epanKernel u))) := hcross.const_mul 2
  unfold roughness
  rw [e, integral_add i1 hsq, integral_add hE.integrable_sq i2, integral_const_mul]
  linarith

/-- Hansen, Theorem 19.4 (p. 681) and footnote 1 (PSE Theorem 17.4): the Epanechnikov kernel
has the smallest roughness among normalized kernels, `R_{K_E} = 3√5/25 ≤ R_K`. -/
theorem epan_roughness_le (hK : IsNormalizedKernel K) : roughness epanKernel ≤ roughness K := by
  have h := epan_roughness_add_le hK
  have : 0 ≤ ∫ u, (K u - epanKernel u) ^ 2 := integral_nonneg fun u => sq_nonneg _
  linarith

/-- Theorem 19.4 for kernels of any scale: `R_{K_E} ≤ σ_K R_K` with `σ_K² = ∫ u²K(u)du`
(the AIMSE depends on the kernel through `σ_K R_K`, which is scale invariant). -/
theorem epan_roughness_le_scaled (hK : IsKernel K) :
    roughness epanKernel ≤ √(∫ u, u ^ 2 * K u) * roughness K := by
  obtain ⟨hN, hR⟩ := kern_normalize hK
  rw [← hR]
  exact epan_roughness_le hN

/-! ### Relative efficiencies, p. 681 -/

/-- `a < x^{2/5} < b` from `a⁵ < x² < b⁵` (for `a, b, x > 0`). -/
theorem epan_rpow_two_fifths_bounds {a b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h1 : a ^ 5 < x ^ 2) (h2 : x ^ 2 < b ^ 5) : a < x ^ ((2 : ℝ) / 5) ∧ x ^ ((2 : ℝ) / 5) < b := by
  have hy : (x ^ ((2 : ℝ) / 5)) ^ 5 = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hy0 : 0 < x ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hx _
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hy0.le (le_of_not_gt h) 5
    linarith
  · by_contra h
    have := pow_le_pow_left₀ hb.le (le_of_not_gt h) 5
    linarith

/-- p. 681: the efficiency loss of the triangular kernel, `(R_K/R_{K_E})^{2/5} − 1`, lies in
`(0.5%, 0.6%)` (printed: "1%"). -/
theorem epan_efficiency_tri :
    1.005 < (roughness triKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) ∧
      (roughness triKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) < 1.006 := by
  rw [triKernel_roughness, epanKernel_roughness]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hx2 : (√6 / 9 / (3 * √5 / 25)) ^ 2 = 3750 / 3645 := by
    rw [div_pow, div_pow, div_pow, mul_pow, h5, h6]; norm_num
  refine epan_rpow_two_fifths_bounds (by norm_num) (by positivity) ?_ ?_ <;>
    rw [hx2] <;> norm_num

/-- p. 681: the efficiency loss of the Gaussian kernel lies in `(2.0%, 2.1%)` (printed:
"2%"). -/
theorem epan_efficiency_gauss :
    1.02 < (roughness gaussKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) ∧
      (roughness gaussKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) < 1.021 := by
  rw [gaussKernel_roughness, epanKernel_roughness]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpi : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hx2 : (1 / (2 * √π) / (3 * √5 / 25)) ^ 2 = 125 / (36 * π) := by
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, h5, hpi]; field_simp; ring
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  refine epan_rpow_two_fifths_bounds (by norm_num) (by positivity) ?_ ?_ <;>
    rw [hx2]
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- p. 681: the efficiency loss of the rectangular kernel lies in `(2.9%, 3.0%)` (printed:
"3%"). -/
theorem epan_efficiency_rect :
    1.029 < (roughness rectKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) ∧
      (roughness rectKernel / roughness epanKernel) ^ ((2 : ℝ) / 5) < 1.03 := by
  rw [rectKernel_roughness, epanKernel_roughness]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2 : (1 / (2 * √3) / (3 * √5 / 25)) ^ 2 = 625 / 540 := by
    rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, h5, h3]; norm_num
  refine epan_rpow_two_fifths_bounds (by norm_num) (by positivity) ?_ ?_ <;>
    rw [hx2] <;> norm_num

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# AIMSE and the optimal bandwidth

Hansen, *Econometrics* (2022), §19.8 (pp. 679–681), §19.9 (p. 681) and §19.23 (pp. 697–698).

* (19.5): `AIMSE(h) = h⁴B̄ + R_K σ̄²/(nh)` (`aimse`), and its `d`-regressor analogue
  `h⁴B̄ + R_K^d σ̄²/(nh^d)` (`aimseD`, p. 697).
* **Theorem 19.3** (`theorem_19_3`): `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}` (19.6) is the unique
  minimiser of (19.5) over `h > 0`; with `h = c n^{−1/5}` the AIMSE is exactly
  `n^{−4/5}(c⁴B̄ + R_Kσ̄²/c) = O(n^{−4/5})` (`theorem_19_3_rate`).
* The optimal AIMSE (p. 680): `AIMSE₀ = (4^{−4/5} + 4^{1/5})(R_K⁴B̄σ̄⁸)^{1/5}n^{−4/5}`
  (`aimse_at_opt`), with `1.649 < 4^{−4/5} + 4^{1/5} < 1.65` (`aimse_const_bounds`).
* **Theorem 19.4** (`theorem_19_4`): among normalized kernels (for which `B̄` and `σ̄²` do not
  depend on the kernel) the Epanechnikov kernel with its optimal bandwidth has AIMSE no larger
  than any kernel with any bandwidth (from `epan_roughness_le`).
* (19.7) (`eq_19_7`): `h₀ = (R_K/4)^{1/5}(σ̄²/(nB̄))^{1/5}`; footnote 3, `(R_K/4)^{1/5}` lies in
  `(0.58, 0.59)` for the Epanechnikov, Gaussian, triangular and biweight kernels
  (`aimse_footnote3_*`) but is above `0.59` (it is `0.591…`) for the rectangular kernel
  (`aimse_footnote3_rect`).
* **Theorem 19.11** (`theorem_19_11`, Exercise 19.6): for `d ≥ 1` regressors the AIMSE is
  minimised by `h₀ = (d R_K^d σ̄²/(4B̄ n))^{1/(4+d)} ∝ n^{−1/(4+d)}`, and with
  `h = c n^{−1/(4+d)}` the AIMSE is exactly `n^{−4/(4+d)}(c⁴B̄ + R_K^dσ̄²/c^d)`
  (`theorem_19_11_rate`, an `O(n^{−4/(4+d)})`).
-/

open Real Filter Asymptotics

namespace Hansen.NonparametricRegression

/-- Hansen, (19.5), p. 680: `AIMSE(h) = h⁴B̄ + R_K σ̄²/(nh)`. -/
noncomputable def aimse (B R S n h : ℝ) : ℝ := h ^ 4 * B + R * S / (n * h)

/-- Hansen, p. 697: the AIMSE with `d` regressors and a common bandwidth,
`h⁴B̄ + R_K^d σ̄²/(nh^d)` (here `C = R_K^d σ̄²`). -/
noncomputable def aimseD (d : ℕ) (B C n h : ℝ) : ℝ := h ^ 4 * B + C / (n * h ^ d)

/-- Hansen, Theorem 19.1.1, p. 677: the NW bias function
`B_nw(x) = m''(x)/2 + f(x)⁻¹f'(x)m'(x)`, in terms of the values `m'(x), m''(x), f(x), f'(x)`. -/
noncomputable def biasNW (m1 m2 f0 f1 : ℝ) : ℝ := m2 / 2 + f1 * m1 / f0

/-- Hansen, Theorem 19.1.2, p. 677: the local linear bias function `B_LL(x) = m''(x)/2`. -/
noncomputable def biasLL (m2 : ℝ) : ℝ := m2 / 2

/-- Hansen, (19.6), p. 680: `h₀ = (R_K σ̄²/(4B̄))^{1/5} n^{−1/5}`. -/
noncomputable def hOpt (B R S n : ℝ) : ℝ := (R * S / (4 * B)) ^ ((1 : ℝ) / 5) * n ^ (-(1 : ℝ) / 5)

/-- `(x^{k/m})^m = x^k` for `x ≥ 0`. -/
theorem aimse_rpow_pow {x : ℝ} (hx : 0 ≤ x) (k : ℝ) (m : ℕ) (hm : m ≠ 0) :
    (x ^ (k / m)) ^ m = x ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  field_simp

/-- The key inequality: `d t^{d+4} + 4 ≥ (d + 4) t^d` for `t ≥ 0` (weighted AM–GM). -/
theorem aimse_amgm (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (d + 4) * t ^ d ≤ d * t ^ (d + 4) + 4 := by
  have hd : (0 : ℝ) < d + 4 := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := d / (d + 4)) (w₂ := 4 / (d + 4))
    (p₁ := t ^ (d + 4)) (p₂ := 1) (by positivity) (by positivity) (by positivity) zero_le_one
    (by field_simp)
  rw [Real.one_rpow, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul ht] at h
  have e : ((d + 4 : ℕ) : ℝ) * (d / (d + 4)) = (d : ℕ) := by push_cast; field_simp
  rw [e] at h
  simp only [Real.rpow_natCast] at h
  have := mul_le_mul_of_nonneg_left h hd.le
  have e2 : (d + 4 : ℝ) * (d / (d + 4) * t ^ (d + 4) + 4 / (d + 4) * 1) =
      d * t ^ (d + 4) + 4 := by field_simp
  linarith

/-- The minimisation step for `h⁴B̄ + C/(nh^d)`: if `4B̄ h₀^{4+d} n = dC` then `h₀` minimises. -/
theorem aimseD_min (d : ℕ) (hd : 1 ≤ d) {B C n h₀ : ℝ} (hB : 0 < B) (hn : 0 < n) (hh₀ : 0 < h₀)
    (hfoc : 4 * B * h₀ ^ (4 + d) * n = d * C) {h : ℝ} (hh : 0 < h) :
    aimseD d B C n h₀ ≤ aimseD d B C n h := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set t := h / h₀ with htdef
  have ht : 0 < t := div_pos hh hh₀
  have hht : h = t * h₀ := by rw [htdef]; field_simp
  have hC : C = 4 * B * h₀ ^ (4 + d) * n / d := by field_simp; linarith
  have key := aimse_amgm d ht.le
  have e1 : C / (n * h₀ ^ d) = 4 * B * h₀ ^ 4 / d := by rw [hC, pow_add]; field_simp
  have e2 : C / (n * (t * h₀) ^ d) = 4 * B * h₀ ^ 4 / (d * t ^ d) := by
    rw [hC, pow_add, mul_pow]; field_simp
  unfold aimseD
  rw [hht, e1, e2, mul_pow]
  have htd : 0 < t ^ d := pow_pos ht d
  have hdiff : t ^ 4 * h₀ ^ 4 * B + 4 * B * h₀ ^ 4 / (d * t ^ d) -
      (h₀ ^ 4 * B + 4 * B * h₀ ^ 4 / d) =
      B * h₀ ^ 4 / (d * t ^ d) * (d * t ^ (d + 4) + 4 - (d + 4) * t ^ d) := by
    field_simp; ring
  have : 0 ≤ B * h₀ ^ 4 / (d * t ^ d) * (d * t ^ (d + 4) + 4 - (d + 4) * t ^ d) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Theorem 19.3** (Hansen, p. 680) and Exercise 19.2: for `B̄ > 0`, `R_Kσ̄² > 0`, `n > 0`,
the bandwidth (19.6) minimises the AIMSE (19.5) over `h > 0`, uniquely. -/
theorem theorem_19_3 {B R S n : ℝ} (hB : 0 < B) (hRS : 0 < R * S) (hn : 0 < n) :
    0 < hOpt B R S n ∧ (∀ h, 0 < h → aimse B R S n (hOpt B R S n) ≤ aimse B R S n h) ∧
      ∀ h, 0 < h → aimse B R S n h = aimse B R S n (hOpt B R S n) → h = hOpt B R S n := by
  set h₀ := hOpt B R S n with hh₀def
  have hq : 0 < R * S / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by unfold h₀ hOpt; positivity
  have h5 : h₀ ^ 5 * n = R * S / (4 * B) := by
    rw [hh₀def, hOpt, mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 5 (by norm_num)
    have a2 := aimse_rpow_pow hn.le (-1) 5 (by norm_num)
    simp only [Nat.cast_ofNat] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  have hfoc : 4 * B * h₀ ^ (4 + 1) * n = (1 : ℕ) * (R * S) := by
    rw [show 4 + 1 = 5 from rfl, mul_assoc (4 * B), h5]; push_cast; field_simp
  have hmin : ∀ h, 0 < h → aimse B R S n h₀ ≤ aimse B R S n h := fun h hh => by
    have := aimseD_min 1 le_rfl hB hn hh₀ hfoc hh
    simpa [aimseD, aimse] using this
  refine ⟨hh₀, hmin, fun h hh heq => ?_⟩
  -- uniqueness: `t⁵ − 5t + 4 = (t − 1)²(t³ + 2t² + 3t + 4)`
  set t := h / h₀ with htdef
  have ht : 0 < t := div_pos hh hh₀
  have hht : h = t * h₀ := by rw [htdef]; field_simp
  have hRS' : R * S = 4 * B * h₀ ^ 5 * n := by
    have := h5; field_simp at this; linarith
  unfold aimse at heq
  rw [hht, hRS'] at heq
  have hfac : (t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) = 0 := by
    have hA : 0 < B * h₀ ^ 4 := by positivity
    field_simp at heq
    have : B * h₀ ^ 4 * (t ^ 5 - 5 * t + 4) = 0 := by nlinarith [heq]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hA.ne'
    · linear_combination h1
  have hpos : 0 < t ^ 3 + 2 * t ^ 2 + 3 * t + 4 := by positivity
  have : (t - 1) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hfac with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  have ht1 : t = 1 := by nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
  rw [hht, ht1, one_mul]

/-- Theorem 19.3, second part (p. 680): with `h = c n^{−1/5}` the AIMSE equals
`n^{−4/5}(c⁴B̄ + R_Kσ̄²/c)`, so `AIMSE = O(n^{−4/5})`. -/
theorem theorem_19_3_rate {B R S c : ℝ} (hc : 0 < c) :
    (∀ n : ℝ, 0 < n → aimse B R S n (c * n ^ (-(1 : ℝ) / 5)) =
      n ^ (-(4 : ℝ) / 5) * (c ^ 4 * B + R * S / c)) ∧
      (fun n : ℕ => aimse B R S n (c * (n : ℝ) ^ (-(1 : ℝ) / 5))) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(4 : ℝ) / 5) := by
  have hid : ∀ n : ℝ, 0 < n → aimse B R S n (c * n ^ (-(1 : ℝ) / 5)) =
      n ^ (-(4 : ℝ) / 5) * (c ^ 4 * B + R * S / c) := fun n hn => by
    unfold aimse
    have e4 : (n ^ (-(1 : ℝ) / 5)) ^ 4 = n ^ (-(4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
    have e1 : n * n ^ (-(1 : ℝ) / 5) = (n ^ (-(4 : ℝ) / 5))⁻¹ := by
      rw [← Real.rpow_neg hn.le, ← Real.rpow_one_add' hn.le (by norm_num)]; norm_num
    have hp : 0 < n ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hn _
    rw [mul_pow, e4, show n * (c * n ^ (-(1 : ℝ) / 5)) = c * (n * n ^ (-(1 : ℝ) / 5)) by ring,
      e1]
    field_simp
  refine ⟨hid, ?_⟩
  refine IsBigO.of_bound (|c ^ 4 * B + R * S / c|) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hid n hn', norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ### The optimal AIMSE and the constant 1.65 -/

/-- p. 680: at `h₀` the two AIMSE terms are `B̄h₀⁴` and `4B̄h₀⁴`, so
`AIMSE₀ = 5B̄h₀⁴`; equivalently `AIMSE₀ = 5·4^{−4/5}(R_K⁴B̄σ̄⁸)^{1/5}n^{−4/5}`, and
`5·4^{−4/5} = 4^{−4/5} + 4^{1/5}` is the printed constant `1.65`. -/
theorem aimse_at_opt {B R S n : ℝ} (hB : 0 < B) (hR : 0 < R) (hS : 0 < S) (hn : 0 < n) :
    aimse B R S n (hOpt B R S n) = 5 * B * hOpt B R S n ^ 4 ∧
      aimse B R S n (hOpt B R S n) =
        (4 ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5)) * (R ^ 4 * B * S ^ 4) ^ ((1 : ℝ) / 5) *
          n ^ (-(4 : ℝ) / 5) := by
  set h₀ := hOpt B R S n with hh₀def
  have hq : 0 < R * S / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by unfold h₀ hOpt; positivity
  have h5 : h₀ ^ 5 * n = R * S / (4 * B) := by
    rw [hh₀def, hOpt, mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 5 (by norm_num)
    have a2 := aimse_rpow_pow hn.le (-1) 5 (by norm_num)
    simp only [Nat.cast_ofNat] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  have hfirst : aimse B R S n h₀ = 5 * B * h₀ ^ 4 := by
    unfold aimse
    have : R * S = 4 * B * h₀ ^ 5 * n := by field_simp at h5; linarith
    rw [this]; field_simp; ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  -- compare fifth powers of two positive numbers
  have e4 : (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) = 5 * 4 ^ (-(4 : ℝ) / 5) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 5) = 4 * 4 ^ (-(4 : ℝ) / 5) := by
      rw [show ((1 : ℝ) / 5) = 1 + (-(4 : ℝ) / 5) by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [this]; ring
  rw [e4]
  have hL : 0 ≤ 5 * B * h₀ ^ 4 := by positivity
  have hRpos : 0 ≤ 5 * 4 ^ (-(4 : ℝ) / 5) * (R ^ 4 * B * S ^ 4) ^ ((1 : ℝ) / 5) *
      n ^ (-(4 : ℝ) / 5) := by positivity
  refine (pow_left_inj₀ hL hRpos (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
  have p1 := aimse_rpow_pow (show (0 : ℝ) ≤ 4 by norm_num) (-4) 5 (by norm_num)
  have p2 := aimse_rpow_pow (show 0 ≤ R ^ 4 * B * S ^ 4 by positivity) 1 5 (by norm_num)
  have p3 := aimse_rpow_pow hn.le (-4) 5 (by norm_num)
  simp only [Nat.cast_ofNat] at p1 p2 p3
  simp only [mul_pow]
  rw [p1, p2, p3, Real.rpow_one]
  have hm4 : ∀ x : ℝ, 0 < x → x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := fun x hx => by
    rw [Real.rpow_neg hx.le]; norm_cast
  rw [hm4 4 (by norm_num), hm4 n hn]
  have h20 : (h₀ ^ 4) ^ 5 = (h₀ ^ 5) ^ 4 := by ring
  rw [h20, show h₀ ^ 5 = R * S / (4 * B) / n by rw [eq_div_iff hn.ne', h5]]
  field_simp

/-- p. 680: the constant `4^{−4/5} + 4^{1/5}` is `1.65` to two decimals:
`1.649 < 4^{−4/5} + 4^{1/5} < 1.65`. -/
theorem aimse_const_bounds :
    1.649 < (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) ∧
      (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) < 1.65 := by
  set y : ℝ := 4 ^ ((4 : ℝ) / 5) with hy
  have hy0 : 0 < y := by positivity
  have hy5 : y ^ 5 = 256 := by
    have := aimse_rpow_pow (x := 4) (by norm_num) 4 5 (by norm_num)
    simp only [Nat.cast_ofNat] at this
    rw [hy, this]; norm_num
  have e : (4 : ℝ) ^ (-(4 : ℝ) / 5) + 4 ^ ((1 : ℝ) / 5) = 5 / y := by
    have h1 : (4 : ℝ) ^ (-(4 : ℝ) / 5) = y⁻¹ := by
      rw [hy, ← Real.rpow_neg (by norm_num)]; norm_num
    have h2 : (4 : ℝ) ^ ((1 : ℝ) / 5) = 4 * y⁻¹ := by
      rw [← h1, show ((1 : ℝ) / 5) = 1 + (-(4 : ℝ) / 5) by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h1, h2]; field_simp; ring
  rw [e]
  have hlo : 3.03031 < y := by
    by_contra h
    have := pow_le_pow_left₀ hy0.le (le_of_not_gt h) 5
    rw [hy5] at this; norm_num at this
  have hhi : y < 3.0321 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) 5
    rw [hy5] at this; norm_num at this
  constructor
  · rw [lt_div_iff₀ hy0]; nlinarith
  · rw [div_lt_iff₀ hy0]; nlinarith

/-- **Theorem 19.4** (Hansen, p. 681): for normalized kernels (Definition 19.2) the AIMSE
terms `B̄`, `σ̄²` do not depend on the kernel, and the Epanechnikov kernel at its optimal
bandwidth has AIMSE no larger than any normalized kernel `K` at any bandwidth `h > 0`. -/
theorem theorem_19_4 {K : ℝ → ℝ} (hK : IsNormalizedKernel K) {B S n : ℝ} (hB : 0 < B)
    (hS : 0 < S) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    aimse B (roughness epanKernel) S n (hOpt B (roughness epanKernel) S n) ≤
      aimse B (roughness K) S n h := by
  have hE : 0 < roughness epanKernel := kern_roughness_pos epanKernel_isKernel
  have h1 := (theorem_19_3 hB (mul_pos hE hS) hn).2.1 h hh
  refine h1.trans ?_
  unfold aimse
  have := epan_roughness_le hK
  gcongr

/-! ### The reference bandwidth (19.7) and footnote 3 -/

/-- Hansen, (19.7), p. 681: `h₀ = (R_K/4)^{1/5}(σ̄²/(nB̄))^{1/5}`. -/
theorem eq_19_7 {B R S n : ℝ} (hB : 0 < B) (hR : 0 ≤ R) (hS : 0 ≤ S) (hn : 0 < n) :
    hOpt B R S n = (R / 4) ^ ((1 : ℝ) / 5) * (S / (n * B)) ^ ((1 : ℝ) / 5) := by
  unfold hOpt
  rw [← Real.mul_rpow (by positivity) (by positivity), show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by
    ring, Real.rpow_neg hn.le, ← Real.inv_rpow hn.le,
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- `a < x^{1/5} < b` from `a⁵ < x < b⁵`. -/
theorem aimse_fifth_root_bounds {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) (h1 : a ^ 5 < x)
    (h2 : x < b ^ 5) : a < x ^ ((1 : ℝ) / 5) ∧ x ^ ((1 : ℝ) / 5) < b := by
  have hy : (x ^ ((1 : ℝ) / 5)) ^ 5 = x := by
    have := aimse_rpow_pow hx 1 5 (by norm_num)
    simpa using this
  have hy0 : 0 ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hx _
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hy0 (le_of_not_gt h) 5
    linarith
  · by_contra h
    have := pow_le_pow_left₀ hb (le_of_not_gt h) 5
    linarith

/-- Footnote 3 (p. 681), Epanechnikov: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_epan :
    0.58 < (roughness epanKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness epanKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [epanKernel_roughness]
  have h1 : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), Gaussian: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_gauss :
    0.58 < (roughness gaussKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness gaussKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [gaussKernel_roughness]
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have h1 : (1.7724 : ℝ) < √π := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have h2 : √π < 1.7725 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hp : 0 < √π := by positivity
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_
  · rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- Footnote 3 (p. 681), triangular: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_tri :
    0.58 < (roughness triKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness triKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [triKernel_roughness]
  have h1 : (2.449 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), biweight: `0.58 < (R_K/4)^{1/5} < 0.59`. -/
theorem aimse_footnote3_biweight :
    0.58 < (roughness biweightKernel / 4) ^ ((1 : ℝ) / 5) ∧
      (roughness biweightKernel / 4) ^ ((1 : ℝ) / 5) < 0.59 := by
  rw [biweightKernel_roughness]
  have h1 : (2.6457 : ℝ) < √7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √7 < 2.6458 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine aimse_fifth_root_bounds (by norm_num) (by positivity) ?_ ?_ <;> nlinarith

/-- Footnote 3 (p. 681), rectangular: `(R_K/4)^{1/5} = (1/(8√3))^{1/5} > 0.59` (it is
`0.5911…`), so the printed bracket `[0.58, 0.59]` does not cover the rectangular kernel. -/
theorem aimse_footnote3_rect : 0.59 < (roughness rectKernel / 4) ^ ((1 : ℝ) / 5) := by
  rw [rectKernel_roughness]
  have h2 : √3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < √3 := by positivity
  have hx : (0.59 : ℝ) ^ 5 < 1 / (2 * √3) / 4 := by
    rw [div_div, lt_div_iff₀ (by positivity)]; nlinarith
  by_contra h
  have h' := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) (le_of_not_gt h) 5
  have := aimse_rpow_pow (show 0 ≤ 1 / (2 * √3) / 4 by positivity) 1 5 (by norm_num)
  simp only [Nat.cast_ofNat, Real.rpow_one] at this
  rw [this] at h'
  linarith

/-! ### Several regressors: Theorem 19.11 -/

/-- **Theorem 19.11** (Hansen, p. 698) and Exercise 19.6: with `d ≥ 1` regressors the AIMSE
`h⁴B̄ + C/(nh^d)` (`C = R_K^dσ̄²`) is minimised over `h > 0` by
`h₀ = (dC/(4B̄))^{1/(4+d)} n^{−1/(4+d)}`. -/
theorem theorem_19_11 (d : ℕ) (hd : 1 ≤ d) {B C n : ℝ} (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    let h₀ := (d * C / (4 * B)) ^ ((1 : ℝ) / (4 + d)) * n ^ (-(1 : ℝ) / (4 + d))
    0 < h₀ ∧ ∀ h, 0 < h → aimseD d B C n h₀ ≤ aimseD d B C n h := by
  intro h₀
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 < d * C / (4 * B) := by positivity
  have hh₀ : 0 < h₀ := by positivity
  have hm : ((4 + d : ℕ) : ℝ) = 4 + d := by push_cast; ring
  have hpow : h₀ ^ (4 + d) * n = d * C / (4 * B) := by
    simp only [h₀]
    rw [mul_pow]
    have a1 := aimse_rpow_pow hq.le 1 (4 + d) (by omega)
    have a2 := aimse_rpow_pow hn.le (-1) (4 + d) (by omega)
    rw [hm] at a1 a2
    rw [a1, a2, Real.rpow_one, Real.rpow_neg_one]
    field_simp
  refine ⟨hh₀, fun h hh => aimseD_min d hd hB hn hh₀ ?_ hh⟩
  rw [mul_assoc (4 * B), hpow]; field_simp

/-- Theorem 19.11, rate (p. 698): with `h = c n^{−1/(4+d)}` the AIMSE equals
`n^{−4/(4+d)}(c⁴B̄ + C/c^d)`, hence is `O(n^{−4/(4+d)})`. -/
theorem theorem_19_11_rate (d : ℕ) {B C c : ℝ} (hc : 0 < c) :
    (∀ n : ℝ, 0 < n → aimseD d B C n (c * n ^ (-(1 : ℝ) / (4 + d))) =
      n ^ (-(4 : ℝ) / (4 + d)) * (c ^ 4 * B + C / c ^ d)) ∧
      (fun n : ℕ => aimseD d B C n (c * (n : ℝ) ^ (-(1 : ℝ) / (4 + d)))) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(4 : ℝ) / (4 + d)) := by
  have hid : ∀ n : ℝ, 0 < n → aimseD d B C n (c * n ^ (-(1 : ℝ) / (4 + d))) =
      n ^ (-(4 : ℝ) / (4 + d)) * (c ^ 4 * B + C / c ^ d) := fun n hn => by
    unfold aimseD
    have hd4 : (4 : ℝ) + d ≠ 0 := by positivity
    have e4 : (n ^ (-(1 : ℝ) / (4 + d))) ^ 4 = n ^ (-(4 : ℝ) / (4 + d)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; field_simp; norm_num
    have ed : n * (n ^ (-(1 : ℝ) / (4 + d))) ^ d = (n ^ (-(4 : ℝ) / (4 + d)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le,
        ← Real.rpow_one_add' hn.le]
      · congr 1; field_simp; ring
      · field_simp; ring_nf; positivity
    have hp : 0 < n ^ (-(4 : ℝ) / (4 + d)) := Real.rpow_pos_of_pos hn _
    rw [mul_pow, e4, mul_pow, show n * (c ^ d * (n ^ (-(1 : ℝ) / (4 + d))) ^ d) =
      c ^ d * (n * (n ^ (-(1 : ℝ) / (4 + d))) ^ d) by ring, ed]
    field_simp
  refine ⟨hid, ?_⟩
  refine IsBigO.of_bound (|c ^ 4 * B + C / c ^ d|) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hid n hn', norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Binned means, Nadaraya–Watson, local linear and local polynomial estimators

Hansen, *Econometrics* (2022), §§19.2–19.5, pp. 671–676. A sample is `X Y : Fin n → ℝ`.

* (19.1) binned means `binnedMean` and (19.2) the Nadaraya–Watson estimator `nw`; the rolling
  binned means estimator is NW with the indicator kernel (`eq_19_1_nw`), and with the
  rectangular kernel of Table 19.1 at bandwidth `h/√3` when no observation sits exactly at
  distance `h` (`binned_eq_nw_rect`); NW does not change if the kernel is scaled
  (`nw_smul_kernel`).
* p. 674: NW solves the weighted least squares problem of `Y` on an intercept, uniquely
  (`nw_wls`, from the exact decomposition `nw_wls_decomp`).
* §§19.4–19.5: local linear and local polynomial estimation as weighted least squares,
  `β̂ = (Z'KZ)⁻¹Z'KY` (`wlsCoef`, `lpDesign`, `lpCoef`); `β̂` minimises the weighted sum of
  squares, uniquely, whenever `Z'KZ` is invertible (`wls_min`, a corollary of
  DynamicProgramming's `least_squares` applied to `diag(√K)Z`); NW is the case `p = 0`
  (`lp_zero_eq_nw`); local polynomial fitting reproduces any polynomial of degree `≤ p`
  exactly and local linear fitting reproduces any line (`wls_reproduces`, `ll_reproduces_line`).
* p. 674, the limits in `h`: `h → ∞` gives the sample mean (`nw_tendsto_mean`, for a kernel
  continuous at `0` with `K(0) > 0`), and `h → 0` gives `m̂(Xᵢ) = Yᵢ` eventually when the `Xⱼ`
  are distinct and `K` has bounded support (`nw_eventually_eq_obs`).
-/

open Finset Filter Topology Matrix

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- Hansen, (19.1), p. 672: the binned means estimator `Σ 1{|Xᵢ − x| ≤ h}Yᵢ / Σ 1{|Xᵢ − x| ≤ h}`. -/
noncomputable def binnedMean (X Y : Fin n → ℝ) (x h : ℝ) : ℝ :=
  (∑ i, (if |X i - x| ≤ h then 1 else 0) * Y i) / ∑ i, (if |X i - x| ≤ h then (1 : ℝ) else 0)

/-- Hansen, (19.2), p. 673: the Nadaraya–Watson estimator
`m̂(x) = Σ K((Xᵢ − x)/h)Yᵢ / Σ K((Xᵢ − x)/h)`. -/
noncomputable def nw (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) : ℝ :=
  (∑ i, K ((X i - x) / h) * Y i) / ∑ i, K ((X i - x) / h)

/-- p. 673: the rolling binned means estimator (19.1) is NW with the indicator kernel
`1{|u| ≤ 1}`. -/
theorem eq_19_1_nw (X Y : Fin n → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    binnedMean X Y x h = nw (fun u => if |u| ≤ 1 then 1 else 0) X Y x h := by
  have e : ∀ i, (|(X i - x) / h| ≤ 1) ↔ (|X i - x| ≤ h) := fun i => by
    rw [abs_div, abs_of_pos hh, div_le_one hh]
  unfold binnedMean nw
  simp only [e]

/-- NW is unchanged when the kernel is multiplied by `c ≠ 0`. -/
theorem nw_smul_kernel (K : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (X Y : Fin n → ℝ) (x h : ℝ) :
    nw (fun u => c * K u) X Y x h = nw K X Y x h := by
  unfold nw
  simp only [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- p. 673: rolling binned means with half-width `h` are NW with the rectangular kernel of
Table 19.1 and bandwidth `h/√3`, provided no `Xᵢ` is exactly at distance `h` from `x` (the
table's kernel uses `|u| < √3`, (19.1) uses `≤`). -/
theorem binned_eq_nw_rect (X Y : Fin n → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h)
    (hX : ∀ i, |X i - x| ≠ h) :
    binnedMean X Y x h = nw rectKernel X Y x (h / √3) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have e : ∀ i, rectKernel ((X i - x) / (h / √3)) =
      1 / (2 * √3) * (if |X i - x| ≤ h then 1 else 0) := fun i => by
    have hmem : (X i - x) / (h / √3) ∈ Set.Ioo (-√3) √3 ↔ |X i - x| ≤ h := by
      rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos (div_pos hh h3), div_lt_iff₀ (div_pos hh h3),
        mul_div_cancel₀ _ h3.ne']
      exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' (hX i)⟩
    by_cases hi : |X i - x| ≤ h
    · simp [rectKernel, Set.indicator_of_mem (hmem.2 hi), hi]
    · simp [rectKernel, Set.indicator_of_notMem (fun h' => hi (hmem.1 h')), hi]
  unfold binnedMean nw
  simp only [e, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ (by positivity)]

/-- p. 674: the weighted sum of squares decomposes about the NW estimate:
`Σ wᵢ(Yᵢ − m)² = Σ wᵢ(Yᵢ − m̂)² + (Σ wᵢ)(m − m̂)²`. -/
theorem nw_wls_decomp (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h m : ℝ)
    (hpos : ∑ i, K ((X i - x) / h) ≠ 0) :
    ∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
      ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 +
        (∑ i, K ((X i - x) / h)) * (m - nw K X Y x h) ^ 2 := by
  have hnum : ∑ i, K ((X i - x) / h) * Y i = (∑ i, K ((X i - x) / h)) * nw K X Y x h := by
    unfold nw; field_simp
  have e : ∀ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
      K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 + K ((X i - x) / h) * (m - nw K X Y x h) ^ 2 -
        2 * (m - nw K X Y x h) * (K ((X i - x) / h) * Y i -
          K ((X i - x) / h) * nw K X Y x h) := fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hnum]
  ring

/-- Hansen, p. 674: with nonnegative weights and `Σ K((Xᵢ − x)/h) > 0`, the NW estimator is
the unique minimiser of `Σ K((Xᵢ − x)/h)(Yᵢ − m)²`. -/
theorem nw_wls (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) (hpos : 0 < ∑ i, K ((X i - x) / h))
    (m : ℝ) :
    ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 ≤ ∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 ∧
      (∑ i, K ((X i - x) / h) * (Y i - m) ^ 2 =
        ∑ i, K ((X i - x) / h) * (Y i - nw K X Y x h) ^ 2 → m = nw K X Y x h) := by
  rw [nw_wls_decomp K X Y x h m hpos.ne']
  refine ⟨le_add_of_nonneg_right (mul_nonneg hpos.le (sq_nonneg _)), fun heq => ?_⟩
  have : (∑ i, K ((X i - x) / h)) * (m - nw K X Y x h) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hpos.ne'
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-! ### Weighted least squares, local linear and local polynomial estimators -/

/-- The weighted least squares coefficient `β̂ = (Z'WZ)⁻¹Z'WY` with `W = diag(w)`
(Hansen, pp. 675–676). -/
noncomputable def wlsCoef {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) :
    Fin k → ℝ :=
  (Zᵀ * diagonal w * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (fun i => w i * Y i))

/-- The weighted sum of squared residuals `Σ wᵢ(Yᵢ − Zᵢ'θ)²`. -/
def wssr {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) (θ : Fin k → ℝ) : ℝ :=
  ∑ i, w i * ((Z *ᵥ θ) i - Y i) ^ 2

/-- Hansen, pp. 675–676: with `w ≥ 0` and `Z'WZ` invertible, `β̂ = (Z'WZ)⁻¹Z'WY` minimises
`Σ wᵢ(Yᵢ − Zᵢ'θ)²`, uniquely. Corollary of DynamicProgramming's `least_squares`
(Sargent–Stachurski) applied to the design `diag(√w)Z` and response `√w ⊙ Y`. -/
theorem wls_min {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Y : Fin n → ℝ) (hdet : IsUnit (Zᵀ * diagonal w * Z).det) (θ : Fin k → ℝ) :
    wssr Z w Y (wlsCoef Z w Y) ≤ wssr Z w Y θ ∧
      (wssr Z w Y θ = wssr Z w Y (wlsCoef Z w Y) → θ = wlsCoef Z w Y) := by
  set s : Fin n → ℝ := fun i => √(w i) with hs
  set Zt := diagonal s * Z with hZt
  set yt : Fin n → ℝ := fun i => s i * Y i with hyt
  have hss : diagonal s * diagonal s = diagonal w := by
    rw [diagonal_mul_diagonal]; congr 1; funext i
    exact Real.mul_self_sqrt (hw i)
  have hgram : Ztᵀ * Zt = Zᵀ * diagonal w * Z := by
    rw [hZt, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, Matrix.mul_assoc]
  have hcross : Ztᵀ *ᵥ yt = Zᵀ *ᵥ (fun i => w i * Y i) := by
    rw [hZt, transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    congr 1
    funext i
    simp only [mulVec_diagonal, hyt, hs, ← mul_assoc, Real.mul_self_sqrt (hw i)]
  have hlsq : SargentStachurski.ApproximationAndLearning.lsq Zt yt = wlsCoef Z w Y := by
    simp only [SargentStachurski.ApproximationAndLearning.lsq, wlsCoef, hgram, hcross]
  have hssr : ∀ θ, SargentStachurski.ApproximationAndLearning.ssr Zt yt θ = wssr Z w Y θ :=
    fun θ => by
      simp only [SargentStachurski.ApproximationAndLearning.ssr, wssr, hZt, ← mulVec_mulVec,
        mulVec_diagonal, hyt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, mul_pow, hs, Real.sq_sqrt (hw i)]
  clear_value Zt yt
  have hinj : Function.Injective Zt.mulVec := by
    intro a b hab
    have h1 : (Zᵀ * diagonal w * Z) *ᵥ a = (Zᵀ * diagonal w * Z) *ᵥ b := by
      rw [← hgram, ← mulVec_mulVec, ← mulVec_mulVec, hab]
    have hU : IsUnit (Zᵀ * diagonal w * Z) := (isUnit_iff_isUnit_det _).2 hdet
    exact (mulVec_injective_iff_isUnit.2 hU) h1
  have := SargentStachurski.ApproximationAndLearning.least_squares Zt yt hinj θ
  rw [hlsq, hssr, hssr] at this
  exact this

/-- Hansen, p. 676: the local polynomial design `Zᵢ(x) = (1, Xᵢ − x, …, (Xᵢ − x)^p/p!)'`. -/
noncomputable def lpDesign (p : ℕ) (X : Fin n → ℝ) (x : ℝ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  fun i j => (X i - x) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)

/-- Hansen, pp. 675–676: the local polynomial estimator
`β̂_LP(x) = (Z'KZ)⁻¹Z'KY` with `K = diag{K((Xᵢ − x)/h)}`; `p = 1` is local linear, and
`m̂(x)` is its first coordinate. -/
noncomputable def lpCoef (K : ℝ → ℝ) (p : ℕ) (X Y : Fin n → ℝ) (x h : ℝ) : Fin (p + 1) → ℝ :=
  wlsCoef (lpDesign p X x) (fun i => K ((X i - x) / h)) Y

/-- Hansen, p. 675: the local linear estimator `m̂_LL(x)`, the intercept of `β̂_LL(x)`. -/
noncomputable def llEst (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) : ℝ := lpCoef K 1 X Y x h 0

/-- Hansen, p. 676: the local polynomial estimator with `p = 0` is the NW estimator. -/
theorem lp_zero_eq_nw (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) :
    lpCoef K 0 X Y x h 0 = nw K X Y x h := by
  set w : Fin n → ℝ := fun i => K ((X i - x) / h)
  have hZ : lpDesign 0 X x = of fun _ _ => (1 : ℝ) := by
    ext i j; simp [lpDesign, Fin.fin_one_eq_zero j]
  have hM : (lpDesign 0 X x)ᵀ * diagonal w * lpDesign 0 X x = of fun _ _ => ∑ i, w i := by
    ext a b; simp [hZ, Matrix.mul_apply, diagonal]
  have hinv : ((lpDesign 0 X x)ᵀ * diagonal w * lpDesign 0 X x)⁻¹ =
      of fun _ _ => (∑ i, w i)⁻¹ := by
    rw [hM, Matrix.inv_def]
    ext a b
    simp [adjugate_fin_one, Ring.inverse_eq_inv', Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [lpCoef, wlsCoef]
  rw [hinv, hZ]
  simp [mulVec, dotProduct, nw, w, div_eq_inv_mul]

/-- Local polynomial fitting is exact for data on the model: if `Y = Zθ` and `Z'WZ` is
invertible then `β̂ = θ` (conditionally on `X`, `E[β̂ | X] = β` when `m` is a polynomial of
degree `≤ p`; p. 682 for the local linear case). -/
theorem wls_reproduces {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ)
    (hdet : IsUnit (Zᵀ * diagonal w * Z).det) (θ : Fin k → ℝ) :
    wlsCoef Z w (Z *ᵥ θ) = θ := by
  have e : (fun i => w i * (Z *ᵥ θ) i) = diagonal w *ᵥ (Z *ᵥ θ) := by
    funext i; simp [mulVec_diagonal]
  rw [wlsCoef, e, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    show (Zᵀ * diagonal w * Z)⁻¹ * Zᵀ * diagonal w * Z =
      (Zᵀ * diagonal w * Z)⁻¹ * (Zᵀ * diagonal w * Z) by simp only [Matrix.mul_assoc],
    Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- Hansen, p. 682: if `m(x) = a + bx` and the data lie on it, `Yᵢ = a + bXᵢ`, the local
linear estimator returns `m̂_LL(x) = a + bx` and slope `b` (whenever `Z'KZ` is invertible). -/
theorem ll_reproduces_line (K : ℝ → ℝ) (X : Fin n → ℝ) (x h a b : ℝ)
    (hdet : IsUnit ((lpDesign 1 X x)ᵀ * diagonal (fun i => K ((X i - x) / h)) *
      lpDesign 1 X x).det) :
    lpCoef K 1 X (fun i => a + b * X i) x h = ![a + b * x, b] := by
  have e : (fun i => a + b * X i) = lpDesign 1 X x *ᵥ ![a + b * x, b] := by
    funext i
    simp [lpDesign, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [lpCoef, e, wls_reproduces _ _ hdet]

/-! ### The two bandwidth limits (p. 674) -/

/-- Hansen, p. 674: as `h → ∞` the NW estimator tends to the sample mean `Ȳ`, for a kernel
continuous at `0` with `K(0) > 0` and `n ≥ 1`. -/
theorem nw_tendsto_mean (K : ℝ → ℝ) (hK : ContinuousAt K 0) (hK0 : 0 < K 0) (hn : 0 < n)
    (X Y : Fin n → ℝ) (x : ℝ) :
    Tendsto (fun h => nw K X Y x h) atTop (𝓝 ((∑ i, Y i) / n)) := by
  have hu : ∀ i, Tendsto (fun h : ℝ => (X i - x) / h) atTop (𝓝 0) := fun i =>
    tendsto_const_nhds.div_atTop tendsto_id
  have hk : ∀ i, Tendsto (fun h : ℝ => K ((X i - x) / h)) atTop (𝓝 (K 0)) := fun i =>
    hK.tendsto.comp (hu i)
  have hnum : Tendsto (fun h => ∑ i, K ((X i - x) / h) * Y i) atTop (𝓝 (∑ i, K 0 * Y i)) :=
    tendsto_finsetSum _ fun i _ => (hk i).mul_const _
  have hden : Tendsto (fun h => ∑ i, K ((X i - x) / h)) atTop (𝓝 (∑ _i : Fin n, K 0)) :=
    tendsto_finsetSum _ fun i _ => hk i
  have hne : (∑ _i : Fin n, K 0) ≠ 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast hn.ne') hK0.ne'
  have hlim : (∑ i, K 0 * Y i) / (∑ _i : Fin n, K 0) = (∑ i, Y i) / n := by
    rw [Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← hlim]
  exact hnum.div hden hne

/-- Hansen, p. 674: as `h → 0`, `m̂(Xᵢ) = Yᵢ` for all small `h` when the `Xⱼ` are distinct and
the kernel has bounded support (`K(u) = 0` for `|u| ≥ a`) with `K(0) > 0`. -/
theorem nw_eventually_eq_obs (K : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (hsupp : ∀ u, a ≤ |u| → K u = 0)
    (hK0 : 0 < K 0) (X Y : Fin n → ℝ) (hX : Function.Injective X) (i : Fin n) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), nw K X Y (X i) h = Y i := by
  -- the smallest gap `δ` to the other observations
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ j, j ≠ i → δ ≤ |X j - X i| := by
    by_cases hs : (Finset.univ.erase i).Nonempty
    · obtain ⟨j₀, hj₀m, hj₀⟩ := Finset.exists_min_image (Finset.univ.erase i)
        (fun j => |X j - X i|) hs
      have hne : j₀ ≠ i := (Finset.mem_erase.1 hj₀m).1
      exact ⟨|X j₀ - X i|, abs_pos.2 (sub_ne_zero.2 fun h => hne (hX h)),
        fun j hj => hj₀ j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)⟩
    · refine ⟨1, one_pos, fun j hj => absurd ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩ hs⟩
  have hpos : (0 : ℝ) < δ / a := div_pos hδ ha
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have hh0 : 0 < h := hh.1
  have hzero : ∀ j, j ≠ i → K ((X j - X i) / h) = 0 := fun j hj => by
    refine hsupp _ ?_
    rw [abs_div, abs_of_pos hh0, le_div_iff₀ hh0]
    have := hh.2
    rw [lt_div_iff₀ ha] at this
    linarith [hgap j hj]
  have hsum : ∀ f : Fin n → ℝ, ∑ j, K ((X j - X i) / h) * f j = K 0 * f i := fun f => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hzero j hj, zero_mul])
      (fun hi => absurd (Finset.mem_univ i) hi), sub_self, zero_div]
  unfold nw
  have h1 := hsum Y
  have h2 := hsum (fun _ => 1)
  simp only [mul_one] at h2
  rw [h1, h2, mul_div_cancel_left₀ _ hK0.ne']

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite-sample moments, leave-one-out errors and variance estimators

Hansen, *Econometrics* (2022), §19.6 (19.3), §19.7 (19.4), §§19.11–19.12, §§19.15–19.16,
pp. 676–691. Conditioning on the regressors is modelled by fixing `X : Fin n → ℝ` (so the
kernel weights and `mᵢ = m(Xᵢ)` are constants) and letting the errors `eᵢ` be random with
`E[eᵢ] = 0`, `var[eᵢ] = σ²(Xᵢ)` and `cov[eᵢ, eⱼ] = 0` for `i ≠ j` (what independent sampling
gives conditionally on `X`), and `Yᵢ = mᵢ + eᵢ`.

* (19.3) `eq_19_3`: `E[m̂_nw(x) | X] = Σ K((Xᵢ − x)/h)m(Xᵢ)/Σ K((Xᵢ − x)/h)`.
* (19.4) `eq_19_4`: `var[m̂_nw(x) | X] = Σ K((Xᵢ − x)/h)²σ²(Xᵢ)/(Σ K((Xᵢ − x)/h))²`.
* p. 690: `β̂(x) = (Z'KZ)⁻¹Z'KY` has conditional mean `(Z'KZ)⁻¹Z'Km` and covariance
  `V_β̂ = (Z'KZ)⁻¹(Z'KDKZ)(Z'KZ)⁻¹` (`wls_cond_mean`, `wls_cond_cov`, `wls_sandwich`); the
  White-type estimator (19.18) is positive semidefinite (`eq_19_18_posSemidef`).
* §19.11: the leave-one-out NW estimator `m̃₋ᵢ` (`nwLoo`) does not depend on `Yᵢ`
  (`nwLoo_indep_obs`); `ẽᵢ = eᵢ + m(Xᵢ) − m̃₋ᵢ(Xᵢ)` (`looErr_decomp`); (19.11) the CV
  criterion `cvCrit`.
* (19.17) the NW conditional-variance estimator `sigma2Hat ≥ 0` (`sigma2Hat_nonneg`) and
  (19.19) the kernel density estimator `fHat ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- The NW estimator is a weighted average: `m̂(x) = Σ (Kᵢ/ΣKⱼ) Yᵢ`. -/
theorem nw_eq_sum (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h : ℝ) :
    nw K X Y x h = ∑ i, K ((X i - x) / h) / (∑ j, K ((X j - x) / h)) * Y i := by
  rw [nw, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of a linear estimator `Σ aᵢ(mᵢ + eᵢ)` with `E[eᵢ] = 0` is `Σ aᵢmᵢ`. -/
theorem fs_mean_linear {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P)
    (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) (m a : Fin n → ℝ) :
    ∫ ω, ∑ i, a i * (m i + e i ω) ∂P = ∑ i, a i * m i := by
  have hi : ∀ i, Integrable (fun ω => a i * (m i + e i ω)) P := fun i =>
    ((integrable_const _).add (hint i)).const_mul _
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (integrable_const _) (hint i), integral_const, h0 i]
  simp

/-- The covariance of two linear estimators with uncorrelated errors:
`cov[Σ aᵢYᵢ, Σ bᵢYᵢ] = Σ aᵢbᵢ var[eᵢ]`. -/
theorem fs_cov_linear {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P)
    (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0) (m a b : Fin n → ℝ) :
    cov[fun ω => ∑ i, a i * (m i + e i ω), fun ω => ∑ i, b i * (m i + e i ω); P] =
      ∑ i, a i * b i * Var[e i; P] := by
  have hX : ∀ (c : Fin n → ℝ) i, MemLp (fun ω => c i * (m i + e i ω)) 2 P := fun c i =>
    ((memLp_const (m i)).add (he i)).const_mul (c i)
  rw [covariance_fun_sum_fun_sum (X := fun i ω => a i * (m i + e i ω))
    (Y := fun i ω => b i * (m i + e i ω)) (hX a) (hX b)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcov : ∀ j, cov[fun ω => a i * (m i + e i ω), fun ω => b j * (m j + e j ω); P] =
      a i * b j * cov[e i, e j; P] := fun j => by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_add_left ((he i).integrable one_le_two),
      covariance_const_add_right ((he j).integrable one_le_two)]
    ring
  simp only [hcov]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hunc i j (Ne.symm hj), mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), covariance_self (he i).aemeasurable]

/-- Hansen, (19.3), p. 676: conditionally on `X`, `E[m̂_nw(x)] = Σ Kᵢ m(Xᵢ)/Σ Kᵢ`. -/
theorem eq_19_3 (K : ℝ → ℝ) (X : Fin n → ℝ) (x h : ℝ) (m : Fin n → ℝ) {e : Fin n → Ω → ℝ}
    (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0) :
    ∫ ω, nw K X (fun i => m i + e i ω) x h ∂P = nw K X m x h := by
  simp only [nw_eq_sum K X _ x h]
  exact fs_mean_linear hint h0 m _

/-- Hansen, (19.4), p. 679: conditionally on `X`, with `var[eᵢ] = σ²(Xᵢ)` and uncorrelated
errors, `var[m̂_nw(x)] = Σ Kᵢ²σ²(Xᵢ)/(Σ Kᵢ)²`. -/
theorem eq_19_4 (K : ℝ → ℝ) (X : Fin n → ℝ) (x h : ℝ) (m σ2 : Fin n → ℝ) {e : Fin n → Ω → ℝ}
    (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) :
    Var[fun ω => nw K X (fun i => m i + e i ω) x h; P] =
      (∑ i, K ((X i - x) / h) ^ 2 * σ2 i) / (∑ i, K ((X i - x) / h)) ^ 2 := by
  simp only [nw_eq_sum K X _ x h]
  have hmeas : AEMeasurable (fun ω => ∑ i, K ((X i - x) / h) / (∑ j, K ((X j - x) / h)) *
      (m i + e i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ =>
      (((memLp_const (m i)).add (he i)).const_mul _).aemeasurable
  rw [← covariance_self hmeas, fs_cov_linear he hunc, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hvar i]; ring

/-! ### Local polynomial estimators: conditional mean and covariance (p. 690) -/

/-- The matrix `A = (Z'WZ)⁻¹Z'W` with `β̂ = AY`. -/
noncomputable def wlsMat {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w : Fin n → ℝ) :
    Matrix (Fin k) (Fin n) ℝ :=
  (Zᵀ * diagonal w * Z)⁻¹ * Zᵀ * diagonal w

/-- `β̂ = AY`. -/
theorem wlsCoef_eq_mulVec {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w Y : Fin n → ℝ) :
    wlsCoef Z w Y = wlsMat Z w *ᵥ Y := by
  have e : (fun i => w i * Y i) = diagonal w *ᵥ Y := by funext i; simp [mulVec_diagonal]
  rw [wlsCoef, wlsMat, e, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Hansen, p. 690: conditionally on `X`, `E[β̂_j(x)] = ((Z'KZ)⁻¹Z'Km)_j`. -/
theorem wls_cond_mean {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w m : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (hint : ∀ i, Integrable (e i) P) (h0 : ∀ i, ∫ ω, e i ω ∂P = 0)
    (j : Fin k) :
    ∫ ω, wlsCoef Z w (fun i => m i + e i ω) j ∂P = wlsCoef Z w m j := by
  simp only [wlsCoef_eq_mulVec, mulVec, dotProduct]
  exact fs_mean_linear hint h0 m _

/-- Hansen, p. 690: conditionally on `X`, `cov[β̂_j, β̂_l] = (A D A')_{jl}` with
`D = diag{σ²(Xᵢ)}`. -/
theorem wls_cond_cov {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w m σ2 : Fin n → ℝ)
    {e : Fin n → Ω → ℝ} (he : ∀ i, MemLp (e i) 2 P) (hunc : ∀ i j, i ≠ j → cov[e i, e j; P] = 0)
    (hvar : ∀ i, Var[e i; P] = σ2 i) (j l : Fin k) :
    cov[fun ω => wlsCoef Z w (fun i => m i + e i ω) j,
      fun ω => wlsCoef Z w (fun i => m i + e i ω) l; P] =
      (wlsMat Z w * diagonal σ2 * (wlsMat Z w)ᵀ) j l := by
  simp only [wlsCoef_eq_mulVec, mulVec, dotProduct]
  rw [fs_cov_linear he hunc]
  simp only [Matrix.mul_apply, diagonal_apply, transpose_apply, hvar, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Hansen, p. 690: `A D A' = (Z'KZ)⁻¹(Z'KDKZ)(Z'KZ)⁻¹`. -/
theorem wls_sandwich {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w σ2 : Fin n → ℝ) :
    wlsMat Z w * diagonal σ2 * (wlsMat Z w)ᵀ =
      (Zᵀ * diagonal w * Z)⁻¹ * (Zᵀ * diagonal w * diagonal σ2 * diagonal w * Z) *
        (Zᵀ * diagonal w * Z)⁻¹ := by
  have hsym : (Zᵀ * diagonal w * Z)ᵀ = Zᵀ * diagonal w * Z := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [wlsMat, transpose_mul, transpose_mul, transpose_nonsing_inv, hsym, diagonal_transpose,
    transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Hansen, (19.18), p. 690: the White-type covariance estimator
`(Z'KZ)⁻¹(Σ Kᵢ²ZᵢZᵢ'ẽᵢ²)(Z'KZ)⁻¹ = A diag(ẽ²) A'` is positive semidefinite. -/
theorem eq_19_18_posSemidef {k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (w et : Fin n → ℝ) :
    (wlsMat Z w * diagonal (fun i => et i ^ 2) * (wlsMat Z w)ᵀ).PosSemidef := by
  have hD : (diagonal (fun i => et i ^ 2)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i => sq_nonneg _
  have := hD.mul_mul_conjTranspose_same (wlsMat Z w)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-! ### Leave-one-out prediction errors and cross-validation (§§19.11–19.12) -/

/-- Hansen, p. 685: the leave-one-out NW estimator `m̃₋ᵢ(x) = Σ_{j≠i} KⱼYⱼ / Σ_{j≠i} Kⱼ`. -/
noncomputable def nwLoo (K : ℝ → ℝ) (X Y : Fin n → ℝ) (i : Fin n) (x h : ℝ) : ℝ :=
  (∑ j ∈ univ.erase i, K ((X j - x) / h) * Y j) / ∑ j ∈ univ.erase i, K ((X j - x) / h)

/-- Hansen, (19.10), p. 685: the leave-one-out prediction error `ẽᵢ = Yᵢ − m̃₋ᵢ(Xᵢ)`. -/
noncomputable def looErr (K : ℝ → ℝ) (X Y : Fin n → ℝ) (h : ℝ) (i : Fin n) : ℝ :=
  Y i - nwLoo K X Y i (X i) h

/-- Hansen, p. 685: `Ỹᵢ = m̃₋ᵢ(Xᵢ)` is not a function of `Yᵢ`. -/
theorem nwLoo_indep_obs (K : ℝ → ℝ) (X : Fin n → ℝ) {Y Y' : Fin n → ℝ} (i : Fin n)
    (hY : ∀ j, j ≠ i → Y j = Y' j) (x h : ℝ) : nwLoo K X Y i x h = nwLoo K X Y' i x h := by
  unfold nwLoo
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [hY j (Finset.ne_of_mem_erase hj)]

/-- Hansen, p. 702 (proof of Theorem 19.7): with `Yⱼ = m(Xⱼ) + eⱼ`,
`ẽᵢ = eᵢ + m(Xᵢ) − m̃₋ᵢ(Xᵢ)`. -/
theorem looErr_decomp (K : ℝ → ℝ) (X : Fin n → ℝ) (m : ℝ → ℝ) (e : Fin n → ℝ) (h : ℝ)
    (i : Fin n) :
    looErr K X (fun j => m (X j) + e j) h i =
      e i + (m (X i) - nwLoo K X (fun j => m (X j) + e j) i (X i) h) := by
  unfold looErr; ring

/-- Hansen, (19.11), p. 685: the cross-validation criterion `CV(h) = n⁻¹ Σ ẽᵢ(h)²w(Xᵢ)`. -/
noncomputable def cvCrit (K : ℝ → ℝ) (X Y : Fin n → ℝ) (wt : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∑ i, looErr K X Y h i ^ 2 * wt (X i)) / n

/-- Hansen, (19.17), p. 690: the NW estimator of `σ²(x)` from the prediction errors. -/
noncomputable def sigma2Hat (K : ℝ → ℝ) (X Y : Fin n → ℝ) (x h b : ℝ) : ℝ :=
  nw K X (fun i => looErr K X Y h i ^ 2) x b

/-- Hansen, p. 690: the NW variance estimator (19.17) is nonnegative (for `K ≥ 0`). -/
theorem sigma2Hat_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X Y : Fin n → ℝ) (x h b : ℝ) :
    0 ≤ sigma2Hat K X Y x h b := by
  unfold sigma2Hat nw
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hK _) (sq_nonneg _))
    (Finset.sum_nonneg fun i _ => hK _)

/-- Hansen, (19.19), p. 691: the kernel density estimator `f̂(x) = (nb)⁻¹ Σ K((Xᵢ − x)/b)`. -/
noncomputable def fHat (K : ℝ → ℝ) (X : Fin n → ℝ) (x b : ℝ) : ℝ :=
  (∑ i, K ((X i - x) / b)) / (n * b)

/-- (19.19): `f̂(x) ≥ 0` for `K ≥ 0` and `b > 0`. -/
theorem fHat_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) (X : Fin n → ℝ) (x : ℝ) {b : ℝ}
    (hb : 0 < b) : 0 ≤ fHat K X x b :=
  div_nonneg (Finset.sum_nonneg fun i _ => hK _) (by positivity)

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Cross-validation is unbiased for the IMSE (Theorem 19.7)

Hansen, *Econometrics* (2022), §19.12, Theorem 19.7 (p. 686) and its proof (p. 702).

The sample `(Xᵢ, eᵢ)`, `i = 0, …, n` (`n + 1` observations), is i.i.d. with law `μ` on
`ℝ × ℝ`: the probability space is `∏ μ` on `Fin (n + 1) → ℝ × ℝ`, and `Yᵢ = m(Xᵢ) + eᵢ`. A
nonparametric estimator is any measurable rule `est(s, x)` computed from a sample `s` of size
`n` (NW, LL and LP all qualify); the leave-one-out estimate at `Xᵢ` applies it to the other `n`
observations. With `E[e | X] = 0` (in the form `E[φ(X)e] = 0`) and a weight `w ≥ 0`,

`E[CV(h)] = σ² + IMSE_{n}` (`theorem_19_7`),

where `σ² = E[e²w(X)]` and `IMSE_n = E∫(est(s, x) − m(x))²w(x)dF(x)` is the integrated MSE of
the estimator from `n` observations (`imse`): the book's (19.12) with `n + 1` observations in
place of `n`. The proof is the book's: the cross term vanishes because the leave-one-out
estimate is independent of `(Xᵢ, eᵢ)` (`measurePreserving_piFinSuccAbove`), and the squared
estimation error integrates to the IMSE.
-/

open MeasureTheory Filter

namespace Hansen.NonparametricRegression

variable {n : ℕ}

/-- The integrated mean squared error of an estimator from `n` observations,
`IMSE = E ∫ (est(s, x) − m(x))² w(x) dF(x)` (p. 685), with `F` the law of `X`. -/
noncomputable def imse (μ : Measure (ℝ × ℝ)) (est : (Fin n → ℝ × ℝ) → ℝ → ℝ) (m w : ℝ → ℝ) :
    ℝ :=
  ∫ s, ∫ z, (m z.1 - est s z.1) ^ 2 * w z.1 ∂μ ∂(Measure.pi fun _ : Fin n => μ)

/-- Hansen, (19.11), p. 685, for a generic estimator: the cross-validation criterion
`CV = (n + 1)⁻¹ Σᵢ (Yᵢ − est(sample without i, Xᵢ))² w(Xᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`. -/
noncomputable def cvGen (est : (Fin n → ℝ × ℝ) → ℝ → ℝ) (m w : ℝ → ℝ)
    (ω : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  (∑ i, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 *
    w (ω i).1) / (n + 1)

/-- The expectation of one leave-one-out term (proof of Theorem 19.7, (19.35)). -/
theorem cv_term (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (est : (Fin n → ℝ × ℝ) → ℝ → ℝ)
    (hest : Measurable fun p : (Fin n → ℝ × ℝ) × ℝ => est p.1 p.2) {m w : ℝ → ℝ}
    (hm : Measurable m) (hw : Measurable w) (hw0 : ∀ v, 0 ≤ w v)
    (hmean : ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : ℝ × ℝ => φ z.1 * z.2) μ →
      ∫ z, φ z.1 * z.2 ∂μ = 0)
    (he2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1) μ)
    (hest2 : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1) (μ.prod (Measure.pi fun _ : Fin n => μ)))
    (i : Fin (n + 1)) :
    ∫ ω, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 * w (ω i).1
      ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ z, z.2 ^ 2 * w z.1 ∂μ + imse μ est m w := by
  set ν := Measure.pi fun _ : Fin n => μ with hν
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  set G : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => (p.1.2 + m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1 with hG
  have hGm : Measurable G :=
    ((((measurable_fst.snd).add (hm.comp measurable_fst.fst)).sub
      (hest.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).mul
      (hw.comp measurable_fst.fst)
  have hcomp : ∫ ω, ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 *
      w (ω i).1 ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ p, G p ∂(μ.prod ν) := by
    rw [← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) G]
    rfl
  rw [hcomp]
  -- the three pieces
  set A : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun p => p.1.2 ^ 2 * w p.1.1 with hA
  set C : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1 with hC
  set D : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ :=
    fun p => 2 * (p.1.2 * ((m p.1.1 - est p.2 p.1.1) * w p.1.1)) with hD
  have hAi : Integrable A (μ.prod ν) := by
    have := he2.comp_fst (ν := ν)
    exact this
  have hDm : Measurable D := measurable_const.mul ((measurable_fst.snd).mul
    (((hm.comp measurable_fst.fst).sub (hest.comp (measurable_snd.prodMk
      measurable_fst.fst))).mul (hw.comp measurable_fst.fst)))
  have hDi : Integrable D (μ.prod ν) := by
    refine (hAi.add hest2).mono' hDm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hw' := hw0 p.1.1
    change |D p| ≤ A p + C p
    simp only [hD, hA, hC]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw', abs_two]
    nlinarith [mul_nonneg (sq_nonneg (|p.1.2| - |m p.1.1 - est p.2 p.1.1|)) hw', sq_abs p.1.2,
      sq_abs (m p.1.1 - est p.2 p.1.1)]
  have hsplit : G = fun p => A p + C p + D p := by
    funext p; simp only [hG, hA, hC, hD]; ring
  have hAC : Integrable (fun p => A p + C p) (μ.prod ν) := hAi.add hest2
  have hGs : ∫ p, G p ∂(μ.prod ν) = ∫ p, (A p + C p + D p) ∂(μ.prod ν) := by rw [hsplit]
  rw [hGs, integral_add hAC hDi, integral_add hAi hest2]
  have h1 : ∫ p, A p ∂(μ.prod ν) = ∫ z, z.2 ^ 2 * w z.1 ∂μ := by
    have := integral_fun_fst (μ := μ) (ν := ν) (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1)
    simpa [probReal_univ] using this
  have h2 : ∫ p, C p ∂(μ.prod ν) = imse μ est m w := by
    rw [imse, ← hν, integral_prod_symm _ hest2]
  have h3 : ∫ p, D p ∂(μ.prod ν) = 0 := by
    rw [integral_prod_symm _ hDi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hDi.prod_left_ae] with s hs
    have e : (fun z : ℝ × ℝ => D (z, s)) =
        fun z => 2 * ((fun v => (m v - est s v) * w v) z.1 * z.2) := by
      funext z; simp only [hD]; ring
    rw [e, integral_const_mul]
    rw [e] at hs
    have hφm : Measurable fun v => (m v - est s v) * w v :=
      (hm.sub (hest.comp (measurable_const.prodMk measurable_id))).mul hw
    rw [hmean _ hφm ((hs.const_mul (1 / 2)).congr (Eventually.of_forall fun z => by ring)),
      mul_zero]
    rfl
  rw [h1, h2, h3, add_zero]

/-- **Theorem 19.7** (Hansen, (19.12), p. 686): for an i.i.d. sample of `n + 1` observations,
`E[CV] = σ² + IMSE_n` with `σ² = E[e²w(X)]`. -/
theorem theorem_19_7 (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (est : (Fin n → ℝ × ℝ) → ℝ → ℝ)
    (hest : Measurable fun p : (Fin n → ℝ × ℝ) × ℝ => est p.1 p.2) {m w : ℝ → ℝ}
    (hm : Measurable m) (hw : Measurable w) (hw0 : ∀ v, 0 ≤ w v)
    (hmean : ∀ φ : ℝ → ℝ, Measurable φ → Integrable (fun z : ℝ × ℝ => φ z.1 * z.2) μ →
      ∫ z, φ z.1 * z.2 ∂μ = 0)
    (he2 : Integrable (fun z : ℝ × ℝ => z.2 ^ 2 * w z.1) μ)
    (hest2 : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1) (μ.prod (Measure.pi fun _ : Fin n => μ))) :
    ∫ ω, cvGen est m w ω ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ z, z.2 ^ 2 * w z.1 ∂μ + imse μ est m w := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ
  have hmp := fun i => measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hint : ∀ i : Fin (n + 1), Integrable (fun ω : Fin (n + 1) → ℝ × ℝ =>
      ((ω i).2 + m (ω i).1 - est (fun j => ω (i.succAbove j)) (ω i).1) ^ 2 * w (ω i).1) P :=
    fun i => by
      have hAi : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => p.1.2 ^ 2 * w p.1.1)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) := he2.comp_fst _
      have hG : Integrable (fun p : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
          (p.1.2 + m p.1.1 - est p.2 p.1.1) ^ 2 * w p.1.1)
          (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
        refine ((hAi.add hest2).const_mul 2).mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact (((((measurable_fst.snd).add (hm.comp measurable_fst.fst)).sub
            (hest.comp (measurable_snd.prodMk measurable_fst.fst))).pow_const 2).mul
            (hw.comp measurable_fst.fst)).aestronglyMeasurable
        · have hw' := hw0 p.1.1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw')]
          simp only [Pi.add_apply]
          nlinarith [sq_nonneg (p.1.2 - (m p.1.1 - est p.2 p.1.1)), mul_nonneg
            (sq_nonneg (p.1.2 - (m p.1.1 - est p.2 p.1.1))) hw']
      rw [← (hmp i).map_eq] at hG
      exact hG.comp_measurable (hmp i).measurable
  unfold cvGen
  rw [integral_div, integral_finsetSum _ fun i _ => hint i]
  rw [Finset.sum_congr rfl fun i _ => cv_term μ est hest hm hw hw0 hmean he2 hest2 i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 19.1–19.6

Hansen, *Econometrics* (2022), §19.27, pp. 704–705. Exercises 19.7–19.11 are empirical and
not formalised.

* Exercise 19.1 (`exercise_19_1_*`): replacing `Y` by `cY` (`c ≠ 0`) scales `m` and the bias
  functions by `c`, `σ²(x)`, `B̄` and `σ̄²` by `c²`, and leaves the optimal bandwidth `h₀`
  unchanged.
* Exercise 19.2 (`exercise_19_2`): (19.6) minimises (19.5) (Theorem 19.3).
* Exercise 19.3 (`exercise_19_3`): the local linear bias `h²m''(x)/2` has the sign of `m''(x)`:
  upward bias where `m` is convex (`m'' > 0`), downward where it is concave.
* Exercise 19.4 (`exercise_19_4`): for `m(x) = α + βx`, `B_nw(x) = βf'(x)/f(x)`, positive
  exactly where `β` and `f'(x)` have the same sign.
* Exercise 19.5 (`exercise_19_5`): for constant `m`, `B_nw = 0` so the AIMSE
  `R_Kσ̄²/(nh)` is strictly decreasing in `h` and has no minimiser (`h₀ = ∞`).
* Exercise 19.6 (`exercise_19_6`): Theorem 19.11.
-/

open MeasureTheory Real

namespace Hansen.NonparametricRegression

/-- Exercise 19.1 (p. 704): rescaling `Y ↦ cY` multiplies `m`, `m'`, `m''` by `c`, hence
`B_nw` and `B_LL` by `c`. -/
theorem exercise_19_1_bias (c m1 m2 f0 f1 : ℝ) :
    biasNW (c * m1) (c * m2) f0 f1 = c * biasNW m1 m2 f0 f1 ∧ biasLL (c * m2) = c * biasLL m2 := by
  unfold biasNW biasLL
  constructor <;> ring

/-- Exercise 19.1 (p. 704): the AIMSE constants scale as `B̄ ↦ c²B̄` (`B̄ = ∫ B(x)²f(x)w(x)dx`)
and `σ̄² ↦ c²σ̄²` (`σ̄² = ∫ σ²(x)w(x)dx`, with `σ²(x) ↦ c²σ²(x)`). -/
theorem exercise_19_1_constants (c : ℝ) (B f w σ2 : ℝ → ℝ) :
    ∫ x, (c * B x) ^ 2 * f x * w x = c ^ 2 * ∫ x, B x ^ 2 * f x * w x ∧
      ∫ x, c ^ 2 * σ2 x * w x = c ^ 2 * ∫ x, σ2 x * w x := by
  constructor
  · rw [← integral_const_mul]; congr 1; funext x; ring
  · rw [← integral_const_mul]; congr 1; funext x; ring

/-- Exercise 19.1 (p. 704): the optimal bandwidth (19.6) is invariant to rescaling `Y`:
`h₀(c²B̄, c²σ̄²) = h₀(B̄, σ̄²)` for `c ≠ 0`. -/
theorem exercise_19_1 {c : ℝ} (hc : c ≠ 0) (B R S n : ℝ) :
    hOpt (c ^ 2 * B) R (c ^ 2 * S) n = hOpt B R S n := by
  unfold hOpt
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  congr 2
  field_simp

/-- Exercise 19.2 (p. 704): (19.6) minimises (19.5); this is Theorem 19.3. -/
theorem exercise_19_2 {B R S n : ℝ} (hB : 0 < B) (hRS : 0 < R * S) (hn : 0 < n) (h : ℝ)
    (hh : 0 < h) : aimse B R S n (hOpt B R S n) ≤ aimse B R S n h :=
  (theorem_19_3 hB hRS hn).2.1 h hh

/-- Exercise 19.3 (p. 704): the local linear asymptotic bias `h²B_LL(x) = h²m''(x)/2` is
positive where `m'' > 0` (convex regions), negative where `m'' < 0` (concave regions), for any
`h ≠ 0`. -/
theorem exercise_19_3 (m2 : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (0 < h ^ 2 * biasLL m2 ↔ 0 < m2) ∧ (h ^ 2 * biasLL m2 < 0 ↔ m2 < 0) := by
  have hp : 0 < h ^ 2 := by positivity
  unfold biasLL
  constructor
  · constructor
    · intro h1; nlinarith
    · intro h1; positivity
  · constructor
    · intro h1; nlinarith
    · intro h1; nlinarith

/-- Exercise 19.4 (p. 704): for the linear regression function `m(x) = α + βx`,
`m' = β`, `m'' = 0`, so `B_nw(x) = βf'(x)/f(x)`; with `f(x) > 0`, `B_nw(x) > 0` iff
`βf'(x) > 0` (for `β > 0`: where `f` is increasing; for `β < 0`: where `f` is decreasing). -/
theorem exercise_19_4 (α β x f0 f1 : ℝ) (hf : 0 < f0) :
    let m : ℝ → ℝ := fun v => α + β * v
    biasNW (deriv m x) (deriv (deriv m) x) f0 f1 = β * f1 / f0 ∧
      (0 < biasNW (deriv m x) (deriv (deriv m) x) f0 f1 ↔ 0 < β * f1) := by
  intro m
  have h1 : deriv m = fun _ => β := by
    funext v; simp only [m]
    rw [deriv_const_add, deriv_const_mul_field', deriv_id'']; simp
  have h2 : deriv (deriv m) x = 0 := by rw [h1]; simp
  have hB : biasNW (deriv m x) (deriv (deriv m) x) f0 f1 = β * f1 / f0 := by
    rw [h2, h1]; unfold biasNW; ring
  exact ⟨hB, by rw [hB]; exact div_pos_iff_of_pos_right hf⟩

/-- Exercise 19.5 (p. 705): for a constant regression function `B_nw = 0`, so the AIMSE is
`R_Kσ̄²/(nh)`, strictly decreasing in `h`; it has no minimiser over `h > 0` (the optimal
bandwidth is `h₀ = ∞`). -/
theorem exercise_19_5 (f0 f1 : ℝ) {R S n : ℝ} (hRS : 0 < R * S) (hn : 0 < n) :
    biasNW 0 0 f0 f1 = 0 ∧ StrictAntiOn (aimse 0 R S n) (Set.Ioi 0) ∧
      ∀ h, 0 < h → ∃ h', 0 < h' ∧ aimse 0 R S n h' < aimse 0 R S n h := by
  have hanti : StrictAntiOn (aimse 0 R S n) (Set.Ioi 0) := by
    intro a ha b _ hab
    simp only [aimse, mul_zero, zero_add]
    exact div_lt_div_of_pos_left hRS (mul_pos hn ha) (mul_lt_mul_of_pos_left hab hn)
  refine ⟨by simp [biasNW], hanti, fun h hh => ⟨2 * h, by positivity, ?_⟩⟩
  exact hanti hh (show (0 : ℝ) < 2 * h by positivity) (by linarith)

/-- Exercise 19.6 (p. 705): Theorem 19.11 — with `d ≥ 1` regressors the AIMSE-optimal
bandwidth is `h₀ = c n^{−1/(4+d)}` and the AIMSE at `h = c n^{−1/(4+d)}` is
`O(n^{−4/(4+d)})`. -/
theorem exercise_19_6 (d : ℕ) (hd : 1 ≤ d) {B C n : ℝ} (hB : 0 < B) (hC : 0 < C) (hn : 0 < n)
    (h : ℝ) (hh : 0 < h) :
    aimseD d B C n ((d * C / (4 * B)) ^ ((1 : ℝ) / (4 + d)) * n ^ (-(1 : ℝ) / (4 + d))) ≤
      aimseD d B C n h :=
  (theorem_19_11 d hd hB hC hn).2 h hh

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Kernel averages: the analytic and probabilistic engine of §19.26

Hansen, *Econometrics* (2022), §19.26, pp. 699–704, and the kernel density facts the chapter
cites from *Probability and Statistics for Economists* (PSE, Theorems 17.1, 17.6).

* `ka_wlln`: a weak law of large numbers for triangular arrays `n⁻¹ Σ_{i<n} gₙ(Zᵢ)` of an
  i.i.d. sample, from `E gₙ(Z₀) → c` and `E gₙ(Z₀)²/n → 0` (Chebyshev, through F4's
  `modes_chebychev_wlln`).
* `ka_integral_law`, `ka_change_var`, `ka_kernel_mean`: if `X` has density `f`,
  `E[h⁻¹L((X − x)/h)ψ(X)] = ∫ L(u)ψ(x + hu)f(x + hu)du` (the change of variables `v = x + hu`
  of (19.29)).
* `ka_approx`: the approximate-identity limit `∫ L(u)g(x + hu)du → g(x)∫L` as `h ↓ 0`, for
  `L` integrable with bounded support and `g` continuous at `x` and bounded near `x`. With
  bounded support (the book's own simplifying assumption, p. 699) continuity of `g` near `x`
  suffices: this is how the gap of the printed proofs (continuity only in a neighbourhood,
  dominated convergence over the whole line) is closed.
* `ka_consistent`: `(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p ψ(x)f(x)∫L` under `hₙ → 0`,
  `nhₙ → ∞`; in particular PSE Theorem 17.6, `f̂(x) →p f(x)` (`ka_density_consistent`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A weak law of large numbers for triangular arrays built from an i.i.d. sample: if
`E gₙ(Z₀) → c` and `E[gₙ(Z₀)²]/n → 0` then `n⁻¹ Σ_{i<n} gₙ(Zᵢ) →p c`. -/
theorem ka_wlln {E : Type*} [MeasurableSpace E] {Z : ℕ → Ω → E} (hZ : RandomSample P Z)
    {g : ℕ → E → ℝ} (hg : ∀ n, Measurable (g n)) (hL2 : ∀ n, MemLp (fun ω => g n (Z 0 ω)) 2 P)
    {c : ℝ} (hmean : Tendsto (fun n => ∫ ω, g n (Z 0 ω) ∂P) atTop (𝓝 c))
    (hsq : Tendsto (fun n : ℕ => (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω)) atTop
      (fun _ => c) := by
  have hid : ∀ n i, IdentDistrib (fun ω => g n (Z i ω)) (fun ω => g n (Z 0 ω)) P P :=
    fun n i => (hZ.identDistrib i).comp (hg n)
  have hmem : ∀ n i, MemLp (fun ω => g n (Z i ω)) 2 P := fun n i => (hid n i).memLp_iff.2 (hL2 n)
  have hsum : ∀ n, MemLp (fun ω => ∑ i ∈ range n, g n (Z i ω)) 2 P := fun n =>
    memLp_finsetSum _ fun i _ => hmem n i
  refine (modes_chebychev_wlln (fun n => (hsum n).const_mul _) ?_ ?_).2
  · refine hmean.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hmem n i).integrable one_le_two]
    simp only [fun i => (hid n i).integral_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  · -- `Var(n⁻¹ Σ gₙ(Zᵢ)) = Var(gₙ(Z₀))/n ≤ E[gₙ(Z₀)²]/n`
    have hvar : ∀ n : ℕ, 0 < n → Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω); P] =
        Var[fun ω => g n (Z 0 ω); P] / n := fun n hn => by
      rw [variance_const_mul]
      have hind : Set.Pairwise ↑(range n) fun i j =>
          (fun ω => g n (Z i ω)) ⟂ᵢ[P] (fun ω => g n (Z j ω)) :=
        fun i _ j _ hij => (hZ.pairwise_indep hij).comp (hg n) (hg n)
      have h := IndepFun.variance_sum (fun i _ => hmem n i) hind
      have e : (∑ i ∈ range n, fun ω => g n (Z i ω)) = fun ω => ∑ i ∈ range n, g n (Z i ω) := by
        funext ω; simp [Finset.sum_apply]
      rw [e] at h
      rw [h]
      simp only [fun i => (hid n i).variance_eq, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
    have hle : ∀ n : ℕ, 0 < n → Var[fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, g n (Z i ω); P] ≤
        (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n := fun n hn => by
      rw [hvar n hn]
      exact div_le_div_of_nonneg_right
        (variance_le_expectation_sq (hL2 n).aestronglyMeasurable) (Nat.cast_nonneg n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun n => variance_nonneg _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using hle n hn

omit [IsProbabilityMeasure P] in
/-- If `X₀` has density `f` then `E φ(X₀) = ∫ f(v)φ(v)dv`. -/
theorem ka_integral_law {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map X₀ = volume.withDensity (fun v => ENNReal.ofReal (f v))) {φ : ℝ → ℝ}
    (hφ : Measurable φ) : ∫ ω, φ (X₀ ω) ∂P = ∫ v, f v * φ v := by
  rw [← integral_map hX₀.aemeasurable hφ.aestronglyMeasurable, hlaw,
    integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf0 _), smul_eq_mul]

/-- The change of variables `v = x + hu`: `∫ F(v)dv = h ∫ F(x + hu)du` for `h > 0`. -/
theorem ka_change_var (F : ℝ → ℝ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ v, F v = h * ∫ u, F (x + h * u) := by
  have h1 := Measure.integral_comp_mul_left (fun w => F (x + w)) h
  have h2 : ∫ w, F (x + w) = ∫ v, F v := integral_add_left_eq_self F x
  rw [h1, h2, abs_of_pos (inv_pos.2 hh), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hh.ne',
    one_mul]

omit [IsProbabilityMeasure P] in
/-- Hansen, (19.29), p. 700: if `X₀` has density `f` then for `h > 0`
`E[h⁻¹L((X₀ − x)/h)ψ(X₀)] = ∫ L(u)ψ(x + hu)f(x + hu)du`. -/
theorem ka_kernel_mean {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map X₀ = volume.withDensity (fun v => ENNReal.ofReal (f v))) {L ψ : ℝ → ℝ}
    (hL : Measurable L) (hψ : Measurable ψ) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ ω, h⁻¹ * L ((X₀ ω - x) / h) * ψ (X₀ ω) ∂P = ∫ u, L u * (ψ (x + h * u) * f (x + h * u)) := by
  have hm : Measurable fun v => h⁻¹ * L ((v - x) / h) * ψ v :=
    (measurable_const.mul (hL.comp ((measurable_id.sub_const x).div_const h))).mul hψ
  rw [ka_integral_law hX₀ hfm hf0 hlaw hm, ka_change_var _ x hh, ← integral_const_mul]
  congr 1
  funext u
  have : (x + h * u - x) / h = u := by field_simp; ring
  rw [this]
  field_simp

/-- The approximate-identity limit: for `L` integrable with `L(u) = 0` for `|u| > a`, and `g`
measurable, continuous at `x` and bounded near `x`, `∫ L(u)g(x + hu)du → g(x)∫L` as `h ↓ 0`. -/
theorem ka_approx {L : ℝ → ℝ} (hL : Integrable L) {a : ℝ} (ha : 0 ≤ a)
    (hsupp : ∀ u, a < |u| → L u = 0) {g : ℝ → ℝ} (hgm : Measurable g) {x : ℝ}
    (hg : ContinuousAt g x) {δ M : ℝ} (hδ : 0 < δ) (hM : ∀ v, |v - x| < δ → |g v| ≤ M) :
    Tendsto (fun h => ∫ u, L u * g (x + h * u)) (𝓝[>] 0) (𝓝 ((∫ u, L u) * g x)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => |L u| * M) ?_ ?_
    (hL.abs.mul_const M) ?_
  · exact Eventually.of_forall fun h => hL.aestronglyMeasurable.mul
      (hgm.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
  · have hpos : (0 : ℝ) < δ / (a + 1) := div_pos hδ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hu : a < |u|
    · rw [hsupp u hu, abs_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (hM _ ?_) (abs_nonneg _)
      rw [not_lt] at hu
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hh.1]
      have h2 := hh.2
      rw [lt_div_iff₀ (by linarith)] at h2
      nlinarith [abs_nonneg u, hh.1]
  · refine Eventually.of_forall fun u => ?_
    refine (tendsto_const_nhds.mul ?_)
    have : Tendsto (fun h : ℝ => x + h * u) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun h : ℝ => x + h * u) (𝓝 0) (𝓝 (x + 0 * u)) :=
        (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds))
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact hg.tendsto.comp this

/-- A sequence `hₙ > 0` with `hₙ → 0` tends to `0` within `(0, ∞)`. -/
theorem ka_tendsto_nhdsGT {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0)) :
    Tendsto hs atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩

/-- A bounded measurable function with bounded support is integrable. -/
theorem ka_integrable_of_bdd {L : ℝ → ℝ} (hLm : Measurable L) {C : ℝ} (hLb : ∀ u, |L u| ≤ C)
    {a : ℝ} (hsupp : ∀ u, a < |u| → L u = 0) : Integrable L := by
  have hI : Integrable (Set.indicator (Set.Icc (-a) a) fun _ => C) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  refine hI.mono' hLm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  by_cases hu : a < |u|
  · rw [hsupp u hu, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => (abs_nonneg _).trans (hLb 0)) u
  · rw [Set.indicator_of_mem (Set.mem_Icc.2 (abs_le.1 (not_lt.1 hu)))]
    exact hLb u

/-- A function continuous at `x` is bounded near `x`. -/
theorem ka_local_bound {g : ℝ → ℝ} {x : ℝ} (hg : ContinuousAt g x) :
    ∃ δ > 0, ∀ v, |v - x| < δ → |g v| ≤ |g x| + 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hg 1 one_pos
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have := h (show dist v x < δ by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this
  have := abs_sub_abs_le_abs_sub (g v) (g x)
  linarith

/-- Kernel averages are consistent: for an i.i.d. sample `Xᵢ` with density `f` continuous at
`x`, `L` bounded measurable with bounded support, `ψ` bounded measurable and continuous at `x`,
`hₙ → 0` and `nhₙ → ∞`,
`(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p (∫L) ψ(x)f(x)`. -/
theorem ka_consistent {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    {Cψ : ℝ} (hψb : ∀ v, |ψ v| ≤ Cψ) (hψc : ContinuousAt ψ x) {hs : ℕ → ℝ}
    (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => n * hs n) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L ((X i ω - x) / hs n) * ψ (X i ω)) atTop
      (fun _ => (∫ u, L u) * (ψ x * f x)) := by
  set g : ℕ → ℝ → ℝ := fun n v => (hs n)⁻¹ * L ((v - x) / hs n) * ψ v with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul (hLm.comp ((measurable_id.sub_const x).div_const _))).mul hψm
  have hgb : ∀ n v, |g n v| ≤ (hs n)⁻¹ * CL * Cψ := fun n v => by
    simp only [hgdef, abs_mul, abs_inv, abs_of_pos (hpos n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hLb _) (inv_nonneg.2 (hpos n).le)) (hψb v)
      (abs_nonneg _) (mul_nonneg (inv_nonneg.2 (hpos n).le) ((abs_nonneg _).trans (hLb 0)))
  have hL2 : ∀ n, MemLp (fun ω => g n (X 0 ω)) 2 P := fun n =>
    MemLp.of_bound ((hgm n).comp (hX.measurable 0)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hgb n _)
  have hLi := ka_integrable_of_bdd hLm hLb hsupp
  have hL2i : Integrable fun u => L u ^ 2 := by
    refine ka_integrable_of_bdd (hLm.pow_const 2) (C := CL ^ 2) (fun u => ?_) (a := a)
      (fun u hu => by rw [hsupp u hu]; ring)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hLb u) 2
  obtain ⟨δ, hδ, hfδ⟩ := ka_local_bound hfc
  have hseq := ka_tendsto_nhdsGT hpos h0
  -- the mean
  have hmean : Tendsto (fun n => ∫ ω, g n (X 0 ω) ∂P) atTop (𝓝 ((∫ u, L u) * (ψ x * f x))) := by
    have hlim := (ka_approx hLi ha hsupp (hψm.mul hfm) (hψc.mul hfc) hδ
      (M := Cψ * (|f x| + 1)) (fun v hv => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hψb v) (hfδ v hv) (abs_nonneg _)
          ((abs_nonneg _).trans (hψb v)))).comp hseq
    refine hlim.congr fun n => ?_
    simp only [Function.comp_apply, hgdef]
    exact (ka_kernel_mean (hX.measurable 0) hfm hf0 hlaw hLm hψm x (hpos n)).symm
  -- the second moment over `n`
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n (X 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    have hlim := (ka_approx hL2i ha (fun u hu => by rw [hsupp u hu]; ring)
      ((hψm.pow_const 2).mul hfm) ((hψc.pow 2).mul hfc) hδ (M := Cψ ^ 2 * (|f x| + 1))
      (fun v hv => by
        rw [Pi.mul_apply, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hψb v) 2) (hfδ v hv) (abs_nonneg _)
          (by positivity))).comp hseq
    have hinv : Tendsto (fun n : ℕ => (n * hs n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnh
    have := hinv.mul hlim
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hm := ka_kernel_mean (hX.measurable 0) hfm hf0 hlaw (hLm.pow_const 2)
      (hψm.pow_const 2) x (hpos n)
    have e : ∀ ω, g n (X 0 ω) ^ 2 =
        (hs n)⁻¹ * ((hs n)⁻¹ * L ((X 0 ω - x) / hs n) ^ 2 * ψ (X 0 ω) ^ 2) := fun ω => by
      simp only [hgdef]; ring
    simp only [Function.comp_apply, e, integral_const_mul, hm]
    field_simp
    simp only [Pi.mul_apply, mul_assoc]
  have h := ka_wlln hX hgm hL2 hmean hsq
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) h
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_inv]; ring

/-- PSE Theorem 17.6 (cited on pp. 700–702): the kernel density estimator
`f̂(x) = (nhₙ)⁻¹ Σ_{i<n} K((Xᵢ − x)/hₙ)` is consistent, `f̂(x) →p f(x)`, for a bounded
measurable kernel with bounded support and `∫K = 1`, `f` continuous at `x`, `hₙ → 0`,
`nhₙ → ∞`. -/
theorem ka_density_consistent {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {K : ℝ → ℝ} (hKm : Measurable K) {CK : ℝ} (hKb : ∀ u, |K u| ≤ CK)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → K u = 0) (hK1 : ∫ u, K u = 1)
    {hs : ℕ → ℝ} (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => n * hs n) atTop atTop) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n * hs n)⁻¹ * ∑ i ∈ range n, K ((X i ω - x) / hs n))
      atTop (fun _ => f x) := by
  have h := ka_consistent hX hfm hf0 hlaw hfc hKm hKb ha hsupp (ψ := fun _ => 1) measurable_const
    (Cψ := 1) (fun _ => by simp) continuousAt_const hpos h0 hnh
  simp only [mul_one, hK1, one_mul] at h
  exact h

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The nonparametric regression model and its assumptions

Hansen, *Econometrics* (2022), §19.1 (p. 671), Assumption 19.1 (p. 677), §19.26 (p. 699).

* `NPModel P Z f σ2`: an i.i.d. sample `Zᵢ = (Xᵢ, eᵢ)` (F4's `RandomSample`) with `X` having
  density `f`, `E[e²] < ∞`, and the conditional moments `E[e | X] = 0`, `E[e² | X] = σ²(X)`
  stated through bounded test functions (`E[φ(X)e] = 0`, `E[φ(X)e²] = E[φ(X)σ²(X)]`);
  `Yᵢ = m(Xᵢ) + eᵢ` for the regression function `m`.
* `IsBSKernel K a`: a kernel (Definition 19.1) that is measurable with `K(u) = 0` for `|u| > a`
  — the book's simplifying assumption for all its technical proofs (p. 699).
* `IsBandwidth hs`: Assumption 19.1.1–19.1.2, `hₙ > 0`, `hₙ → 0`, `nhₙ → ∞`.
* Non-vacuity: `npModel_instance` (`X ∼ U[0, 1]`, `e ∼ N(0, 1)` independent of `X`,
  `σ² ≡ 1`), `epanKernel_isBSKernel`, `bandwidth_instance` (`hₙ = (n + 1)^{−1/5}`, the
  AIMSE-optimal rate, with `nhₙ⁵ ≤ 1`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The nonparametric regression model of §19.1 for an i.i.d. sample `Zᵢ = (Xᵢ, eᵢ)`:
`X` has density `f`, `E e² < ∞`, `E[e | X] = 0` and `E[e² | X] = σ²(X)` (in the form
`E[φ(X)e] = 0`, `E[φ(X)e²] = E[φ(X)σ²(X)]` for bounded measurable `φ`). -/
structure NPModel (P : Measure Ω) (Z : ℕ → Ω → ℝ × ℝ) (f σ2 : ℝ → ℝ) : Prop where
  sample : RandomSample P Z
  f_meas : Measurable f
  f_nonneg : ∀ v, 0 ≤ f v
  density : P.map (fun ω => (Z 0 ω).1) = volume.withDensity (fun v => ENNReal.ofReal (f v))
  err_sq : MemLp (fun ω => (Z 0 ω).2) 2 P
  σ2_meas : Measurable σ2
  cond_mean : ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    ∫ ω, φ (Z 0 ω).1 * (Z 0 ω).2 ∂P = 0
  cond_var : ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    ∫ ω, φ (Z 0 ω).1 * (Z 0 ω).2 ^ 2 ∂P = ∫ ω, φ (Z 0 ω).1 * σ2 (Z 0 ω).1 ∂P

/-- A kernel (Definition 19.1) that is measurable and vanishes outside `[−a, a]` (p. 699). -/
structure IsBSKernel (K : ℝ → ℝ) (a : ℝ) : Prop where
  isKernel : IsKernel K
  meas : Measurable K
  a_nonneg : 0 ≤ a
  supp : ∀ u, a < |u| → K u = 0

/-- Assumption 19.1.1–19.1.2 (p. 677): `hₙ > 0`, `hₙ → 0` and `nhₙ → ∞`. -/
structure IsBandwidth (hs : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < hs n
  to_zero : Tendsto hs atTop (𝓝 0)
  nh_top : Tendsto (fun n : ℕ => n * hs n) atTop atTop

/-- The regressors of the sample form a random sample with density `f`. -/
theorem NPModel.xSample {P : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ}
    (hM : NPModel P Z f σ2) : RandomSample P (fun i ω => (Z i ω).1) :=
  hM.sample.comp measurable_fst

/-- The Epanechnikov kernel vanishes outside `[−√5, √5]`. -/
theorem epanKernel_isBSKernel : IsBSKernel epanKernel (√5) where
  isKernel := epanKernel_isKernel
  meas := (by fun_prop : Measurable fun u : ℝ => 3 / (4 * √5) * (1 - u ^ 2 / 5)).indicator
    measurableSet_Ioo
  a_nonneg := Real.sqrt_nonneg _
  supp u hu := by
    refine Set.indicator_of_notMem (fun h => ?_) _
    exact absurd (abs_lt.2 h) (not_lt.2 hu.le)

/-- Non-vacuity of `IsBandwidth`: `hₙ = (n + 1)^{−1/5}` (the AIMSE-optimal rate of
Theorem 19.3), which also satisfies `nhₙ⁵ ≤ 1`, i.e. (19.15). -/
theorem bandwidth_instance :
    IsBandwidth (fun n => ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ∧
      ∀ n : ℕ, (n : ℝ) * (((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ^ 5 ≤ 1 := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h5 : ∀ n : ℕ, (((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ^ 5 = ((n : ℝ) + 1)⁻¹ := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  refine ⟨⟨fun n => Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩, fun n => ?_⟩
  · exact (tendsto_rpow_neg_atTop (by norm_num)).comp hN
  · have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (4 / 5 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp hN).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : ((n : ℝ) + 1) ^ (4 / 5 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
      rw [show (4 / 5 : ℝ) = 1 + (-(1 / 5 : ℝ)) by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    have hc : 0 < ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    rw [e]
    nlinarith
  · rw [h5, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith

/-- The uniform density on `[0, 1]`. -/
noncomputable def uniDens : ℝ → ℝ := Set.indicator (Set.Icc 0 1) fun _ => 1

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem uniDens_isProb :
    IsProbabilityMeasure (volume.withDensity fun v => ENNReal.ofReal (uniDens v)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have e : (fun v => ENNReal.ofReal (uniDens v)) = Set.indicator (Set.Icc 0 1) fun _ => 1 := by
    funext v; unfold uniDens
    by_cases hv : v ∈ Set.Icc (0 : ℝ) 1 <;> simp [hv]
  rw [e, lintegral_indicator measurableSet_Icc]
  simp

/-- `uniDens` is continuous at every interior point of `[0, 1]`, where it equals one. -/
theorem uniDens_continuousAt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt uniDens x ∧ uniDens x = 1 := by
  have hev : uniDens =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with v hv
    simp [uniDens, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hv)]
  exact ⟨(continuousAt_congr hev).2 continuousAt_const, hev.eq_of_nhds⟩

/-- The law of `(X, e)` in the instance: `U[0, 1] ⊗ N(0, 1)`. -/
noncomputable def npInstLaw : Measure (ℝ × ℝ) :=
  (volume.withDensity fun v => ENNReal.ofReal (uniDens v)).prod (gaussianReal 0 1)

/-- `npInstLaw` is a probability measure. -/
theorem npInstLaw_isProb : IsProbabilityMeasure npInstLaw := by
  have := uniDens_isProb
  unfold npInstLaw; infer_instance

/-- Hansen, (19.14), p. 688: a bound `E[|e|ʳ | X = v] ≤ σ̄` for `v` near `x`, some `r > 2`,
stated through nonnegative bounded test functions supported near `x` (with the integrability
that the conditional moment presumes). -/
structure CondMomentBound (P : Measure Ω) (Z : ℕ → Ω → ℝ × ℝ) (x r σb : ℝ) : Prop where
  r_gt : 2 < r
  bound : ∃ δ > 0, ∀ φ : ℝ → ℝ, Measurable φ → (∀ v, 0 ≤ φ v) → (∃ C, ∀ v, φ v ≤ C) →
    (∀ v, δ ≤ |v - x| → φ v = 0) →
    Integrable (fun ω => φ (Z 0 ω).1 * |(Z 0 ω).2| ^ r) P ∧
      ∫ ω, φ (Z 0 ω).1 * |(Z 0 ω).2| ^ r ∂P ≤ σb * ∫ ω, φ (Z 0 ω).1 ∂P

/-- Non-vacuity of `NPModel` and of (19.14): the coordinate process on
`∏ (U[0, 1] ⊗ N(0, 1))` — `X` uniform, `e` standard normal independent of `X` — is a model
with `f = uniDens` and `σ² ≡ 1`, and satisfies (19.14) at every `x` with `r = 3`,
`σ̄ = E|e|³`. -/
theorem npModel_instance : ∃ P : Measure (ℕ → ℝ × ℝ), IsProbabilityMeasure P ∧
    NPModel P (fun i ω => ω i) uniDens (fun _ => 1) ∧
    ∀ x, CondMomentBound P (fun i ω => ω i) x 3 (∫ e, |e| ^ (3 : ℝ) ∂(gaussianReal 0 1)) := by
  have := uniDens_isProb
  have := npInstLaw_isProb
  set ν := volume.withDensity fun v => ENNReal.ofReal (uniDens v) with hν
  obtain ⟨hR, -⟩ := randomSample_coord npInstLaw
  set P := Measure.infinitePi fun _ : ℕ => npInstLaw with hP
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ => ω 0) P npInstLaw :=
    measurePreserving_eval_infinitePi _ 0
  have hint : ∀ g : ℝ × ℝ → ℝ, Measurable g → ∫ ω, g (ω 0) ∂P = ∫ z, g z ∂npInstLaw :=
    fun g hg => by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  have hfst : ∀ φ : ℝ → ℝ, ∫ z, φ z.1 ∂npInstLaw = ∫ v, φ v ∂ν := fun φ => by
    have h1 := integral_prod_mul (μ := ν) (ν := gaussianReal 0 1) (fun v => φ v)
      (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at h1
    rw [npInstLaw, ← hν, h1]
  have hsq : ∫ e, e ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h1 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h1
    simpa using h1.symm
  have hg : Integrable (fun e : ℝ => |e| ^ (3 : ℝ)) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_rpow (by norm_num)
      (by norm_num)
    simpa [Real.norm_eq_abs] using this
  refine ⟨P, inferInstance, ⟨hR,
    (by fun_prop : Measurable fun _ : ℝ => (1 : ℝ)).indicator measurableSet_Icc,
    fun v => Set.indicator_nonneg (fun _ _ => zero_le_one) v, ?_, ?_, measurable_const, ?_, ?_⟩,
    fun x => ⟨by norm_num, ⟨1, one_pos, fun φ hφ hφ0 ⟨C, hC⟩ _ => ?_⟩⟩⟩
  · have : (fun ω : ℕ → ℝ × ℝ => (ω 0).1) = Prod.fst ∘ fun ω => ω 0 := rfl
    rw [this, ← Measure.map_map measurable_fst hmp.measurable, hmp.map_eq, npInstLaw,
      Measure.map_fst_prod, measure_univ, one_smul]
  · have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h2 : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) npInstLaw (gaussianReal 0 1) :=
      measurePreserving_snd
    exact (h1.comp_measurePreserving h2).comp_measurePreserving hmp
  · intro φ hφ _
    rw [hint (fun z => φ z.1 * z.2) ((hφ.comp measurable_fst).mul measurable_snd),
      npInstLaw, integral_prod_mul (fun v => φ v) (fun e => e), integral_id_gaussianReal,
      mul_zero]
  · intro φ hφ _
    rw [hint (fun z => φ z.1 * z.2 ^ 2) ((hφ.comp measurable_fst).mul
      (measurable_snd.pow_const 2)),
      hint (fun z => φ z.1 * 1) ((hφ.comp measurable_fst).mul measurable_const), npInstLaw,
      integral_prod_mul (fun v => φ v) (fun e => e ^ 2), hsq,
      integral_prod_mul (fun v => φ v) (fun _ => (1 : ℝ))]
    simp
  · have hφi : Integrable φ ν :=
      (integrable_const C).mono' hφ.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 v)]; exact hC v)
    have hi : Integrable (fun z : ℝ × ℝ => φ z.1 * |z.2| ^ (3 : ℝ)) npInstLaw :=
      hφi.mul_prod hg
    have hi' := hi
    rw [← hmp.map_eq] at hi'
    refine ⟨hi'.comp_measurable hmp.measurable, le_of_eq ?_⟩
    rw [hint (fun z => φ z.1 * |z.2| ^ (3 : ℝ))
        ((hφ.comp measurable_fst).mul
          ((continuous_abs.measurable.comp measurable_snd).pow_const _)),
      hint (fun z => φ z.1) (hφ.comp measurable_fst), hfst, npInstLaw, ← hν,
      integral_prod_mul (fun v => φ v) (fun e => |e| ^ (3 : ℝ)), mul_comm]

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of the Nadaraya–Watson estimator and its conditional variance

Hansen, *Econometrics* (2022), Theorem 19.8 (p. 687), Theorem 19.2.1 (p. 679), and their
proofs in §19.26 (pp. 701–703). Throughout, `NPModel` is the regression model, the kernel has
bounded support (`IsBSKernel`, the book's assumption for its proofs, p. 699) and the bandwidth
satisfies Assumption 19.1.1–19.1.2 (`IsBandwidth`). Only continuity *at* `x` of `m`, `f` and
`σ²` is used (Assumption 19.1.3 asks for continuity on a neighbourhood).

* `ka_consistent_local`: kernel averages of `ψ(Xᵢ)` for `ψ` only measurable and continuous at
  `x` (the truncation `ψ·1{|v − x| ≤ δ}` agrees with `ψ` inside the kernel window once
  `hₙa < δ`).
* `cons_error_avg`: `(nhₙ)⁻¹ Σ L((Xᵢ − x)/hₙ)eᵢ →p 0` (mean zero, `nh·var → ∫L²σ²f`), the
  `ĝ(x) →p 0` step of the proof of Theorem 19.8.
* **Theorem 19.8** (`theorem_19_8`): `m̂_nw(x) →p m(x)`.
* **Theorem 19.2.1** (`theorem_19_2`): `nhₙ var[m̂_nw(x) | X] →p R_Kσ²(x)/f(x)`, i.e.
  `var[m̂_nw(x) | X] = R_Kσ²(x)/(f(x)nh) + o_p(1/(nh))` (`theorem_19_2_isop`, with F4's `Isop`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The NW estimator computed from the first `n` observations `(Xᵢ, Yᵢ)`, `Yᵢ = m(Xᵢ) + eᵢ`,
with bandwidth `hₙ`. -/
noncomputable def nwSample (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (m : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  nw K (fun i : Fin n => (Z i ω).1) (fun i : Fin n => m (Z i ω).1 + (Z i ω).2) x (hs n)

/-- Hansen, (19.4): the conditional variance `Σ Kᵢ²σ²(Xᵢ)/(Σ Kᵢ)²` of the NW estimator,
computed from the first `n` regressors. -/
noncomputable def nwCondVar (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (σ2 : ℝ → ℝ) (x : ℝ)
    (hs : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) ^ 2 * σ2 (Z i ω).1) /
    (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2

/-- Kernel averages for `ψ` measurable and continuous at `x` (not necessarily bounded):
`(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)ψ(Xᵢ) →p (∫L)ψ(x)f(x)`. -/
theorem ka_consistent_local {X : ℕ → Ω → ℝ} (hX : RandomSample P X) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf0 : ∀ v, 0 ≤ f v)
    (hlaw : P.map (X 0) = volume.withDensity (fun v => ENNReal.ofReal (f v))) {x : ℝ}
    (hfc : ContinuousAt f x) {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψc : ContinuousAt ψ x) {hs : ℕ → ℝ} (hb : IsBandwidth hs) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L ((X i ω - x) / hs n) * ψ (X i ω)) atTop
      (fun _ => (∫ u, L u) * (ψ x * f x)) := by
  obtain ⟨δ, hδ, hbd⟩ := ka_local_bound hψc
  set S := Set.Icc (x - δ / 2) (x + δ / 2) with hS
  set ψδ := Set.indicator S ψ with hψδ
  have hψδm : Measurable ψδ := hψm.indicator measurableSet_Icc
  have hψδb : ∀ v, |ψδ v| ≤ |ψ x| + 1 := fun v => by
    by_cases hv : v ∈ S
    · rw [hψδ, Set.indicator_of_mem hv]
      exact hbd v (by rw [abs_lt]; constructor <;> linarith [hv.1, hv.2])
    · rw [hψδ, Set.indicator_of_notMem hv, abs_zero]; positivity
  have hnear : ψδ =ᶠ[𝓝 x] ψ := by
    filter_upwards [Ioo_mem_nhds (show x - δ / 2 < x by linarith)
      (show x < x + δ / 2 by linarith)] with v hv
    exact Set.indicator_of_mem (Set.Ioo_subset_Icc_self hv) _
  have hψδc : ContinuousAt ψδ x := (continuousAt_congr hnear).2 hψc
  have hψδx : ψδ x = ψ x := hnear.eq_of_nhds
  have h := ka_consistent hX hfm hf0 hlaw hfc hLm hLb ha hsupp hψδm hψδb hψδc hb.pos hb.to_zero
    hb.nh_top
  rw [hψδx] at h
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) h
  have hpos : (0 : ℝ) < δ / 2 / (a + 1) := by positivity
  filter_upwards [hb.to_zero.eventually (gt_mem_nhds hpos)] with n hn
  refine Eventually.of_forall fun ω => ?_
  refine congrArg (fun s => ((n : ℝ) * hs n)⁻¹ * s) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hv : X i ω ∈ S
  · rw [hψδ, Set.indicator_of_mem hv]
  · rw [hψδ, Set.indicator_of_notMem hv, hsupp, zero_mul, zero_mul]
    have hp := hb.pos n
    rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
    have : δ / 2 < |X i ω - x| := by
      by_contra hc
      exact hv ⟨by linarith [neg_abs_le (X i ω - x), not_lt.1 hc],
        by linarith [le_abs_self (X i ω - x), not_lt.1 hc]⟩
    rw [lt_div_iff₀ (by linarith)] at hn
    nlinarith

/-- The error average of the proof of Theorem 19.8 (p. 702): `(nhₙ)⁻¹ Σ_{i<n} L((Xᵢ − x)/hₙ)eᵢ
→p 0`, since it has mean zero and `n hₙ · var = ∫ L(u)²σ²(x + hu)f(x + hu)du → (∫L²)σ²(x)f(x)`
(19.38). -/
theorem cons_error_avg {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) {L : ℝ → ℝ} (hLm : Measurable L)
    {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL) {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0)
    {hs : ℕ → ℝ} (hb : IsBandwidth hs) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n * hs n)⁻¹ * ∑ i ∈ range n, L (((Z i ω).1 - x) / hs n) * (Z i ω).2) atTop
      (fun _ => 0) := by
  set g : ℕ → ℝ × ℝ → ℝ := fun n z => (hs n)⁻¹ * L ((z.1 - x) / hs n) * z.2 with hgdef
  have hφm : ∀ n, Measurable fun v : ℝ => L ((v - x) / hs n) := fun n =>
    hLm.comp ((measurable_id.sub_const x).div_const _)
  have hCL : 0 ≤ CL := (abs_nonneg _).trans (hLb 0)
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul ((hφm n).comp measurable_fst)).mul measurable_snd
  have hL2 : ∀ n, MemLp (fun ω => g n (Z 0 ω)) 2 P := fun n => by
    refine (hM.err_sq.const_mul ((hs n)⁻¹ * CL)).of_le
      ((hgm n).comp (hM.sample.measurable 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hgdef, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hb.pos n),
      abs_of_nonneg (mul_nonneg (inv_nonneg.2 (hb.pos n).le) hCL)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLb _)
      (inv_nonneg.2 (hb.pos n).le)) (abs_nonneg _)
  have hmean : ∀ n, ∫ ω, g n (Z 0 ω) ∂P = 0 := fun n => by
    simp only [hgdef, mul_assoc]
    rw [integral_const_mul, hM.cond_mean _ (hφm n) ⟨CL, fun v => hLb _⟩, mul_zero]
  have hLi2 : Integrable fun u => L u ^ 2 :=
    ka_integrable_of_bdd (hLm.pow_const 2) (C := CL ^ 2)
      (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hLb u) 2)
      (a := a) (fun u hu => by rw [hsupp u hu]; ring)
  obtain ⟨δ, hδ, hσf⟩ := ka_local_bound (hσc.mul hfc)
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n (Z 0 ω) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    have hlim := (ka_approx hLi2 ha (fun u hu => by rw [hsupp u hu]; ring)
      (hM.σ2_meas.mul hM.f_meas) (hσc.mul hfc) hδ hσf).comp
      (ka_tendsto_nhdsGT hb.pos hb.to_zero)
    have := (tendsto_inv_atTop_zero.comp hb.nh_top).mul hlim
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp := hb.pos n
    have e1 : ∀ ω, g n (Z 0 ω) ^ 2 =
        (hs n)⁻¹ ^ 2 * (L (((Z 0 ω).1 - x) / hs n) ^ 2 * (Z 0 ω).2 ^ 2) := fun ω => by
      simp only [hgdef]; ring
    have hcv := hM.cond_var (fun v => L ((v - x) / hs n) ^ 2) ((hφm n).pow_const 2)
      ⟨CL ^ 2, fun v => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hLb _) 2⟩
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      (hLm.pow_const 2) hM.σ2_meas x hp
    have e2 : ∫ ω, L (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P =
        hs n * ∫ ω, (hs n)⁻¹ * L (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P := by
      rw [← integral_const_mul]; congr 1; funext ω; field_simp
    simp only [Function.comp_apply, e1, integral_const_mul]
    rw [hcv, e2, hkm]
    simp only [Pi.mul_apply]
    field_simp
  have h := ka_wlln hM.sample hgm hL2 (by simp only [hmean]; exact tendsto_const_nhds) hsq
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) h
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_inv]; ring

/-- The NW estimator as a ratio of kernel averages, `m̂ = T̂/f̂` with
`T̂ = m(x)f̂ + b̂ + ĝ` ((19.36), p. 702). -/
theorem cons_nw_decomp (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (m : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (hp : 0 < hs n) (ω : Ω) :
    nwSample K Z m x hs n ω =
      (m x * ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) +
        (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x) +
        (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2) /
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) := by
  unfold nwSample nw
  rw [Fin.sum_univ_eq_sum_range (fun i => K (((Z i ω).1 - x) / hs n) *
      (m (Z i ω).1 + (Z i ω).2)),
    Fin.sum_univ_eq_sum_range (fun i => K (((Z i ω).1 - x) / hs n))]
  have e : m x * ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) +
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x) +
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2 =
      (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 + (Z i ω).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  by_cases hc : (n * hs n)⁻¹ = 0
  · rw [hc, zero_mul, zero_mul, div_zero]
    have : (n : ℝ) * hs n = 0 := inv_eq_zero.1 hc
    rcases mul_eq_zero.1 this with h1 | h1
    · have hn : n = 0 := by exact_mod_cast h1
      subst hn; simp
    · exact absurd h1 hp.ne'
  · rw [mul_div_mul_left _ _ hc]

/-- **Theorem 19.8** (Hansen, p. 687), Nadaraya–Watson part: under the model, a kernel with
bounded support, `hₙ → 0`, `nhₙ → ∞`, `m`, `f`, `σ²` continuous at `x` and `f(x) > 0`,
`m̂_nw(x) →p m(x)`. -/
theorem theorem_19_8 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {m : ℝ → ℝ}
    (hm : Measurable m) {x : ℝ} (hmc : ContinuousAt m x) (hfc : ContinuousAt f x)
    (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    TendstoInMeasure P (nwSample K Z m x hs) atTop (fun _ => m x) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hf := ka_density_consistent hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hbias := ka_consistent_local hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp (hm.sub_const (m x)) (hmc.sub continuousAt_const) hb
  simp only [sub_self, zero_mul, mul_zero] at hbias
  have herr := cons_error_avg hM hfc hσc hK.meas hKb hK.a_nonneg hK.supp hb
  have hconst : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => m x) atTop (fun _ => m x) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hT := cmt_plim_add (cmt_plim_add (cmt_plim_mul hconst hf) hbias) herr
  have hR := cmt_plim_div hT hf hfx.ne'
  rw [add_zero, add_zero, mul_div_cancel_right₀ _ hfx.ne'] at hR
  refine TendstoInMeasure.congr_left (fun n => Eventually.of_forall fun ω => ?_) hR
  exact (cons_nw_decomp K Z m x hs n (hb.pos n) ω).symm

/-- `nh · (19.4) = v̂/f̂²` with `v̂ = (nh)⁻¹ Σ Kᵢ²σ²(Xᵢ)` and `f̂ = (nh)⁻¹ Σ Kᵢ` (p. 701). -/
theorem cons_condVar_eq (K : ℝ → ℝ) (Z : ℕ → Ω → ℝ × ℝ) (σ2 : ℝ → ℝ) (x : ℝ) (hs : ℕ → ℝ)
    (n : ℕ) (hn : 0 < n) (hp : 0 < hs n) (ω : Ω) :
    n * hs n * nwCondVar K Z σ2 x hs n ω =
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) ^ 2 * σ2 (Z i ω).1) /
        ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2 := by
  have hc : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
  unfold nwCondVar
  rw [mul_pow]
  by_cases hS : ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) = 0
  · simp [hS]
  · field_simp

/-- **Theorem 19.2.1** (Hansen, p. 679), in the form proved on p. 701:
`nhₙ var[m̂_nw(x) | X] →p R_Kσ²(x)/f(x)`. -/
theorem theorem_19_2 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    TendstoInMeasure P (fun n ω => n * hs n * nwCondVar K Z σ2 x hs n ω) atTop
      (fun _ => roughness K * σ2 x / f x) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hf := ka_density_consistent hX hM.f_meas hM.f_nonneg hlaw hfc hK.meas hKb hK.a_nonneg
    hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hv := ka_consistent_local hX hM.f_meas hM.f_nonneg hlaw hfc (hK.meas.pow_const 2)
    (CL := CK ^ 2) (fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb u) 2)
    hK.a_nonneg (fun u hu => by rw [hK.supp u hu]; ring) hM.σ2_meas hσc hb
  have hf2 : TendstoInMeasure P (fun (n : ℕ) ω =>
      ((n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) ^ 2) atTop
      (fun _ => f x ^ 2) := by
    have := cmt_plim_mul hf hf
    simpa [sq] using this
  have hR := cmt_plim_div hv hf2 (pow_ne_zero 2 hfx.ne')
  have e : (∫ u, K u ^ 2) * (σ2 x * f x) / f x ^ 2 = roughness K * σ2 x / f x := by
    rw [roughness]; field_simp
  rw [e] at hR
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) hR
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun ω => (cons_condVar_eq K Z σ2 x hs n hn (hb.pos n) ω).symm

/-- **Theorem 19.2.1** (Hansen, p. 679), as printed: `var[m̂_nw(x) | X] = R_Kσ²(x)/(f(x)nh) +
o_p(1/(nh))`, with F4's `Isop` (`Zₙ = o_p(aₙ)` iff `aₙ⁻¹Zₙ →p 0`). -/
theorem theorem_19_2_isop {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2)
    {K : ℝ → ℝ} {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) (hfx : 0 < f x) :
    Isop P (fun n ω => nwCondVar K Z σ2 x hs n ω - roughness K * σ2 x / (f x * (n * hs n)))
      (fun n => (n * hs n)⁻¹) := by
  have h := theorem_19_2 hM hK hb hfc hσc hfx
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => roughness K * σ2 x / f x) atTop
      (fun _ => roughness K * σ2 x / f x) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hd := (modes_tendstoInMeasure_iff_sub).1 h
  unfold Isop
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) hd
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hc0 : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) (hb.pos n)
  simp only [inv_inv, smul_eq_mul]
  rw [mul_sub, mul_div_assoc', mul_comm (f x) (n * hs n),
    mul_div_mul_left _ _ hc0.ne']

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The bias expansion (19.29)–(19.32)

Hansen, *Econometrics* (2022), proof of Theorem 19.1.1, pp. 700–701.

* `bias_taylor2`: Peano's form of Taylor's theorem to second order,
  `m(x + t) − m(x) − m'(x)t − m''(x)t²/2 = o(t²)`, assuming only that `m` is differentiable
  near `x` and `m'` is differentiable at `x` (the book assumes `m''` continuous on `N`);
  `bias_taylor1`: `f(x + t) − f(x) − f'(x)t = o(t)` for `f` differentiable at `x` (the book
  assumes `f'` continuous on `N`). These are (19.30).
* `bias_integral`: for a normalized kernel with bounded support,
  `∫ K(u)(m(x + hu) − m(x))f(x + hu)du = h²(m''(x)f(x)/2 + m'(x)f'(x)) + o(h²)
  = h²f(x)B_nw(x) + o(h²)` ((19.31)–(19.32); `bias_integral_eq_B`).
* `bias_sq_integral_le`: `∫ K(u)²(m(x + hu) − m(x) − c h²)²f(x + hu)du = O(h²)`, the second
  moment bound of (19.33).
-/

open MeasureTheory Filter Topology

namespace Hansen.NonparametricRegression

/-- Hansen, (19.30), p. 700 (first line): Peano's second-order Taylor remainder. If `m` has
derivative `m'(v)` at every `v` near `x` and `m'` has derivative `m₂` at `x`, then for every
`ε > 0`, `|m(x + t) − m(x) − m'(x)t − m₂t²/2| ≤ εt²` for small `|t|`. -/
theorem bias_taylor2 {m m' : ℝ → ℝ} {x m₂ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| < δ → |m (x + t) - m x - m' x * t - m₂ / 2 * t ^ 2| ≤ ε * t ^ 2 := by
  have hlo := (hasDerivAt_iff_isLittleO.1 hd2).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hlo)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  set R : ℝ → ℝ := fun s => m (x + s) - m x - m' x * s - m₂ / 2 * s ^ 2 with hR
  set S := Set.Icc (-|t|) |t|
  have hS : ∀ s ∈ S, dist (x + s) x < δ := fun s hs => by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact lt_of_le_of_lt (abs_le.2 hs) ht
  have hder : ∀ s ∈ S, HasDerivWithinAt R (m' (x + s) - m' x - m₂ * s) S s := fun s hs => by
    have h1 : HasDerivAt (fun s => m (x + s)) (m' (x + s)) s :=
      ((hball (hS s hs)).1).comp_const_add x s
    have h2 : HasDerivAt (fun s : ℝ => m₂ / 2 * s ^ 2) (m₂ * s) s := by
      have := ((hasDerivAt_pow 2 s).const_mul (m₂ / 2))
      convert this using 1; push_cast; ring
    have h3 := ((h1.sub_const (m x)).sub ((hasDerivAt_id s).const_mul (m' x))).sub h2
    simp only [id, mul_one] at h3
    exact h3.hasDerivWithinAt
  have hbound : ∀ s ∈ S, ‖m' (x + s) - m' x - m₂ * s‖ ≤ ε * |t| := fun s hs => by
    have := (hball (hS s hs)).2
    simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, mul_comm m₂ s]
    exact this.trans (mul_le_mul_of_nonneg_left (abs_le.2 hs) hε.le)
  have hmvt := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (show (0 : ℝ) ∈ S from ⟨by linarith [abs_nonneg t], abs_nonneg t⟩)
    (show t ∈ S from abs_le.1 le_rfl)
  have hR0 : R 0 = 0 := by simp [hR]
  rw [hR0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |R t| ≤ ε * |t| * |t| := hmvt
    _ = ε * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Hansen, (19.30), p. 700 (second line): `f(x + t) = f(x) + f'(x)t + o(t)`. -/
theorem bias_taylor1 {f : ℝ → ℝ} {x f₁ : ℝ} (hf : HasDerivAt f f₁ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| < δ → |f (x + t) - f x - f₁ * t| ≤ ε * |t| := by
  have hlo := (hasDerivAt_iff_isLittleO.1 hf).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hlo
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have := hball (show dist (x + t) x < δ by rwa [Real.dist_eq, add_sub_cancel_left])
  simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at this
  rwa [mul_comm f₁]

/-- The pointwise bound on the remainder `D` of (19.31): with `|rₘ| ≤ εt²`, `|r_f| ≤ ε|t|`,
`|t| ≤ 1`, `ε ≤ 1`, the product remainder is at most `ε t²(|f₀| + |f₁| + 1 + |m₁| + |m₂|)`. -/
theorem bias_product_bound {t ε m₁ m₂ f₀ f₁ rm rf : ℝ} (ht : |t| ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1) (hrm : |rm| ≤ ε * t ^ 2) (hrf : |rf| ≤ ε * |t|) :
    |(m₁ * t + m₂ / 2 * t ^ 2 + rm) * (f₀ + f₁ * t + rf) - (m₁ * t + m₂ / 2 * t ^ 2) *
      (f₀ + f₁ * t)| ≤ ε * t ^ 2 * (|f₀| + |f₁| + 1 + |m₁| + |m₂|) := by
  have e : (m₁ * t + m₂ / 2 * t ^ 2 + rm) * (f₀ + f₁ * t + rf) - (m₁ * t + m₂ / 2 * t ^ 2) *
      (f₀ + f₁ * t) = rm * (f₀ + f₁ * t + rf) + (m₁ + m₂ / 2 * t) * t * rf := by ring
  have hta : 0 ≤ |t| := abs_nonneg t
  have h1 : |f₀ + f₁ * t + rf| ≤ |f₀| + |f₁| + 1 := by
    have : |rf| ≤ 1 := hrf.trans (by nlinarith)
    calc |f₀ + f₁ * t + rf| ≤ |f₀| + |f₁ * t| + |rf| := abs_add_three _ _ _
      _ ≤ |f₀| + |f₁| + 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg f₁]
  have h2 : |m₁ + m₂ / 2 * t| ≤ |m₁| + |m₂| := by
    calc |m₁ + m₂ / 2 * t| ≤ |m₁| + |m₂ / 2 * t| := abs_add_le _ _
      _ ≤ |m₁| + |m₂| := by
        rw [abs_mul, abs_div]; norm_num; nlinarith [abs_nonneg m₂]
  rw [e]
  calc |rm * (f₀ + f₁ * t + rf) + (m₁ + m₂ / 2 * t) * t * rf|
      ≤ |rm| * |f₀ + f₁ * t + rf| + |m₁ + m₂ / 2 * t| * |t| * |rf| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ ε * t ^ 2 * (|f₀| + |f₁| + 1) + (|m₁| + |m₂|) * |t| * (ε * |t|) := by
        gcongr
    _ = ε * t ^ 2 * (|f₀| + |f₁| + 1 + |m₁| + |m₂|) := by
        rw [show (|m₁| + |m₂|) * |t| * (ε * |t|) = ε * |t| ^ 2 * (|m₁| + |m₂|) by ring, sq_abs]
        ring

/-- Hansen, (19.29)–(19.32), pp. 700: for a normalized kernel with bounded support,
`m` differentiable near `x` with `m'` differentiable at `x` (derivative `m₂`), and `f`
differentiable at `x` (derivative `f₁`),
`h⁻²[∫ K(u)(m(x + hu) − m(x))f(x + hu)du − h²(m₂f(x)/2 + m'(x)f₁)] → 0` as `h ↓ 0`. -/
theorem bias_integral {K : ℝ → ℝ} (hK : IsNormalizedKernel K) (hKm : Measurable K) {a : ℝ}
    (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → K u = 0) {m m' f : ℝ → ℝ} (hmm : Measurable m)
    (hfm : Measurable f) {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) (hf1 : HasDerivAt f f₁ x) :
    Tendsto (fun h => ((∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) -
      h ^ 2 * (m₂ / 2 * f x + m' x * f₁)) / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := |f x| + |f₁| + 1 + |m' x| + |m₂| with hC
  have hC0 : 0 < C := by positivity
  set ε₁ := min (ε / (2 * C)) 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁C : ε₁ * C < ε := by
    have : ε₁ ≤ ε / (2 * C) := min_le_left _ _
    calc ε₁ * C ≤ ε / (2 * C) * C := mul_le_mul_of_nonneg_right this hC0.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨δm, hδm, hm⟩ := bias_taylor2 hd hd2 hε₁0
  obtain ⟨δf, hδf, hf⟩ := bias_taylor1 hf1 hε₁0
  set δ := min (min δm δf) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδm hδf) one_pos
  have hpos : 0 < δ / (a + 1) := div_pos hδ0 (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  have hh0 : 0 < h := hh.1
  -- the polynomial part and the remainder
  set Pl : ℝ → ℝ := fun u => K u * ((m' x * (h * u) + m₂ / 2 * (h * u) ^ 2) *
    (f x + f₁ * (h * u))) with hPl
  set G : ℝ → ℝ := fun u => K u * ((m (x + h * u) - m x) * f (x + h * u)) with hG
  have hDb : ∀ u, |G u - Pl u| ≤ ε₁ * C * h ^ 2 * (u ^ 2 * K u) := fun u => by
    by_cases hu : a < |u|
    · simp [hG, hPl, hsupp u hu]
    · have htu : |h * u| < δ := by
        rw [abs_mul, abs_of_pos hh0]
        have h2 := hh.2
        rw [lt_div_iff₀ (by linarith)] at h2
        nlinarith [abs_nonneg u, not_lt.1 hu]
      have ht1 : |h * u| ≤ 1 := htu.le.trans (min_le_right _ _)
      have hrm := hm (h * u) (htu.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hrf := hf (h * u) (htu.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hb := bias_product_bound (m₁ := m' x) (m₂ := m₂) (f₀ := f x) (f₁ := f₁) ht1
        hε₁0.le hε₁1 hrm hrf
      have e1 : m (x + h * u) - m x = m' x * (h * u) + m₂ / 2 * (h * u) ^ 2 +
          (m (x + h * u) - m x - m' x * (h * u) - m₂ / 2 * (h * u) ^ 2) := by ring
      have e2 : f (x + h * u) = f x + f₁ * (h * u) + (f (x + h * u) - f x - f₁ * (h * u)) := by
        ring
      simp only [hG, hPl]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hK.nonneg u), e1, e2]
      calc K u * |_| ≤ K u * (ε₁ * (h * u) ^ 2 * C) := mul_le_mul_of_nonneg_left hb (hK.nonneg u)
        _ = ε₁ * C * h ^ 2 * (u ^ 2 * K u) := by ring
  have hPli : Integrable Pl := by
    have e : Pl = fun u => (m' x * f x * h) * (u ^ 1 * K u) +
        ((m' x * f₁ + m₂ / 2 * f x) * h ^ 2) * (u ^ 2 * K u) +
        (m₂ / 2 * f₁ * h ^ 3) * (u ^ 3 * K u) := by
      funext u; simp only [hPl]; ring
    rw [e]
    exact (((hK.integrable_pow 1).const_mul _).add ((hK.integrable_pow 2).const_mul _)).add
      ((hK.integrable_pow 3).const_mul _)
  have hPlint : ∫ u, Pl u = h ^ 2 * (m₂ / 2 * f x + m' x * f₁) := by
    have i1 : Integrable (fun u => m' x * f x * h * (u ^ 1 * K u)) :=
      (hK.integrable_pow 1).const_mul _
    have i2 : Integrable (fun u => (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) :=
      (hK.integrable_pow 2).const_mul _
    have i3 : Integrable (fun u => m₂ / 2 * f₁ * h ^ 3 * (u ^ 3 * K u)) :=
      (hK.integrable_pow 3).const_mul _
    have i12 : Integrable (fun u => m' x * f x * h * (u ^ 1 * K u) +
        (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) := i1.add i2
    have e : Pl = fun u => (m' x * f x * h * (u ^ 1 * K u) +
        (m' x * f₁ + m₂ / 2 * f x) * h ^ 2 * (u ^ 2 * K u)) +
        m₂ / 2 * f₁ * h ^ 3 * (u ^ 3 * K u) := by
      funext u; simp only [hPl]; ring
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, hK.var_one]
    have h1 : ∫ u, u ^ 1 * K u = 0 := by simpa using kern_moment_one hK.isKernel
    rw [h1, kern_moment_three hK.isKernel]
    ring
  have hbnd : Integrable fun u => ε₁ * C * h ^ 2 * (u ^ 2 * K u) :=
    (hK.integrable_pow 2).const_mul _
  have hGi : Integrable G := by
    refine (hPli.norm.add hbnd).mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact (hKm.mul (((hmm.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
        measurable_const).mul (hfm.comp (measurable_const.add
          (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · have := hDb u
      rw [Real.norm_eq_abs]
      calc |G u| = |Pl u + (G u - Pl u)| := by ring_nf
        _ ≤ |Pl u| + |G u - Pl u| := abs_add_le _ _
        _ ≤ ‖Pl u‖ + ε₁ * C * h ^ 2 * (u ^ 2 * K u) := by rw [Real.norm_eq_abs]; linarith
  have hdiff : |(∫ u, G u) - h ^ 2 * (m₂ / 2 * f x + m' x * f₁)| ≤ ε₁ * C * h ^ 2 := by
    rw [← hPlint]
    calc |(∫ u, G u) - ∫ u, Pl u| = |∫ u, (G u - Pl u)| := by rw [integral_sub hGi hPli]
      _ ≤ ∫ u, |G u - Pl u| := abs_integral_le_integral_abs
      _ ≤ ∫ u, ε₁ * C * h ^ 2 * (u ^ 2 * K u) :=
          integral_mono (hGi.sub hPli).abs hbnd hDb
      _ = ε₁ * C * h ^ 2 := by rw [integral_const_mul, hK.var_one, mul_one]
  have hh2 : 0 < h ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hh2, div_lt_iff₀ hh2]
  calc |(∫ u, G u) - h ^ 2 * (m₂ / 2 * f x + m' x * f₁)| ≤ ε₁ * C * h ^ 2 := hdiff
    _ < ε * h ^ 2 := mul_lt_mul_of_pos_right hε₁C hh2

/-- (19.32): `m₂f(x)/2 + m'(x)f₁ = f(x)B_nw(x)` when `f(x) ≠ 0`. -/
theorem bias_integral_eq_B {f₀ f₁ m₁ m₂ : ℝ} (hf : f₀ ≠ 0) :
    m₂ / 2 * f₀ + m₁ * f₁ = f₀ * biasNW m₁ m₂ f₀ f₁ := by
  unfold biasNW; field_simp

end Hansen.NonparametricRegression

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of the Nadaraya–Watson estimator

Hansen, *Econometrics* (2022), Theorem 19.9 (p. 688), Theorem 19.10 (p. 689) and the proof of
Theorem 19.9 in §19.26 (pp. 703–704).

* `norm_bias_step`: `√(nh)(b̂(x) − h²B_nw(x)f̂(x)) →p 0` when `nh⁵ = O(1)` (19.15): its mean is
  `√(nh⁵)·o(1)` by the bias expansion (`bias_integral`) and its variance is
  `∫ K²(m(x + hu) − m(x) − h²B)²f(x + hu)du → 0`.
* `norm_clt`: `√(nh) ĝ(x) = Σᵢ (nh)^{−1/2}K((Xᵢ − x)/h)eᵢ →d N(0, R_Kσ²(x)f(x))`, by F4's
  Lindeberg–Feller theorem `lindeberg_clt` (the book's Theorem 6.4), the Lindeberg condition
  following from the conditional moment bound (19.14) as on p. 704.
* **Theorem 19.9** (`theorem_19_9`): `√(nh)(m̂_nw(x) − m(x) − h²B_nw(x)) →d N(0, R_Kσ²(x)/f(x))`.
* **Theorem 19.10** (`theorem_19_10`): with `nh⁵ → 0`, `√(nh)(m̂_nw(x) − m(x)) →d
  N(0, R_Kσ²(x)/f(x))`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded `L` with support in `[−a, a]` times a function bounded near `x`, at scale
`h < δ/(a + 1)`, is integrable. -/
theorem norm_local_integrable {L : ℝ → ℝ} (hLm : Measurable L) {CL : ℝ} (hLb : ∀ u, |L u| ≤ CL)
    {a : ℝ} (ha : 0 ≤ a) (hsupp : ∀ u, a < |u| → L u = 0) {g : ℝ → ℝ} (hgm : Measurable g)
    {x δ M : ℝ} (hgb : ∀ v, |v - x| < δ → |g v| ≤ M) {h : ℝ} (hh : 0 < h)
    (hhδ : h * (a + 1) < δ) : Integrable fun u => L u * g (x + h * u) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hgb x (by
    rw [sub_self, abs_zero]; nlinarith))
  have hCL : 0 ≤ CL := (abs_nonneg _).trans (hLb 0)
  refine ka_integrable_of_bdd (hLm.mul (hgm.comp (measurable_const.add
    (measurable_const.mul measurable_id)))) (C := CL * M) (fun u => ?_) (a := a) (fun u hu => ?_)
  · by_cases hu : a < |u|
    · rw [hsupp u hu, zero_mul, abs_zero]; positivity
    · rw [abs_mul]
      refine mul_le_mul (hLb u) (hgb _ ?_) (abs_nonneg _) hCL
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hh]
      nlinarith [not_lt.1 hu, abs_nonneg u]
  · rw [hsupp u hu, zero_mul]

/-- The bias step of the proof of Theorem 19.9 (p. 703): with `nhₙ⁵ ≤ C` (19.15),
`√(nh)(b̂(x) − h²B_nw(x)f̂(x)) = (nh)^{−1/2} Σ K((Xᵢ − x)/h)(m(Xᵢ) − m(x) − h²B_nw(x)) →p 0`. -/
theorem norm_bias_step {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    {C5 : ℝ} (hnh5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ C5) {m m' : ℝ → ℝ} (hm : Measurable m)
    {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v) (hd2 : HasDerivAt m' m₂ x)
    (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n * hs n))⁻¹ * ∑ i ∈ range n,
      K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x - hs n ^ 2 * biasNW (m' x) m₂ (f x) f₁))
      atTop (fun _ => 0) := by
  set B := biasNW (m' x) m₂ (f x) f₁ with hB
  have hmc : ContinuousAt m x := (hd.self_of_nhds).continuousAt
  have hfc : ContinuousAt f x := hf1.continuousAt
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hKb 0)
  -- truncation of `m − m(x)` near `x`
  obtain ⟨δ0, hδ0, hmδ⟩ := ka_local_bound (hmc.sub continuousAt_const :
    ContinuousAt (fun v => m v - m x) x)
  replace hmδ : ∀ v, |v - x| < δ0 → |m v - m x| ≤ 1 := fun v hv => by simpa using hmδ v hv
  obtain ⟨δf, hδf, hfδ⟩ := ka_local_bound hfc
  set δ := min (δ0 / 2) δf with hδdef
  have hδ : 0 < δ := lt_min (by positivity) hδf
  set S := Set.Icc (x - δ) (x + δ) with hS
  set mT : ℝ → ℝ := Set.indicator S fun v => m v - m x with hmT
  have hmTm : Measurable mT := (hm.sub_const _).indicator measurableSet_Icc
  have hmTb : ∀ v, |mT v| ≤ 1 := fun v => by
    by_cases hv : v ∈ S
    · rw [hmT, Set.indicator_of_mem hv]
      exact hmδ v (by
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, min_le_left (δ0 / 2) δf])
    · rw [hmT, Set.indicator_of_notMem hv, abs_zero]; exact zero_le_one
  have hmTeq : ∀ v, |v - x| ≤ δ → mT v = m v - m x := fun v hv => by
    rw [hmT, Set.indicator_of_mem (show v ∈ S from ⟨by linarith [neg_abs_le (v - x)],
      by linarith [le_abs_self (v - x)]⟩)]
  have hnear : mT =ᶠ[𝓝 x] fun v => m v - m x := by
    filter_upwards [Ioo_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith)]
      with v hv
    exact hmTeq v (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hmTc : ContinuousAt mT x := (continuousAt_congr hnear).2 (hmc.sub continuousAt_const)
  have hmTx : mT x = 0 := by rw [hmTeq x (by simp [hδ.le]), sub_self]
  -- the kernel window eventually lies inside `[x − δ, x + δ]`
  have hwin : ∀ᶠ n in atTop, hs n * (a + 1) < δ := by
    have := hb.to_zero.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (a + 1) by
      have := hK.a_nonneg; positivity))
    filter_upwards [this] with n hn
    rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at hn
  have hKwin : ∀ n, hs n * (a + 1) < δ → ∀ v, K ((v - x) / hs n) * (mT v - hs n ^ 2 * B) =
      K ((v - x) / hs n) * (m v - m x - hs n ^ 2 * B) := fun n hn v => by
    by_cases hv : |v - x| ≤ δ
    · rw [hmTeq v hv]
    · rw [hK.supp, zero_mul, zero_mul]
      have hp := hb.pos n
      rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
      nlinarith [hK.a_nonneg, not_le.1 hv]
  -- the array
  set g : ℕ → ℝ → ℝ := fun n v =>
    (n / √(n * hs n)) * K ((v - x) / hs n) * (mT v - hs n ^ 2 * B) with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (measurable_const.mul (hK.meas.comp ((measurable_id.sub_const x).div_const _))).mul
      (hmTm.sub measurable_const)
  have hX := hM.xSample
  have hlaw : P.map ((fun i ω => (Z i ω).1) 0) = _ := hM.density
  have hL2 : ∀ n, MemLp (fun ω => g n ((Z 0 ω).1)) 2 P := fun n => by
    refine MemLp.of_bound ((hgm n).comp (hX.measurable 0)).aestronglyMeasurable
      (|n / √(n * hs n)| * CK * (1 + hs n ^ 2 * |B|)) (Eventually.of_forall fun ω => ?_)
    simp only [hgdef, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _)) ?_ (abs_nonneg _)
      (by positivity)
    calc |mT _ - hs n ^ 2 * B| ≤ |mT _| + |hs n ^ 2 * B| := abs_sub _ _
      _ ≤ 1 + hs n ^ 2 * |B| := by
        rw [abs_mul (hs n ^ 2) B, abs_of_nonneg (sq_nonneg (hs n))]; linarith [hmTb (Z 0 ω).1]
  have hseq := ka_tendsto_nhdsGT hb.pos hb.to_zero
  -- mean: `E gₙ = √(nh) A(h)` with `A(h)/h² → 0`
  set A : ℝ → ℝ := fun h => ∫ u, K u * ((mT (x + h * u) - h ^ 2 * B) * f (x + h * u)) with hA
  have hAmean : ∀ n, 0 < n → ∫ ω, g n ((Z 0 ω).1) ∂P = √(n * hs n) * A (hs n) := fun n hn => by
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hkm := ka_kernel_mean (hX.measurable 0) hM.f_meas hM.f_nonneg hlaw hK.meas
      (hmTm.sub (measurable_const (a := hs n ^ 2 * B))) x hp
    have e : ∀ ω, g n ((Z 0 ω).1) = (n / √(n * hs n) * hs n) *
        ((hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) * (mT (Z 0 ω).1 - hs n ^ 2 * B)) := fun ω => by
      simp only [hgdef]; field_simp
    have hkm' : ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) * (mT (Z 0 ω).1 - hs n ^ 2 * B) ∂P =
        A (hs n) := hkm
    have hsp : 0 < √(n * hs n) := Real.sqrt_pos.2 hnh
    simp only [e, integral_const_mul]
    rw [hkm']
    congr 1
    rw [div_mul_eq_mul_div, div_eq_iff hsp.ne', Real.mul_self_sqrt hnh.le]
  have hJ : Tendsto (fun h => ∫ u, K u * f (x + h * u)) (𝓝[>] 0) (𝓝 (f x)) := by
    have := ka_approx hK.isKernel.integrable hK.a_nonneg hK.supp hM.f_meas hfc hδf hfδ
    rwa [hK.isKernel.integral_one, one_mul] at this
  have hI := bias_integral hKn hK.meas hK.a_nonneg hK.supp hm hM.f_meas hd hd2 hf1
  have hAh : Tendsto (fun h => A h / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : m₂ / 2 * f x + m' x * f₁ = f x * B := bias_integral_eq_B hfx.ne'
    have hlim := hI.add ((hJ.const_mul B).const_sub (f x * B))
    rw [show (0 : ℝ) + (f x * B - B * f x) = 0 by ring] at hlim
    refine hlim.congr' ?_
    have hpos : (0 : ℝ) < δ / (a + 1) := by have := hK.a_nonneg; positivity
    filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
    have hh0 : 0 < h := hh.1
    have hhw : h * (a + 1) < δ := by
      have := hh.2; rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at this
    have hgb : ∀ v, |v - x| < δ → |(m v - m x) * f v| ≤ 1 * (|f x| + 1) := fun v hv => by
      rw [abs_mul]
      exact mul_le_mul (hmδ v (by linarith [min_le_left (δ0 / 2) δf]))
        (hfδ v (hv.trans_le (min_le_right _ _))) (abs_nonneg _) zero_le_one
    have hi1 : Integrable fun u => K u * ((m (x + h * u) - m x) * f (x + h * u)) :=
      norm_local_integrable hK.meas hKb hK.a_nonneg hK.supp
      ((hm.sub_const (m x)).mul hM.f_meas) hgb hh0 hhw
    have hi2 := norm_local_integrable hK.meas hKb hK.a_nonneg hK.supp hM.f_meas
      (fun v hv => hfδ v (hv.trans_le (min_le_right _ _))) hh0 hhw
    have hAeq : A h = (∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) -
        h ^ 2 * B * ∫ u, K u * f (x + h * u) := by
      rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul (h ^ 2 * B))]
      change (∫ u, K u * ((mT (x + h * u) - h ^ 2 * B) * f (x + h * u))) = _
      congr 1; funext u
      by_cases hu : a < |u|
      · rw [hK.supp u hu]; ring
      · have : |x + h * u - x| ≤ δ := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]
          nlinarith [not_lt.1 hu, abs_nonneg u]
        rw [hmTeq _ this]; ring
    rw [hAeq, hc]
    generalize (∫ u, K u * ((m (x + h * u) - m x) * f (x + h * u))) = I
    generalize (∫ u, K u * f (x + h * u)) = J
    have hh2 : h ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hmean : Tendsto (fun n => ∫ ω, g n ((Z 0 ω).1) ∂P) atTop (𝓝 0) := by
    have hAn := hAh.comp hseq
    have hb5 : ∀ n : ℕ, (n : ℝ) * hs n ^ 5 ≤ C5 →
        |√(n * hs n) * A (hs n)| ≤ √C5 * |(A ∘ hs) n / hs n ^ 2| := fun n h5 => by
      have hp := hb.pos n
      have e : √(n * hs n) * A (hs n) = √(n * hs n ^ 5) * (A (hs n) / hs n ^ 2) := by
        rw [show (n : ℝ) * hs n ^ 5 = (n * hs n) * (hs n ^ 2) ^ 2 by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ n * hs n) ((hs n ^ 2) ^ 2),
          Real.sqrt_sq (by positivity)]
        field_simp
      rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h5) (abs_nonneg _)
    have hz : Tendsto (fun n : ℕ => √C5 * |(A ∘ hs) n / hs n ^ 2|) atTop (𝓝 0) := by
      have := (hAn.abs.const_mul (√C5))
      simpa using this
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_gt_atTop 0, hnh5] with n hn h5
    rw [hAmean n hn, Real.norm_eq_abs]
    exact hb5 n h5
  -- second moment: `E gₙ²/n = ∫ K²(mT(x + hu) − h²B)²f(x + hu)du → 0`
  have hA2 : Tendsto (fun h => ∫ u, K u ^ 2 * ((mT (x + h * u) - h ^ 2 * B) ^ 2 * f (x + h * u)))
      (𝓝[>] 0) (𝓝 0) := by
    have hK2 : Integrable fun u => K u ^ 2 := hK.isKernel.integrable_sq
    suffices hlim0 : Tendsto (fun h => ∫ u, K u ^ 2 * ((mT (x + h * u) - h ^ 2 * B) ^ 2 *
        f (x + h * u))) (𝓝[>] 0) (𝓝 (∫ u, K u ^ 2 * ((0 : ℝ) * f x))) by simpa using hlim0
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => K u ^ 2 * ((1 + |B|) ^ 2 * (|f x| + 1))) ?_ ?_ (hK2.mul_const _) ?_
    · exact Eventually.of_forall fun h => ((hK.meas.pow_const 2).mul
        (((hmTm.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
          measurable_const).pow_const 2 |>.mul (hM.f_meas.comp (measurable_const.add
            (measurable_const.mul measurable_id))))).aestronglyMeasurable
    · have hpos : (0 : ℝ) < min 1 (δ / (a + 1)) := lt_min one_pos (by
        have := hK.a_nonneg; positivity)
      filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
      refine Eventually.of_forall fun u => ?_
      have hh0 : 0 < h := hh.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      by_cases hu : a < |u|
      · rw [hK.supp u hu]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hhu : |x + h * u - x| < δ := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hh0]
          have h2 := hh.2.trans_le (min_le_right _ _)
          rw [lt_div_iff₀ (by linarith [hK.a_nonneg])] at h2
          nlinarith [not_lt.1 hu, abs_nonneg u]
        have hh1 : h ≤ 1 := (hh.2.trans_le (min_le_left _ _)).le
        rw [abs_mul, abs_pow]
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
          (hfδ _ (hhu.trans_le (min_le_right _ _))) (abs_nonneg _) (by positivity)
        calc |mT (x + h * u) - h ^ 2 * B| ≤ |mT (x + h * u)| + |h ^ 2 * B| := abs_sub _ _
          _ ≤ 1 + |B| := by
            rw [abs_mul (h ^ 2) B, abs_of_nonneg (sq_nonneg h)]
            have : h ^ 2 ≤ 1 := by nlinarith
            nlinarith [hmTb (x + h * u), abs_nonneg B]
    · refine Eventually.of_forall fun u => ?_
      have hxu : Tendsto (fun h : ℝ => x + h * u) (𝓝[>] 0) (𝓝 x) := by
        have h1 : Tendsto (fun h : ℝ => x + h * u) (𝓝 0) (𝓝 (x + 0 * u)) :=
          tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
        simpa using h1.mono_left nhdsWithin_le_nhds
      have hh2 : Tendsto (fun h : ℝ => h ^ 2 * B) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun h : ℝ => h ^ 2 * B) (𝓝 0) (𝓝 (0 ^ 2 * B)) :=
          (tendsto_id.pow 2).mul_const B
        simpa using this.mono_left nhdsWithin_le_nhds
      have h1 := ((hmTc.tendsto.comp hxu).sub hh2).pow 2
      rw [hmTx, sub_zero] at h1
      have := tendsto_const_nhds (x := K u ^ 2) |>.mul (h1.mul (hfc.tendsto.comp hxu))
      simpa using this
  have hsq : Tendsto (fun n : ℕ => (∫ ω, g n ((Z 0 ω).1) ^ 2 ∂P) / n) atTop (𝓝 0) := by
    refine (hA2.comp hseq).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := hb.pos n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hnh : (0 : ℝ) < n * hs n := mul_pos hn' hp
    have hkm := ka_kernel_mean (hX.measurable 0) hM.f_meas hM.f_nonneg hlaw (hK.meas.pow_const 2)
      ((hmTm.sub (measurable_const (a := hs n ^ 2 * B))).pow_const 2) x hp
    have hsq : √(n * hs n) ^ 2 = n * hs n := Real.sq_sqrt hnh.le
    have e : ∀ ω, g n ((Z 0 ω).1) ^ 2 = (n / √(n * hs n)) ^ 2 * hs n *
        ((hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 * (mT (Z 0 ω).1 - hs n ^ 2 * B) ^ 2) :=
      fun ω => by simp only [hgdef]; field_simp
    have hkm' : ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 *
        (mT (Z 0 ω).1 - hs n ^ 2 * B) ^ 2 ∂P = ∫ u, K u ^ 2 *
          ((mT (x + hs n * u) - hs n ^ 2 * B) ^ 2 * f (x + hs n * u)) := hkm
    simp only [Function.comp_apply, e, integral_const_mul]
    rw [hkm', div_pow, hsq]
    field_simp
  have h := ka_wlln hM.xSample hgm hL2 hmean hsq
  refine TendstoInMeasure.congr' ?_ (EventuallyEq.refl _ _) h
  filter_upwards [hwin, eventually_gt_atTop 0] with n hn hn0
  refine Eventually.of_forall fun ω => ?_
  have hp := hb.pos n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnh : (0 : ℝ) < n * hs n := mul_pos hn' hp
  simp only [hgdef, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hKwin n hn ((Z i ω).1)
  rw [mul_assoc (_ / _), this]
  field_simp

/-- The Lindeberg truncation bound used on p. 704: `1{ε ≤ |y|}y² ≤ ε^{2−r}|y|^r` for `r > 2`. -/
theorem norm_lind_ineq {ε r : ℝ} (hε : 0 < ε) (hr : 2 < r) (y : ℝ) :
    {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) y ≤ ε ^ (2 - r) * |y| ^ r := by
  by_cases hy : ε ≤ |y|
  · rw [Set.indicator_of_mem (show y ∈ {z : ℝ | ε ≤ |z|} from hy)]
    have hy0 : 0 < |y| := hε.trans_le hy
    have h1 : |y| ^ (2 - r) ≤ ε ^ (2 - r) := Real.rpow_le_rpow_of_nonpos hε hy (by linarith)
    have h2 : y ^ 2 = |y| ^ r * |y| ^ (2 - r) := by
      rw [← Real.rpow_add hy0, show r + (2 - r) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs]
    rw [h2, mul_comm (ε ^ (2 - r))]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [Set.indicator_of_notMem (show y ∉ {z : ℝ | ε ≤ |z|} from hy)]
    exact mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The CLT step of the proof of Theorem 19.9 (pp. 703–704): under (19.14),
`√(nh)ĝ(x) = Σ_{i<n} (nh)^{−1/2}K((Xᵢ − x)/h)eᵢ →d N(0, R_Kσ²(x)f(x))`, by F4's Lindeberg–Feller
theorem (the book's Theorem 6.4). -/
theorem norm_clt {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) {hs : ℕ → ℝ} (hb : IsBandwidth hs) {x : ℝ}
    (hfc : ContinuousAt f x) (hσc : ContinuousAt σ2 x) {r σb : ℝ}
    (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => ∑ k : Fin n,
      (√(n * hs n))⁻¹ * (K (((Z k ω).1 - x) / hs n) * (Z k ω).2)) atTop id (fun _ => P)
      (gaussianReal 0 (roughness K * σ2 x * f x).toNNReal) := by
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hKb 0)
  have hr := hmb.r_gt
  obtain ⟨δm, hδm, hmom⟩ := hmb.bound
  set c : ℕ → ℝ := fun n => (√(n * hs n))⁻¹ with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => inv_nonneg.2 (Real.sqrt_nonneg _)
  set φ : ℕ → ℝ × ℝ → ℝ := fun n z => c n * (K ((z.1 - x) / hs n) * z.2) with hφ
  have hKx : ∀ n, Measurable fun v : ℝ => K ((v - x) / hs n) := fun n =>
    hK.meas.comp ((measurable_id.sub_const x).div_const _)
  have hφm : ∀ n, Measurable (φ n) := fun n =>
    measurable_const.mul (((hKx n).comp measurable_fst).mul measurable_snd)
  have hid : ∀ n (k : ℕ), IdentDistrib (fun ω => φ n (Z k ω)) (fun ω => φ n (Z 0 ω)) P P :=
    fun n k => (hM.sample.identDistrib k).comp (hφm n)
  have hL20 : ∀ n, MemLp (fun ω => φ n (Z 0 ω)) 2 P := fun n => by
    refine (hM.err_sq.const_mul (c n * CK)).of_le
      ((hφm n).comp (hM.sample.measurable 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hφ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n),
      abs_of_nonneg (mul_nonneg (hc0 n) hCK0)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKb _) (hc0 n)) (abs_nonneg _)
  have hL2 : ∀ n (k : ℕ), MemLp (fun ω => φ n (Z k ω)) 2 P := fun n k =>
    (hid n k).memLp_iff.2 (hL20 n)
  have hmean0 : ∀ n, ∫ ω, φ n (Z 0 ω) ∂P = 0 := fun n => by
    simp only [hφ]
    rw [integral_const_mul]
    have := hM.cond_mean _ (hKx n) ⟨CK, fun v => hKb _⟩
    rw [this, mul_zero]
  have hseq := ka_tendsto_nhdsGT hb.pos hb.to_zero
  refine lindeberg_clt (P := fun _ => P) (X := fun n (k : Fin n) ω => φ n (Z k ω))
    (fun n k => (hφm n).comp (hM.sample.measurable k)) (fun n => ?_) (fun n k => hL2 n k)
    (fun n k => by rw [(hid n k).integral_eq]; exact hmean0 n) ?_ ?_
  · exact (hM.sample.indep.precomp (g := fun k : Fin n => (k : ℕ)) Fin.val_injective).comp
      (fun _ => φ n) (fun _ => hφm n)
  · -- the variance condition
    have hLi2 : Integrable fun u => K u ^ 2 := hK.isKernel.integrable_sq
    obtain ⟨δ, hδ, hσf⟩ := ka_local_bound (hσc.mul hfc)
    have hlim := (ka_approx hLi2 hK.a_nonneg (fun u hu => by rw [hK.supp u hu]; ring)
      (hM.σ2_meas.mul hM.f_meas) (hσc.mul hfc) hδ hσf).comp hseq
    have hR : 0 ≤ roughness K * σ2 x * f x ∨ roughness K * σ2 x * f x < 0 := le_or_gt 0 _
    have hval : (∫ u, K u ^ 2) * ((σ2 * f) x) = roughness K * σ2 x * f x := by
      rw [roughness, Pi.mul_apply]; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hc2 : c n ^ 2 = (n * hs n)⁻¹ := by
      rw [hc, inv_pow, Real.sq_sqrt hnh.le]
    have hterm : ∀ k : Fin n, ∫ ω, φ n (Z k ω) ^ 2 ∂P = ∫ ω, φ n (Z 0 ω) ^ 2 ∂P := fun k =>
      ((hid n k).comp (measurable_id.pow_const 2)).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcv := hM.cond_var (fun v => K ((v - x) / hs n) ^ 2) ((hKx n).pow_const 2)
      ⟨CK ^ 2, fun v => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb _) 2⟩
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      (hK.meas.pow_const 2) hM.σ2_meas x hp
    have e1 : ∀ ω, φ n (Z 0 ω) ^ 2 = c n ^ 2 * (K (((Z 0 ω).1 - x) / hs n) ^ 2 * (Z 0 ω).2 ^ 2) :=
      fun ω => by simp only [hφ]; ring
    have e2 : ∫ ω, K (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P =
        hs n * ∫ ω, (hs n)⁻¹ * K (((Z 0 ω).1 - x) / hs n) ^ 2 * σ2 (Z 0 ω).1 ∂P := by
      rw [← integral_const_mul]; congr 1; funext ω; field_simp
    simp only [Function.comp_apply, e1, integral_const_mul]
    rw [hcv, e2, hkm, hc2]
    simp only [Pi.mul_apply]
    field_simp
  · -- the Lindeberg condition, from (19.14)
    intro ε hε
    have hKr : Measurable fun u => K u ^ r := hK.meas.pow_const r
    have hKrb : ∀ u, |K u ^ r| ≤ CK ^ r := fun u => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hK.isKernel.nonneg u) _)]
      exact Real.rpow_le_rpow (hK.isKernel.nonneg u) (hCK u) (by linarith)
    have hKrs : ∀ u, a < |u| → K u ^ r = 0 := fun u hu => by
      rw [hK.supp u hu, Real.zero_rpow (by linarith)]
    have hKri := ka_integrable_of_bdd hKr hKrb hKrs
    obtain ⟨δf, hδf, hfδ⟩ := ka_local_bound hfc
    have hJ := (ka_approx hKri hK.a_nonneg hKrs hM.f_meas hfc hδf hfδ).comp hseq
    -- the bound `(nh)^{1 − r/2} · ε^{2−r} σ̄ J(h) → 0`
    have hpow : Tendsto (fun n : ℕ => ((n : ℝ) * hs n) ^ (-(r / 2 - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp hb.nh_top
    have hbound := (hpow.mul ((hJ.const_mul (σb * ε ^ (2 - r)))))
    rw [zero_mul] at hbound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun z _ => sq_nonneg z) _) ?_
    have hwin : ∀ᶠ n in atTop, hs n * (a + 1) < δm := by
      have := hb.to_zero.eventually (gt_mem_nhds (show (0 : ℝ) < δm / (a + 1) by
        have := hK.a_nonneg; positivity))
      filter_upwards [this] with n hn
      rwa [lt_div_iff₀ (by linarith [hK.a_nonneg])] at hn
    filter_upwards [hwin, eventually_gt_atTop 0] with n hn hn0
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn0) hp
    -- the test function `ψ(v) = K((v − x)/h)^r`, supported in `|v − x| < δm`
    set ψ : ℝ → ℝ := fun v => K ((v - x) / hs n) ^ r with hψ
    have hψm : Measurable ψ := hKr.comp ((measurable_id.sub_const x).div_const _)
    have hψ0 : ∀ v, 0 ≤ ψ v := fun v => Real.rpow_nonneg (hK.isKernel.nonneg _) _
    have hψb : ∃ C, ∀ v, ψ v ≤ C := ⟨CK ^ r, fun v => (le_abs_self _).trans (hKrb _)⟩
    have hψs : ∀ v, δm ≤ |v - x| → ψ v = 0 := fun v hv => by
      refine hKrs _ ?_
      rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp]
      nlinarith [hK.a_nonneg]
    obtain ⟨hint, hle⟩ := hmom ψ hψm hψ0 hψb hψs
    have hterm : ∀ k : Fin n, ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z k ω)) ∂P
        = ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ∂P := fun k =>
      ((hid n k).comp ((measurable_id.pow_const 2).indicator
        (measurableSet_le measurable_const continuous_abs.measurable))).integral_eq
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- pointwise bound and integration
    have hpt : ∀ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ≤
        ε ^ (2 - r) * (c n ^ r * (ψ (Z 0 ω).1 * |(Z 0 ω).2| ^ r)) := fun ω => by
      refine (norm_lind_ineq hε hr _).trans (le_of_eq ?_)
      simp only [hφ, hψ, abs_mul, abs_of_nonneg (hc0 n),
        abs_of_nonneg (hK.isKernel.nonneg _)]
      rw [Real.mul_rpow (hc0 n) (mul_nonneg (hK.isKernel.nonneg _) (abs_nonneg _)),
        Real.mul_rpow (hK.isKernel.nonneg _) (abs_nonneg _)]
    have hLint : Integrable (fun ω => {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2)
        (φ n (Z 0 ω))) P := by
      refine (hL20 n).integrable_sq.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (((measurable_id.pow_const 2).indicator (measurableSet_le measurable_const
          continuous_abs.measurable)).comp
            ((hφm n).comp (hM.sample.measurable 0))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => sq_nonneg z) _)]
        by_cases h : φ n (Z 0 ω) ∈ {z : ℝ | ε ≤ |z|}
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
    have hint2 := (hint.const_mul (c n ^ r)).const_mul (ε ^ (2 - r))
    have hmono := integral_mono hLint hint2 hpt
    rw [integral_const_mul, integral_const_mul] at hmono
    have hkm := ka_kernel_mean (hM.sample.measurable 0 |>.fst) hM.f_meas hM.f_nonneg hM.density
      hKr (measurable_const (a := (1 : ℝ))) x hp
    have hEψ : ∫ ω, ψ (Z 0 ω).1 ∂P = hs n * ∫ u, K u ^ r * (1 * f (x + hs n * u)) := by
      rw [← hkm, ← integral_const_mul]; congr 1; funext ω; simp only [hψ]; field_simp
    have hcr : (n : ℝ) * c n ^ r * hs n = ((n : ℝ) * hs n) ^ (-(r / 2 - 1)) := by
      change (n : ℝ) * ((√(n * hs n))⁻¹) ^ r * hs n = _
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (Real.rpow_nonneg hnh.le _),
        ← Real.rpow_mul hnh.le, ← Real.rpow_neg hnh.le]
      rw [show (n : ℝ) * ((n * hs n) ^ (-(1 / 2 * r))) * hs n =
        (n * hs n) ^ (1 : ℝ) * (n * hs n) ^ (-(1 / 2 * r)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hnh]
      congr 1; ring
    have hσb0 : 0 ≤ σb * ∫ ω, ψ (Z 0 ω).1 ∂P := (integral_nonneg fun ω =>
      mul_nonneg (hψ0 _) (Real.rpow_nonneg (abs_nonneg _) _)).trans hle
    calc (n : ℝ) * ∫ ω, {z : ℝ | ε ≤ |z|}.indicator (fun z => z ^ 2) (φ n (Z 0 ω)) ∂P
        ≤ n * (ε ^ (2 - r) * (c n ^ r * (σb * ∫ ω, ψ (Z 0 ω).1 ∂P))) := by
          refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle
            (Real.rpow_nonneg (hc0 n) _)) (Real.rpow_nonneg hε.le _)
      _ = ((n : ℝ) * hs n) ^ (-(r / 2 - 1)) * (σb * ε ^ (2 - r) *
          ((fun h => ∫ u, K u ^ r * f (x + h * u)) ∘ hs) n) := by
          rw [hEψ, ← hcr]
          simp only [Function.comp_apply, one_mul]
          ring

/-- The NW estimator from the first `n` observations is measurable. -/
theorem nwSample_measurable {Z : ℕ → Ω → ℝ × ℝ} (hZ : ∀ i, Measurable (Z i)) {K : ℝ → ℝ}
    (hK : Measurable K) {m : ℝ → ℝ} (hm : Measurable m) (x : ℝ) (hs : ℕ → ℝ) (n : ℕ) :
    Measurable (nwSample K Z m x hs n) := by
  unfold nwSample nw
  refine (Finset.measurable_sum _ fun i _ => ?_).div (Finset.measurable_sum _ fun i _ => ?_)
  · exact (hK.comp (((hZ i).fst.sub_const x).div_const _)).mul
      ((hm.comp (hZ i).fst).add (hZ i).snd)
  · exact hK.comp (((hZ i).fst.sub_const x).div_const _)

omit [IsProbabilityMeasure P] in
/-- Two sequences that agree wherever `Fₙ ≠ 0`, with `Fₙ →p c ≠ 0`, differ by `o_p(1)`. -/
theorem norm_eq_off_null {T V F : ℕ → Ω → ℝ} {c : ℝ}
    (hF : TendstoInMeasure P F atTop (fun _ => c)) (hc : c ≠ 0)
    (hTV : ∀ᶠ n in atTop, ∀ ω, F n ω ≠ 0 → T n ω = V n ω) :
    TendstoInMeasure P (T - V) atTop 0 := by
  rw [tendstoInMeasure_iff_dist] at hF ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hF |c| (abs_pos.2 hc))
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [hTV] with n hn
  refine measure_mono fun ω hω => ?_
  by_cases h : F n ω = 0
  · change |c| ≤ dist (F n ω) c
    rw [h, dist_comm, dist_zero_right, Real.norm_eq_abs]
  · exfalso
    have hω' : ε ≤ dist ((T - V) n ω) ((0 : Ω → ℝ) ω) := hω
    rw [Pi.sub_apply, Pi.sub_apply, hn ω h, sub_self, Pi.zero_apply, dist_self] at hω'
    linarith

/-- **Theorem 19.9** (Hansen, p. 688), Nadaraya–Watson part: under the model, a normalized
kernel with bounded support, `hₙ → 0`, `nhₙ → ∞`, `nhₙ⁵ = O(1)` (19.15), the conditional moment
bound (19.14), `m` differentiable near `x` with `m'` differentiable at `x`, `f` differentiable
at `x` with `f(x) > 0`, and `σ²` continuous at `x`,
`√(nh)(m̂_nw(x) − m(x) − h²B_nw(x)) →d N(0, R_Kσ²(x)/f(x))`. -/
theorem theorem_19_9 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    {C5 : ℝ} (hnh5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ C5) {m m' : ℝ → ℝ} (hm : Measurable m)
    {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v) (hd2 : HasDerivAt m' m₂ x)
    (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x) (hσc : ContinuousAt σ2 x) {r σb : ℝ}
    (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n * hs n) *
      (nwSample K Z m x hs n ω - m x - hs n ^ 2 * biasNW (m' x) m₂ (f x) f₁)) atTop id
      (fun _ => P) (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal) := by
  set B := biasNW (m' x) m₂ (f x) f₁ with hB
  have hfc : ContinuousAt f x := hf1.continuousAt
  obtain ⟨CK, hCK⟩ := hK.isKernel.bdd
  have hKb : ∀ u, |K u| ≤ CK := fun u => by rw [abs_of_nonneg (hK.isKernel.nonneg u)]; exact hCK u
  have hZm := hM.sample.measurable
  have hKx : ∀ n, Measurable fun v : ℝ => K ((v - x) / hs n) := fun n =>
    hK.meas.comp ((measurable_id.sub_const x).div_const _)
  have hS := norm_clt hM hK hb hfc hσc hmb
  have hD := norm_bias_step hM hK hKn hb hnh5 hm hd hd2 hf1 hfx
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k : Fin n,
    (√(n * hs n))⁻¹ * (K (((Z k ω).1 - x) / hs n) * (Z k ω).2) with hSdef
  set D : ℕ → Ω → ℝ := fun n ω => (√(n * hs n))⁻¹ * ∑ i ∈ range n,
    K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x - hs n ^ 2 * B) with hDdef
  have hDm : ∀ n, AEMeasurable (D n) P := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => ((hKx n).comp (hZm i).fst).mul
      (((hm.comp (hZm i).fst).sub_const _).sub_const _))).aemeasurable
  have hW := eq_2_1_7 hS hD hDm
  -- `f̂⁻¹ →p f(x)⁻¹`
  set F : ℕ → Ω → ℝ := fun n ω => (n * hs n)⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)
    with hFdef
  have hF : TendstoInMeasure P F atTop (fun _ => f x) :=
    ka_density_consistent hM.xSample hM.f_meas hM.f_nonneg hM.density hfc hK.meas hKb
      hK.a_nonneg hK.supp hK.isKernel.integral_one hb.pos hb.to_zero hb.nh_top
  have hFm : ∀ n, Measurable (F n) := fun n =>
    measurable_const.mul (Finset.measurable_sum _ fun i _ => (hKx n).comp (hZm i).fst)
  have hinv : TendstoInMeasure P (fun n ω => (F n ω)⁻¹) atTop (fun _ => (f x)⁻¹) := by
    have h1 := cmt_plim_div (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := (1 : ℝ)))) hF hfx.ne'
    simpa [one_div] using h1
  have hV := hW.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ => p.1 * p.2)
    continuous_mul hinv (fun n => ((hFm n).inv).aemeasurable)
  -- `T − V →p 0`
  have hTV : ∀ᶠ n in atTop, ∀ ω, F n ω ≠ 0 →
      √(n * hs n) * (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B) =
        (S n ω + D n ω) * (F n ω)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    intro ω hF0
    have hp := hb.pos n
    have hnh : (0 : ℝ) < n * hs n := mul_pos (by exact_mod_cast hn) hp
    have hsp : 0 < √(n * hs n) := Real.sqrt_pos.2 hnh
    have hsq : √(n * hs n) * √(n * hs n) = n * hs n := Real.mul_self_sqrt hnh.le
    rw [cons_nw_decomp K Z m x hs n hp ω]
    have eS : S n ω = (√(n * hs n))⁻¹ * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2 :=
      by simp only [hSdef]; rw [Fin.sum_univ_eq_sum_range (fun i => (√(n * hs n))⁻¹ *
        (K (((Z i ω).1 - x) / hs n) * (Z i ω).2)), Finset.mul_sum]
    have eD : D n ω = (√(n * hs n))⁻¹ * ((∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) *
        (m (Z i ω).1 - m x)) - hs n ^ 2 * B * ∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) := by
      simp only [hDdef]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eS, eD]
    simp only [hFdef] at hF0 ⊢
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n)) = S1 at hF0 ⊢
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (m (Z i ω).1 - m x)) = S2
    generalize (∑ i ∈ range n, K (((Z i ω).1 - x) / hs n) * (Z i ω).2) = S3
    have hS1 : S1 ≠ 0 := fun h => hF0 (by rw [h, mul_zero])
    field_simp
    rw [Real.sq_sqrt hnh.le]
    ring
  have hdiff := norm_eq_off_null hF hfx.ne' (T := fun n ω => √(n * hs n) *
      (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B))
    (V := fun n ω => (S n ω + D n ω) * (F n ω)⁻¹) hTV
  have hT := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hV hdiff (fun n =>
    (measurable_const.mul (((nwSample_measurable hZm hK.meas hm x hs n).sub_const _).sub_const
      _)).aemeasurable)
  -- identify the limit law
  have hlaw : (gaussianReal 0 (roughness K * σ2 x * f x).toNNReal).map (fun z => z * (f x)⁻¹) =
      (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal).map id := by
    rw [Measure.map_id, gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    rw [show roughness K * σ2 x / f x = (f x)⁻¹ ^ 2 * (roughness K * σ2 x * f x) by
      field_simp, Real.toNNReal_mul (sq_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
  refine ⟨hT.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert hT.tendsto using 3
  congr 1
  exact Subtype.ext hlaw.symm

/-- **Theorem 19.10** (Hansen, p. 689), Nadaraya–Watson part: under the conditions of
Theorem 19.9 and the undersmoothing condition `nhₙ⁵ → 0`,
`√(nh)(m̂_nw(x) − m(x)) →d N(0, R_Kσ²(x)/f(x))`. -/
theorem theorem_19_10 {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ} (hM : NPModel P Z f σ2) {K : ℝ → ℝ}
    {a : ℝ} (hK : IsBSKernel K a) (hKn : IsNormalizedKernel K) {hs : ℕ → ℝ} (hb : IsBandwidth hs)
    (hus : Tendsto (fun n : ℕ => (n : ℝ) * hs n ^ 5) atTop (𝓝 0)) {m m' : ℝ → ℝ}
    (hm : Measurable m) {x m₂ f₁ : ℝ} (hd : ∀ᶠ v in 𝓝 x, HasDerivAt m (m' v) v)
    (hd2 : HasDerivAt m' m₂ x) (hf1 : HasDerivAt f f₁ x) (hfx : 0 < f x)
    (hσc : ContinuousAt σ2 x) {r σb : ℝ} (hmb : CondMomentBound P Z x r σb) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x))
      atTop id (fun _ => P) (gaussianReal 0 (roughness K * σ2 x / f x).toNNReal) := by
  have hC5 : ∀ᶠ n : ℕ in atTop, (n : ℝ) * hs n ^ 5 ≤ 1 :=
    (hus.eventually (gt_mem_nhds one_pos)).mono fun n hn => hn.le
  have h9 := theorem_19_9 hM hK hKn hb hC5 hm hd hd2 hf1 hfx hσc hmb
  set B := biasNW (m' x) m₂ (f x) f₁
  -- the bias term `√(nh)h²B = √(nh⁵)B → 0`
  have hbias : Tendsto (fun n : ℕ => √(n * hs n) * (hs n ^ 2 * B)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => √((n : ℝ) * hs n ^ 5) * B) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hus).mul_const B
      simpa using this
    refine h1.congr fun n => ?_
    have hp := hb.pos n
    rw [show (n : ℝ) * hs n ^ 5 = (n * hs n) * (hs n ^ 2) ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
    · ring
  have hY := modes_tendstoInMeasure_of_tendsto_const (P := P) hbias
  have h := eq_2_1_7 h9 hY (fun n => aemeasurable_const)
  have e : (fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x)) =
      fun (n : ℕ) ω => √(n * hs n) * (nwSample K Z m x hs n ω - m x - hs n ^ 2 * B) +
        √(n * hs n) * (hs n ^ 2 * B) := by
    funext n ω; ring
  rw [e]
  exact h

end Hansen.NonparametricRegression

set_option linter.style.longLine false
#print axioms Hansen.NonparametricRegression.IsKernel
#print axioms Hansen.NonparametricRegression.IsKernel.mk
#print axioms Hansen.NonparametricRegression.IsKernel.nonneg
#print axioms Hansen.NonparametricRegression.IsKernel.bdd
#print axioms Hansen.NonparametricRegression.IsKernel.symm
#print axioms Hansen.NonparametricRegression.IsKernel.integral_one
#print axioms Hansen.NonparametricRegression.IsKernel.moments
#print axioms Hansen.NonparametricRegression.kernMoment
#print axioms Hansen.NonparametricRegression.roughness
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.mk
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.isKernel
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.var_one
#print axioms Hansen.NonparametricRegression.IsKernel.integrable
#print axioms Hansen.NonparametricRegression.IsKernel.aesm
#print axioms Hansen.NonparametricRegression.IsKernel.integrable_pow
#print axioms Hansen.NonparametricRegression.IsKernel.integrable_sq
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.nonneg
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.integral_one
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.integrable
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.integrable_pow
#print axioms Hansen.NonparametricRegression.IsNormalizedKernel.integrable_sq
#print axioms Hansen.NonparametricRegression.kern_roughness_le
#print axioms Hansen.NonparametricRegression.kern_odd_moment
#print axioms Hansen.NonparametricRegression.kern_moment_one
#print axioms Hansen.NonparametricRegression.kern_moment_three
#print axioms Hansen.NonparametricRegression.kern_var_nonneg
#print axioms Hansen.NonparametricRegression.kern_roughness_pos
#print axioms Hansen.NonparametricRegression.kern_var_pos
#print axioms Hansen.NonparametricRegression.kernRescale
#print axioms Hansen.NonparametricRegression.kern_rescale_isKernel
#print axioms Hansen.NonparametricRegression.kern_rescale_var
#print axioms Hansen.NonparametricRegression.kern_rescale_roughness
#print axioms Hansen.NonparametricRegression.kern_normalize
#print axioms Hansen.NonparametricRegression.kern_integral_indicator
#print axioms Hansen.NonparametricRegression.kern_indicator_mul
#print axioms Hansen.NonparametricRegression.kern_integrable_indicator
#print axioms Hansen.NonparametricRegression.kern_indicator_isKernel
#print axioms Hansen.NonparametricRegression.rectKernel
#print axioms Hansen.NonparametricRegression.gaussKernel
#print axioms Hansen.NonparametricRegression.epanKernel
#print axioms Hansen.NonparametricRegression.triKernel
#print axioms Hansen.NonparametricRegression.biweightKernel
#print axioms Hansen.NonparametricRegression.ktab_integral_pow
#print axioms Hansen.NonparametricRegression.ktab_integral_poly
#print axioms Hansen.NonparametricRegression.ktab_sqrt_sq
#print axioms Hansen.NonparametricRegression.rectKernel_isKernel
#print axioms Hansen.NonparametricRegression.rectKernel_isNormalizedKernel
#print axioms Hansen.NonparametricRegression.rectKernel_roughness
#print axioms Hansen.NonparametricRegression.epanKernel_isKernel
#print axioms Hansen.NonparametricRegression.epanKernel_isNormalizedKernel
#print axioms Hansen.NonparametricRegression.epanKernel_roughness
#print axioms Hansen.NonparametricRegression.biweightKernel_isKernel
#print axioms Hansen.NonparametricRegression.biweightKernel_isNormalizedKernel
#print axioms Hansen.NonparametricRegression.biweightKernel_roughness
#print axioms Hansen.NonparametricRegression.ktab_integral_abs
#print axioms Hansen.NonparametricRegression.ktab_integral_poly0
#print axioms Hansen.NonparametricRegression.triKernel_isKernel
#print axioms Hansen.NonparametricRegression.triKernel_isNormalizedKernel
#print axioms Hansen.NonparametricRegression.triKernel_roughness
#print axioms Hansen.NonparametricRegression.gaussKernel_apply
#print axioms Hansen.NonparametricRegression.gaussKernel_isKernel
#print axioms Hansen.NonparametricRegression.gaussKernel_isNormalizedKernel
#print axioms Hansen.NonparametricRegression.gaussKernel_roughness
#print axioms Hansen.NonparametricRegression.epanQuad
#print axioms Hansen.NonparametricRegression.epan_integrable_mul
#print axioms Hansen.NonparametricRegression.epan_abs_bdd
#print axioms Hansen.NonparametricRegression.epan_pointwise
#print axioms Hansen.NonparametricRegression.epan_quad_orth
#print axioms Hansen.NonparametricRegression.epan_cross_nonneg
#print axioms Hansen.NonparametricRegression.epan_roughness_add_le
#print axioms Hansen.NonparametricRegression.epan_roughness_le
#print axioms Hansen.NonparametricRegression.epan_roughness_le_scaled
#print axioms Hansen.NonparametricRegression.epan_rpow_two_fifths_bounds
#print axioms Hansen.NonparametricRegression.epan_efficiency_tri
#print axioms Hansen.NonparametricRegression.epan_efficiency_gauss
#print axioms Hansen.NonparametricRegression.epan_efficiency_rect
#print axioms Hansen.NonparametricRegression.aimse
#print axioms Hansen.NonparametricRegression.aimseD
#print axioms Hansen.NonparametricRegression.biasNW
#print axioms Hansen.NonparametricRegression.biasLL
#print axioms Hansen.NonparametricRegression.hOpt
#print axioms Hansen.NonparametricRegression.aimse_rpow_pow
#print axioms Hansen.NonparametricRegression.aimse_amgm
#print axioms Hansen.NonparametricRegression.aimseD_min
#print axioms Hansen.NonparametricRegression.theorem_19_3
#print axioms Hansen.NonparametricRegression.theorem_19_3_rate
#print axioms Hansen.NonparametricRegression.aimse_at_opt
#print axioms Hansen.NonparametricRegression.aimse_const_bounds
#print axioms Hansen.NonparametricRegression.theorem_19_4
#print axioms Hansen.NonparametricRegression.eq_19_7
#print axioms Hansen.NonparametricRegression.aimse_fifth_root_bounds
#print axioms Hansen.NonparametricRegression.aimse_footnote3_epan
#print axioms Hansen.NonparametricRegression.aimse_footnote3_gauss
#print axioms Hansen.NonparametricRegression.aimse_footnote3_tri
#print axioms Hansen.NonparametricRegression.aimse_footnote3_biweight
#print axioms Hansen.NonparametricRegression.aimse_footnote3_rect
#print axioms Hansen.NonparametricRegression.theorem_19_11
#print axioms Hansen.NonparametricRegression.theorem_19_11_rate
#print axioms Hansen.NonparametricRegression.binnedMean
#print axioms Hansen.NonparametricRegression.nw
#print axioms Hansen.NonparametricRegression.eq_19_1_nw
#print axioms Hansen.NonparametricRegression.nw_smul_kernel
#print axioms Hansen.NonparametricRegression.binned_eq_nw_rect
#print axioms Hansen.NonparametricRegression.nw_wls_decomp
#print axioms Hansen.NonparametricRegression.nw_wls
#print axioms Hansen.NonparametricRegression.wlsCoef
#print axioms Hansen.NonparametricRegression.wssr
#print axioms Hansen.NonparametricRegression.wls_min
#print axioms Hansen.NonparametricRegression.lpDesign
#print axioms Hansen.NonparametricRegression.lpCoef
#print axioms Hansen.NonparametricRegression.llEst
#print axioms Hansen.NonparametricRegression.lp_zero_eq_nw
#print axioms Hansen.NonparametricRegression.wls_reproduces
#print axioms Hansen.NonparametricRegression.ll_reproduces_line
#print axioms Hansen.NonparametricRegression.nw_tendsto_mean
#print axioms Hansen.NonparametricRegression.nw_eventually_eq_obs
#print axioms Hansen.NonparametricRegression.nw_eq_sum
#print axioms Hansen.NonparametricRegression.fs_mean_linear
#print axioms Hansen.NonparametricRegression.fs_cov_linear
#print axioms Hansen.NonparametricRegression.eq_19_3
#print axioms Hansen.NonparametricRegression.eq_19_4
#print axioms Hansen.NonparametricRegression.wlsMat
#print axioms Hansen.NonparametricRegression.wlsCoef_eq_mulVec
#print axioms Hansen.NonparametricRegression.wls_cond_mean
#print axioms Hansen.NonparametricRegression.wls_cond_cov
#print axioms Hansen.NonparametricRegression.wls_sandwich
#print axioms Hansen.NonparametricRegression.eq_19_18_posSemidef
#print axioms Hansen.NonparametricRegression.nwLoo
#print axioms Hansen.NonparametricRegression.looErr
#print axioms Hansen.NonparametricRegression.nwLoo_indep_obs
#print axioms Hansen.NonparametricRegression.looErr_decomp
#print axioms Hansen.NonparametricRegression.cvCrit
#print axioms Hansen.NonparametricRegression.sigma2Hat
#print axioms Hansen.NonparametricRegression.sigma2Hat_nonneg
#print axioms Hansen.NonparametricRegression.fHat
#print axioms Hansen.NonparametricRegression.fHat_nonneg
#print axioms Hansen.NonparametricRegression.imse
#print axioms Hansen.NonparametricRegression.cvGen
#print axioms Hansen.NonparametricRegression.cv_term
#print axioms Hansen.NonparametricRegression.theorem_19_7
#print axioms Hansen.NonparametricRegression.exercise_19_1_bias
#print axioms Hansen.NonparametricRegression.exercise_19_1_constants
#print axioms Hansen.NonparametricRegression.exercise_19_1
#print axioms Hansen.NonparametricRegression.exercise_19_2
#print axioms Hansen.NonparametricRegression.exercise_19_3
#print axioms Hansen.NonparametricRegression.exercise_19_4
#print axioms Hansen.NonparametricRegression.exercise_19_5
#print axioms Hansen.NonparametricRegression.exercise_19_6
#print axioms Hansen.NonparametricRegression.ka_wlln
#print axioms Hansen.NonparametricRegression.ka_integral_law
#print axioms Hansen.NonparametricRegression.ka_change_var
#print axioms Hansen.NonparametricRegression.ka_kernel_mean
#print axioms Hansen.NonparametricRegression.ka_approx
#print axioms Hansen.NonparametricRegression.ka_tendsto_nhdsGT
#print axioms Hansen.NonparametricRegression.ka_integrable_of_bdd
#print axioms Hansen.NonparametricRegression.ka_local_bound
#print axioms Hansen.NonparametricRegression.ka_consistent
#print axioms Hansen.NonparametricRegression.ka_density_consistent
#print axioms Hansen.NonparametricRegression.NPModel
#print axioms Hansen.NonparametricRegression.NPModel.mk
#print axioms Hansen.NonparametricRegression.NPModel.sample
#print axioms Hansen.NonparametricRegression.NPModel.f_meas
#print axioms Hansen.NonparametricRegression.NPModel.f_nonneg
#print axioms Hansen.NonparametricRegression.NPModel.density
#print axioms Hansen.NonparametricRegression.NPModel.err_sq
#print axioms Hansen.NonparametricRegression.NPModel.σ2_meas
#print axioms Hansen.NonparametricRegression.NPModel.cond_mean
#print axioms Hansen.NonparametricRegression.NPModel.cond_var
#print axioms Hansen.NonparametricRegression.IsBSKernel
#print axioms Hansen.NonparametricRegression.IsBSKernel.mk
#print axioms Hansen.NonparametricRegression.IsBSKernel.isKernel
#print axioms Hansen.NonparametricRegression.IsBSKernel.meas
#print axioms Hansen.NonparametricRegression.IsBSKernel.a_nonneg
#print axioms Hansen.NonparametricRegression.IsBSKernel.supp
#print axioms Hansen.NonparametricRegression.IsBandwidth
#print axioms Hansen.NonparametricRegression.IsBandwidth.mk
#print axioms Hansen.NonparametricRegression.IsBandwidth.pos
#print axioms Hansen.NonparametricRegression.IsBandwidth.to_zero
#print axioms Hansen.NonparametricRegression.IsBandwidth.nh_top
#print axioms Hansen.NonparametricRegression.NPModel.xSample
#print axioms Hansen.NonparametricRegression.epanKernel_isBSKernel
#print axioms Hansen.NonparametricRegression.bandwidth_instance
#print axioms Hansen.NonparametricRegression.uniDens
#print axioms Hansen.NonparametricRegression.uniDens_isProb
#print axioms Hansen.NonparametricRegression.uniDens_continuousAt
#print axioms Hansen.NonparametricRegression.npInstLaw
#print axioms Hansen.NonparametricRegression.npInstLaw_isProb
#print axioms Hansen.NonparametricRegression.CondMomentBound
#print axioms Hansen.NonparametricRegression.CondMomentBound.mk
#print axioms Hansen.NonparametricRegression.CondMomentBound.r_gt
#print axioms Hansen.NonparametricRegression.CondMomentBound.bound
#print axioms Hansen.NonparametricRegression.npModel_instance
#print axioms Hansen.NonparametricRegression.nwSample
#print axioms Hansen.NonparametricRegression.nwCondVar
#print axioms Hansen.NonparametricRegression.ka_consistent_local
#print axioms Hansen.NonparametricRegression.cons_error_avg
#print axioms Hansen.NonparametricRegression.cons_nw_decomp
#print axioms Hansen.NonparametricRegression.theorem_19_8
#print axioms Hansen.NonparametricRegression.cons_condVar_eq
#print axioms Hansen.NonparametricRegression.theorem_19_2
#print axioms Hansen.NonparametricRegression.theorem_19_2_isop
#print axioms Hansen.NonparametricRegression.bias_taylor2
#print axioms Hansen.NonparametricRegression.bias_taylor1
#print axioms Hansen.NonparametricRegression.bias_product_bound
#print axioms Hansen.NonparametricRegression.bias_integral
#print axioms Hansen.NonparametricRegression.bias_integral_eq_B
#print axioms Hansen.NonparametricRegression.norm_local_integrable
#print axioms Hansen.NonparametricRegression.norm_bias_step
#print axioms Hansen.NonparametricRegression.norm_lind_ineq
#print axioms Hansen.NonparametricRegression.norm_clt
#print axioms Hansen.NonparametricRegression.nwSample_measurable
#print axioms Hansen.NonparametricRegression.norm_eq_off_null
#print axioms Hansen.NonparametricRegression.theorem_19_9
#print axioms Hansen.NonparametricRegression.theorem_19_10
