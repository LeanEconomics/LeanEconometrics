/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique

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
