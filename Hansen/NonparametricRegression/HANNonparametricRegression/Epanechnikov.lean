/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.KernelTable
import Mathlib.Analysis.Real.Pi.Bounds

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
