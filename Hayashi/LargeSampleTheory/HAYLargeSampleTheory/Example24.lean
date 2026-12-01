/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Projection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Example 2.4: a white noise process that is not strictly stationary

Hayashi, *Econometrics* (2000), Example 2.4 (p. 101), Review Question 2.2.2 (p. 108) and Review
Question 2.9.2 (p. 141). `w` is uniform on `(0, 2π)` and `zᵢ = cos(iw)`, `i = 1, 2, …` (here
`ex24Z i = z_{i+1}`).

Proved:
* `E(zᵢ) = 0`, `Var(zᵢ) = 1/2`, `Cov(zᵢ, zⱼ) = 0` for `i ≠ j` (`ex24_mean`, `ex24_cross`), so
  `{zᵢ}` is white noise (`example_2_4_whiteNoise`);
* `{zᵢ}` is not strictly stationary (`example_2_4_not_stationary`): `z₂ = 2z₁² − 1` always, but
  `z₃ = 2z₂² − 1` fails with positive probability;
* Review Question 2.2.2: `E(z₂ | z₁) = z₂ = 2z₁² − 1 ≠ 0`, so `{zᵢ}` is not an m.d.s.
  (`review_2_2_2`);
* Review Question 2.9.2: for any white noise the zero coefficients satisfy the orthogonality
  conditions (2.9.5) of the projection on `(1, εᵢ₋₁, …, εᵢ₋ₘ)` (`review_2_9_2`), but for the
  process of Example 2.4, `E(z₂ | z₁) ≠ 0` (`review_2_9_2_example`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.ErgodicStationary
open scoped ENNReal

/-- Hayashi, Example 2.4: the uniform distribution on `(0, 2π]`. -/
noncomputable def ex24P : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Hayashi, Example 2.4: `ex24Z i w = z_{i+1} = cos((i + 1)w)`. -/
noncomputable def ex24Z : ℕ → ℝ → ℝ := fun i w => Real.cos (((i : ℝ) + 1) * w)

/-- `ex24P` is a probability measure. -/
theorem ex24_prob : IsProbabilityMeasure ex24P := by
  constructor
  rw [ex24P, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- Expectations under `ex24P` are averages over `(0, 2π]`. -/
theorem ex24_integral (f : ℝ → ℝ) :
    ∫ w, f w ∂ex24P = (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..2 * Real.pi, f w := by
  rw [ex24P, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- `∫₀^{2π} cos(mw) dw = 0` for every integer `m ≠ 0`. -/
theorem ex24_cos_int {m : ℤ} (hm : m ≠ 0) :
    ∫ w in (0 : ℝ)..2 * Real.pi, Real.cos ((m : ℝ) * w) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm', integral_cos, mul_zero,
    Real.sin_zero, sub_zero]
  have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [this, Real.sin_int_mul_pi, smul_zero]

/-- `E cos(mw) = 0` for every integer `m ≠ 0`. -/
theorem ex24_cos_mean {m : ℤ} (hm : m ≠ 0) : ∫ w, Real.cos ((m : ℝ) * w) ∂ex24P = 0 := by
  rw [ex24_integral, ex24_cos_int hm, mul_zero]

/-- Hayashi, Example 2.4: `E(zᵢ) = 0`. -/
theorem ex24_mean (i : ℕ) : ∫ w, ex24Z i w ∂ex24P = 0 := by
  have h := ex24_cos_mean (m := (i : ℤ) + 1) (by omega)
  simpa [ex24Z] using h

/-- Hayashi, Example 2.4: `E(zᵢzⱼ) = 1/2` if `i = j` and `0` otherwise. -/
theorem ex24_cross (i j : ℕ) :
    ∫ w, ex24Z i w * ex24Z j w ∂ex24P = if i = j then 1 / 2 else 0 := by
  have hpt : ∀ w, ex24Z i w * ex24Z j w =
      (Real.cos (((i : ℤ) - j : ℤ) * w) + Real.cos (((i : ℤ) + j + 2 : ℤ) * w)) / 2 := by
    intro w
    have h1 := Real.cos_sub (((i : ℝ) + 1) * w) (((j : ℝ) + 1) * w)
    have h2 := Real.cos_add (((i : ℝ) + 1) * w) (((j : ℝ) + 1) * w)
    have e1 : ((i : ℤ) - j : ℤ) * w = ((i : ℝ) + 1) * w - ((j : ℝ) + 1) * w := by
      push_cast; ring
    have e2 : ((i : ℤ) + j + 2 : ℤ) * w = ((i : ℝ) + 1) * w + ((j : ℝ) + 1) * w := by
      push_cast; ring
    rw [e1, e2, h1, h2, ex24Z, ex24Z]
    ring
  have hc : ∀ m : ℤ, IntervalIntegrable (fun w => Real.cos ((m : ℝ) * w)) volume 0
      (2 * Real.pi) := fun m => (Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).intervalIntegrable _ _
  have h2 : ((i : ℤ) + j + 2 : ℤ) ≠ 0 := by omega
  rw [ex24_integral]
  simp only [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc _) (hc _),
    ex24_cos_int h2, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, ite_true]
    field_simp
  · have h1 : ((i : ℤ) - j : ℤ) ≠ 0 := by omega
    rw [ex24_cos_int h1]
    simp [hij]

/-- `zᵢ` is measurable. -/
theorem ex24_measurable (i : ℕ) : Measurable (ex24Z i) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable

/-- `zᵢ` is bounded, hence square integrable. -/
theorem ex24_memLp (i : ℕ) : MemLp (ex24Z i) 2 ex24P := by
  have := ex24_prob
  refine MemLp.of_bound (ex24_measurable i).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Hayashi, **Example 2.4** (p. 101): `{zᵢ}` is white noise: covariance stationary with
`E(zᵢ) = 0`, `Var(zᵢ) = 1/2` and `Cov(zᵢ, zⱼ) = 0` for `i ≠ j`. -/
theorem example_2_4_whiteNoise : IsWhiteNoise ex24P ex24Z := by
  have := ex24_prob
  have hcov : ∀ i j, cov[ex24Z i, ex24Z j; ex24P] = if i = j then 1 / 2 else 0 := fun i j => by
    rw [covariance_eq_sub (ex24_memLp i) (ex24_memLp j), ex24_mean, ex24_mean, mul_zero,
      sub_zero]
    exact ex24_cross i j
  refine ⟨⟨ex24_memLp, fun t => by rw [ex24_mean, ex24_mean], fun t j => ?_⟩, ex24_mean,
    fun j hj => ?_⟩
  · rw [hcov, hcov]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  · rw [autocov, hcov]
    simp [hj]

/-- `z₂ = 2z₁² − 1` (double angle), here `ex24Z 1 = 2 (ex24Z 0)² − 1`. -/
theorem ex24_double (i : ℕ) (w : ℝ) :
    Real.cos (2 * (((i : ℝ) + 1) * w)) = 2 * ex24Z i w ^ 2 - 1 := by
  rw [Real.cos_two_mul, ex24Z]

/-- Hayashi, **Example 2.4** (p. 101): `{zᵢ}` "is not even strictly stationary". -/
theorem example_2_4_not_stationary : ¬ IsStrictlyStationary ex24P ex24Z := by
  have := ex24_prob
  intro hst
  have hpair := stat_map_pair ex24_measurable hst 1 0 1
  set A : Set (ℝ × ℝ) := {q | q.2 = 2 * q.1 ^ 2 - 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun measurable_snd (measurable_const.mul (measurable_fst.pow_const 2)
      |>.sub measurable_const)
  have hm : ∀ j k, Measurable fun w => (ex24Z j w, ex24Z k w) := fun j k =>
    (ex24_measurable j).prodMk (ex24_measurable k)
  have h1 : ex24P.map (fun w => (ex24Z 0 w, ex24Z 1 w)) A = 1 := by
    rw [Measure.map_apply (hm 0 1) hA]
    have : (fun w => (ex24Z 0 w, ex24Z 1 w)) ⁻¹' A = Set.univ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Set.mem_univ, iff_true]
      rw [← ex24_double 0 w, ex24Z]
      congr 1
      push_cast
      ring
    rw [this, measure_univ]
  rw [← hpair] at h1
  rw [Measure.map_apply (hm _ _) hA] at h1
  -- the event `cos 3w ≠ cos 4w` has positive probability
  set U : Set ℝ := Set.Ioo 0 (2 * Real.pi) ∩ {w | Real.cos (3 * w) ≠ Real.cos (4 * w)}
  have hUo : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)) (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)))
  have hUne : (Real.pi / 2) ∈ U := by
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, Real.cos_two_pi]
    norm_num
  have hUpos : 0 < ex24P U := by
    rw [ex24P, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) ?_
    rw [Measure.restrict_apply hUo.measurableSet]
    have hsub : U ⊆ U ∩ Set.Ioc 0 (2 * Real.pi) := fun w hw =>
      ⟨hw, hw.1.1, hw.1.2.le⟩
    exact ((hUo.measure_pos volume ⟨_, hUne⟩).trans_le (measure_mono hsub)).ne'
  have hdisj : U ⊆ ((fun w => (ex24Z (1 + 0) w, ex24Z (1 + 1) w)) ⁻¹' A)ᶜ := by
    intro w hw hA'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A] at hA'
    apply hw.2
    have e3 : ex24Z (1 + 1) w = Real.cos (3 * w) := by
      simp only [ex24Z]
      congr 1
      push_cast
      ring
    have e4 : 2 * ex24Z (1 + 0) w ^ 2 - 1 = Real.cos (4 * w) := by
      rw [← ex24_double, show (4 : ℝ) * w = 2 * ((((1 + 0 : ℕ) : ℝ) + 1) * w) by push_cast; ring]
    rw [← e3, hA', e4]
  have hcompl : ex24P ((fun w => (ex24Z (1 + 0) w, ex24Z (1 + 1) w)) ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl ((hm _ _) hA) (measure_ne_top _ _), h1, measure_univ, tsub_self]
  exact hUpos.ne' (measure_mono_null hdisj hcompl)

/-- `z₂` is not almost surely `0` (`E(z₂²) = 1/2`). -/
theorem ex24_ne_zero : ¬ (ex24Z 1 =ᵐ[ex24P] 0) := by
  intro h0
  have h2 : ∫ w, ex24Z 1 w * ex24Z 1 w ∂ex24P = 0 := by
    have h3 : (fun w => ex24Z 1 w * ex24Z 1 w) =ᵐ[ex24P] fun _ => 0 :=
      h0.mono fun w hw => by
        simp only [Pi.zero_apply] at hw
        simp only [hw, mul_zero]
    rw [integral_congr_ae h3, integral_zero]
  rw [ex24_cross 1 1] at h2
  norm_num at h2

/-- Hayashi, **Review Question 2.2.2** (p. 108): for the white noise of Example 2.4,
`E(z₂ | z₁) = z₂ = 2z₁² − 1` ("you should be able to forecast the future exactly if you know
the value of `z₁`"), so `{zᵢ}` is not a martingale difference sequence (with respect to its own
past). -/
theorem review_2_2_2 :
    ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] =ᵐ[ex24P] ex24Z 1 ∧
      ¬ IsMDS ex24P (pastFiltration ex24Z ex24_measurable) ex24Z := by
  have := ex24_prob
  have hz1 : ex24Z 1 = fun w => 2 * ex24Z 0 w ^ 2 - 1 := by
    funext w
    rw [← ex24_double 0 w, ex24Z]
    congr 1
    push_cast
    ring
  have hm : StronglyMeasurable[pastFiltration ex24Z ex24_measurable 1] (ex24Z 1) := by
    have h0m : Measurable[pastFiltration ex24Z ex24_measurable 1] (ex24Z 0) :=
      mds_measurable_pastFiltration ex24_measurable 0
    rw [hz1]
    exact (((h0m.pow_const 2).const_mul 2).sub_const 1).stronglyMeasurable
  have hce : ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] = ex24Z 1 :=
    condExp_of_stronglyMeasurable ((pastFiltration ex24Z ex24_measurable).le 1) hm
      ((ex24_memLp 1).integrable one_le_two)
  refine ⟨by rw [hce], fun hmds => ?_⟩
  have h0 := hmds.2.2 1
  rw [hce] at h0
  exact ex24_ne_zero h0

/-- Hayashi, **Review Question 2.9.2** (p. 141): for white noise `{εᵢ}` the least squares
projection of `εᵢ` on `(1, εᵢ₋₁, …, εᵢ₋ₘ)` has all coefficients zero — the zero coefficients
satisfy the orthogonality conditions (2.9.5): `E(εᵢ) = 0` and `E(εᵢ₋ⱼεᵢ) = 0` for `1 ≤ j`. -/
theorem review_2_9_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (h : IsWhiteNoise P ε) (i j : ℕ) (hj : 0 < j) :
    ∫ ω, ε i ω ∂P = 0 ∧ ∫ ω, ε i ω * ε (i + j) ω ∂P = 0 := by
  refine ⟨h.2.1 i, ?_⟩
  have h1 := h.1.2.2 i j
  have h2 := h.2.2 j hj.ne'
  rw [autocov] at h2
  rw [h2, covariance_eq_sub (h.1.1 _) (h.1.1 _), h.2.1, h.2.1, mul_zero, sub_zero] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- Hayashi, **Review Question 2.9.2** (p. 141), the last part: `E(εᵢ | εᵢ₋₁, …) = 0` need not
hold for white noise — for Example 2.4, `E*(z₂ | 1, z₁) = 0` (`review_2_9_2`) while
`E(z₂ | z₁) = z₂ ≠ 0`. -/
theorem review_2_9_2_example :
    ¬ (ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] =ᵐ[ex24P] 0) := by
  intro h
  exact ex24_ne_zero (review_2_2_2.1.symm.trans h)

end Hayashi.LargeSampleTheory
