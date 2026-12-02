/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSingleEquationGMM.WeakIV

/-!
# Identification failure and weak instruments (Hansen §§12.35–12.38)

Hansen, *Econometrics* (2022), §12.35, pp. 385–386, §12.36, pp. 387–389, §12.38, pp. 393–396.
The scalar model (12.69) `Y = Xβ + e`, `X = Zγ + u`, with the instrument `Z`, written in Hayashi's
notation of Analytical Exercise 10 (`Hayashi.SingleEquationGMM.WeakIVAssumptions`): instrument
`xᵢ = Zᵢ`, structural error `εᵢ = eᵢ`, reduced-form error `vᵢ = uᵢ`, `gᵢ = (Zᵢeᵢ, Zᵢuᵢ)'` an
ergodic stationary m.d.s. with `S = E[gᵢgᵢ'] > 0` (i.i.d. data are a special case,
`weak_instance`).

* (§12.35, `eq_12_35_iv`) identification failure `γ = 0`:
  `β̂_iv − β = ΣZᵢeᵢ/ΣZᵢuᵢ →d ξ₁/ξ₂`, `(ξ₁, ξ₂) ~ N(0, S)`; the limit is not degenerate, so
  `β̂_iv` is inconsistent (`failure_not_consistent`).
* **Theorem 12.18** for IV/2SLS with `k = ℓ = 1`, `C = 1` (`theorem_12_18_iv`): under the
  local-to-zero reduced form `γ = n^{−1/2}`, `β̂ − β →d ξₑ/(Q_Z + ξ₂)` and `β̂` is inconsistent
  (Hayashi's Analytical Exercise 10(e)–(f), `exercise_3_10_e`, `exercise_3_10_f`).
* (12.83) (`eq_12_83`): with `ρ = 1` the limit of the `t`-ratio is `S₁ = ξ|1 + ξ/μ|`;
  (12.84) (`eq_12_84_event`): `|ξ(1 + ξ/μ)| ≥ x` iff `(ξ + μ/2)² ≥ μ²/4 + xμ` or
  `(ξ + μ/2)² ≤ μ²/4 − xμ`, the event whose probability is the noncentral `χ²₁(μ²/4)` expression.

Not formalised: the OLS and LIML parts of Theorem 12.18 and general `C`, `k₂ > 1`
(the general matrix limit (12.72)); the Cauchy law and median of `ξ₀/ξ₂`; the numerical
Stock–Yogo thresholds (`τ² = 1.70`, `c = 8.7`) and Tables 12.4–12.5.
-/

namespace Hansen.InstrumentalVariables

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Hayashi.SingleEquationGMM

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, **Theorem 12.18** (p. 389), the 2SLS/IV limit (12.72) for `k = ℓ = 1`, `C = 1`:
under the local-to-zero reduced form `γ = n^{−1/2}`, `β̂_iv − β →d ξₑ/(Q_Z + ξ₂)` with
`(ξₑ, ξ₂) ~ N(0, S)` and `Q_Z = E[Z²]` (Hayashi's `exercise_3_10_e`); `β̂_iv` is inconsistent
(`exercise_3_10_f`). -/
theorem theorem_12_18_iv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ}
    {σx2 : ℝ} (h : WeakIVAssumptions P x ε v σx2) (β : ℝ) :
    TendstoInDistribution (fun n ω => deltaW x ε v β n ω - β) atTop
        (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / (σx2 + u 1)) (fun _ => P)
        (multivariateGaussian 0 (smatW P x ε v)) ∧
      ¬ TendstoInMeasure P (deltaW x ε v β) atTop (fun _ => β) :=
  ⟨exercise_3_10_e h β, exercise_3_10_f h β⟩

/-- `√n ḡ = n^{−1/2} Σ gᵢ`, the normalised scores `(n^{−1/2}ΣZᵢeᵢ, n^{−1/2}ΣZᵢuᵢ)`. -/
noncomputable def failU (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 2) :=
  (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, gW x ε v t ω

omit [MeasurableSpace Ω] in
/-- The coordinates of `failU`. -/
theorem failure_U_apply (x ε v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    failU x ε v n ω 0 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * ε t ω ∧
      failU x ε v n ω 1 = (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, x t ω * v t ω := by
  simp [failU, gW, Finset.sum_apply]

/-- The CLT for the scores: `n^{−1/2} Σ gᵢ →d N(0, S)` (F5's `theorem_14_11`). -/
theorem failure_U_conv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) :
    TendstoInDistribution (failU x ε v) atTop id (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  obtain ⟨ℱ, hm⟩ := h.mds
  have hF : Measurable fun w : ℝ × ℝ × ℝ =>
      (WithLp.toLp 2 ![w.1 * w.2.1, w.1 * w.2.2] : EuclideanSpace ℝ (Fin 2)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => by fin_cases i <;> fun_prop)
  have hw : ∀ t, Measurable fun ω => (x t ω, ε t ω, v t ω) := fun t =>
    (h.meas_x t).prodMk ((h.meas_e t).prodMk (h.meas_v t))
  have hst : IsStrictlyStationary P (gW x ε v) := stat_comp hw h.stationary hF
  have herg : IsErgodicProc P (gW x ε v) := erg_comp h.ergodic hF
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => hF.comp (hw t)
  have hclt := theorem_14_11 hm hgm hst herg h.g_sq
  rw [mdsclt_covMat_eq hm 0] at hclt
  exact hclt

/-- Hansen, **§12.35** (p. 386), identification failure `γ = 0` (so `X = u`): the IV estimator
`β̂_iv = ΣZᵢYᵢ/ΣZᵢXᵢ` satisfies `β̂_iv − β →d ξ₁/ξ₂` with `(ξ₁, ξ₂) ~ N(0, S)`, `S = E[gg']`,
`g = (Ze, Zu)'` (the continuous mapping theorem: the ratio is continuous off `{ξ₂ = 0}`, a
null set). -/
theorem eq_12_35_iv {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ} {σx2 : ℝ}
    (h : WeakIVAssumptions P x ε v σx2) (β : ℝ) :
    TendstoInDistribution (fun n ω => deltaB x ε v 0 β n ω - β) atTop
      (fun u : EuclideanSpace ℝ (Fin 2) => u 0 / u 1) (fun _ => P)
      (multivariateGaussian 0 (smatW P x ε v)) := by
  set N := multivariateGaussian 0 (smatW P x ε v)
  have hU := failure_U_conv h
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => w 0 / w 1
  have hρm : Measurable ρ := by fun_prop
  have hnull : N {u : EuclideanSpace ℝ (Fin 2) | id u 1 = 0} = 0 :=
    weak_marginal_null h.S_posDef 1 0
  have hD : N (id ⁻¹' {w | ¬ContinuousAt ρ w}) = 0 := by
    refine measure_mono_null (fun u hu => ?_) hnull
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    by_contra hne
    exact hu (ContinuousAt.div (by fun_prop) (by fun_prop) hne)
  have h6 := theorem_6_7 hU hρm hD
  have hF : IsClosed {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hU.tendsto hF
  simp only [ProbabilityMeasure.coe_mk] at hlim
  have hVF : (N.map id) {w | w 1 = 0} = 0 := by
    rw [Measure.map_id]
    exact hnull
  rw [hVF] at hlim
  have hbad : Tendsto (fun n => (P.map (failU x ε v n)) {w | w 1 = 0}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) hlim
  have hgm : ∀ t, Measurable (gW x ε v t) := fun t => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (h.meas_x t).mul (h.meas_e t)
      · exact (h.meas_x t).mul (h.meas_v t))
  have hUm : ∀ n, Measurable (failU x ε v n) := fun n =>
    Measurable.const_smul (g := fun ω => ∑ t ∈ Finset.range n, gW x ε v t ω)
      (Finset.measurable_fun_sum (Finset.range n) fun t _ => hgm t) (√(n : ℝ))⁻¹
  have hdm : ∀ n, Measurable (deltaB x ε v 0 β n) := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun t _ => (h.meas_x t).mul
      ((((h.meas_x t).mul_const _).add (h.meas_v t)).mul_const _ |>.add (h.meas_e t)))).div
    (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      (h.meas_x t).mul (((h.meas_x t).mul_const _).add (h.meas_v t))))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h6.congr (fun n => .rfl) (ae_of_all _ fun u => rfl)) ?_
    fun n => ((hdm n).sub measurable_const).aemeasurable
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbad (Eventually.of_forall fun _ => zero_le) ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Measure.map_apply (hUm n) hF.measurableSet]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
  by_contra hne
  apply hω
  have hn' : 0 < n := by omega
  have hs : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn'))
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn'.ne')
  obtain ⟨hU0, hU1⟩ := failure_U_apply x ε v n ω
  have hsum : ∑ t ∈ Finset.range n, x t ω * v t ω ≠ 0 := by
    intro h0; apply hne; rw [hU1, h0, mul_zero]
  simp only [Pi.sub_apply, ρ, hU0, hU1, deltaB, sxyB, sxzB]
  rw [mul_div_mul_left _ _ hs]
  have e1 : ∑ t ∈ Finset.range n, x t ω * (x t ω * 0 + v t ω) =
      ∑ t ∈ Finset.range n, x t ω * v t ω := by simp
  have e2 : ∑ t ∈ Finset.range n, x t ω * ((x t ω * 0 + v t ω) * β + ε t ω) =
      (∑ t ∈ Finset.range n, x t ω * v t ω) * β + ∑ t ∈ Finset.range n, x t ω * ε t ω := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, e2, mul_div_mul_left _ _ hn0]
  field_simp
  ring

/-- Hansen, p. 386: under identification failure `β̂_iv` is inconsistent: if it converged in
probability to `β` its error would converge in law to the point mass at `0`, but the law of
`ξ₁/ξ₂` is not degenerate (`P(ξ₁ = 0) = 0`). -/
theorem failure_not_consistent {P : Measure Ω} [IsProbabilityMeasure P] {x ε v : ℕ → Ω → ℝ}
    {σx2 : ℝ} (h : WeakIVAssumptions P x ε v σx2) :
    (multivariateGaussian 0 (smatW P x ε v)) {u : EuclideanSpace ℝ (Fin 2) | u 0 / u 1 = 0} =
      0 := by
  refine measure_mono_null (fun u hu => ?_) (measure_union_null
    (weak_marginal_null h.S_posDef 0 0) (weak_marginal_null h.S_posDef 1 0))
  simp only [Set.mem_ofPred_eq, div_eq_zero_iff] at hu
  rcases hu with hu | hu
  · exact Or.inl hu
  · exact Or.inr hu

/-- Hansen, (12.82)–(12.83), p. 394: with `ρ = 1` (`ξ₁ = ξ₂ = ξ`), the limit of the `t`-ratio
`ξ/√(1 − 2ξ/(μ + ξ) + (ξ/(μ + ξ))²)` is `S₁ = ξ|1 + ξ/μ|` (for `μ ≠ 0`, `μ + ξ ≠ 0`). -/
theorem eq_12_83 {ξ μ : ℝ} (hμ : μ ≠ 0) (h : μ + ξ ≠ 0) :
    ξ / √(1 - 2 * (ξ / (μ + ξ)) + (ξ / (μ + ξ)) ^ 2) = ξ * |1 + ξ / μ| := by
  have e : 1 - 2 * (ξ / (μ + ξ)) + (ξ / (μ + ξ)) ^ 2 = (μ / (μ + ξ)) ^ 2 := by
    field_simp; ring
  rw [e, Real.sqrt_sq_eq_abs, abs_div, div_div_eq_mul_div, show 1 + ξ / μ = (μ + ξ) / μ by
    field_simp, abs_div]
  field_simp

/-- Hansen, (12.84), p. 395: for `μ > 0`, `|ξ(1 + ξ/μ)| ≥ x` iff
`(ξ + μ/2)² ≥ μ²/4 + xμ` or `(ξ + μ/2)² ≤ μ²/4 − xμ` (the quadratic-formula step; with
`ξ ~ N(0, 1)`, `(ξ + μ/2)²` is noncentral `χ²₁(μ²/4)`). -/
theorem eq_12_84_event {ξ μ x : ℝ} (hμ : 0 < μ) :
    x ≤ |ξ * (1 + ξ / μ)| ↔
      μ ^ 2 / 4 + x * μ ≤ (ξ + μ / 2) ^ 2 ∨ (ξ + μ / 2) ^ 2 ≤ μ ^ 2 / 4 - x * μ := by
  have e : ξ * (1 + ξ / μ) = ((ξ + μ / 2) ^ 2 - μ ^ 2 / 4) / μ := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hμ, le_div_iff₀ hμ, le_abs]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

end Hansen.InstrumentalVariables
