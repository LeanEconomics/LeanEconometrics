/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.Consistency

/-!
# Exercises of Hansen Chapter 24 (pp. 809–810)

Exercises 24.1, 24.2, 24.6, 24.7 are (24.4), (24.5), (24.13), (24.14) (`theorem_24_1_eq_24_4`,
`theorem_24_1_eq_24_5`, `theorem_24_2_eq_24_13`, `theorem_24_2_eq_24_14`); Exercise 24.10 is
`eq_24_19`, Exercise 24.11 `exercise_24_11`, Exercise 24.12 `exercise_24_12`. Here:

* **24.3**: `E ψ_τ(Y − θ) = 0` makes `θ` a `τ`-quantile (`F(θ−) = τ ≤ F(θ)`, a minimiser of
  `E ρ_τ(Y − θ)`, `θ ≥ q_τ`) (`exercise_24_3`); with atoms the equation can have no solution
  (`exercise_24_3_atoms`).
* **24.4**: for `e | X` symmetric about zero, `E[Y | X = x] = x'β` and `x'β` is a conditional
  median (`exercise_24_4_a`); OLS and LAD both estimate `β`: `E[X(Y − X'β)] = 0`
  (`exercise_24_4_b_ols`) and `β` minimises `E|Y − X'b|` (`exercise_24_4_b_lad`); (c) at
  `τ = 1/2`, `V⁰ = (4f(0)²)⁻¹Q⁻¹`, smaller than `σ²Q⁻¹` iff `2f(0)σ > 1` (`exercise_24_4_c`).
* **24.5**: OLS maximises `R²` over all coefficient vectors, so a higher `R²` for OLS than for
  LAD is automatic and no argument for OLS (`exercise_24_5`).
* **24.8–24.9**: with binary regressors the conditional quantile is linear in `X`
  (`exercise_24_8`), and saturated with an interaction for two binary regressors
  (`exercise_24_9`).
* 24.13–24.16 are empirical (not formalised).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile lt_quantile_iff)

/-- **Exercise 24.3** (Hansen, p. 809): if `E|Y| < ∞` and `E ψ_τ(Y − θ) = 0` (`0 < τ < 1`), then
`P(Y < θ) = τ ≤ P(Y ≤ θ)`: `θ` is a `τ`-quantile of `Y`, it minimises `E ρ_τ(Y − θ')`, and it
is at least the generalised-inverse quantile `q_τ`. -/
theorem exercise_24_3 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {τ θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (h : ∫ y, psiTau τ (y - θ) ∂μ = 0) :
    μ.real (Set.Iio θ) = τ ∧ τ ≤ μ.real (Set.Iic θ) ∧
      IsMinOn (fun t => ∫ y, checkFn τ (y - t) ∂μ) Set.univ θ ∧
      quantile (cdf μ) τ ≤ θ := by
  rw [pop_integral_psi] at h
  have h1 : μ.real (Set.Iio θ) = τ := by linarith
  have h2 : τ ≤ μ.real (Set.Iic θ) := h1 ▸ measureReal_mono Set.Iio_subset_Iic_self
  refine ⟨h1, h2, pop_isMinOn_of_le hμ h1.le h2, ?_⟩
  by_contra hc
  push Not at hc
  have := (lt_quantile_iff (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) hτ0 hτ1 θ).1 hc
  rw [cdf_eq_real] at this
  linarith

/-- **Exercise 24.3**, the case with atoms: for `Y` equal to `0` or `1` with probability `1/2`
each and `τ = 1/4`, no `θ` solves `E ψ_τ(Y − θ) = 0`. -/
theorem exercise_24_3_atoms (θ : ℝ) :
    ∫ y, psiTau (1 / 4) (y - θ) ∂((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 1) ≠ 0 := by
  have hP : IsProbabilityMeasure ((1 / 2 : ENNReal) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ENNReal) • Measure.dirac 1) := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  rw [pop_integral_psi]
  simp only [measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, Set.mem_Iio, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.inv_two_add_inv_two, ENNReal.toReal_inv]

/-- **Exercise 24.4 (a)** (Hansen, p. 810): if the conditional law of `e` given `X = x` is
symmetric about zero (`ν = ν ∘ (−)`) with a finite mean, then for `Y = x'β + e`,
`E[Y | X = x] = x'β` and `x'β` is a conditional median (it minimises `E[|Y − θ| | X = x]`). -/
theorem exercise_24_4_a {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : Integrable id ν)
    (hsym : ν.map (fun e => -e) = ν) (m : ℝ) :
    ∫ y, y ∂(ν.map (fun e => m + e)) = m ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂(ν.map (fun e => m + e))) Set.univ m := by
  have hmeas : Measurable fun e : ℝ => m + e := measurable_const.add measurable_id
  have hmean : ∫ e, e ∂ν = 0 := by
    have h := integral_map (μ := ν) (measurable_neg.aemeasurable) (f := fun e : ℝ => e)
      aestronglyMeasurable_id
    rw [hsym, integral_neg] at h
    linarith
  have hμ : Integrable id (ν.map fun e => m + e) :=
    (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2
      ((integrable_const m).add hν)
  refine ⟨?_, ?_⟩
  · have h := integral_map (μ := ν) hmeas.aemeasurable (f := fun y : ℝ => y)
      aestronglyMeasurable_id
    rw [h]
    have h2 : ∫ e, (m + e) ∂ν = ∫ _e, m ∂ν + ∫ e, e ∂ν := integral_add (integrable_const m) hν
    rw [h2, hmean]
    simp
  · -- `P(Y < m) = P(e < 0) = P(e > 0) ≤ 1/2 ≤ P(e ≤ 0) = P(Y ≤ m)`
    have hlt : (ν.map fun e => m + e).real (Set.Iio m) = ν.real (Set.Iio 0) := by
      rw [map_measureReal_apply hmeas measurableSet_Iio]
      congr 1
      ext e
      simp
    have hle : (ν.map fun e => m + e).real (Set.Iic m) = ν.real (Set.Iic 0) := by
      rw [map_measureReal_apply hmeas measurableSet_Iic]
      congr 1
      ext e
      simp
    have hneg : ν.real (Set.Iio 0) = ν.real (Set.Ioi 0) := by
      conv_lhs => rw [← hsym]
      rw [map_measureReal_apply measurable_neg measurableSet_Iio]
      congr 1
      ext e
      simp
    have htot := measureReal_add_measureReal_compl (μ := ν) (measurableSet_Iic (a := (0 : ℝ)))
    rw [Set.compl_Iic, probReal_univ] at htot
    have hsub : ν.real (Set.Iio 0) ≤ ν.real (Set.Iic 0) := measureReal_mono Set.Iio_subset_Iic_self
    have hm := pop_isMinOn_of_le hμ (τ := 1 / 2) (q := m) (by rw [hlt]; linarith)
      (by rw [hle]; linarith)
    intro θ _
    have h := hm (Set.mem_univ θ)
    simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
    linarith

/-- **Exercise 24.4 (b)**, OLS (Hansen, p. 810): if the conditional mean of `Y` given `X = x` is
`x'β`, then `E[X(Y − X'β)] = 0`, so OLS (the linear projection) estimates `β`. -/
theorem exercise_24_4_b_ols {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) {β : Fin k → ℝ} (j : Fin k)
    (hint : Integrable (fun ω => X ω j * (Y ω - X ω ⬝ᵥ β)) P)
    (hmean : ∀ᵐ x ∂(P.map X), ∫ y, y ∂(condDistrib Y X P x) = x ⬝ᵥ β)
    (hcint : ∀ᵐ x ∂(P.map X), Integrable id (condDistrib Y X P x)) :
    ∫ ω, X ω j * (Y ω - X ω ⬝ᵥ β) ∂P = 0 := by
  have hlin : Measurable fun x : Fin k → ℝ => x ⬝ᵥ β :=
    Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _
  have hfm : Measurable fun p : (Fin k → ℝ) × ℝ => p.1 j * (p.2 - p.1 ⬝ᵥ β) :=
    ((measurable_pi_apply j).comp measurable_fst).mul
      (measurable_snd.sub (hlin.comp measurable_fst))
  rw [(cond_iterated hX hY hfm hint).1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hmean, hcint] with x hx hxi
  simp only [Pi.zero_apply]
  have h2 : ∫ y, (y - x ⬝ᵥ β) ∂(condDistrib Y X P x) =
      ∫ y, y ∂(condDistrib Y X P x) - ∫ _y, x ⬝ᵥ β ∂(condDistrib Y X P x) :=
    integral_sub hxi (integrable_const _)
  rw [integral_const_mul, h2, integral_const, hx]
  simp

/-- **Exercise 24.4 (b)**, LAD (Hansen, p. 810): if `x'β` is a conditional median of `Y` given
`X = x` for `P_X`-a.e. `x` (`F(x'β− | x) ≤ 1/2 ≤ F(x'β | x)`), with `E|Y|, E‖X‖ < ∞`, then `β`
minimises `E|Y − X'b|`: LAD estimates `β` too. -/
theorem exercise_24_4_b_lad {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {X : Ω → Fin k → ℝ} {Y : Ω → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable Y P) (hXi : ∀ j, Integrable (fun ω => X ω j) P)
    {β : Fin k → ℝ}
    (hmed : ∀ᵐ x ∂(P.map X), (condDistrib Y X P x).real (Set.Iio (x ⬝ᵥ β)) ≤ 1 / 2 ∧
      1 / 2 ≤ (condDistrib Y X P x).real (Set.Iic (x ⬝ᵥ β))) :
    IsMinOn (fun b => ∫ ω, |Y ω - X ω ⬝ᵥ b| ∂P) Set.univ β := by
  have hlin : ∀ b : Fin k → ℝ,
      Measurable fun p : (Fin k → ℝ) × ℝ => checkFn (1 / 2) (p.2 - p.1 ⬝ᵥ b) :=
    fun b => (continuous_checkFn _).measurable.comp (measurable_snd.sub
      ((Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).mul_const _).comp
        measurable_fst))
  have e : ∀ c : Fin k → ℝ, ∫ ω, |Y ω - X ω ⬝ᵥ c| ∂P =
      2 * ∫ ω, checkFn (1 / 2) (Y ω - X ω ⬝ᵥ c) ∂P := fun c => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad _)
  intro b _
  simp only [Set.mem_ofPred_eq, e]
  obtain ⟨h1, h1i⟩ := cond_iterated hX hY (hlin β) (integrable_check_lin hX hY hint hXi _ β)
  obtain ⟨h2, h2i⟩ := cond_iterated hX hY (hlin b) (integrable_check_lin hX hY hint hXi _ b)
  rw [h1, h2]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae h1i h2i ?_) (by norm_num)
  filter_upwards [hmed, condDistrib_integrable_id hX hY hint] with x hx hxi
  exact pop_isMinOn_of_le hxi hx.1 hx.2 (Set.mem_univ (x ⬝ᵥ b))

/-- **Exercise 24.4 (c)** (Hansen, p. 810; p. 799): at `τ = 1/2` the quantile-independence
variance of LAD is `τ(1 − τ)f(0)⁻²Q⁻¹ = (4f(0)²)⁻¹Q⁻¹`, against `σ²Q⁻¹` for OLS: LAD has the
smaller scale exactly when `2f(0)σ > 1` (for `f(0), σ > 0`). -/
theorem exercise_24_4_c {f σ : ℝ} (hf : 0 < f) (hσ : 0 < σ) :
    (1 / 2 * (1 - 1 / 2) / f ^ 2 = 1 / (4 * f ^ 2)) ∧
      (1 / (4 * f ^ 2) < σ ^ 2 ↔ 1 < 2 * f * σ) := by
  refine ⟨by ring, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · intro h
    nlinarith [mul_pos hf hσ]
  · intro h
    nlinarith [mul_pos hf hσ]

/-- **Exercise 24.5** (Hansen, p. 810): OLS maximises `R² = 1 − SSR/SST` over all coefficient
vectors: if `β̂` solves the normal equations `Σᵢ Xᵢ(Yᵢ − Xᵢ'β̂) = 0` and `SST > 0`, every `b`
(the LAD estimate included) has `R²(b) ≤ R²(β̂)`. A higher `R²` for OLS is automatic and is no
reason to prefer OLS: the colleague is not correct. -/
theorem exercise_24_5 {n k : ℕ} (Y : Fin n → ℝ) (X : Fin n → Fin k → ℝ) {βh : Fin k → ℝ}
    (hNE : ∀ j, ∑ i, X i j * (Y i - X i ⬝ᵥ βh) = 0) {SST : ℝ} (hSST : 0 < SST)
    (b : Fin k → ℝ) :
    1 - (∑ i, (Y i - X i ⬝ᵥ b) ^ 2) / SST ≤ 1 - (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2) / SST := by
  have hcross : ∑ i, (Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b)) = 0 := by
    have e : ∀ i, (Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b)) =
        ∑ j, (βh - b) j * (X i j * (Y i - X i ⬝ᵥ βh)) := by
      intro i
      rw [show X i ⬝ᵥ (βh - b) = ∑ j, X i j * (βh - b) j from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hNE j, mul_zero]
  have hdecomp : ∑ i, (Y i - X i ⬝ᵥ b) ^ 2 =
      ∑ i, (Y i - X i ⬝ᵥ βh) ^ 2 + ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2 := by
    have e : ∀ i, (Y i - X i ⬝ᵥ b) ^ 2 = (Y i - X i ⬝ᵥ βh) ^ 2 +
        2 * ((Y i - X i ⬝ᵥ βh) * (X i ⬝ᵥ (βh - b))) + (X i ⬝ᵥ (βh - b)) ^ 2 := by
      intro i
      rw [dotProduct_sub]
      ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hnn : 0 ≤ ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hdecomp]
  have : (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2) / SST ≤
      (∑ i, (Y i - X i ⬝ᵥ βh) ^ 2 + ∑ i, (X i ⬝ᵥ (βh - b)) ^ 2) / SST :=
    div_le_div_of_nonneg_right (by linarith) hSST.le
  linarith

/-- **Exercise 24.8** (Hansen, p. 810): with a binary regressor the conditional quantile is
linear: `Q_τ[Y | X = x] = q(0) + (q(1) − q(0))x` for `x ∈ {0, 1}`. -/
theorem exercise_24_8 (q : ℝ → ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    q x = q 0 + (q 1 - q 0) * x := by
  rcases hx with rfl | rfl <;> ring

/-- **Exercise 24.9** (Hansen, p. 810): with two binary regressors the conditional quantile is
the saturated model `Q_τ[Y | X₁, X₂] = a + bX₁ + cX₂ + dX₁X₂` with `a = q(0,0)`,
`b = q(1,0) − q(0,0)`, `c = q(0,1) − q(0,0)`, `d = q(1,1) − q(1,0) − q(0,1) + q(0,0)`. -/
theorem exercise_24_9 (q : ℝ → ℝ → ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ = 0 ∨ x₁ = 1)
    (h₂ : x₂ = 0 ∨ x₂ = 1) :
    q x₁ x₂ = q 0 0 + (q 1 0 - q 0 0) * x₁ + (q 0 1 - q 0 0) * x₂ +
      (q 1 1 - q 1 0 - q 0 1 + q 0 0) * (x₁ * x₂) := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> ring

end Hansen.QuantileRegression
