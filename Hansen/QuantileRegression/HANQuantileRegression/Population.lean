/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANQuantileRegression.CheckFunction
import EMFSamplingDistributions.Quantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The median and quantiles as minimisers (Hansen, Theorems 24.1–24.2, pp. 790–795, 807–808)

For a probability law `μ` on `ℝ` (the law of `Y`) with distribution function `F = cdf μ` and
`F(θ−) = μ(−∞, θ)`:

* `E ψ_τ(Y − θ) = τ − F(θ−)` (`pop_integral_psi`) and `E sgn(Y − θ) = P(Y > θ) − P(Y < θ)`
  (`pop_integral_sgn`), `= 1 − 2F(θ)` without atoms (`pop_integral_sgn_noatom`);
* the two subgradient bounds (`pop_bound_left`, `pop_bound_right`) give the exact
  characterisation of the minimisers of `θ ↦ E ρ_τ(Y − θ)` (`E|Y| < ∞`): `q` is a minimiser iff
  `F(q−) ≤ τ ≤ F(q)` (`pop_isMinOn_iff`). The generalised inverse `q_τ = inf {x : F(x) ≥ τ}`
  (F3's `quantile`) is always one (`quantile_isMinOn`);
* **Theorem 24.2** (24.11)–(24.12) (`theorem_24_2_eq_24_11`, `theorem_24_2_eq_24_12`) and
  **Theorem 24.1** (24.2)–(24.3) (`theorem_24_1_eq_24_2`, `theorem_24_1_eq_24_3`), for a random
  variable `Y` on a probability space, with "continuously distributed" read as "no atoms";
* the derivative: `d/dθ E ρ_τ(Y − θ) = F(θ) − τ = −E ψ_τ(Y − θ)` at every `θ` without an atom
  (`pop_hasDerivAt`), and `d/dθ E|Y − θ| = 2F(θ) − 1 = −E sgn(Y − θ)`
  (`pop_hasDerivAt_abs`).

**Corrections.** (i) The proofs on p. 808 state `d/dθ E|Y − θ| = E sgn(Y − θ)` and
`d/dθ E ρ_τ(Y − θ) = E ψ_τ(Y − θ)`: the sign is wrong (`pop_deriv_printed_false`,
`pop_deriv_abs_printed_false`). (ii) "`m` (`q_τ`) is the unique minimiser" does not follow from
continuity of `Y`: every point of a flat stretch of `F` at level `τ` minimises
(`theorem_24_1_unique_printed_false`, a law without atoms whose minimisers of `E|Y − θ|` include
`1` and `2`). Uniqueness holds when `F < τ` to the left of `q` and `F > τ` to its right
(`theorem_24_2_unique`, `theorem_24_1_unique`).
-/

namespace Hansen.QuantileRegression

open MeasureTheory ProbabilityTheory Filter Topology
open Hansen.MEstimators (checkFn example_lad)
open Econometrics.SamplingDistributions (quantile quantile_le_cdf lt_quantile_iff cdf_quantile_eq
  quantile_cdf_continuous quantile_measureReal_Iio)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- `ψ_τ(y − θ) = τ − 1{y < θ}`. -/
theorem psiTau_sub_eq (τ θ y : ℝ) :
    psiTau τ (y - θ) = τ - (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
  simp only [psiTau, Set.indicator, Set.mem_Iio, sub_neg]

/-- `ψ_τ(Y − θ)` is integrable (it is bounded and measurable). -/
theorem pop_integrable_psi (τ θ : ℝ) : Integrable (fun y => psiTau τ (y - θ)) μ := by
  simp only [psiTau_sub_eq]
  exact (integrable_const τ).sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)

/-- Hansen, proof of Theorem 24.2 (p. 808): `E ψ_τ(Y − θ) = τ − P(Y < θ)`. -/
theorem pop_integral_psi (τ θ : ℝ) : ∫ y, psiTau τ (y - θ) ∂μ = τ - μ.real (Set.Iio θ) := by
  simp only [psiTau_sub_eq]
  rw [integral_sub (integrable_const τ)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio), integral_const,
    integral_indicator_const _ measurableSet_Iio]
  simp

/-- The other end of the subdifferential: `E[τ − 1{Y ≤ θ}] = τ − P(Y ≤ θ)`. -/
theorem pop_integral_psi' (τ θ : ℝ) :
    ∫ y, (τ - if y - θ ≤ 0 then 1 else 0) ∂μ = τ - μ.real (Set.Iic θ) := by
  have e : ∀ y, (τ - if y - θ ≤ 0 then (1 : ℝ) else 0) =
      τ - (Set.Iic θ).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    simp only [Set.indicator, Set.mem_Iic, sub_nonpos]
  simp only [e]
  rw [integral_sub (integrable_const τ)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic), integral_const,
    integral_indicator_const _ measurableSet_Iic]
  simp

/-- Hansen, proof of Theorem 24.1 (p. 807): `E sgn(Y − θ) = P(Y > θ) − P(Y < θ)`. -/
theorem pop_integral_sgn (θ : ℝ) :
    ∫ y, sgnH (y - θ) ∂μ = μ.real (Set.Ioi θ) - μ.real (Set.Iio θ) := by
  have e : ∀ y, sgnH (y - θ) = (Set.Ioi θ).indicator (fun _ => (1 : ℝ)) y -
      (Set.Iio θ).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio, sub_pos, sub_neg]
  simp only [e]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iio),
    integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Iio]
  simp

/-- Hansen, p. 808: without an atom at `θ`, `E sgn(Y − θ) = 1 − 2P(Y < θ)`, a nonincreasing
function of `θ`. -/
theorem pop_integral_sgn_noatom {θ : ℝ} (hθ : μ {θ} = 0) :
    ∫ y, sgnH (y - θ) ∂μ = 1 - 2 * μ.real (Set.Iio θ) := by
  rw [pop_integral_sgn]
  have h := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iic (a := θ))
  rw [Set.compl_Iic, probReal_univ] at h
  have h2 : μ.real (Set.Iic θ) = μ.real (Set.Iio θ) := by
    rw [measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  linarith

/-- `ρ_τ(Y − θ)` is integrable when `E|Y| < ∞`. -/
theorem pop_integrable_check (hμ : Integrable id μ) (τ θ : ℝ) :
    Integrable (fun y => checkFn τ (y - θ)) μ := by
  refine Integrable.mono' ((hμ.sub (integrable_const θ)).norm.const_mul (|τ| + 1))
    ((continuous_checkFn τ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  simpa [Real.norm_eq_abs] using abs_checkFn_le τ (y - θ)

/-- Hansen, proof of Theorem 24.2 (p. 808), first subgradient bound:
`E ρ_τ(Y − θ) ≥ E ρ_τ(Y − q) + (q − θ)(τ − P(Y < q))`. -/
theorem pop_bound_left (hμ : Integrable id μ) (τ θ q : ℝ) :
    ∫ y, checkFn τ (y - q) ∂μ + (q - θ) * (τ - μ.real (Set.Iio q)) ≤
      ∫ y, checkFn τ (y - θ) ∂μ := by
  have hle : ∀ y, checkFn τ (y - q) + psiTau τ (y - q) * (q - θ) ≤ checkFn τ (y - θ) := by
    intro y
    have := checkFn_subgrad τ (y - q) (y - θ)
    rwa [show y - θ - (y - q) = q - θ by ring] at this
  have hi : ∫ y, (checkFn τ (y - q) + psiTau τ (y - q) * (q - θ)) ∂μ ≤
      ∫ y, checkFn τ (y - θ) ∂μ := integral_mono ((pop_integrable_check hμ τ q).add
    ((pop_integrable_psi τ q).mul_const (q - θ))) (pop_integrable_check hμ τ θ) hle
  rw [integral_add (pop_integrable_check hμ τ q) ((pop_integrable_psi τ q).mul_const (q - θ)),
    integral_mul_const, pop_integral_psi] at hi
  linarith

/-- Hansen, proof of Theorem 24.2 (p. 808), second subgradient bound:
`E ρ_τ(Y − θ) ≥ E ρ_τ(Y − q) + (q − θ)(τ − P(Y ≤ q))`. -/
theorem pop_bound_right (hμ : Integrable id μ) (τ θ q : ℝ) :
    ∫ y, checkFn τ (y - q) ∂μ + (q - θ) * (τ - μ.real (Set.Iic q)) ≤
      ∫ y, checkFn τ (y - θ) ∂μ := by
  have hint : Integrable (fun y => (τ - if y - q ≤ 0 then (1 : ℝ) else 0)) μ := by
    have e : ∀ y, (τ - if y - q ≤ 0 then (1 : ℝ) else 0) =
        τ - (Set.Iic q).indicator (fun _ => (1 : ℝ)) y := by
      intro y
      simp only [Set.indicator, Set.mem_Iic, sub_nonpos]
    simp only [e]
    exact (integrable_const τ).sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
  have hle : ∀ y, checkFn τ (y - q) + (τ - if y - q ≤ 0 then 1 else 0) * (q - θ) ≤
      checkFn τ (y - θ) := by
    intro y
    have := checkFn_subgrad' τ (y - q) (y - θ)
    rwa [show y - θ - (y - q) = q - θ by ring] at this
  have hi : ∫ y, (checkFn τ (y - q) + (τ - if y - q ≤ 0 then 1 else 0) * (q - θ)) ∂μ ≤
      ∫ y, checkFn τ (y - θ) ∂μ := integral_mono ((pop_integrable_check hμ τ q).add
    (hint.mul_const (q - θ))) (pop_integrable_check hμ τ θ) hle
  rw [integral_add (pop_integrable_check hμ τ q) (hint.mul_const (q - θ)), integral_mul_const,
    pop_integral_psi'] at hi
  linarith

/-- Sufficiency: if `F(q−) ≤ τ ≤ F(q)` then `q` minimises `θ ↦ E ρ_τ(Y − θ)` (`E|Y| < ∞`). -/
theorem pop_isMinOn_of_le (hμ : Integrable id μ) {τ q : ℝ} (h1 : μ.real (Set.Iio q) ≤ τ)
    (h2 : τ ≤ μ.real (Set.Iic q)) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q := by
  intro θ _
  simp only [Set.mem_ofPred_eq]
  rcases le_total θ q with h | h
  · have := pop_bound_left hμ τ θ q
    nlinarith
  · have := pop_bound_right hμ τ θ q
    nlinarith

/-- Measure continuity from below: if `P(Y ≤ q − 1/(n+1)) ≤ c` for every `n` then
`P(Y < q) ≤ c`. -/
theorem pop_Iio_le_of_forall (q c : ℝ)
    (h : ∀ n : ℕ, μ.real (Set.Iic (q - 1 / ((n : ℝ) + 1))) ≤ c) : μ.real (Set.Iio q) ≤ c := by
  set s : ℕ → Set ℝ := fun n => Set.Iic (q - 1 / ((n : ℝ) + 1)) with hs
  have hmono : Monotone s := by
    intro m n hmn
    refine Set.Iic_subset_Iic.2 ?_
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hU : (⋃ n, s n) = Set.Iio q := by
    ext x
    simp only [Set.mem_iUnion, hs, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  exact le_of_tendsto' ht' fun n => h n

/-- Measure continuity from above: if `c ≤ P(Y < q + 1/(n+1))` for every `n` then
`c ≤ P(Y ≤ q)`. -/
theorem pop_le_Iic_of_forall (q c : ℝ)
    (h : ∀ n : ℕ, c ≤ μ.real (Set.Iio (q + 1 / ((n : ℝ) + 1)))) : c ≤ μ.real (Set.Iic q) := by
  set s : ℕ → Set ℝ := fun n => Set.Iio (q + 1 / ((n : ℝ) + 1)) with hs
  have hmono : Antitone s := by
    intro m n hmn
    refine Set.Iio_subset_Iio ?_
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hI : (⋂ n, s n) = Set.Iic q := by
    ext x
    simp only [Set.mem_iInter, hs, Set.mem_Iic, Set.mem_Iio]
    constructor
    · intro hx
      by_contra hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hc))
      have := hx n
      linarith
    · intro hx n
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => measurableSet_Iio.nullMeasurableSet)
    hmono ⟨0, measure_ne_top μ _⟩
  rw [hI] at ht
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  exact ge_of_tendsto' ht' fun n => h n

/-- Necessity: every minimiser `q` of `θ ↦ E ρ_τ(Y − θ)` satisfies `F(q−) ≤ τ ≤ F(q)`. -/
theorem pop_le_of_isMinOn (hμ : Integrable id μ) {τ q : ℝ}
    (hq : IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q) :
    μ.real (Set.Iio q) ≤ τ ∧ τ ≤ μ.real (Set.Iic q) := by
  -- `0 ≤ E ρ(Y − θ) − E ρ(Y − q) ≤ (q − θ)(τ − P(Y < θ))`
  have key : ∀ θ, 0 ≤ (q - θ) * (τ - μ.real (Set.Iio θ)) := by
    intro θ
    have h1 := pop_bound_left hμ τ q θ
    have h2 : ∫ y, checkFn τ (y - q) ∂μ ≤ ∫ y, checkFn τ (y - θ) ∂μ := hq (Set.mem_univ θ)
    nlinarith
  constructor
  · refine pop_Iio_le_of_forall q τ fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := key (q - 1 / ((n : ℝ) + 1) / 2)
    have hlt : μ.real (Set.Iic (q - 1 / ((n : ℝ) + 1))) ≤
        μ.real (Set.Iio (q - 1 / ((n : ℝ) + 1) / 2)) :=
      measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
    nlinarith
  · refine pop_le_Iic_of_forall q τ fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := key (q + 1 / ((n : ℝ) + 1))
    nlinarith

/-- **The minimisers of the expected check loss**: for `E|Y| < ∞`, `q` minimises
`θ ↦ E ρ_τ(Y − θ)` iff `F(q−) ≤ τ ≤ F(q)` (the `τ`-quantiles of `Y`). -/
theorem pop_isMinOn_iff (hμ : Integrable id μ) (τ q : ℝ) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ q ↔
      μ.real (Set.Iio q) ≤ τ ∧ τ ≤ μ.real (Set.Iic q) :=
  ⟨pop_le_of_isMinOn hμ, fun h => pop_isMinOn_of_le hμ h.1 h.2⟩

/-- The generalised inverse `q_τ = inf {x : F(x) ≥ τ}` satisfies `F(q_τ−) ≤ τ ≤ F(q_τ)` for every
law and `0 < τ < 1`. -/
theorem quantile_bracket {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    μ.real (Set.Iio (quantile (cdf μ) τ)) ≤ τ ∧ τ ≤ μ.real (Set.Iic (quantile (cdf μ) τ)) := by
  have h0 := tendsto_cdf_atBot μ
  have h1 := tendsto_cdf_atTop μ
  set q := quantile (cdf μ) τ
  refine ⟨?_, ?_⟩
  · refine pop_Iio_le_of_forall q τ fun n => ?_
    have hlt : q - 1 / ((n : ℝ) + 1) < q := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [← cdf_eq_real]
    exact ((lt_quantile_iff h0 h1 hτ0 hτ1 _).1 hlt).le
  · rw [← cdf_eq_real]
    exact quantile_le_cdf h0 h1 hτ0 hτ1

/-- The generalised-inverse quantile minimises the expected check loss, for every law with
`E|Y| < ∞` and `0 < τ < 1` (no continuity needed). -/
theorem quantile_isMinOn (hμ : Integrable id μ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ (quantile (cdf μ) τ) :=
  pop_isMinOn_of_le hμ (quantile_bracket hτ0 hτ1).1 (quantile_bracket hτ0 hτ1).2

/-- Without atoms, `F(q_τ−) = F(q_τ) = τ`. -/
theorem quantile_Iio_eq (hatom : ∀ x, μ {x} = 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    μ.real (Set.Iio (quantile (cdf μ) τ)) = τ := by
  rw [quantile_measureReal_Iio μ hatom]
  exact cdf_quantile_eq (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
    (quantile_cdf_continuous μ hatom) hτ0 hτ1

/-- (24.11) for a law: without atoms `E ψ_τ(Y − q_τ) = 0`. -/
theorem pop_eq_24_11 (hatom : ∀ x, μ {x} = 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ y, psiTau τ (y - quantile (cdf μ) τ) ∂μ = 0 := by
  rw [pop_integral_psi, quantile_Iio_eq hatom hτ0 hτ1, sub_self]

/-- **Uniqueness, corrected** (Hansen, Theorem 24.2, "unique minimizer"): if `F < τ` to the left
of `q` and `F > τ` to the right (e.g. `F` continuous and strictly increasing at `q`), then `q` is
the only minimiser of `θ ↦ E ρ_τ(Y − θ)`. -/
theorem theorem_24_2_unique (hμ : Integrable id μ) {τ q : ℝ}
    (hlt : ∀ x < q, cdf μ x < τ) (hgt : ∀ x, q < x → τ < cdf μ x) {θ : ℝ}
    (hθ : IsMinOn (fun θ => ∫ y, checkFn τ (y - θ) ∂μ) Set.univ θ) : θ = q := by
  obtain ⟨h1, h2⟩ := pop_le_of_isMinOn hμ hθ
  rcases lt_trichotomy θ q with h | h | h
  · have := hlt θ h
    rw [cdf_eq_real] at this
    linarith
  · exact h
  · have hm : q < (q + θ) / 2 := by linarith
    have := hgt _ hm
    rw [cdf_eq_real] at this
    have hle : μ.real (Set.Iic ((q + θ) / 2)) ≤ μ.real (Set.Iio θ) :=
      measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
    linarith

/-! ### The derivative of the expected check loss -/

/-- Without an atom at `θ`, the distribution function is continuous at `θ`. -/
theorem cdf_continuousAt_of_noatom {θ : ℝ} (hθ : μ {θ} = 0) : ContinuousAt (cdf μ) θ := by
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton θ
  rw [measure_cdf, hθ, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) h

/-- **The derivative of the expected check loss** (Hansen, proof of Theorem 24.2, p. 808,
corrected sign): if `E|Y| < ∞` and `P(Y = θ) = 0`, then
`d/dθ E ρ_τ(Y − θ) = F(θ) − τ`. -/
theorem pop_hasDerivAt (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (cdf μ θ - τ) θ := by
  set G : ℝ → ℝ := fun t => ∫ y, checkFn τ (y - t) ∂μ with hG
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  have hc := cdf_continuousAt_of_noatom hθ
  -- two-sided bounds on the slope
  have hlow : ∀ s, (s - θ) * (cdf μ θ - τ) ≤ G s - G θ := by
    intro s
    have := pop_bound_left hμ τ s θ
    rw [hIio] at this
    simp only [hG]
    nlinarith
  have hup : ∀ s, G s - G θ ≤ (s - θ) * (μ.real (Set.Iio s) - τ) := by
    intro s
    have := pop_bound_left hμ τ θ s
    simp only [hG]
    nlinarith
  rw [hasDerivAt_iff_tendsto_slope]
  set L : ℝ → ℝ := fun s => min (cdf μ θ) (cdf μ (2 * s - θ)) - τ with hL
  set U : ℝ → ℝ := fun s => max (cdf μ θ) (cdf μ s) - τ with hU
  have hLt : Tendsto L (𝓝[≠] θ) (𝓝 (cdf μ θ - τ)) := by
    have hlin : Tendsto (fun s : ℝ => 2 * s - θ) (𝓝 θ) (𝓝 θ) := by
      have : Tendsto (fun s : ℝ => 2 * s - θ) (𝓝 θ) (𝓝 (2 * θ - θ)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto θ
      rwa [show 2 * θ - θ = θ by ring] at this
    have h2 := (hc.tendsto.comp hlin).mono_left (nhdsWithin_le_nhds (s := {θ}ᶜ))
    have := (tendsto_const_nhds (x := cdf μ θ)).min h2
    rw [min_self] at this
    exact this.sub_const τ
  have hUt : Tendsto U (𝓝[≠] θ) (𝓝 (cdf μ θ - τ)) := by
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {θ}ᶜ))
    have := (tendsto_const_nhds (x := cdf μ θ)).max h2
    rw [max_self] at this
    exact this.sub_const τ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLt hUt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ θ := hs
    rw [slope_def_field]
    rcases hs'.lt_or_gt with h | h
    · -- `s < θ`: slope ≥ F(2s − θ) − τ ≥ L s
      have hneg : s - θ < 0 := by linarith
      have hb := hup s
      have hF : cdf μ (2 * s - θ) ≤ μ.real (Set.Iio s) := by
        rw [cdf_eq_real]
        exact measureReal_mono (Set.Iic_subset_Iio.2 (by linarith))
      rw [le_div_iff_of_neg hneg]
      have : L s ≤ cdf μ (2 * s - θ) - τ := by
        simp only [hL]
        linarith [min_le_right (cdf μ θ) (cdf μ (2 * s - θ))]
      nlinarith
    · have hpos : 0 < s - θ := by linarith
      rw [le_div_iff₀ hpos]
      have : L s ≤ cdf μ θ - τ := by
        simp only [hL]
        linarith [min_le_left (cdf μ θ) (cdf μ (2 * s - θ))]
      nlinarith [hlow s]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ θ := hs
    rw [slope_def_field]
    rcases hs'.lt_or_gt with h | h
    · have hneg : s - θ < 0 := by linarith
      rw [div_le_iff_of_neg hneg]
      have : cdf μ θ - τ ≤ U s := by
        simp only [hU]
        linarith [le_max_left (cdf μ θ) (cdf μ s)]
      nlinarith [hlow s]
    · have hpos : 0 < s - θ := by linarith
      rw [div_le_iff₀ hpos]
      have hF : μ.real (Set.Iio s) ≤ cdf μ s := by
        rw [cdf_eq_real]
        exact measureReal_mono Set.Iio_subset_Iic_self
      have : cdf μ s - τ ≤ U s := by
        simp only [hU]
        linarith [le_max_right (cdf μ θ) (cdf μ s)]
      nlinarith [hup s]

/-- The derivative equals `−E ψ_τ(Y − θ)` (the correctly signed form of p. 808). -/
theorem pop_hasDerivAt_neg_psi (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (-∫ y, psiTau τ (y - θ) ∂μ) θ := by
  have h := pop_hasDerivAt hμ τ hθ
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  rwa [pop_integral_psi, hIio, neg_sub]

/-- **Printed error** (Hansen, proof of Theorem 24.2, p. 808): the displayed
`d/dθ E ρ_τ(Y − θ) = E ψ_τ(Y − θ)` is false wherever `F(θ) ≠ τ` (the true derivative is
`−E ψ_τ(Y − θ) = F(θ) − τ`, `pop_hasDerivAt`). -/
theorem pop_deriv_printed_false (hμ : Integrable id μ) (τ : ℝ) {θ : ℝ} (hθ : μ {θ} = 0)
    (hne : cdf μ θ ≠ τ) :
    ¬ HasDerivAt (fun t => ∫ y, checkFn τ (y - t) ∂μ) (∫ y, psiTau τ (y - θ) ∂μ) θ := by
  intro h
  have h' := (pop_hasDerivAt_neg_psi hμ τ hθ).unique h
  have h'' := pop_hasDerivAt hμ τ hθ
  rw [pop_integral_psi] at h'
  have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
  rw [hIio] at h'
  exact hne (by linarith)

omit [IsProbabilityMeasure μ] in
/-- `E|Y − θ| = 2 E ρ_{1/2}(Y − θ)`. -/
theorem pop_abs_eq (θ : ℝ) :
    ∫ y, |y - θ| ∂μ = 2 * ∫ y, checkFn (1 / 2) (y - θ) ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => example_lad (y - θ))

/-- Hansen, proof of Theorem 24.1 (p. 808), corrected sign: without an atom at `θ`,
`d/dθ E|Y − θ| = 2F(θ) − 1 = −E sgn(Y − θ)`. -/
theorem pop_hasDerivAt_abs (hμ : Integrable id μ) {θ : ℝ} (hθ : μ {θ} = 0) :
    HasDerivAt (fun t => ∫ y, |y - t| ∂μ) (2 * cdf μ θ - 1) θ ∧
      2 * cdf μ θ - 1 = -∫ y, sgnH (y - θ) ∂μ := by
  have e : (fun t => ∫ y, |y - t| ∂μ) = fun t => 2 * ∫ y, checkFn (1 / 2) (y - t) ∂μ :=
    funext pop_abs_eq
  refine ⟨?_, ?_⟩
  · rw [e]
    have := (pop_hasDerivAt hμ (1 / 2) hθ).const_mul 2
    convert this using 1
    ring
  · rw [pop_integral_sgn_noatom hθ]
    have hIio : μ.real (Set.Iio θ) = cdf μ θ := by
      rw [cdf_eq_real, measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' hθ)]
    rw [hIio]
    ring

/-- **Printed error** (Hansen, proof of Theorem 24.1, p. 808): the displayed
`d/dθ E|Y − θ| = E sgn(Y − θ)` is false wherever `F(θ) ≠ 1/2`. -/
theorem pop_deriv_abs_printed_false (hμ : Integrable id μ) {θ : ℝ} (hθ : μ {θ} = 0)
    (hne : cdf μ θ ≠ 1 / 2) :
    ¬ HasDerivAt (fun t => ∫ y, |y - t| ∂μ) (∫ y, sgnH (y - θ) ∂μ) θ := by
  intro h
  obtain ⟨hd, he⟩ := pop_hasDerivAt_abs hμ hθ
  have := hd.unique h
  exact hne (by linarith)

/-! ### Theorems 24.1 and 24.2 for a random variable -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- **Theorem 24.2**, (24.11) (Hansen, p. 795): if `Y` is continuously distributed (no atoms),
the quantile `q_τ` (`0 < τ < 1`) satisfies `E ψ_τ(Y − q_τ) = 0`. -/
theorem theorem_24_2_eq_24_11 (hY : Measurable Y) (hatom : ∀ x, P {ω | Y ω = x} = 0) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∫ ω, psiTau τ (Y ω - quantile (cdf (P.map Y)) τ) ∂P = 0 := by
  have hatom' : ∀ x, P.map Y {x} = 0 := fun x => by
    rw [Measure.map_apply hY (measurableSet_singleton x)]
    exact hatom x
  have hm : Measurable fun y => psiTau τ (y - quantile (cdf (P.map Y)) τ) := by
    simp only [psiTau_sub_eq]
    exact measurable_const.sub (measurable_const.indicator measurableSet_Iio)
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable]
  exact pop_eq_24_11 hatom' hτ0 hτ1

/-- **Theorem 24.2**, (24.12) (Hansen, p. 795): if in addition `E|Y| < ∞`, `q_τ` minimises
`θ ↦ E ρ_τ(Y − θ)`. (No continuity is needed for this part: `quantile_isMinOn`.) -/
theorem theorem_24_2_eq_24_12 (hY : Measurable Y) (hint : Integrable Y P) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsMinOn (fun θ => ∫ ω, checkFn τ (Y ω - θ) ∂P) Set.univ (quantile (cdf (P.map Y)) τ) := by
  have hμ : Integrable id (P.map Y) := (integrable_map_measure
    aestronglyMeasurable_id hY.aemeasurable).2 hint
  have e : ∀ θ, ∫ ω, checkFn τ (Y ω - θ) ∂P = ∫ y, checkFn τ (y - θ) ∂(P.map Y) := fun θ =>
    (integral_map hY.aemeasurable
      ((continuous_checkFn τ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable).symm
  simp only [e]
  exact quantile_isMinOn hμ hτ0 hτ1

/-- **Theorem 24.1**, (24.2) (Hansen, p. 790): if `Y` is continuously distributed (no atoms), the
median `m = q_{1/2}` satisfies `E sgn(Y − m) = 0`. -/
theorem theorem_24_1_eq_24_2 (hY : Measurable Y) (hatom : ∀ x, P {ω | Y ω = x} = 0) :
    ∫ ω, sgnH (Y ω - quantile (cdf (P.map Y)) (1 / 2)) ∂P = 0 := by
  have hatom' : ∀ x, P.map Y {x} = 0 := fun x => by
    rw [Measure.map_apply hY (measurableSet_singleton x)]
    exact hatom x
  have hm : Measurable fun y => sgnH (y - quantile (cdf (P.map Y)) (1 / 2)) := by
    have : Measurable sgnH := by
      have e : sgnH = fun x => (Set.Ioi 0).indicator (fun _ => (1 : ℝ)) x -
          (Set.Iio 0).indicator (fun _ => (1 : ℝ)) x :=
        funext fun x => by simp only [sgnH_eq, Set.indicator, Set.mem_Ioi, Set.mem_Iio]
      rw [e]
      exact (measurable_const.indicator measurableSet_Ioi).sub
        (measurable_const.indicator measurableSet_Iio)
    exact this.comp (measurable_id.sub measurable_const)
  rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable,
    pop_integral_sgn_noatom (hatom' _), quantile_Iio_eq hatom' (by norm_num) (by norm_num)]
  norm_num

/-- **Theorem 24.1**, (24.3) (Hansen, p. 790): if `E|Y| < ∞`, the median minimises
`θ ↦ E|Y − θ|`. -/
theorem theorem_24_1_eq_24_3 (hY : Measurable Y) (hint : Integrable Y P) :
    IsMinOn (fun θ => ∫ ω, |Y ω - θ| ∂P) Set.univ (quantile (cdf (P.map Y)) (1 / 2)) := by
  have h := theorem_24_2_eq_24_12 hY hint (τ := 1 / 2) (by norm_num) (by norm_num)
  intro θ _
  have h1 := h (Set.mem_univ θ)
  simp only [Set.mem_ofPred_eq] at h1 ⊢
  have e : ∀ t, ∫ ω, |Y ω - t| ∂P = 2 * ∫ ω, checkFn (1 / 2) (Y ω - t) ∂P := fun t => by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => example_lad (Y ω - t))
  rw [e, e]
  linarith

/-- **Theorem 24.1, uniqueness, corrected**: if `F < 1/2` to the left of `m` and `F > 1/2` to
the right, `m` is the only minimiser of `θ ↦ E|Y − θ|`. -/
theorem theorem_24_1_unique (hμ : Integrable id μ) {m : ℝ}
    (hlt : ∀ x < m, cdf μ x < 1 / 2) (hgt : ∀ x, m < x → 1 / 2 < cdf μ x) {θ : ℝ}
    (hθ : IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ θ) : θ = m := by
  refine theorem_24_2_unique hμ hlt hgt fun t _ => ?_
  have h := hθ (Set.mem_univ t)
  simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
  linarith

/-! ### The printed uniqueness claim -/

/-- A law without atoms with a flat distribution function at level `1/2`: half the mass uniform
on `[0, 1]`, half uniform on `[2, 3]` (`F = 1/2` on `[1, 2]`). -/
noncomputable def flatLaw : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Set.Icc 0 1) +
    (1 / 2 : ENNReal) • volume.restrict (Set.Icc 2 3)

/-- `flatLaw` is a probability measure. -/
theorem flatLaw_isProb : IsProbabilityMeasure flatLaw := by
  constructor
  simp only [flatLaw, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_two_add_inv_two

/-- `flatLaw` has no atoms. -/
theorem flatLaw_noatom (x : ℝ) : flatLaw {x} = 0 := by
  have h : ∀ s : Set ℝ, volume.restrict s {x} = 0 := fun s => by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [flatLaw, h]

/-- `flatLaw` has a finite mean. -/
theorem flatLaw_integrable : Integrable id flatLaw :=
  ((show Integrable id (volume.restrict (Set.Icc (0 : ℝ) 1)) from
      continuous_id.integrableOn_Icc).smul_measure (by simp)).add_measure
    ((show Integrable id (volume.restrict (Set.Icc (2 : ℝ) 3)) from
      continuous_id.integrableOn_Icc).smul_measure (by simp))

/-- `F(1) = 1/2` and `P(Y < 2) ≤ 1/2` for `flatLaw`. -/
theorem flatLaw_cdf : flatLaw (Set.Iic 1) = 1 / 2 ∧ flatLaw (Set.Iio 2) ≤ 1 / 2 := by
  have e1 : Set.Iic (1 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 1 := Set.inter_eq_right.2 fun x hx => hx.2
  have e2 : Set.Iic (1 : ℝ) ∩ Set.Icc 2 3 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1, h.2.1]
  have e3 : Set.Iio (2 : ℝ) ∩ Set.Icc 2 3 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    intro h
    linarith [h.1, h.2.1]
  refine ⟨?_, ?_⟩
  · simp only [flatLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iic, e1, e2, Real.volume_Icc, measure_empty]
    norm_num
  · simp only [flatLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iio, e3, measure_empty, mul_zero, add_zero]
    calc (1 / 2 : ENNReal) * volume (Set.Iio (2 : ℝ) ∩ Set.Icc (0 : ℝ) 1)
        ≤ 1 / 2 * volume (Set.Icc (0 : ℝ) 1) := by
          exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
      _ = 1 / 2 := by simp

/-- **Printed error** (Hansen, Theorems 24.1–24.2 and their proofs, pp. 790, 795, 808: "`m` is
the unique minimizer" for continuously distributed `Y`): `flatLaw` has no atoms and a finite
mean, yet both `1` and `2` minimise `θ ↦ E|Y − θ|`. Uniqueness needs `F` strictly increasing at
the median (`theorem_24_1_unique`). -/
theorem theorem_24_1_unique_printed_false :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 0) ∧ Integrable id μ ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ 1 ∧
      IsMinOn (fun θ => ∫ y, |y - θ| ∂μ) Set.univ 2 := by
  have hP := flatLaw_isProb
  obtain ⟨h1, h2⟩ := flatLaw_cdf
  have hr1 : flatLaw.real (Set.Iic 1) = 1 / 2 := by
    rw [measureReal_def, h1]
    norm_num
  have hr2 : flatLaw.real (Set.Iio 2) ≤ 1 / 2 := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (by norm_num) h2
    simpa using this
  have hle1 : flatLaw.real (Set.Iio 1) ≤ flatLaw.real (Set.Iic 1) :=
    measureReal_mono Set.Iio_subset_Iic_self
  have hle2 : flatLaw.real (Set.Iic 1) ≤ flatLaw.real (Set.Iic 2) :=
    measureReal_mono (Set.Iic_subset_Iic.2 (by norm_num))
  have habs : ∀ q, IsMinOn (fun θ => ∫ y, checkFn (1 / 2) (y - θ) ∂flatLaw) Set.univ q →
      IsMinOn (fun θ => ∫ y, |y - θ| ∂flatLaw) Set.univ q := by
    intro q hq t _
    have h := hq (Set.mem_univ t)
    simp only [Set.mem_ofPred_eq, pop_abs_eq] at h ⊢
    linarith
  refine ⟨flatLaw, hP, flatLaw_noatom, flatLaw_integrable, habs _ ?_, habs _ ?_⟩
  · exact pop_isMinOn_of_le flatLaw_integrable (by linarith) (by linarith)
  · exact pop_isMinOn_of_le flatLaw_integrable hr2 (by linarith)

end Hansen.QuantileRegression
