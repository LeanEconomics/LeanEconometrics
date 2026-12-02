/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANHypothesisTesting.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Confidence intervals by test inversion and Bonferroni corrections

Hansen, *Econometrics* (2022), §§9.19–9.20, pp. 243–245.

Proved:
* §9.19 (test inversion): for any test statistic `T(θ)` and critical value `c`, the confidence
  set `Ĉ = {θ : T(θ) ≤ c}` has coverage `P[θ ∈ Ĉ] = P[Accept | θ] = 1 − P[Type I error]`
  (`inv_coverage`), and asymptotic coverage `1 − α` whenever the test has asymptotic size `α`
  (`inv_coverage_tendsto`); (9.16) the interval `θ̂ ± c·s(θ̂)` is `{θ : |T(θ)| ≤ c}` (Hansen Ch 7
  `inf_mem_ci_iff`); for `β₂ ≠ 0`, `θ = β₁/β₂` iff `β₁ − θβ₂ = 0` (`inv_ratio_linear`).
* §9.20 (Bonferroni): `{min_j p_j < α} = ⋃_j {p_j < α}` (`bonf_min_lt_iff`), Boole's inequality
  `P[min_j p_j < α] ≤ Σ_j P[p_j < α]` (`bonf_le_sum`); if each `P[p_j < α] → α` the bound tends
  to `kα` (`bonf_asymptotic`), and with the corrected level `α/k` it tends to `α`
  (`bonf_corrected`); asymptotically uniform p-values satisfy `P[p_j < u] → u`
  (`bonf_uniform_lt`); the numerical illustration (`bonf_examples`).

Printed slip (p. 245): Boole's inequality is written `P[⋃ⱼ Aⱼ] ≤ Σⱼ P[A_k]` (index `k` for `j`).
-/

namespace Hansen.HypothesisTesting

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### §9.19 Test inversion -/

/-- Hansen, §9.19, p. 243: for a test "accept if `T(θ) ≤ c`", the confidence set
`Ĉ = {θ : T(θ) ≤ c}` covers `θ` exactly when the test accepts, so
`P[θ ∈ Ĉ] = P[Accept | θ] = 1 − P[T(θ) > c]`. -/
theorem inv_coverage {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Θ → Ω → ℝ) (hT : ∀ θ, Measurable (T θ)) (c : ℝ) (θ : Θ) :
    P.real {ω | θ ∈ {θ' | T θ' ω ≤ c}} = P.real {ω | T θ ω ≤ c} ∧
      P.real {ω | T θ ω ≤ c} = 1 - rejProb P (T θ) c := by
  refine ⟨rfl, ?_⟩
  rw [basic_power_eq P (hT θ) c]
  ring

/-- Hansen, §9.19, p. 243: inverting a test of asymptotic size `α` gives a confidence set of
asymptotic coverage `1 − α`. -/
theorem inv_coverage_tendsto {Ω Θ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Θ → ℕ → Ω → ℝ) (hT : ∀ θ n, Measurable (T θ n)) (c : ℝ)
    (θ : Θ) {α : ℝ} (hα : Tendsto (fun n => rejProb P (T θ n) c) atTop (𝓝 α)) :
    Tendsto (fun n => P.real {ω | θ ∈ {θ' | T θ' n ω ≤ c}}) atTop (𝓝 (1 - α)) := by
  have h : ∀ n, P.real {ω | θ ∈ {θ' | T θ' n ω ≤ c}} = 1 - rejProb P (T θ n) c := fun n => by
    rw [basic_power_eq P (hT θ n) c]
    simp only [Set.mem_ofPred_eq]
    ring
  simp_rw [h]
  exact hα.const_sub 1

/-- Hansen, p. 244: for `β₂ ≠ 0` the nonlinear hypothesis `θ = β₁/β₂` is the linear restriction
`β₁ − θβ₂ = 0`. -/
theorem inv_ratio_linear {β₁ β₂ θ : ℝ} (h₂ : β₂ ≠ 0) : θ = β₁ / β₂ ↔ β₁ - θ * β₂ = 0 := by
  rw [eq_div_iff h₂, sub_eq_zero, eq_comm]

/-! ### §9.20 Bonferroni -/

/-- Hansen, p. 244: one of `k` tests is "significant" iff the smallest p-value is below `α`:
`{min_j p_j < α} = ⋃_j {p_j < α}`. -/
theorem bonf_min_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℝ) (α : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty p < α ↔ ∃ j, p j < α := by
  rw [Finset.inf'_lt_iff]
  simp

/-- Hansen, p. 245 (Boole's inequality): `P[min_j p_j < α] ≤ Σ_j P[p_j < α]`. -/
theorem bonf_le_sum {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → Ω → ℝ) (α : ℝ) :
    P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j ω) < α} ≤
      ∑ j, P.real {ω | p j ω < α} := by
  have hset : {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j ω) < α} =
      ⋃ j, {ω | p j ω < α} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact bonf_min_lt_iff (fun j => p j ω) α
  rw [hset]
  exact measureReal_iUnion_fintype_le _

/-- Hansen, p. 245: if each test has `P[p_j < α] → α`, the familywise rejection probability
`P[min_j p_j < α]` is bounded by `Σ_j P[p_j < α] → kα`. -/
theorem bonf_asymptotic {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → ℕ → Ω → ℝ) {α : ℝ}
    (hp : ∀ j, Tendsto (fun n => P.real {ω | p j n ω < α}) atTop (𝓝 α)) :
    (∀ n, P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j n ω) < α} ≤
      ∑ j, P.real {ω | p j n ω < α}) ∧
      Tendsto (fun n => ∑ j, P.real {ω | p j n ω < α}) atTop (𝓝 (Fintype.card ι * α)) := by
  refine ⟨fun n => bonf_le_sum P (fun j => p j n) α, ?_⟩
  have h := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => hp j
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Hansen, p. 245: with the Bonferroni level `α/k` (if each `P[p_j < α/k] → α/k`), the
familywise rejection probability is bounded by `Σ_j P[p_j < α/k] → α`. -/
theorem bonf_corrected {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    [Fintype ι] [Nonempty ι] (p : ι → ℕ → Ω → ℝ) {α : ℝ}
    (hp : ∀ j, Tendsto (fun n => P.real {ω | p j n ω < α / Fintype.card ι}) atTop
      (𝓝 (α / Fintype.card ι))) :
    (∀ n, P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun j => p j n ω) <
        α / Fintype.card ι} ≤ ∑ j, P.real {ω | p j n ω < α / Fintype.card ι}) ∧
      Tendsto (fun n => ∑ j, P.real {ω | p j n ω < α / Fintype.card ι}) atTop (𝓝 α) := by
  obtain ⟨h1, h2⟩ := bonf_asymptotic P p hp
  refine ⟨h1, ?_⟩
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rwa [mul_div_cancel₀ α hk] at h2

/-- Portmanteau for lower half-lines: if `X →d Z` and `Z` has no atom at `u`, then
`P[X < u] → P[Z < u]`. -/
theorem inv_tendsto_lt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ}
    {Z : Ω' → ℝ} (h : TendstoInDistribution X atTop Z (fun _ => P) P') {u : ℝ}
    (hu : P' (Z ⁻¹' {u}) = 0) :
    Tendsto (fun n => P.real {ω | X n ω < u}) atTop (𝓝 (P'.real {ω | Z ω < u})) := by
  have hfr : (P'.map Z) (frontier (Set.Iio u)) = 0 := by
    rw [frontier_Iio, Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (measurableSet_singleton u)]
    exact hu
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Iio u) hfr
  simp only [ProbabilityMeasure.coe_mk] at h1
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Iio] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iio]
  rfl

/-- Hansen, p. 244: an asymptotically uniform p-value (`p →d U[0, 1]`, Basic's
`basic_pValue_tendsto_uniform`) has `P[p < u] → u` for every `u ∈ [0, 1]`, which is the property
`lim P[p_j < α] = α` assumed in §9.20. -/
theorem bonf_uniform_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1))] {p : ℕ → Ω → ℝ}
    (hp : TendstoInDistribution p atTop id (fun _ => P) (volume.restrict (Set.Icc 0 1)))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun n => P.real {ω | p n ω < u}) atTop (𝓝 u) := by
  have hatom : (volume.restrict (Set.Icc (0 : ℝ) 1)) (id ⁻¹' {u}) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  have h := inv_tendsto_lt hp hatom
  rwa [show (volume.restrict (Set.Icc (0 : ℝ) 1)).real {ω | id ω < u} =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iio u) from rfl,
    basic_uniform_Iio hu0 hu1] at h

/-- Hansen, p. 245: the numerical illustration — individual p-values `0.04` and `0.15` give the
Bonferroni familywise p-value `2 × 0.04 = 0.08 > 0.05` (no rejection; `0.04 > 0.05/2`), while
`0.01` and `0.15` give `0.02 < 0.05` (rejection). -/
theorem bonf_examples : (2 : ℝ) * 0.04 = 0.08 ∧ (0.05 : ℝ) < 0.08 ∧ (0.05 : ℝ) / 2 < 0.04 ∧
    (2 : ℝ) * 0.01 = 0.02 ∧ (0.02 : ℝ) < 0.05 := by
  norm_num

end Hansen.HypothesisTesting
