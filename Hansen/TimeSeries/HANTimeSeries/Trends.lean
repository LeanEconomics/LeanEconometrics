/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Time trends (Hansen §14.42, pp. 491–493)

Bruce E. Hansen, *Econometrics* (2022), **Theorem 14.36**: for every `r > 0`,
`n^{−1−r} Σ_{t=1}^n t^r → 1/(1 + r)` (`theorem_14_36`), and its two uses
`n^{−2} Σ t → 1/2`, `n^{−3} Σ t² → 1/3` (`theorem_14_36_one`, `theorem_14_36_two`).

Hansen calls it the limit of a Riemann sum for `∫₀¹ xʳ dx`. The proof here brackets the sum
between the integrals `∫₀ⁿ xʳ dx = n^{r+1}/(r + 1)` and `∫₁^{n+1} xʳ dx ≤ (n + 1)^{r+1}/(r + 1)`
(monotone comparison, Mathlib's `MonotoneOn.integral_le_sum`, `MonotoneOn.sum_le_integral`).
The limit of the trend design matrix (p. 493) is F4's `eq_2_12_10`.
-/

namespace Hansen.TimeSeries

open Filter Topology

/-- The sum `Σ_{t=1}^n t^r` as a sum over `range n`. -/
theorem trend_sum_eq (r : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r = ∑ i ∈ Finset.range n, ((1 : ℝ) + i) ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    push_cast
    ring_nf

/-- Lower bound `n^{r+1}/(r + 1) ≤ Σ_{t=1}^n t^r`. -/
theorem trend_lower {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (n : ℝ) ^ (r + 1) / (r + 1) ≤ ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ r) (Set.Icc (0 : ℝ) ((0 : ℝ) + (n : ℕ))) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx.1 hxy hr.le
  have h := MonotoneOn.integral_le_sum (x₀ := 0) (a := n) hmono
  rw [integral_rpow (Or.inl (by linarith)), zero_add,
    Real.zero_rpow (by linarith), sub_zero] at h
  rw [trend_sum_eq]
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  push_cast
  ring_nf

/-- Upper bound `Σ_{t=1}^n t^r ≤ (n + 1)^{r+1}/(r + 1)`. -/
theorem trend_upper {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r ≤ ((n : ℝ) + 1) ^ (r + 1) / (r + 1) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ r) (Set.Icc (1 : ℝ) ((1 : ℝ) + (n : ℕ))) :=
    fun x hx y _ hxy => Real.rpow_le_rpow (by linarith [hx.1]) hxy hr.le
  have h := MonotoneOn.sum_le_integral (x₀ := 1) (a := n) hmono
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow] at h
  rw [trend_sum_eq]
  refine h.trans ?_
  rw [add_comm (1 : ℝ)]
  gcongr
  linarith

/-- Hansen, **Theorem 14.36** (p. 492): for any `r > 0`, `n^{−1−r} Σ_{t=1}^n t^r → 1/(1 + r)`. -/
theorem theorem_14_36 {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-1 - r) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ r) atTop
      (𝓝 (1 / (1 + r))) := by
  have hr1 : 0 < r + 1 := by linarith
  -- `((n + 1)/n)^{r+1} → 1`
  have hq : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / n) ^ (r + 1) / (r + 1)) atTop
      (𝓝 (1 / (1 + r))) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
      have := tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    have h2 := ((Real.continuousAt_rpow_const 1 (r + 1) (Or.inl one_ne_zero)).tendsto.comp
      h1).div_const (r + 1)
    rw [Real.one_rpow] at h2
    rw [show (1 : ℝ) / (1 + r) = 1 / (r + 1) by rw [add_comm]]
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl := trend_lower hr n
    have hp : 0 < (n : ℝ) ^ (-1 - r) := Real.rpow_pos_of_pos hn' _
    have e : (n : ℝ) ^ (-1 - r) * ((n : ℝ) ^ (r + 1) / (r + 1)) = 1 / (1 + r) := by
      rw [mul_div_assoc', ← Real.rpow_add hn', show -1 - r + (r + 1) = (0 : ℝ) by ring,
        Real.rpow_zero, add_comm]
    calc 1 / (1 + r) = (n : ℝ) ^ (-1 - r) * ((n : ℝ) ^ (r + 1) / (r + 1)) := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hp.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hu := trend_upper hr n
    have hp : 0 < (n : ℝ) ^ (-1 - r) := Real.rpow_pos_of_pos hn' _
    have e : (n : ℝ) ^ (-1 - r) * (((n : ℝ) + 1) ^ (r + 1) / (r + 1)) =
        (((n : ℝ) + 1) / n) ^ (r + 1) / (r + 1) := by
      rw [Real.div_rpow (by positivity) hn'.le, show (-1 - r) = -(r + 1) by ring,
        Real.rpow_neg hn'.le]
      field_simp
    calc _ ≤ (n : ℝ) ^ (-1 - r) * (((n : ℝ) + 1) ^ (r + 1) / (r + 1)) :=
          mul_le_mul_of_nonneg_left hu hp.le
      _ = _ := e

/-- Hansen, p. 492: `n^{−2} Σ_{t=1}^n t → 1/2` (Theorem 14.36 with `r = 1`). -/
theorem theorem_14_36_one :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ)) atTop
      (𝓝 (1 / 2)) := by
  have h := theorem_14_36 (r := 1) one_pos
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
  refine h.congr fun n => ?_
  rw [show (-1 - 1 : ℝ) = -2 by norm_num]
  simp only [Real.rpow_one]

/-- Hansen, p. 492: `n^{−3} Σ_{t=1}^n t² → 1/3` (Theorem 14.36 with `r = 2`). -/
theorem theorem_14_36_two :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-3 : ℝ) * ∑ t ∈ Finset.Icc 1 n, (t : ℝ) ^ 2) atTop
      (𝓝 (1 / 3)) := by
  have h := theorem_14_36 (r := 2) two_pos
  rw [show (1 : ℝ) / (1 + 2) = 1 / 3 by norm_num] at h
  refine h.congr fun n => ?_
  rw [show (-1 - 2 : ℝ) = -3 by norm_num]
  simp only [Real.rpow_two]

end Hansen.TimeSeries
