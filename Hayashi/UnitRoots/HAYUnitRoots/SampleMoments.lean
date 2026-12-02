/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Sample moments of I(1) series: demeaning, detrending and their algebra

Hayashi, *Econometrics*, §9.2, pp. 568–572: the demeaned series (9.2.14), the detrended series
(9.2.16) and the statistics of Proposition 9.2,
`T⁻² Σ_{t=1}^T z_{t−1}²` (`urSq`) and `T⁻¹ Σ_{t=1}^T Δξ_t z_{t−1}` (`urCross`), for
`z = ξ, ξ^μ, ξ^τ`. A sample is a sequence `ξ : ℕ → ℝ` read at dates `0, …, T`; the sums over
`t = 1, …, T` of the book are sums over `k = t − 1 ∈ {0, …, T − 1}`.

* `demeanSeq T ξ k = ξ_k − (ξ_0 + ⋯ + ξ_{T−1})/T`, (9.2.14).
* `trendSlope`, `trendIntercept`: the OLS coefficients `δ̂`, `α̂` of the regression of `ξ_t` on
  `(1, t)`, `t = 0, …, T − 1`; `detrendSeq T ξ k = ξ_k − α̂ − δ̂ k`, (9.2.16). They are the OLS
  coefficients: the residuals satisfy the normal equations (`detrend_normal_one`,
  `detrend_normal_t`) whenever `T ≥ 2`.
* The sums `Σ_{k<T} k = T(T−1)/2`, `Σ k² = (T−1)T(2T−1)/6` (`smom_sum_id`, `smom_sum_sq`),
  summation by parts (`smom_sum_mul_diff`) and the identity
  `Δξ_t ξ_{t−1} = ½ (ξ_t² − ξ_{t−1}² − (Δξ_t)²)` summed (`smom_sum_diff_mul`), the algebra
  behind Analytical Exercise 1.
* `smom_urCross_eq`: `T⁻¹ Σ Δξ_t ξ_{t−1} = (ξ_T² − ξ_0²)/(2T) − (1/(2T)) Σ (Δξ_t)²`.
* Review Questions 9.2.4 and 9.2.5: the demeaned series does not depend on `ξ_0` (an added
  constant), the detrended series does not depend on an added linear trend `α + δ t`
  (`demeanSeq_add_const`, `detrendSeq_add_trend`).
-/

namespace Hayashi.UnitRoots

open Finset

/-- `T⁻² Σ_{t=1}^T z_{t−1}²`. -/
noncomputable def urSq (T : ℕ) (z : ℕ → ℝ) : ℝ := (1 / (T : ℝ) ^ 2) * ∑ k ∈ range T, z k ^ 2

/-- `T⁻¹ Σ_{t=1}^T Δξ_t z_{t−1}`. -/
noncomputable def urCross (T : ℕ) (ξ z : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) - ξ k) * z k

/-- `T⁻¹ Σ_{t=1}^T (Δξ_t)²`, the sample second moment of the increments. -/
noncomputable def incrSq (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2

/-- The mean `(ξ_0 + ⋯ + ξ_{T−1})/T` of the lagged values. -/
noncomputable def lagMean (T : ℕ) (ξ : ℕ → ℝ) : ℝ := (1 / (T : ℝ)) * ∑ k ∈ range T, ξ k

/-- Hayashi, (9.2.14), p. 568: the demeaned series `ξ_t^μ = ξ_t − (ξ_0 + ⋯ + ξ_{T−1})/T`. -/
noncomputable def demeanSeq (T : ℕ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ := ξ k - lagMean T ξ

/-- The OLS slope `δ̂` of `ξ_t` on `(1, t)`, `t = 0, …, T − 1`:
`δ̂ = (Σ t ξ_t − t̄ Σ ξ_t)/Σ (t − t̄)²` with `t̄ = (T − 1)/2`, `Σ (t − t̄)² = T(T² − 1)/12`. -/
noncomputable def trendSlope (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, (k : ℝ) * ξ k - ((T : ℝ) - 1) / 2 * ∑ k ∈ range T, ξ k) /
    ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12)

/-- The OLS intercept `α̂ = ξ̄ − δ̂ t̄`. -/
noncomputable def trendIntercept (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  lagMean T ξ - trendSlope T ξ * (((T : ℝ) - 1) / 2)

/-- Hayashi, (9.2.16), p. 568: the detrended series `ξ_t^τ = ξ_t − α̂ − δ̂ t`. -/
noncomputable def detrendSeq (T : ℕ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ξ k - trendIntercept T ξ - trendSlope T ξ * k

/-! ### Elementary sums -/

/-- `Σ_{k<T} k = T(T − 1)/2`. -/
theorem smom_sum_id (T : ℕ) : ∑ k ∈ range T, (k : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `Σ_{k<T} k² = (T − 1) T (2T − 1)/6`. -/
theorem smom_sum_sq (T : ℕ) :
    ∑ k ∈ range T, (k : ℝ) ^ 2 = ((T : ℝ) - 1) * T * (2 * T - 1) / 6 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Telescoping: `Σ_{k<T} (ξ_{k+1} − ξ_k) = ξ_T − ξ_0`. -/
theorem smom_sum_diff (T : ℕ) (ξ : ℕ → ℝ) : ∑ k ∈ range T, (ξ (k + 1) - ξ k) = ξ T - ξ 0 :=
  sum_range_sub ξ T

/-- Summation by parts: `Σ_{k<T} k (ξ_{k+1} − ξ_k) = T ξ_T − Σ_{k<T} ξ_k − ξ_T + ξ_0`. -/
theorem smom_sum_mul_diff (T : ℕ) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (k : ℝ) * (ξ (k + 1) - ξ k) =
      T * ξ T - ∑ k ∈ range T, ξ k - ξ T + ξ 0 := by
  induction T with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

/-- The identity behind Analytical Exercise 1 (Hayashi, p. 607):
`Σ_{t=1}^T Δξ_t ξ_{t−1} = ½ (ξ_T² − ξ_0²) − ½ Σ_{t=1}^T (Δξ_t)²`. -/
theorem smom_sum_diff_mul (T : ℕ) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (ξ (k + 1) - ξ k) * ξ k =
      (ξ T ^ 2 - ξ 0 ^ 2) / 2 - (∑ k ∈ range T, (ξ (k + 1) - ξ k) ^ 2) / 2 := by
  have h : ∀ k, (ξ (k + 1) - ξ k) * ξ k =
      ((ξ (k + 1) ^ 2 - ξ k ^ 2) - (ξ (k + 1) - ξ k) ^ 2) / 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => h k, ← sum_div, sum_sub_distrib,
    sum_range_sub (fun k => ξ k ^ 2)]
  ring

/-- `T⁻¹ Σ Δξ_t ξ_{t−1} = (ξ_T² − ξ_0²)/(2T) − ½ T⁻¹ Σ (Δξ_t)²`. -/
theorem smom_urCross_eq (T : ℕ) (ξ : ℕ → ℝ) :
    urCross T ξ ξ = (1 / (T : ℝ)) * ((ξ T ^ 2 - ξ 0 ^ 2) / 2) - incrSq T ξ / 2 := by
  unfold urCross incrSq
  rw [smom_sum_diff_mul]
  ring

/-! ### Normal equations of the detrending regression -/

/-- The detrended residuals sum to zero (the normal equation for the intercept), `T ≥ 2`. -/
theorem detrend_normal_one {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k = 0 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, ← mul_sum, smom_sum_id]
  simp only [nsmul_eq_mul]
  field_simp
  ring

/-- The detrended residuals are orthogonal to the trend (the normal equation for the time
coefficient), `T ≥ 2`. -/
theorem detrend_normal_t {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, (k : ℝ) * detrendSeq T ξ k = 0 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  have e : ∀ k : ℕ, (k : ℝ) * (ξ k - ((1 / (T : ℝ)) * ∑ j ∈ range T, ξ j -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (((T : ℝ) - 1) / 2)) -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * k) =
      (k : ℝ) * ξ k - ((1 / (T : ℝ)) * ∑ j ∈ range T, ξ j -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (((T : ℝ) - 1) / 2)) * k -
      (∑ j ∈ range T, (j : ℝ) * ξ j - ((T : ℝ) - 1) / 2 * ∑ j ∈ range T, ξ j) /
        ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) * (k : ℝ) ^ 2 := fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    smom_sum_id, smom_sum_sq]
  field_simp
  ring

/-! ### Review Questions 9.2.4–9.2.5 -/

/-- Hayashi, **Review Question 9.2.4** (p. 572): the demeaned series does not depend on the
initial value: adding a constant `c` to every `ξ_t` (as a change of `ξ_0` does in
`ξ_t = ξ_0 + u_1 + ⋯ + u_t`) leaves `ξ_t^μ` unchanged (answer: No). -/
theorem demeanSeq_add_const {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    demeanSeq T (fun j => ξ j + c) k = demeanSeq T ξ k := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold demeanSeq lagMean
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Hayashi, **Review Question 9.2.5** (p. 572): the detrended series does not depend on an
added linear trend `α + δ t` (answer: No), `T ≥ 2`. -/
theorem detrendSeq_add_trend {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) (α δ : ℝ) (k : ℕ) :
    detrendSeq T (fun j => ξ j + α + δ * j) k = detrendSeq T ξ k := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold detrendSeq trendIntercept trendSlope lagMean
  have e1 : ∀ j : ℕ, (j : ℝ) * (ξ j + α + δ * j) = (j : ℝ) * ξ j + α * j + δ * (j : ℝ) ^ 2 :=
    fun j => by ring
  rw [sum_congr rfl fun j _ => e1 j, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    smom_sum_id, smom_sum_sq]
  field_simp
  ring

end Hayashi.UnitRoots
