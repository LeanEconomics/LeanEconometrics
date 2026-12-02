/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Logs and percentages

Hansen, *Econometrics* (2022), §2.4, pp. 16–17.

Proved: (2.2); the approximation (2.3) `log(1 + x) = x + O(x²)` with an explicit constant; the
difference of expected logs is the log ratio of geometric means.

Correction: the text says `log(1 + x) ≃ x` is "within 0.001 for `|x| ≤ 0.1`" and that
`100(log a − log b)` is within 0.1 percentage points of `p` for `|p| ≤ 10`. Both are false
(`log_approx_printed_false`, `pct_approx_printed_false`: at `x = 0.1` the error exceeds 0.0046);
they hold for `|x| ≤ 0.04` and `|p| ≤ 4` (`log_approx_corrected`, `pct_approx_corrected`).
-/

namespace Hansen.ConditionalExpectation

open Real

/-- Hansen, (2.2), p. 16: for `a, b > 0` with percentage difference `p = 100(a − b)/b`,
`log a − log b = log(1 + p/100)`. -/
theorem eq_2_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b = log (1 + (100 * ((a - b) / b)) / 100) := by
  rw [← log_div ha.ne' hb.ne']
  congr 1
  field_simp
  ring

/-- `|log(1 + x) − x| ≤ x²/(1 − |x|)` for `|x| < 1` (the series of `log(1 + x)`). -/
theorem log_one_add_sub_le {x : ℝ} (hx : |x| < 1) :
    |log (1 + x) - x| ≤ x ^ 2 / (1 - |x|) := by
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, sub_neg_eq_add, abs_neg] at h
  rw [show log (1 + x) - x = -x + log (1 + x) by ring]
  simpa [add_comm] using h

/-- Hansen, (2.3), p. 16: `log(1 + x) = x + O(x²)`: `|log(1 + x) − x| ≤ 2x²` for `|x| ≤ 1/2`. -/
theorem eq_2_3 {x : ℝ} (hx : |x| ≤ 1 / 2) : |log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := log_one_add_sub_le (lt_of_le_of_lt hx (by norm_num))
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg x, abs_nonneg x]

/-- `log 1.1 < 0.099`. -/
theorem log_one_point_one_lt : log (1 + 1 / 10) < 99 / 1000 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h := quadratic_le_exp_of_nonneg (x := 99 / 1000) (by norm_num)
  linarith

/-- Hansen, §2.4, p. 16: "the approximation `log(1 + x) ≃ x` is within 0.001 for `|x| ≤ 0.1`" is
false: at `x = 0.1` the error exceeds 0.001. -/
theorem log_approx_printed_false : ¬ ∀ x : ℝ, |x| ≤ 1 / 10 → |log (1 + x) - x| ≤ 1 / 1000 := by
  intro h
  have h1 := h (1 / 10) (by rw [abs_of_pos (by norm_num)])
  have h2 := log_one_point_one_lt
  rw [abs_le] at h1
  linarith [h1.1]

/-- Hansen, §2.4, p. 16, corrected: `log(1 + x) ≃ x` is within 0.001 for `|x| ≤ 0.04`. -/
theorem log_approx_corrected {x : ℝ} (hx : |x| ≤ 4 / 100) : |log (1 + x) - x| < 1 / 1000 := by
  have hx1 : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have h := abs_log_sub_add_sum_range_le (x := -x) (by rwa [abs_neg]) 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one,
    Nat.cast_zero, Nat.cast_one, div_one, sub_neg_eq_add, abs_neg] at h
  have hsq : x ^ 2 ≤ (4 / 100) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hcube : |x| ^ 3 ≤ (4 / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have hden : |x| ^ (2 + 1) / (1 - |x|) ≤ (4 / 100) ^ 3 / (96 / 100) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [abs_nonneg x]
  have htri : |log (1 + x) - x| ≤ |(-x + (-x) ^ 2 / (1 + 1)) + log (1 + x)| + x ^ 2 / 2 := by
    calc |log (1 + x) - x| = |((-x + (-x) ^ 2 / (1 + 1)) + log (1 + x)) + (-(x ^ 2 / 2))| := by
          congr 1; ring
      _ ≤ |(-x + (-x) ^ 2 / (1 + 1)) + log (1 + x)| + |-(x ^ 2 / 2)| := abs_add_le _ _
      _ = |(-x + (-x) ^ 2 / (1 + 1)) + log (1 + x)| + x ^ 2 / 2 := by
          rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)]
  have : (2 : ℝ) + 1 = 2 + 1 := rfl
  norm_num at h hden
  norm_num at htri ⊢
  nlinarith [h, hden, htri, hsq]

/-- Hansen, §2.4, p. 17: "the approximation error is less than 0.1 percentage points for
`|p| ≤ 10`" is false: at `p = 10`, `p − 100 log(1 + p/100) > 0.1`. -/
theorem pct_approx_printed_false :
    ¬ ∀ p : ℝ, |p| ≤ 10 → |p - 100 * log (1 + p / 100)| < 1 / 10 := by
  intro h
  have h1 := h 10 (by norm_num)
  have h2 := log_one_point_one_lt
  rw [abs_lt] at h1
  norm_num at h1 h2
  linarith [h1.2]

/-- Hansen, §2.4, p. 17, corrected: `100(log a − log b)` is within 0.1 percentage points of `p`
for `|p| ≤ 4`. -/
theorem pct_approx_corrected {p : ℝ} (hp : |p| ≤ 4) : |p - 100 * log (1 + p / 100)| < 1 / 10 := by
  have h := log_approx_corrected (x := p / 100) (by rw [abs_div]; norm_num; linarith)
  have e : p - 100 * log (1 + p / 100) = -(100 * (log (1 + p / 100) - p / 100)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
  linarith

/-- Hansen, §2.4, p. 17: with geometric means `θⱼ = exp(E[log Xⱼ])`,
`100(E[log X₂] − E[log X₁]) = 100(log θ₂ − log θ₁)`. -/
theorem geometric_mean_log_diff (m₁ m₂ : ℝ) :
    100 * (m₂ - m₁) = 100 * (log (exp m₂) - log (exp m₁)) := by
  rw [log_exp, log_exp]

end Hansen.ConditionalExpectation
