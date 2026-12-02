/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.DickeyFuller

/-!
# Dickey–Fuller tests with an intercept and with a time trend

Hayashi, *Econometrics*, §9.3, pp. 577–583: the AR(1) model with intercept (9.3.10)–(9.3.14)
and **Proposition 9.4**, the AR(1) model with trend (9.3.15)–(9.3.20) and **Proposition 9.5**,
and the numerical invariance of the statistics.

**OLS through Frisch–Waugh.** The regression of `y_t` on `(1, y_{t−1})` is computed as
`ρ̂^μ = Σ y^μ_{t−1} y_t / Σ (y^μ_{t−1})²`, `α̂ = ȳ − ρ̂^μ ȳ_{−1}` (`dfRhoMu`, `dfAlphaMu`), and
the regression of `y_t` on `(1, t, y_{t−1})` as `ρ̂^τ = Σ y^τ_{t−1} y_t / Σ (y^τ_{t−1})²` with
`(α̂, δ̂)` the OLS coefficients of `y_t − ρ̂^τ y_{t−1}` on `(1, t − 1)` (`dfRhoTau`,
`dfResidTau`). That these are the OLS estimates is shown by the normal equations
(`dfMu_normal_one`, `dfMu_normal_y`, `dfTau_normal_one`, `dfTau_normal_t`, `dfTau_normal_y`):
the residuals are orthogonal to every regressor. (Using `t − 1` instead of `t` as the trend
regressor changes `α̂` by `δ̂` and nothing else.) The `t`-values use the FWL standard error
`s/√Σ (y^μ_{t−1})²` (resp. `y^τ`), the `(2,2)` (resp. `(3,3)`) element of `s²(X'X)⁻¹`; for the
intercept model the scalar identity is `exercise_9_2_e`.

* Analytical Exercise 2(a), 3(a): `T(ρ̂^μ − 1) = T⁻¹Σ Δy_t y^μ_{t−1} / T⁻²Σ (y^μ_{t−1})²`
  (`exercise_9_2_a`) and the same with `y^τ` (`exercise_9_3_a`).
* `dfMu_s2_eq`, `dfTau_s2_eq`: `s² = (q − h(E + b²/a))/(1 − p h)` with `p = 2, 3`.
* **Proposition 9.4** (`prop_9_4_rho`, `prop_9_4_t`) and **Proposition 9.5** (`prop_9_5_rho`,
  `prop_9_5_t`, for a random walk with or without drift).
* Invariance (pp. 579–583): `ρ̂^μ`, `t^μ` do not depend on `α` (adding a constant);
  `ρ̂^τ`, `t^τ` do not depend on `(α, δ)` (`dfRhoMu_add_const`, `dfTMu_add_const`,
  `dfRhoTau_add_trend`, `dfTTau_add_trend`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-! ### Demeaning and detrending: orthogonality facts -/

/-- `Σ_{k<T} ξ^μ_k = 0`. -/
theorem demean_sum_zero {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k = 0 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold demeanSeq lagMean
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- `Σ ξ^μ_k z_k = Σ ξ^μ_k (z_k − c)` for every constant `c`. -/
theorem demean_sum_mul_sub {T : ℕ} (hT : 0 < T) (ξ z : ℕ → ℝ) (c : ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k * (z k - c) = ∑ k ∈ range T, demeanSeq T ξ k * z k := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, demean_sum_zero hT, zero_mul, sub_zero]

/-- `Σ ξ^μ_k ξ_k = Σ (ξ^μ_k)²`. -/
theorem demean_sum_mul_self {T : ℕ} (hT : 0 < T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, demeanSeq T ξ k * ξ k = ∑ k ∈ range T, demeanSeq T ξ k ^ 2 := by
  rw [← demean_sum_mul_sub hT ξ ξ (lagMean T ξ)]
  exact sum_congr rfl fun k _ => by unfold demeanSeq; ring

/-- `Σ ξ^τ_k (z_k − a − b k) = Σ ξ^τ_k z_k` (`T ≥ 2`). -/
theorem detrend_sum_mul_sub {T : ℕ} (hT : 2 ≤ T) (ξ z : ℕ → ℝ) (a b : ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k * (z k - a - b * k) =
      ∑ k ∈ range T, detrendSeq T ξ k * z k := by
  have e : ∀ k : ℕ, detrendSeq T ξ k * (z k - a - b * k) =
      detrendSeq T ξ k * z k - a * detrendSeq T ξ k - b * ((k : ℝ) * detrendSeq T ξ k) :=
    fun k => by ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    detrend_normal_one hT, detrend_normal_t hT]
  ring

/-- `Σ ξ^τ_k ξ_k = Σ (ξ^τ_k)²` (`T ≥ 2`). -/
theorem detrend_sum_mul_self {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) :
    ∑ k ∈ range T, detrendSeq T ξ k * ξ k = ∑ k ∈ range T, detrendSeq T ξ k ^ 2 := by
  rw [← detrend_sum_mul_sub hT ξ ξ (trendIntercept T ξ) (trendSlope T ξ)]
  exact sum_congr rfl fun k _ => by unfold detrendSeq; ring

/-- Detrending is linear: `(a − c b)^τ = a^τ − c b^τ`. -/
theorem detrendSeq_sub_smul (T : ℕ) (a b : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    detrendSeq T (fun j => a j - c * b j) k = detrendSeq T a k - c * detrendSeq T b k := by
  unfold detrendSeq trendIntercept trendSlope lagMean
  simp only [mul_sub, sum_sub_distrib, ← mul_sum]
  have e : ∀ j : ℕ, (j : ℝ) * (c * b j) = c * ((j : ℝ) * b j) := fun j => by ring
  simp only [e, ← mul_sum]
  ring

/-! ### The regression with intercept -/

/-- Hayashi, p. 579: the OLS estimate `ρ̂^μ` of `ρ` in (9.3.11), by Frisch–Waugh
`Σ y^μ_{t−1} y_t / Σ (y^μ_{t−1})²`. -/
noncomputable def dfRhoMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, demeanSeq T y k * y (k + 1)) / ∑ k ∈ range T, demeanSeq T y k ^ 2

/-- The OLS intercept `α̂* = ȳ − ρ̂^μ ȳ_{−1}` in (9.3.11). -/
noncomputable def dfAlphaMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ k ∈ range T, y (k + 1) - dfRhoMu T y * lagMean T y

/-- The OLS residual of (9.3.11). -/
noncomputable def dfResidMu (T : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  y (k + 1) - dfAlphaMu T y - dfRhoMu T y * y k

/-- `s² = (T − 2)⁻¹ Σ (residuals)²` for (9.3.11). -/
noncomputable def dfS2Mu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / ((T : ℝ) - 2)) * ∑ k ∈ range T, dfResidMu T y k ^ 2

/-- The `t`-value `t^μ = (ρ̂^μ − 1)/(s/√Σ (y^μ_{t−1})²)`. -/
noncomputable def dfTMu (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoMu T y - 1) / (√(dfS2Mu T y) / √(∑ k ∈ range T, demeanSeq T y k ^ 2))

/-- The normal equation for the intercept: the residuals of (9.3.11) sum to zero. -/
theorem dfMu_normal_one {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) :
    ∑ k ∈ range T, dfResidMu T y k = 0 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold dfResidMu dfAlphaMu lagMean
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp
  ring

/-- The normal equation for `y_{t−1}`: the residuals of (9.3.11) are orthogonal to `y_{t−1}`
(when `Σ (y^μ_{t−1})² ≠ 0`). -/
theorem dfMu_normal_y {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ)
    (h : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0) :
    ∑ k ∈ range T, dfResidMu T y k * y k = 0 := by
  have hz := dfMu_normal_one hT y
  have e : ∑ k ∈ range T, dfResidMu T y k * y k =
      ∑ k ∈ range T, dfResidMu T y k * demeanSeq T y k := by
    have : ∀ k, dfResidMu T y k * y k =
        dfResidMu T y k * demeanSeq T y k + lagMean T y * dfResidMu T y k := fun k => by
      unfold demeanSeq; ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
  rw [e]
  have e2 : ∀ k, dfResidMu T y k * demeanSeq T y k =
      demeanSeq T y k * (y (k + 1) - dfAlphaMu T y) - dfRhoMu T y * (demeanSeq T y k * y k) :=
    fun k => by unfold dfResidMu; ring
  rw [sum_congr rfl fun k _ => e2 k, sum_sub_distrib, ← mul_sum, demean_sum_mul_sub hT,
    demean_sum_mul_self hT]
  unfold dfRhoMu
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 2(a)** (p. 607):
`T(ρ̂^μ − 1) = [T⁻¹ Σ Δy_t y^μ_{t−1}] / [T⁻² Σ (y^μ_{t−1})²]`. -/
theorem exercise_9_2_a {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    (T : ℝ) * (dfRhoMu T y - 1) = urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have e : ∑ k ∈ range T, demeanSeq T y k * y (k + 1) =
      ∑ k ∈ range T, demeanSeq T y k ^ 2 + ∑ k ∈ range T, (y (k + 1) - y k) * demeanSeq T y k := by
    rw [← demean_sum_mul_self hT, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold dfRhoMu urCross urSq
  rw [e]
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 2(e)** (p. 608), the scalar identity behind the standard
error: the `(2,2)` element of `(X'X)⁻¹` for `X = (1, y_{t−1})`, `T/(T Σy² − (Σy)²)`, equals
`1/Σ (y^μ_{t−1})²`. -/
theorem exercise_9_2_e {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) :
    (T : ℝ) / (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) =
      1 / ∑ k ∈ range T, demeanSeq T y k ^ 2 := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have e : ∑ k ∈ range T, demeanSeq T y k ^ 2 =
      (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) / T := by
    rw [← demean_sum_mul_self hT]
    unfold demeanSeq lagMean
    rw [sum_congr rfl fun k _ => show (y k - 1 / (T : ℝ) * ∑ j ∈ range T, y j) * y k =
      y k ^ 2 - (1 / (T : ℝ) * ∑ j ∈ range T, y j) * y k by ring, sum_sub_distrib, ← mul_sum]
    field_simp
  rw [e]
  rcases eq_or_ne (T * ∑ k ∈ range T, y k ^ 2 - (∑ k ∈ range T, y k) ^ 2) 0 with h | h
  · rw [h]; simp
  · field_simp

/-- The residual sum of squares of (9.3.11):
`s² = (q − h((y_T − y_0)²/T + d²/c))/(1 − 2h)` with `q = T⁻¹Σ(Δy)²`, `h = 1/T`,
`c = T⁻²Σ(y^μ)²`, `d = T⁻¹ΣΔy y^μ` (`T ≥ 3`, `c ≠ 0`). -/
theorem dfMu_s2_eq {T : ℕ} (hT : 3 ≤ T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    dfS2Mu T y = (incrSq T y - (1 / (T : ℝ)) * ((y T / √(T : ℝ) - y 0 / √(T : ℝ)) ^ 2 +
      urCross T y (demeanSeq T y) ^ 2 / urSq T (demeanSeq T y))) / (1 - 2 * (1 / (T : ℝ))) := by
  have hT' : (3 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT2 : (T : ℝ) - 2 ≠ 0 := by linarith
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hρ := exercise_9_2_a (by omega) y h
  -- the residual in deviation form
  set mD := (1 / (T : ℝ)) * ∑ k ∈ range T, (y (k + 1) - y k) with hmD
  have he : ∀ k, dfResidMu T y k =
      (y (k + 1) - y k - mD) - (dfRhoMu T y - 1) * demeanSeq T y k := by
    intro k
    unfold dfResidMu dfAlphaMu demeanSeq
    rw [hmD, sum_sub_distrib]
    unfold lagMean
    ring
  set X := ∑ k ∈ range T, (y (k + 1) - y k) * demeanSeq T y k with hX
  set S := ∑ k ∈ range T, demeanSeq T y k ^ 2 with hSdef
  set Q := ∑ k ∈ range T, (y (k + 1) - y k) ^ 2 with hQ
  have hρ' : dfRhoMu T y - 1 = X / S := by
    have hc : urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) = (T : ℝ) * (X / S) := by
      unfold urCross urSq; rw [← hX, ← hSdef]; field_simp
    rw [hc] at hρ
    exact mul_left_cancel₀ hT0 hρ
  have hSD : ∑ k ∈ range T, (y (k + 1) - y k) = y T - y 0 := smom_sum_diff T y
  have hcross : ∑ k ∈ range T, (y (k + 1) - y k - mD) * demeanSeq T y k = X := by
    have h1 := demean_sum_mul_sub (T := T) (by omega) y (fun k => y (k + 1) - y k) mD
    calc ∑ k ∈ range T, (y (k + 1) - y k - mD) * demeanSeq T y k
        = ∑ k ∈ range T, demeanSeq T y k * (y (k + 1) - y k - mD) :=
          sum_congr rfl fun k _ => by ring
      _ = ∑ k ∈ range T, demeanSeq T y k * (y (k + 1) - y k) := h1
      _ = X := sum_congr rfl fun k _ => by ring
  have hsq : ∑ k ∈ range T, (y (k + 1) - y k - mD) ^ 2 = Q - (y T - y 0) ^ 2 / T := by
    have e : ∀ k, (y (k + 1) - y k - mD) ^ 2 =
        (y (k + 1) - y k) ^ 2 - 2 * mD * (y (k + 1) - y k) + mD ^ 2 := fun k => by ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, hSD,
      sum_const, card_range, nsmul_eq_mul, hmD, hSD]
    field_simp
    ring
  have hSSR : ∑ k ∈ range T, dfResidMu T y k ^ 2 = Q - (y T - y 0) ^ 2 / T - X ^ 2 / S := by
    have e : ∀ k, dfResidMu T y k ^ 2 = (y (k + 1) - y k - mD) ^ 2
        - 2 * (dfRhoMu T y - 1) * ((y (k + 1) - y k - mD) * demeanSeq T y k)
        + (dfRhoMu T y - 1) ^ 2 * demeanSeq T y k ^ 2 := fun k => by rw [he k]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hcross, hsq, hρ', ← hSdef]
    field_simp
    ring
  unfold dfS2Mu incrSq urCross urSq
  rw [hSSR, ← hX, ← hSdef, ← hQ, div_sub_div_same, div_pow, hu]
  field_simp
  ring

/-- Hayashi, (9.3.14)'s statistic: `t^μ = [T⁻¹ Σ Δy_t y^μ_{t−1}] / (√(T⁻²Σ(y^μ_{t−1})²) s)`
(Analytical Exercise 2(e)). -/
theorem dfTMu_eq {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (h : urSq T (demeanSeq T y) ≠ 0) :
    dfTMu T y = urCross T y (demeanSeq T y) /
      (√(urSq T (demeanSeq T y)) * √(dfS2Mu T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, demeanSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, demeanSeq T y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hρ := exercise_9_2_a hT y h
  have hρ' : dfRhoMu T y - 1 = urCross T y (demeanSeq T y) / urSq T (demeanSeq T y) / T := by
    rw [← hρ]; field_simp
  unfold dfTMu
  rw [hρ']
  have hsq : √(urSq T (demeanSeq T y)) = √(∑ k ∈ range T, demeanSeq T y k ^ 2) / T := by
    unfold urSq
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hTp.le,
      Real.sqrt_one]
    ring
  rw [hsq]
  set S := ∑ k ∈ range T, demeanSeq T y k ^ 2 with hSdef
  have hr : 0 < √S := Real.sqrt_pos.2 hSp
  set r := √S with hrdef
  have hSr : S = r ^ 2 := (Real.sq_sqrt hSp.le).symm
  have hu : urSq T (demeanSeq T y) = r ^ 2 / T ^ 2 := by
    unfold urSq; rw [← hSdef, hSr]; ring
  rw [hu]
  rcases eq_or_ne (√(dfS2Mu T y)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp


/-- Hayashi, p. 579: adding a constant `α` to `y_t` does not change `ρ̂^μ`. -/
theorem dfRhoMu_add_const (T : ℕ) (y : ℕ → ℝ) (c : ℝ) :
    dfRhoMu T (fun j => y j + c) = dfRhoMu T y := by
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp [dfRhoMu]
  unfold dfRhoMu
  simp only [demeanSeq_add_const hT y c]
  congr 1
  rw [← demean_sum_mul_sub hT y (fun k => y (k + 1) + c) c]
  exact sum_congr rfl fun k _ => by ring

/-- Hayashi, p. 579: adding a constant does not change the residuals of (9.3.11). -/
theorem dfResidMu_add_const {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    dfResidMu T (fun j => y j + c) k = dfResidMu T y k := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  unfold dfResidMu dfAlphaMu lagMean
  rw [dfRhoMu_add_const, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Hayashi, p. 579 (and p. 580, invariance to `y_0`): `t^μ` does not depend on `α`. -/
theorem dfTMu_add_const {T : ℕ} (hT : 0 < T) (y : ℕ → ℝ) (c : ℝ) :
    dfTMu T (fun j => y j + c) = dfTMu T y := by
  unfold dfTMu dfS2Mu
  simp only [dfRhoMu_add_const, dfResidMu_add_const hT, demeanSeq_add_const hT y c]

/-! ### The regression with trend -/

/-- Hayashi, p. 582: the OLS estimate `ρ̂^τ` of `ρ` in (9.3.17), by Frisch–Waugh
`Σ y^τ_{t−1} y_t / Σ (y^τ_{t−1})²`. -/
noncomputable def dfRhoTau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range T, detrendSeq T y k * y (k + 1)) / ∑ k ∈ range T, detrendSeq T y k ^ 2

/-- The OLS residual of (9.3.17): `y_t − ρ̂^τ y_{t−1}` detrended on `(1, t − 1)`. -/
noncomputable def dfResidTau (T : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  detrendSeq T (fun j => y (j + 1) - dfRhoTau T y * y j) k

/-- `s² = (T − 3)⁻¹ Σ (residuals)²` for (9.3.17). -/
noncomputable def dfS2Tau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / ((T : ℝ) - 3)) * ∑ k ∈ range T, dfResidTau T y k ^ 2

/-- The `t`-value `t^τ = (ρ̂^τ − 1)/(s/√Σ (y^τ_{t−1})²)`. -/
noncomputable def dfTTau (T : ℕ) (y : ℕ → ℝ) : ℝ :=
  (dfRhoTau T y - 1) / (√(dfS2Tau T y) / √(∑ k ∈ range T, detrendSeq T y k ^ 2))

/-- The normal equations for the intercept and the trend of (9.3.17). -/
theorem dfTau_normal_one {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) :
    ∑ k ∈ range T, dfResidTau T y k = 0 ∧ ∑ k ∈ range T, (k : ℝ) * dfResidTau T y k = 0 :=
  ⟨detrend_normal_one hT _, detrend_normal_t hT _⟩

/-- The normal equation for `y_{t−1}` of (9.3.17) (when `Σ (y^τ_{t−1})² ≠ 0`). -/
theorem dfTau_normal_y {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ)
    (h : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0) :
    ∑ k ∈ range T, dfResidTau T y k * y k = 0 := by
  have e1 : ∑ k ∈ range T, dfResidTau T y k * y k =
      ∑ k ∈ range T, dfResidTau T y k *
        (detrendSeq T y k + trendIntercept T y + trendSlope T y * k) := by
    exact sum_congr rfl fun k _ => by unfold detrendSeq; ring
  have e2 : ∀ k, dfResidTau T y k * (detrendSeq T y k + trendIntercept T y +
      trendSlope T y * k) = detrendSeq T y k * dfResidTau T y k +
        trendIntercept T y * dfResidTau T y k + trendSlope T y * ((k : ℝ) * dfResidTau T y k) :=
    fun k => by ring
  rw [e1, sum_congr rfl fun k _ => e2 k, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    (dfTau_normal_one hT y).1, (dfTau_normal_one hT y).2, mul_zero, mul_zero, add_zero,
    add_zero]
  set w : ℕ → ℝ := fun j => y (j + 1) - dfRhoTau T y * y j with hw
  have e3 : ∀ k, detrendSeq T y k * dfResidTau T y k = detrendSeq T y k *
      (w k - trendIntercept T w - trendSlope T w * k) := fun k => rfl
  rw [sum_congr rfl fun k _ => e3 k, detrend_sum_mul_sub hT y w]
  simp only [hw]
  rw [sum_congr rfl fun k _ => show detrendSeq T y k * (y (k + 1) - dfRhoTau T y * y k) =
    detrendSeq T y k * y (k + 1) - dfRhoTau T y * (detrendSeq T y k * y k) by ring,
    sum_sub_distrib, ← mul_sum, detrend_sum_mul_self hT]
  unfold dfRhoTau
  field_simp
  ring

/-- Hayashi, **Analytical Exercise 3(a)** (p. 608):
`T(ρ̂^τ − 1) = [T⁻¹ Σ Δy_t y^τ_{t−1}] / [T⁻² Σ (y^τ_{t−1})²]`. -/
theorem exercise_9_3_a {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    (T : ℝ) * (dfRhoTau T y - 1) = urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have e : ∑ k ∈ range T, detrendSeq T y k * y (k + 1) =
      ∑ k ∈ range T, detrendSeq T y k ^ 2 +
        ∑ k ∈ range T, (y (k + 1) - y k) * detrendSeq T y k := by
    rw [← detrend_sum_mul_self hT, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold dfRhoTau urCross urSq
  rw [e]
  field_simp
  ring

/-- The detrended series is unchanged by adding `α + δ t` (any `T ≥ 2`), function form. -/
theorem detrendSeq_add_trend_fun {T : ℕ} (hT : 2 ≤ T) (ξ : ℕ → ℝ) (α δ : ℝ) :
    detrendSeq T (fun j => ξ j + α + δ * j) = detrendSeq T ξ :=
  funext fun k => detrendSeq_add_trend hT ξ α δ k

/-- Hayashi, p. 583 (numerical invariance): adding `α + δ t` to `y_t` does not change `ρ̂^τ`. -/
theorem dfRhoTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfRhoTau T (fun j => y j + α + δ * j) = dfRhoTau T y := by
  unfold dfRhoTau
  rw [detrendSeq_add_trend_fun hT]
  congr 1
  have h := detrend_sum_mul_sub hT y (fun k => y (k + 1) + α + δ * ((k : ℝ) + 1)) (α + δ) δ
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← h]
  exact sum_congr rfl fun k _ => by ring

/-- Hayashi, p. 583: adding `α + δ t` to `y_t` does not change the residuals of (9.3.17). -/
theorem dfResidTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfResidTau T (fun j => y j + α + δ * j) = dfResidTau T y := by
  funext k
  unfold dfResidTau
  rw [dfRhoTau_add_trend hT]
  have e : (fun j : ℕ => (y (j + 1) + α + δ * ((j + 1 : ℕ) : ℝ)) -
      dfRhoTau T y * (y j + α + δ * j)) = fun j : ℕ => (y (j + 1) - dfRhoTau T y * y j) +
        (α + δ - dfRhoTau T y * α) + (δ - dfRhoTau T y * δ) * j := by
    funext j; push_cast; ring
  rw [e, detrendSeq_add_trend hT]

/-- Hayashi, p. 583 (numerical invariance): `t^τ` does not depend on `(α, δ)`. -/
theorem dfTTau_add_trend {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (α δ : ℝ) :
    dfTTau T (fun j => y j + α + δ * j) = dfTTau T y := by
  unfold dfTTau dfS2Tau
  rw [dfRhoTau_add_trend hT, dfResidTau_add_trend hT, detrendSeq_add_trend_fun hT]

/-- The correction term of `s²` for (9.3.17), as a function of the moments: with
`G = z_T − m₀ − h(z_T − z_0) − r̄ (z_T − z_0)`, `E = (z_T − z_0)² + κ G²`. -/
noncomputable def dfTauE (v : DFSpace) : ℝ :=
  (v.1.2.1 - v.1.1) ^ 2 + v.2.2.2.1 *
    (v.1.2.1 - v.1.2.2.1 - v.2.2.2.2 * (v.1.2.1 - v.1.1) - v.2.2.1 * (v.1.2.1 - v.1.1)) ^ 2

/-- The correction term of `s²` for (9.3.11): `E = (z_T − z_0)²`. -/
noncomputable def dfMuE (v : DFSpace) : ℝ := (v.1.2.1 - v.1.1) ^ 2

/-- The residual sum of squares of (9.3.17): `s² = (q − h(E + f²/e))/(1 − 3h)` with
`e = T⁻²Σ(y^τ)²`, `f = T⁻¹ΣΔy y^τ` (`T ≥ 4`, `e ≠ 0`). -/
theorem dfTau_s2_eq {T : ℕ} (hT : 4 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    dfS2Tau T y = (incrSq T y - (1 / (T : ℝ)) *
      (dfTauE (baseStats T (fun k => y k / √(T : ℝ)), nuisStat T (incrSq T y)) +
        urCross T y (detrendSeq T y) ^ 2 / urSq T (detrendSeq T y))) /
      (1 - 3 * (1 / (T : ℝ))) := by
  have hT' : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hT2 : 2 ≤ T := by omega
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hT3 : (T : ℝ) - 3 ≠ 0 := by linarith
  have hT1 : (T : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hρ := exercise_9_3_a hT2 y h
  set D : ℕ → ℝ := fun k => y (k + 1) - y k with hDdef
  set X := ∑ k ∈ range T, (y (k + 1) - y k) * detrendSeq T y k with hX
  set S := ∑ k ∈ range T, detrendSeq T y k ^ 2 with hSdef
  set Q := ∑ k ∈ range T, (y (k + 1) - y k) ^ 2 with hQ
  have hρ' : dfRhoTau T y - 1 = X / S := by
    have hc : urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) = (T : ℝ) * (X / S) := by
      unfold urCross urSq; rw [← hX, ← hSdef]; field_simp
    rw [hc] at hρ
    exact mul_left_cancel₀ hT0 hρ
  -- the residual is `Δ^τ − (ρ̂ − 1) y^τ`
  have he : ∀ k, dfResidTau T y k = detrendSeq T D k - (dfRhoTau T y - 1) * detrendSeq T y k := by
    intro k
    unfold dfResidTau
    rw [← detrendSeq_sub_smul]
    congr 1
    funext j
    simp only [hDdef]
    ring
  have hcross : ∑ k ∈ range T, detrendSeq T D k * detrendSeq T y k = X := by
    have h1 := detrend_sum_mul_sub hT2 y D (trendIntercept T D) (trendSlope T D)
    calc ∑ k ∈ range T, detrendSeq T D k * detrendSeq T y k
        = ∑ k ∈ range T, detrendSeq T y k * (D k - trendIntercept T D - trendSlope T D * k) :=
          sum_congr rfl fun k _ => by unfold detrendSeq; ring
      _ = ∑ k ∈ range T, detrendSeq T y k * D k := h1
      _ = X := sum_congr rfl fun k _ => by simp only [hDdef]; ring
  -- the detrended increments
  have hDsq : ∑ k ∈ range T, detrendSeq T D k ^ 2 =
      Q - (y T - y 0) ^ 2 / T - (T * y T - ∑ k ∈ range T, y k - y T + y 0
        - ((T : ℝ) - 1) / 2 * (y T - y 0)) ^ 2 / ((T : ℝ) * ((T : ℝ) ^ 2 - 1) / 12) := by
    rw [← detrend_sum_mul_self hT2 D]
    have e : ∀ k, detrendSeq T D k * D k =
        D k ^ 2 - trendIntercept T D * D k - trendSlope T D * ((k : ℝ) * D k) := fun k => by
      unfold detrendSeq; ring
    rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    have hA : ∑ k ∈ range T, D k = y T - y 0 := smom_sum_diff T y
    have hB : ∑ k ∈ range T, (k : ℝ) * D k = T * y T - ∑ k ∈ range T, y k - y T + y 0 :=
      smom_sum_mul_diff T y
    unfold trendIntercept trendSlope lagMean
    rw [hA, hB]
    simp only [hDdef, ← hQ]
    field_simp
    ring
  have hSSR : ∑ k ∈ range T, dfResidTau T y k ^ 2 =
      ∑ k ∈ range T, detrendSeq T D k ^ 2 - X ^ 2 / S := by
    have e : ∀ k, dfResidTau T y k ^ 2 = detrendSeq T D k ^ 2
        - 2 * (dfRhoTau T y - 1) * (detrendSeq T D k * detrendSeq T y k)
        + (dfRhoTau T y - 1) ^ 2 * detrendSeq T y k ^ 2 := fun k => by rw [he k]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hcross, hρ', ← hSdef]
    field_simp
    ring
  have hu : √(T : ℝ) ^ 2 = T := Real.sq_sqrt (by positivity)
  have hu0 : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hm0 : ∑ k ∈ range T, y k / √(T : ℝ) = (∑ k ∈ range T, y k) / √(T : ℝ) :=
    (sum_div _ _ _).symm
  unfold dfS2Tau incrSq urCross urSq dfTauE baseStats nuisStat
  simp only
  rw [hSSR, hDsq, hm0, ← hX, ← hSdef, ← hQ]
  set S0 := ∑ k ∈ range T, y k
  set u := √(T : ℝ)
  rw [← hu]
  have hu1 : (u ^ 2) ^ 2 - 1 ≠ 0 := by rw [hu]; exact hT1
  have hu4 : u ^ 4 - 1 ≠ 0 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact hu1
  have hu3 : u ^ 2 - 3 ≠ 0 := by rw [hu]; exact hT3
  field_simp
  ring

/-- `t^τ = [T⁻¹ Σ Δy_t y^τ_{t−1}] / (√(T⁻²Σ(y^τ_{t−1})²) s)`. -/
theorem dfTTau_eq {T : ℕ} (hT : 2 ≤ T) (y : ℕ → ℝ) (h : urSq T (detrendSeq T y) ≠ 0) :
    dfTTau T y = urCross T y (detrendSeq T y) /
      (√(urSq T (detrendSeq T y)) * √(dfS2Tau T y)) := by
  have hT0 : (T : ℝ) ≠ 0 := by positivity
  have hTp : (0 : ℝ) < T := by positivity
  have hS : ∑ k ∈ range T, detrendSeq T y k ^ 2 ≠ 0 := by
    intro h0; apply h; unfold urSq; rw [h0, mul_zero]
  have hSp : 0 < ∑ k ∈ range T, detrendSeq T y k ^ 2 :=
    lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) (Ne.symm hS)
  have hρ := exercise_9_3_a hT y h
  have hρ' : dfRhoTau T y - 1 = urCross T y (detrendSeq T y) / urSq T (detrendSeq T y) / T := by
    rw [← hρ]; field_simp
  unfold dfTTau
  rw [hρ']
  set S := ∑ k ∈ range T, detrendSeq T y k ^ 2 with hSdef
  have hr : 0 < √S := Real.sqrt_pos.2 hSp
  set r := √S with hrdef
  have hSr : S = r ^ 2 := (Real.sq_sqrt hSp.le).symm
  have hu : urSq T (detrendSeq T y) = r ^ 2 / T ^ 2 := by
    unfold urSq; rw [← hSdef, hSr]; ring
  have hsq : √(r ^ 2 / (T : ℝ) ^ 2) = r / T := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le, Real.sqrt_sq hTp.le]
  rw [hu, hsq]
  rcases eq_or_ne (√(dfS2Tau T y)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp


/-! ### Measurability -/

/-- The statistics of this module are measurable functions of the sample. -/
theorem dfTrend_measurable (T : ℕ) :
    Measurable (fun y : ℕ → ℝ => (T : ℝ) * (dfRhoMu T y - 1)) ∧
      Measurable (fun y : ℕ → ℝ => dfTMu T y) ∧
      Measurable (fun y : ℕ → ℝ => (T : ℝ) * (dfRhoTau T y - 1)) ∧
      Measurable (fun y : ℕ → ℝ => dfTTau T y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dfRhoMu demeanSeq lagMean
    fun_prop
  · unfold dfTMu dfS2Mu dfResidMu dfAlphaMu dfRhoMu demeanSeq lagMean
    fun_prop
  · unfold dfRhoTau detrendSeq trendIntercept trendSlope lagMean
    fun_prop
  · unfold dfTTau dfS2Tau dfResidTau dfRhoTau detrendSeq trendIntercept trendSlope lagMean
    fun_prop

/-! ### Propositions 9.4 and 9.5 -/

/-- `DF^μ_ρ = ½([W^μ(1)]² − [W^μ(0)]² − 1)/∫₀¹ (W^μ)²`, (9.3.13). -/
noncomputable def dfRhoMuLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) / wSqInt (demeanPath f)

/-- `DF^μ_t = ½([W^μ(1)]² − [W^μ(0)]² − 1)/√(∫₀¹ (W^μ)²)`, (9.3.14). -/
noncomputable def dfTMuLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2 - 1)) / √(wSqInt (demeanPath f))

/-- `DF^τ_ρ = ½([W^τ(1)]² − [W^τ(0)]² − 1)/∫₀¹ (W^τ)²`, (9.3.19). -/
noncomputable def dfRhoTauLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1)) / wSqInt (detrendPath f)

/-- `DF^τ_t = ½([W^τ(1)]² − [W^τ(0)]² − 1)/√(∫₀¹ (W^τ)²)`, (9.3.20). -/
noncomputable def dfTTauLimit (f : C(unitInterval, ℝ)) : ℝ :=
  (1 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2 - 1)) / √(wSqInt (detrendPath f))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The DF `ρ^μ` statistic for a general driftless I(1) process satisfying the FCLT (`λ ≠ 0`):
`T(ρ̂^μ − 1) ⇒ ((λ²/2)([W^μ(1)]² − [W^μ(0)]²) − γ₀/2)/(λ²∫(W^μ)²)`. -/
theorem df_rhoMu_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => ξ k ω) - 1)) atTop
      (fun f => (lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2) /
        (lam ^ 2 * wSqInt (demeanPath f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_prop92Map)))
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_demeanPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hL := df_rho_generic hξm lam γ0 hF hq ha hb ha0
    (R := fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => ξ k ω) - 1))
    (fun T => (dfTrend_measurable T).1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    exact exercise_9_2_a (by omega) _ hω

/-- The DF `t^μ` statistic for a general driftless I(1) process satisfying the FCLT
(`λ ≠ 0`, `γ₀ > 0`). -/
theorem df_tMu_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTMu T (fun k => ξ k ω)) atTop
      (fun f => (lam ^ 2 / 2 * (demeanPath f 1 ^ 2 - demeanPath f 0 ^ 2) - γ0 / 2) /
        (√(lam ^ 2 * wSqInt (demeanPath f)) * √γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_prop92Map)))
  have hE : Continuous dfMuE := by unfold dfMuE; fun_prop
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.1 ≤ 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_demeanPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    have hw : 0 ≤ wSqInt (demeanPath f) :=
      intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    have : lam ^ 2 * wSqInt (demeanPath f) = 0 := le_antisymm hf (by positivity)
    exact (mul_eq_zero.1 this).resolve_left hl2.ne'
  have hL := df_t_generic hξm lam hγ hF hq ha hb hE 2 ha0
    (R := fun (T : ℕ) ω => dfTMu T (fun k => ξ k ω))
    (fun T => (dfTrend_measurable T).2.1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 3] with T hT ω hω
    rw [← prop92Stats_eq_map (by omega)] at hω
    simp only [dfTMap]
    rw [← prop92Stats_eq_map (by omega)]
    simp only [nuisStat, dfMuE, baseStats]
    rw [dfTMu_eq (by omega) _ hω, dfMu_s2_eq hT _ hω]
    rfl

/-- The DF `ρ^τ` statistic for a general driftless I(1) process satisfying the FCLT. -/
theorem df_rhoTau_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) (γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => ξ k ω) - 1)) atTop
      (fun f => (lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) /
        (lam ^ 2 * wSqInt (detrendPath f))) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.2.2.1 = 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_detrendPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit, mul_eq_zero, hl2, false_or] at hf
    exact hf
  have hL := df_rho_generic hξm lam γ0 hF hq ha hb ha0
    (R := fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => ξ k ω) - 1))
    (fun T => (dfTrend_measurable T).2.2.1.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 2] with T hT ω hω
    rw [← prop92Stats_eq_map hT] at hω ⊢
    exact exercise_9_3_a hT _ hω

/-- The DF `t^τ` statistic for a general driftless I(1) process satisfying the FCLT
(`λ ≠ 0`, `γ₀ > 0`). -/
theorem df_tTau_of_fclt [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) {lam : ℝ}
    (hlam : lam ≠ 0) {γ0 : ℝ} (hγ : 0 < γ0)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTTau T (fun k => ξ k ω)) atTop
      (fun f => (lam ^ 2 / 2 * (detrendPath f 1 ^ 2 - detrendPath f 0 ^ 2) - γ0 / 2) /
        (√(lam ^ 2 * wSqInt (detrendPath f)) * √γ0)) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hl2 : 0 < lam ^ 2 := by positivity
  have ha : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hb : Continuous fun v : DFSpace => (prop92Map v).2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_prop92Map))))
  have hE : Continuous dfTauE := by unfold dfTauE; fun_prop
  have ha0 : (wienerMeasure : Measure C(unitInterval, ℝ))
      {f | (prop92Map (pathStats (lam • f), nuisLimit γ0)).2.2.2.2.1 ≤ 0} = 0 := by
    refine measure_mono_null (fun f hf => ?_) wienerMeasure_wSqInt_detrendPath_eq_zero
    simp only [Set.mem_ofPred_eq, prop92Map_limit] at hf
    have hw : 0 ≤ wSqInt (detrendPath f) :=
      intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    have : lam ^ 2 * wSqInt (detrendPath f) = 0 := le_antisymm hf (by positivity)
    exact (mul_eq_zero.1 this).resolve_left hl2.ne'
  have hL := df_t_generic hξm lam hγ hF hq ha hb hE 3 ha0
    (R := fun (T : ℕ) ω => dfTTau T (fun k => ξ k ω))
    (fun T => (dfTrend_measurable T).2.2.2.comp (measurable_pi_iff.2 hξm)) ?_
  · refine hL.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
    simp only [prop92Map_limit]
  · filter_upwards [eventually_ge_atTop 4] with T hT ω hω
    rw [← prop92Stats_eq_map (by omega)] at hω
    simp only [dfTMap]
    rw [← prop92Stats_eq_map (by omega)]
    rw [dfTTau_eq (by omega) _ hω, dfTau_s2_eq hT _ hω]
    rfl

/-- The random-walk FCLT hypotheses, collected: for `y_k = y_0 + e_0 + ⋯ + e_{k−1}` with i.i.d.
increments, `polygonal T (y/√T) ⇒ σW` and `T⁻¹Σ(Δy)² →p σ²`. -/
theorem df_rw_hyps [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    (∀ k, Measurable (y k)) ∧
    (haveI := isProbabilityMeasure_wienerMeasure;
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => y k ω / √(T : ℝ)))
      atTop (fun f => √(∫ ω, e 0 ω ^ 2 ∂P) • f) (fun _ => P) wienerMeasure) ∧
    TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => y k ω)) atTop
      (fun _ => ∫ ω, e 0 ω ^ 2 ∂P) := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => y0 ω + ∑ i ∈ range k, e i ω := funext (hy k)
    rw [this]
    exact hy0.add (Finset.measurable_sum _ fun i _ => he.measurable i)
  have hF := fclt_I1 he hL h0 hσ (ξ := y) (R := fun _ _ => 0) 1 hy0 (fun _ => measurable_const)
    (fun k ω => by rw [hy, one_mul, add_zero]) prop92_maxNorm_zero
  rw [one_mul] at hF
  exact ⟨hym, hF, prop92_rw_incrSq he hL hy⟩

/-- **Proposition 9.4, DF `ρ^μ` statistic** (Hayashi, p. 579): for a driftless random walk with
i.i.d. increments and any initial value (`y_0 = α + z_0`), the regression of `y_t` on
`(1, y_{t−1})` gives `T(ρ̂^μ − 1) ⇒ DF^μ_ρ`. -/
theorem prop_9_4_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoMu T (fun k => y k ω) - 1)) atTop
      dfRhoMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hym, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 hy
  have h := df_rhoMu_of_fclt hym (Real.sqrt_pos.2 hσ).ne' _ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  simp only [dfRhoMuLimit, Real.sq_sqrt hσ.le]
  rcases eq_or_ne (wSqInt (demeanPath f)) 0 with hw | hw
  · simp [hw]
  · field_simp

/-- **Proposition 9.4, DF `t^μ` statistic** (Hayashi, p. 580): `t^μ ⇒ DF^μ_t`. -/
theorem prop_9_4_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTMu T (fun k => y k ω)) atTop
      dfTMuLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  obtain ⟨hym, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 hy
  have h := df_tMu_of_fclt hym (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  refine h.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun f => ?_)
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P
  have hs : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  simp only [dfTMuLimit, hs]
  rw [Real.sqrt_mul hσ.le]
  have hsp : 0 < √σ2 := Real.sqrt_pos.2 hσ
  rcases eq_or_ne (√(wSqInt (demeanPath f))) 0 with hw0 | hw0
  · simp [hw0]
  · field_simp
    rw [hs]
    ring

/-- **Proposition 9.5, DF `ρ^τ` statistic** (Hayashi, p. 582): for a random walk with or
without drift, `y_t = y_0 + δ t + ε_1 + ⋯ + ε_t`, with i.i.d. increments and any initial value,
the regression of `y_t` on `(1, t, y_{t−1})` gives `T(ρ̂^τ − 1) ⇒ DF^τ_ρ`. -/
theorem prop_9_5_rho [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    (δ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + δ * k + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (T : ℝ) * (dfRhoTau T (fun k => y k ω) - 1)) atTop
      dfRhoTauLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set ξ : ℕ → Ω → ℝ := fun k ω => y0 ω + ∑ i ∈ range k, e i ω with hξ
  obtain ⟨hξm, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 (y := ξ) fun k ω => rfl
  have h := df_rhoTau_of_fclt hξm (Real.sqrt_pos.2 hσ).ne' _ hF hq
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => ξ k ω + 0 + δ * k := funext fun ω => by rw [hy]; simp only [hξ]; ring
    rw [this]
    exact ((hξm k).add measurable_const).add measurable_const
  refine p92_congr_eventually (h.congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun f => ?_)) (fun T => ((dfTrend_measurable T).2.2.1.comp
      (measurable_pi_iff.2 hym)).aemeasurable) ?_
  · simp only [dfRhoTauLimit, Real.sq_sqrt hσ.le]
    rcases eq_or_ne (wSqInt (detrendPath f)) 0 with hw | hw
    · simp [hw]
    · field_simp
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    have e : (fun k => y k ω) = fun k => ξ k ω + 0 + δ * k := funext fun k => by
      rw [hy]; simp only [hξ]; ring
    rw [e, dfRhoTau_add_trend hT]

/-- **Proposition 9.5, DF `t^τ` statistic** (Hayashi, p. 582): `t^τ ⇒ DF^τ_t` for a random walk
with or without drift. -/
theorem prop_9_5_t [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {e : ℕ → Ω → ℝ} (he : RandomSample P e) (hL : MemLp (e 0) 2 P)
    (h0 : ∫ ω, e 0 ω ∂P = 0) (hσ : 0 < ∫ ω, e 0 ω ^ 2 ∂P) {y0 : Ω → ℝ} (hy0 : Measurable y0)
    (δ : ℝ) {y : ℕ → Ω → ℝ} (hy : ∀ k ω, y k ω = y0 ω + δ * k + ∑ i ∈ range k, e i ω) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => dfTTau T (fun k => y k ω)) atTop
      dfTTauLimit (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  set ξ : ℕ → Ω → ℝ := fun k ω => y0 ω + ∑ i ∈ range k, e i ω with hξ
  obtain ⟨hξm, hF, hq⟩ := df_rw_hyps he hL h0 hσ hy0 (y := ξ) fun k ω => rfl
  have h := df_tTau_of_fclt hξm (Real.sqrt_pos.2 hσ).ne' hσ hF hq
  have hym : ∀ k, Measurable (y k) := fun k => by
    have : y k = fun ω => ξ k ω + 0 + δ * k := funext fun ω => by rw [hy]; simp only [hξ]; ring
    rw [this]
    exact ((hξm k).add measurable_const).add measurable_const
  set σ2 := ∫ ω, e 0 ω ^ 2 ∂P
  have hs : √σ2 ^ 2 = σ2 := Real.sq_sqrt hσ.le
  refine p92_congr_eventually (h.congr (fun _ => ae_of_all _ fun _ => rfl)
    (ae_of_all _ fun f => ?_)) (fun T => ((dfTrend_measurable T).2.2.2.comp
      (measurable_pi_iff.2 hym)).aemeasurable) ?_
  · simp only [dfTTauLimit, hs]
    rw [Real.sqrt_mul hσ.le]
    have hsp : 0 < √σ2 := Real.sqrt_pos.2 hσ
    rcases eq_or_ne (√(wSqInt (detrendPath f))) 0 with hw0 | hw0
    · simp [hw0]
    · field_simp
      rw [hs]
      ring
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    have e : (fun k => y k ω) = fun k => ξ k ω + 0 + δ * k := funext fun k => by
      rw [hy]; simp only [hξ]; ring
    rw [e, dfTTau_add_trend hT]

end Hayashi.UnitRoots
