/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonlinearLeastSquares.Models
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Threshold models and testing for nonlinear components (Hansen §§23.7–23.8)

Hansen, *Econometrics* (2022), §§23.7–23.8, pp. 780–786.

* `thresholdFn`: `Y = β₁'X₁ + β₂'X₂ 1{Q ≥ γ} + e`; the full threshold specification is
  `θ₁'X` below and `θ₂'X` above the threshold with `θ₁ = β₁`, `θ₂ = β₁ + β₂`
  (`threshold_full`).
* `simpleThr`: `α₁ + β₁X + α₂1{X ≥ γ} + β₂X1{X ≥ γ}`. It is continuous at `γ` iff
  `α₂ + β₂γ = 0` (`threshold_continuousAt_iff`), which is the regression kink restriction; the
  kink function (23.4) (with `β₃ = 0`) is a simple threshold function satisfying it
  (`kink_eq_threshold`). **Printed error** (p. 780): the restriction is printed `α + βγ = 0`; read
  as `α₁ + β₁γ = 0` it is neither necessary nor sufficient (`threshold_printed_false`).
* p. 783: the limit law of the threshold `F` statistic, `P[ξ ≤ x] = (1 − e^{−x/2})²` (`xiCdf`),
  is a distribution function on `[0, ∞)` (`xiCdf_zero`, `xiCdf_mono`, `xiCdf_lt_one`,
  `xiCdf_tendsto_one`); its `1 − α` quantile solves `(1 − e^{−c/2})² = 1 − α` uniquely and is
  `c₁₋α = −2 log(1 − √(1 − α))` (`xiQuantile`, `xiQuantile_spec`, `xiQuantile_unique`,
  `xiQuantile_pos`); `7.35 < c.95 < 7.36` and `10.59 < c.99 < 10.6` (`xi_c95`, `xi_c99`: the
  printed `7.35` and `10.6` are correct roundings).
* p. 783: the test-inversion confidence set
  `{γ : n(S*ₙ(γ) − S*ₙ(γ̂))/S*ₙ(γ̂) ≤ c} = {γ : S*ₙ(γ) ≤ S*ₙ(γ̂)(1 + c/n)}` (`ci_threshold_eq`).
* §23.8: `Fₙ(γ) = n(S̃ₙ − S*ₙ(γ))/S*ₙ(γ)` (`fStat`) is an affine function of `1/S*ₙ(γ)`
  (`fStat_affine`), so `F = max_γ Fₙ(γ) = Fₙ(γ̂)` (`fStat_max`, `fStat_iSup`).
* §23.8, p. 786: the `F` statistic is unchanged when `X'b` is added to `Y` (`ssrMin_shift`,
  `ssrMin₂_shift`, `fStat_shift_invariant`): this is why the bootstrap may use
  `Yᵢ* = β̂'Xᵢ + êᵢξᵢ*`. **Printed slip**: Hansen writes "invariant to the bootstrap value of `δ`"
  (and `β̂'Zᵢ`); the invariance is in `β`.
* The asymptotic theory (Chan 1993, Hansen 2000, Andrews–Ploberger 1994, Hansen 1996) is
  deferred (proposal decision 6, empirical-process results); the multiplier bootstrap algorithm
  and the Card–Mas–Rothstein application are not formalised (algorithm, empirical).
-/

namespace Hansen.NonlinearLeastSquares

open Filter Topology

/-! ### Threshold regression functions -/

/-- Hansen, §23.7, p. 780: the threshold regression function `β₁'X₁ + β₂'X₂ 1{Q ≥ γ}`. -/
noncomputable def thresholdFn {k₁ k₂ : ℕ} (β₁ : Fin k₁ → ℝ) (β₂ : Fin k₂ → ℝ) (γ : ℝ)
    (x₁ : Fin k₁ → ℝ) (x₂ : Fin k₂ → ℝ) (q : ℝ) : ℝ :=
  β₁ ⬝ᵥ x₁ + (β₂ ⬝ᵥ x₂) * if γ ≤ q then 1 else 0

/-- Hansen, p. 780: the full threshold specification (`X₁ = X₂ = X`) is `θ₁'X` for `Q < γ` and
`θ₂'X` for `Q ≥ γ`, with `θ₁ = β₁` and `θ₂ = β₁ + β₂`. -/
theorem threshold_full {k : ℕ} (β₁ β₂ : Fin k → ℝ) (γ : ℝ) (x : Fin k → ℝ) (q : ℝ) :
    thresholdFn β₁ β₂ γ x x q = if q < γ then β₁ ⬝ᵥ x else (β₁ + β₂) ⬝ᵥ x := by
  unfold thresholdFn
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_le.2 h2)
  · rw [mul_one, add_dotProduct]
  · rw [mul_zero, add_zero]
  · exact absurd (not_lt.1 h2) h1

/-- Hansen, p. 780: the simple full threshold model with one regressor,
`α₁ + β₁X + α₂1{X ≥ γ} + β₂X1{X ≥ γ}`. -/
noncomputable def simpleThr (α₁ β₁ α₂ β₂ γ x : ℝ) : ℝ :=
  α₁ + β₁ * x + α₂ * (if γ ≤ x then 1 else 0) + β₂ * x * (if γ ≤ x then 1 else 0)

/-- Hansen, p. 780, **corrected**: the simple threshold function is continuous at `X = γ` (no
discontinuity, the regression kink model) iff `α₂ + β₂γ = 0`. -/
theorem threshold_continuousAt_iff (α₁ β₁ α₂ β₂ γ : ℝ) :
    ContinuousAt (simpleThr α₁ β₁ α₂ β₂ γ) γ ↔ α₂ + β₂ * γ = 0 := by
  constructor
  · intro h
    have h1 : Tendsto (simpleThr α₁ β₁ α₂ β₂ γ) (𝓝[<] γ) (𝓝 (simpleThr α₁ β₁ α₂ β₂ γ γ)) :=
      h.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (simpleThr α₁ β₁ α₂ β₂ γ) (𝓝[<] γ) (𝓝 (α₁ + β₁ * γ)) := by
      have hc : Tendsto (fun x => α₁ + β₁ * x) (𝓝[<] γ) (𝓝 (α₁ + β₁ * γ)) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).tendsto γ).mono_left
          nhdsWithin_le_nhds
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : ¬ γ ≤ x := not_le.2 hx
      simp only [simpleThr, hx', ↓reduceIte, mul_zero, add_zero]
    have := tendsto_nhds_unique h1 h2
    simp only [simpleThr, le_refl, ↓reduceIte, mul_one] at this
    linarith
  · intro h
    have e : simpleThr α₁ β₁ α₂ β₂ γ = fun x => α₁ + β₁ * x + β₂ * max (x - γ) 0 := by
      funext x
      have hα : α₂ = -(β₂ * γ) := by linarith
      by_cases hx : γ ≤ x
      · simp only [simpleThr, hx, ↓reduceIte, max_eq_left (sub_nonneg.2 hx), hα]
        ring
      · simp only [simpleThr, hx, ↓reduceIte, max_eq_right (by linarith [not_le.1 hx] :
          x - γ ≤ 0)]
        ring
    rw [e]
    exact (by fun_prop : Continuous fun x => α₁ + β₁ * x + β₂ * max (x - γ) 0).continuousAt

/-- Hansen, p. 780, **printed error**: "The Regression Kink model imposes the restriction
`α + βγ = 0`". Read as `α₁ + β₁γ = 0` it is neither sufficient (`α₁ = β₁ = β₂ = 0`, `α₂ = 1`,
`γ = 0`: a jump) nor necessary (`α₁ = 1`, `β₁ = α₂ = β₂ = 0`, `γ = 0`: continuous); the
restriction is `α₂ + β₂γ = 0` (`threshold_continuousAt_iff`). -/
theorem threshold_printed_false :
    ((0 : ℝ) + 0 * 0 = 0 ∧ ¬ ContinuousAt (simpleThr 0 0 1 0 0) 0) ∧
      (ContinuousAt (simpleThr 1 0 0 0 0) 0 ∧ (1 : ℝ) + 0 * 0 ≠ 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨?_, by norm_num⟩⟩
  · rw [threshold_continuousAt_iff]
    norm_num
  · rw [threshold_continuousAt_iff]
    norm_num

/-- Hansen, pp. 773 and 780: the regression kink function (23.4) (with `β₃ = 0`) is the simple
threshold function with `α₁ = β₄ − β₁c`, slope `β₁`, `α₂ = −(β₂ − β₁)c`, slope change
`β₂ − β₁` and `γ = c`; it satisfies the kink restriction `α₂ + (β₂ − β₁)c = 0`. -/
theorem kink_eq_threshold (β₁ β₂ β₄ c x y : ℝ) :
    kinkFn β₁ β₂ 0 β₄ c x y = simpleThr (β₄ - β₁ * c) β₁ (-((β₂ - β₁) * c)) (β₂ - β₁) c x ∧
      -((β₂ - β₁) * c) + (β₂ - β₁) * c = 0 := by
  refine ⟨?_, by ring⟩
  by_cases hx : c ≤ x
  · simp only [kinkFn, simpleThr, hx, ↓reduceIte, min_eq_right (sub_nonneg.2 hx),
      max_eq_left (sub_nonneg.2 hx)]
    ring
  · have h' : x - c ≤ 0 := by linarith [not_le.1 hx]
    simp only [kinkFn, simpleThr, hx, ↓reduceIte, min_eq_left h', max_eq_right h']
    ring

/-! ### The limit law `ξ` and its quantiles (p. 783) -/

/-- Hansen, p. 783: `P[ξ ≤ x] = (1 − exp(−x/2))²`. -/
noncomputable def xiCdf (x : ℝ) : ℝ := (1 - Real.exp (-x / 2)) ^ 2

/-- `P[ξ ≤ 0] = 0`. -/
theorem xiCdf_zero : xiCdf 0 = 0 := by simp [xiCdf]

/-- The distribution function of `ξ` is nondecreasing on `[0, ∞)`. -/
theorem xiCdf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : xiCdf x ≤ xiCdf y := by
  unfold xiCdf
  have h1 : Real.exp (-y / 2) ≤ Real.exp (-x / 2) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- `P[ξ ≤ x] < 1`. -/
theorem xiCdf_lt_one {x : ℝ} (hx : 0 ≤ x) : xiCdf x < 1 := by
  unfold xiCdf
  have h1 := Real.exp_pos (-x / 2)
  have h2 : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

/-- `P[ξ ≤ x] → 1` as `x → ∞`. -/
theorem xiCdf_tendsto_one : Tendsto xiCdf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (-x / 2)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
      have h0 := tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      refine h0.congr fun x => ?_
      simp [neg_div]
    exact Real.tendsto_exp_atBot.comp this
  have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2
  simp only [sub_zero, one_pow] at this
  exact this

/-- Hansen, p. 783: the `1 − α` quantile of `ξ`, `c₁₋α = −2 log(1 − √(1 − α))`. -/
noncomputable def xiQuantile (α : ℝ) : ℝ := -2 * Real.log (1 - Real.sqrt (1 - α))

/-- For `0 < α < 1`, `0 < √(1 − α) < 1`. -/
theorem xi_sqrt_bounds {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < Real.sqrt (1 - α) ∧ Real.sqrt (1 - α) < 1 := by
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- Hansen, p. 783: `c₁₋α = −2 log(1 − √(1 − α))` solves `(1 − exp(−c₁₋α/2))² = 1 − α`. -/
theorem xiQuantile_spec {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : xiCdf (xiQuantile α) = 1 - α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  have he : Real.exp (-xiQuantile α / 2) = 1 - Real.sqrt (1 - α) := by
    have : -xiQuantile α / 2 = Real.log (1 - Real.sqrt (1 - α)) := by
      unfold xiQuantile
      ring
    rw [this, Real.exp_log (by linarith)]
  rw [xiCdf, he, sub_sub_cancel, Real.sq_sqrt (by linarith)]

/-- Hansen, p. 783: `c₁₋α > 0`. -/
theorem xiQuantile_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < xiQuantile α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  unfold xiQuantile
  have : Real.log (1 - Real.sqrt (1 - α)) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

/-- Hansen, p. 783: the solution of `(1 − exp(−c/2))² = 1 − α` with `c ≥ 0` is unique, so it is
the `1 − α` quantile `c₁₋α`. -/
theorem xiQuantile_unique {α c : ℝ} (h0 : 0 < α) (h1 : α < 1) (hc : 0 ≤ c)
    (h : xiCdf c = 1 - α) : c = xiQuantile α := by
  obtain ⟨hs0, hs1⟩ := xi_sqrt_bounds h0 h1
  have hn : 0 ≤ 1 - Real.exp (-c / 2) := by
    have : Real.exp (-c / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hs : 1 - Real.exp (-c / 2) = Real.sqrt (1 - α) := by
    rw [← h, xiCdf, Real.sqrt_sq hn]
  have he : Real.exp (-c / 2) = 1 - Real.sqrt (1 - α) := by linarith
  have hl : -c / 2 = Real.log (1 - Real.sqrt (1 - α)) := by
    rw [← he, Real.log_exp]
  unfold xiQuantile
  linarith

/-- Upper bound `exp x ≤ Σ_{m<10} x^m/m! + x^10·11/(10!·10)` for `0 ≤ x ≤ 1`. -/
theorem xi_exp_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
      x ^ 10 * (10 + 1) / (Nat.factorial 10 * 10) :=
  Real.exp_bound' h0 h1 (by norm_num)

/-- Hansen, p. 783: `c.95 = −2 log(1 − √.95) ∈ (7.35, 7.36)`: the printed `7.35` is correct. -/
theorem xi_c95 : 7.35 < xiQuantile 0.05 ∧ xiQuantile 0.05 < 7.36 := by
  have hs1 : (0.974679 : ℝ) < Real.sqrt (1 - 0.05) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (1 - 0.05) < (0.97468 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 1 - Real.sqrt (1 - 0.05) := by linarith
  have he3 : ∀ y : ℝ, Real.exp (3 + y) = Real.exp 1 ^ 3 * Real.exp y := by
    intro y
    rw [Real.exp_add]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  have hel := Real.exp_one_gt_d9
  have heu := Real.exp_one_lt_d9
  unfold xiQuantile
  constructor
  · -- `1 − √.95 < exp(−3.675)`, i.e. `(1 − √.95) exp(3.675) < 1`
    have hu := xi_exp_upper (x := 0.675) (by norm_num) (by norm_num)
    have hE : Real.exp 3.675 < 2.7182818286 ^ 3 * 1.9641 := by
      rw [show (3.675 : ℝ) = 3 + 0.675 by norm_num, he3]
      have h3 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 :=
        pow_lt_pow_left₀ heu (by positivity) (by norm_num)
      have h4 : Real.exp 0.675 ≤ 1.9641 :=
        hu.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      calc Real.exp 1 ^ 3 * Real.exp 0.675 ≤ Real.exp 1 ^ 3 * 1.9641 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ < 2.7182818286 ^ 3 * 1.9641 := by nlinarith
    have hlog : Real.log (1 - Real.sqrt (1 - 0.05)) < -3.675 := by
      rw [Real.log_lt_iff_lt_exp hpos, Real.exp_neg, lt_inv_comm₀ hpos (Real.exp_pos _)]
      calc Real.exp 3.675 < 2.7182818286 ^ 3 * 1.9641 := hE
        _ < (1 - 0.974679)⁻¹ := by norm_num
        _ < (1 - Real.sqrt (1 - 0.05))⁻¹ := by
            rw [inv_lt_inv₀ (by norm_num) hpos]
            linarith
    linarith
  · -- `exp(−3.68) < 1 − √.95`
    have hl := Real.sum_le_exp_of_nonneg (x := 0.68) (by norm_num) 8
    have hE : 2.7182818283 ^ 3 * 1.9738 < Real.exp 3.68 := by
      rw [show (3.68 : ℝ) = 3 + 0.68 by norm_num, he3]
      have h3 : 2.7182818283 ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ hel (by positivity) (by norm_num)
      have h4 : 1.9738 ≤ Real.exp 0.68 :=
        le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) hl
      calc (2.7182818283 : ℝ) ^ 3 * 1.9738 < Real.exp 1 ^ 3 * 1.9738 := by nlinarith
        _ ≤ Real.exp 1 ^ 3 * Real.exp 0.68 := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hlog : -3.68 < Real.log (1 - Real.sqrt (1 - 0.05)) := by
      rw [Real.lt_log_iff_exp_lt hpos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hpos]
      calc (1 - Real.sqrt (1 - 0.05))⁻¹ < (1 - 0.97468)⁻¹ := by
            rw [inv_lt_inv₀ hpos (by norm_num)]
            linarith
        _ < 2.7182818283 ^ 3 * 1.9738 := by norm_num
        _ < Real.exp 3.68 := hE
    linarith

/-- Hansen, p. 783: `c.99 = −2 log(1 − √.99) ∈ (10.59, 10.6)`: the printed `10.6` is the
rounding of `10.59…`. -/
theorem xi_c99 : 10.59 < xiQuantile 0.01 ∧ xiQuantile 0.01 < 10.6 := by
  have hs1 : (0.994987 : ℝ) < Real.sqrt (1 - 0.01) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (1 - 0.01) < (0.9949875 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < 1 - Real.sqrt (1 - 0.01) := by linarith
  have he5 : ∀ y : ℝ, Real.exp (5 + y) = Real.exp 1 ^ 5 * Real.exp y := by
    intro y
    rw [Real.exp_add]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  have hel := Real.exp_one_gt_d9
  have heu := Real.exp_one_lt_d9
  unfold xiQuantile
  constructor
  · -- `(1 − √.99) exp(5.295) < 1`
    have hu := xi_exp_upper (x := 0.295) (by norm_num) (by norm_num)
    have hE : Real.exp 5.295 < 2.7182818286 ^ 5 * 1.34313 := by
      rw [show (5.295 : ℝ) = 5 + 0.295 by norm_num, he5]
      have h3 : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 :=
        pow_lt_pow_left₀ heu (by positivity) (by norm_num)
      have h4 : Real.exp 0.295 ≤ 1.34313 :=
        hu.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      calc Real.exp 1 ^ 5 * Real.exp 0.295 ≤ Real.exp 1 ^ 5 * 1.34313 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ < 2.7182818286 ^ 5 * 1.34313 := by nlinarith
    have hlog : Real.log (1 - Real.sqrt (1 - 0.01)) < -5.295 := by
      rw [Real.log_lt_iff_lt_exp hpos, Real.exp_neg, lt_inv_comm₀ hpos (Real.exp_pos _)]
      calc Real.exp 5.295 < 2.7182818286 ^ 5 * 1.34313 := hE
        _ < (1 - 0.994987)⁻¹ := by norm_num
        _ < (1 - Real.sqrt (1 - 0.01))⁻¹ := by
            rw [inv_lt_inv₀ (by norm_num) hpos]
            linarith
    linarith
  · -- `exp(−5.3) < 1 − √.99`
    have hl := Real.sum_le_exp_of_nonneg (x := 0.3) (by norm_num) 8
    have hE : 2.7182818283 ^ 5 * 1.34985 < Real.exp 5.3 := by
      rw [show (5.3 : ℝ) = 5 + 0.3 by norm_num, he5]
      have h3 : 2.7182818283 ^ 5 < Real.exp 1 ^ 5 :=
        pow_lt_pow_left₀ hel (by positivity) (by norm_num)
      have h4 : 1.34985 ≤ Real.exp 0.3 :=
        le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) hl
      calc (2.7182818283 : ℝ) ^ 5 * 1.34985 < Real.exp 1 ^ 5 * 1.34985 := by nlinarith
        _ ≤ Real.exp 1 ^ 5 * Real.exp 0.3 := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hlog : -5.3 < Real.log (1 - Real.sqrt (1 - 0.01)) := by
      rw [Real.lt_log_iff_exp_lt hpos, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hpos]
      calc (1 - Real.sqrt (1 - 0.01))⁻¹ < (1 - 0.9949875)⁻¹ := by
            rw [inv_lt_inv₀ hpos (by norm_num)]
            linarith
        _ < 2.7182818283 ^ 5 * 1.34985 := by norm_num
        _ < Real.exp 5.3 := hE
    linarith

/-! ### Confidence sets and the `F` statistic -/

/-- Hansen, p. 783: the test-inversion confidence set for the threshold,
`{γ : n(S*ₙ(γ) − S*ₙ(γ̂))/S*ₙ(γ̂) ≤ c} = {γ : S*ₙ(γ) ≤ S*ₙ(γ̂)(1 + c/n)}`
(for `S*ₙ(γ̂) > 0`, `n > 0`). -/
theorem ci_threshold_eq {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hS : 0 < S γh) {n : ℝ} (hn : 0 < n)
    (c : ℝ) : {γ | n * (S γ - S γh) / S γh ≤ c} = {γ | S γ ≤ S γh * (1 + c / n)} := by
  ext γ
  simp only [Set.mem_ofPred_eq]
  have e : S γh * (1 + c / n) = (n * S γh + c * S γh) / n := by
    field_simp
  rw [div_le_iff₀ hS, e, le_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- Hansen, §23.8, p. 784: `Fₙ(γ) = n(S̃ₙ − S*ₙ(γ))/S*ₙ(γ)`, the classical `F` statistic for
`H₀ : δ = 0` at a known `γ`. -/
noncomputable def fStat (n St Ss : ℝ) : ℝ := n * (St - Ss) / Ss

/-- Hansen, p. 785: "`Fₙ(γ)` is an affine function of the inverse of `S*ₙ(γ)`":
`Fₙ(γ) = nS̃ₙ · S*ₙ(γ)⁻¹ − n`. -/
theorem fStat_affine (n St : ℝ) {Ss : ℝ} (hS : Ss ≠ 0) : fStat n St Ss = n * St * Ss⁻¹ - n := by
  unfold fStat
  field_simp

/-- Hansen, p. 784: `F = max_γ Fₙ(γ) = Fₙ(γ̂)`: if `γ̂` minimises the concentrated criterion
`S*ₙ > 0` and `nS̃ₙ ≥ 0`, then `γ̂` maximises `Fₙ`. -/
theorem fStat_max {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hpos : ∀ γ, 0 < S γ)
    (hmin : ∀ γ, S γh ≤ S γ) {n St : ℝ} (hn : 0 ≤ n * St) (γ : Γ) :
    fStat n St (S γ) ≤ fStat n St (S γh) := by
  rw [fStat_affine n St (hpos γ).ne', fStat_affine n St (hpos γh).ne']
  have : n * St * (S γ)⁻¹ ≤ n * St * (S γh)⁻¹ :=
    mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hpos γ) (hpos γh)).2 (hmin γ)) hn
  linarith

/-- Hansen, p. 784: `F = sup_γ Fₙ(γ) = Fₙ(γ̂)`. -/
theorem fStat_iSup {Γ : Type*} (S : Γ → ℝ) {γh : Γ} (hpos : ∀ γ, 0 < S γ)
    (hmin : ∀ γ, S γh ≤ S γ) {n St : ℝ} (hn : 0 ≤ n * St) :
    ⨆ γ, fStat n St (S γ) = fStat n St (S γh) := by
  have hb : BddAbove (Set.range fun γ => fStat n St (S γ)) :=
    ⟨fStat n St (S γh), by rintro _ ⟨γ, rfl⟩; exact fStat_max S hpos hmin hn γ⟩
  have : Nonempty Γ := ⟨γh⟩
  exact le_antisymm (ciSup_le (fStat_max S hpos hmin hn)) (le_ciSup hb γh)

/-! ### Invariance of the `F` statistic (the bootstrap remark, p. 786) -/

/-- The least-squares criterion minimised over the coefficients: `S̃(Y) = inf_β Σ (Yᵢ − Xᵢ'β)²`. -/
noncomputable def ssrMin {n k : ℕ} (X : Fin n → Fin k → ℝ) (Y : Fin n → ℝ) : ℝ :=
  ⨅ β : Fin k → ℝ, ∑ i, (Y i - X i ⬝ᵥ β) ^ 2

/-- The criterion of the alternative, `S*(Y) = inf_{β,δ} Σ (Yᵢ − Xᵢ'β − Zᵢ'δ)²`
(with `Zᵢ = Xᵢ(γ)` at a given `γ`). -/
noncomputable def ssrMin₂ {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) : ℝ :=
  ⨅ θ : (Fin k → ℝ) × (Fin l → ℝ), ∑ i, (Y i - X i ⬝ᵥ θ.1 - Z i ⬝ᵥ θ.2) ^ 2

/-- Adding `Xᵢ'b` to `Yᵢ` does not change `S̃`. -/
theorem ssrMin_shift {n k : ℕ} (X : Fin n → Fin k → ℝ) (Y : Fin n → ℝ) (b : Fin k → ℝ) :
    ssrMin X (fun i => Y i + X i ⬝ᵥ b) = ssrMin X Y := by
  unfold ssrMin
  refine Equiv.iInf_congr (Equiv.subRight b) fun β => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.subRight_apply, dotProduct_sub]
  ring

/-- Adding `Xᵢ'b` to `Yᵢ` does not change `S*`. -/
theorem ssrMin₂_shift {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) (b : Fin k → ℝ) :
    ssrMin₂ X Z (fun i => Y i + X i ⬝ᵥ b) = ssrMin₂ X Z Y := by
  unfold ssrMin₂
  refine Equiv.iInf_congr ((Equiv.subRight b).prodCongr (Equiv.refl _)) fun θ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.prodCongr_apply, Equiv.subRight_apply, Equiv.refl_apply, Prod.map_fst,
    Prod.map_snd, dotProduct_sub]
  ring

/-- Hansen, §23.8, p. 786: "In step 2b you can alternatively set `Yᵢ* = β̂'Zᵢ + êᵢξᵢ*`. Tests on
`δ` are invariant to the bootstrap value of [`β`]": the `F` statistic `n(S̃ − S*)/S*` is unchanged
when `Xᵢ'b` is added to every `Yᵢ`. -/
theorem fStat_shift_invariant {n k l : ℕ} (X : Fin n → Fin k → ℝ) (Z : Fin n → Fin l → ℝ)
    (Y : Fin n → ℝ) (b : Fin k → ℝ) (N : ℝ) :
    fStat N (ssrMin X (fun i => Y i + X i ⬝ᵥ b)) (ssrMin₂ X Z (fun i => Y i + X i ⬝ᵥ b)) =
      fStat N (ssrMin X Y) (ssrMin₂ X Z Y) := by
  rw [ssrMin_shift, ssrMin₂_shift]

end Hansen.NonlinearLeastSquares
