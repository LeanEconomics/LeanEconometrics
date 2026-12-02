/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.CovarianceStationary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Modeling trends

Hayashi, *Econometrics*, §9.1, pp. 557–563: integrated processes, the difference operator, the
I(−1) example, I(1) processes in levels, and the forecasting algebra of trend-stationary and
difference-stationary processes.

* (9.1.2): `trendsDiff` (`Δξ_t = ξ_t − ξ_{t−1}`) and `eq_9_1_2` for `Δ²`.
* (9.1.4): an I(1) process in levels, `ξ_t = ξ_0 + δ t + u_1 + ⋯ + u_t` (`eq_9_1_4`).
* Footnote 1 (p. 558): `u_t = d_t ε_t`, `d_t ∈ {1, 2}` alternating, is not covariance stationary
  although it has no trend (`trends_footnote_1`).
* Review Question 9.1.1 (p. 563): for a process with constant second moments the first
  difference has `Var(√T v̄) = E[((u_T − u_0)/√T)²] → 0`, so its long-run variance (defined as
  that limit) is zero (`review_9_1_1`); the autocovariances of `Δu` are
  `2γ_j − γ_{j+1} − γ_{j−1}` (`review_9_1_1_autocov`), so `Δu` is covariance stationary.
* Forecasts (9.1.6)–(9.1.13): the iteration `z_{t+s} = ρ^s z_t + Σ_{j<s} ρ^j ε_{t+s−j}`
  (`eq_9_1_8_iter`), the conditional expectation `E(z_{t+s} | ℱ_t) = ρ^s z_t` when the future
  innovations have conditional mean zero (`eq_9_1_8`), the forecast of `y_t = α + δt + z_t`
  (`eq_9_1_9`), its mean-square convergence to the trend for `|ρ| < 1` (`eq_9_1_10`) and the
  random-walk-with-drift forecast `δ s + y_t` for `ρ = 1` (`eq_9_1_13`).
* The reparameterisations (9.3.12) and (9.3.18) of the trend models of §9.3
  (`eq_9_3_12`, `eq_9_3_18`).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Econometrics.ErgodicStationary

/-- Hayashi, (9.1.2), p. 559: the difference operator `Δξ_t = (1 − L)ξ_t = ξ_t − ξ_{t−1}`. -/
def trendsDiff (ξ : ℤ → ℝ) (t : ℤ) : ℝ := ξ t - ξ (t - 1)

/-- Hayashi, (9.1.2), p. 559: `Δ²ξ_t = (ξ_t − ξ_{t−1}) − (ξ_{t−1} − ξ_{t−2})`. -/
theorem eq_9_1_2 (ξ : ℤ → ℝ) (t : ℤ) :
    trendsDiff (trendsDiff ξ) t = (ξ t - ξ (t - 1)) - (ξ (t - 1) - ξ (t - 2)) := by
  unfold trendsDiff
  ring_nf

/-- Hayashi, (9.1.4), p. 559: if `Δξ_t = δ + u_t` for `t ≥ 1` then
`ξ_t = ξ_0 + δ t + (u_1 + ⋯ + u_t)`. -/
theorem eq_9_1_4 (ξ u : ℕ → ℝ) (δ : ℝ) (h : ∀ t, ξ (t + 1) - ξ t = δ + u (t + 1)) (t : ℕ) :
    ξ t = ξ 0 + δ * t + ∑ s ∈ range t, u (s + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := h n
    push_cast
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, footnote 1, p. 558: let `ε_t` have mean zero and unit variance and
`u_t = d_t ε_t` with `d_t = 2` for even `t` and `1` for odd `t`. Then `{u_t}` is not covariance
stationary (its variance depends on `t`) although it has no trend. -/
theorem trends_footnote_1 [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hm : ∀ t, AEMeasurable (ε t) P) (hv : ∀ t, variance (ε t) P = 1) :
    ¬ IsCovStationary P (fun t ω => (if Even t then (2 : ℝ) else 1) * ε t ω) := by
  intro h
  have h1 := h.2.2 1 0
  simp only [add_zero] at h1
  rw [covariance_self ((hm 1).const_mul _), covariance_self ((hm 0).const_mul _)] at h1
  have e1 : (fun ω => (if Even 1 then (2 : ℝ) else 1) * ε 1 ω) = (1 : ℝ) • ε 1 := by
    funext ω; simp
  have e0 : (fun ω => (if Even 0 then (2 : ℝ) else 1) * ε 0 ω) = (2 : ℝ) • ε 0 := by
    funext ω; simp
  have e1' : (fun ω => (if Even 1 then (2 : ℝ) else 1) * ε 1 ω) = fun ω => 1 * ε 1 ω := by
    funext ω; simp
  have e0' : (fun ω => (if Even 0 then (2 : ℝ) else 1) * ε 0 ω) = fun ω => 2 * ε 0 ω := by
    funext ω; simp
  rw [e1', e0', variance_const_mul, variance_const_mul, hv, hv] at h1
  norm_num at h1

/-- Hayashi, **Review Question 9.1.1** (p. 563): if `E u_t² = E u_0²` for all `t` (as for a
covariance-stationary `u` with mean zero), then for `v_t = Δu_t`,
`Var(√T v̄) = E[((v_1 + ⋯ + v_T)/√T)²] = E[((u_T − u_0)/√T)²] → 0`: the long-run variance of
the first difference is zero. -/
theorem review_9_1_1 {u : ℕ → Ω → ℝ} (hL : ∀ t, MemLp (u t) 2 P)
    (hs : ∀ t, ∫ ω, u t ω ^ 2 ∂P = ∫ ω, u 0 ω ^ 2 ∂P) :
    Tendsto (fun T : ℕ => ∫ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) / √(T : ℝ)) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hint : ∀ t, Integrable (fun ω => u t ω ^ 2) P := fun t => (hL t).integrable_sq
  have hbound : ∀ T : ℕ, 0 < T → ∫ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) /
      √(T : ℝ)) ^ 2 ∂P ≤ 4 * (∫ ω, u 0 ω ^ 2 ∂P) * (1 / (T : ℝ)) := by
    intro T hT
    have hTp : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have e : ∀ ω, ((∑ t ∈ range T, (u (t + 1) ω - u t ω)) / √(T : ℝ)) ^ 2 =
        (u T ω - u 0 ω) ^ 2 * (1 / (T : ℝ)) := fun ω => by
      rw [sum_range_sub (fun t => u t ω), div_pow, Real.sq_sqrt hTp.le]
      ring
    simp only [e]
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ∫ ω, (u T ω - u 0 ω) ^ 2 ∂P ≤ ∫ ω, 2 * (u T ω ^ 2 + u 0 ω ^ 2) ∂P := by
          refine integral_mono ((hL T).sub (hL 0)).integrable_sq
            (((hint T).add (hint 0)).const_mul 2) fun ω => ?_
          nlinarith [sq_nonneg (u T ω + u 0 ω)]
      _ = 4 * ∫ ω, u 0 ω ^ 2 ∂P := by
          rw [integral_const_mul, integral_add (hint T) (hint 0), hs T]
          ring
  have hlim : Tendsto (fun T : ℕ => 4 * (∫ ω, u 0 ω ^ 2 ∂P) * (1 / (T : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (4 * ∫ ω, u 0 ω ^ 2 ∂P)
    simpa only [mul_zero] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun T => integral_nonneg fun ω => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact hbound T hT

/-- Hayashi, **Review Question 9.1.1** (p. 563): if `E(u_t u_s) = γ(t − s)` then
`E(Δu_{t+j} Δu_t) = 2γ(j) − γ(j + 1) − γ(j − 1)` depends only on `j`, so `Δu` is covariance
stationary (with mean zero when `u` has mean zero). -/
theorem review_9_1_1_autocov {u : ℕ → Ω → ℝ} (hL : ∀ t, MemLp (u t) 2 P) {γ : ℤ → ℝ}
    (hγ : ∀ t s : ℕ, ∫ ω, u t ω * u s ω ∂P = γ ((t : ℤ) - s)) (t j : ℕ) :
    ∫ ω, (u (t + j + 1) ω - u (t + j) ω) * (u (t + 1) ω - u t ω) ∂P =
      2 * γ j - γ (j + 1) - γ (j - 1) := by
  have hi : ∀ a b, Integrable (fun ω => u a ω * u b ω) P := fun a b =>
    (hL a).integrable_mul (hL b)
  have e : ∀ ω, (u (t + j + 1) ω - u (t + j) ω) * (u (t + 1) ω - u t ω) =
      (u (t + j + 1) ω * u (t + 1) ω - u (t + j + 1) ω * u t ω) -
        (u (t + j) ω * u (t + 1) ω - u (t + j) ω * u t ω) := fun ω => by ring
  simp only [e]
  rw [integral_sub (f := fun ω => u (t + j + 1) ω * u (t + 1) ω - u (t + j + 1) ω * u t ω)
      (g := fun ω => u (t + j) ω * u (t + 1) ω - u (t + j) ω * u t ω)
      ((hi _ _).sub (hi _ _)) ((hi _ _).sub (hi _ _)),
    integral_sub (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _), hγ, hγ, hγ, hγ]
  push_cast
  ring_nf

/-! ### Forecasts -/

/-- Hayashi, (9.1.8), p. 561, the iteration behind it: if `z_{t+1} = ρ z_t + ε_{t+1}` then
`z_{t+s} = ρ^s z_t + Σ_{j<s} ρ^j ε_{t+s−j}`. -/
theorem eq_9_1_8_iter {z ε : ℕ → ℝ} {ρ : ℝ} (h : ∀ t, z (t + 1) = ρ * z t + ε (t + 1))
    (t s : ℕ) :
    z (t + s) = ρ ^ s * z t + ∑ j ∈ range s, ρ ^ j * ε (t + s - j) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [show t + (n + 1) = (t + n) + 1 by omega, h, ih, sum_range_succ', pow_zero, one_mul,
      show t + n + 1 - 0 = t + n + 1 by omega, mul_add, mul_sum]
    have e : ∀ j ∈ range n, ρ * (ρ ^ j * ε (t + n - j)) = ρ ^ (j + 1) * ε (t + n + 1 - (j + 1)) :=
      fun j _ => by
        rw [show t + n + 1 - (j + 1) = t + n - j by omega]
        ring
    rw [sum_congr rfl e]
    ring

/-- The iterates `z_{t+n}` of `z_{t+1} = ρ z_t + ε_{t+1}` are integrable. -/
theorem trends_integrable_iter {z ε : ℕ → Ω → ℝ} {ρ : ℝ}
    (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω) {t : ℕ} (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (n : ℕ) : Integrable (z (t + n)) P := by
  induction n with
  | zero => simpa using hzi
  | succ n ih =>
    have e : z (t + (n + 1)) = fun ω => ρ * z (t + n) ω + ε (t + n + 1) ω := funext (h _)
    rw [e]
    exact (ih.const_mul ρ).add (hεi _)

/-- Hayashi, (9.1.8), p. 561: if `z_{t+1} = ρ z_t + ε_{t+1}`, `z_t` is `ℱ_t`-measurable and the
future innovations have conditional mean zero, `E(ε_{t+j} | ℱ_t) = 0` (`j ≥ 1`; e.g. independent
white noise), then `E(z_{t+s} | ℱ_t) = ρ^s z_t`. -/
theorem eq_9_1_8 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε : ℕ → Ω → ℝ}
    {ρ : ℝ} (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[z (t + s) | ℱ t] =ᵐ[P] fun ω => ρ ^ s * z t ω := by
  have hint : ∀ n, Integrable (z (t + n)) P := trends_integrable_iter h hzi hεi
  induction s with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    exact (condExp_of_stronglyMeasurable (ℱ.le t) hzm hzi).eventuallyEq
  | succ n ih =>
    have e : z (t + (n + 1)) = (fun ω => ρ * z (t + n) ω) + ε (t + (n + 1)) := funext (h _)
    rw [e]
    filter_upwards [condExp_add ((hint n).const_mul ρ) (hεi _) (ℱ t),
      condExp_smul (μ := P) ρ (z (t + n)) (ℱ t), ih, hε (n + 1) (by omega)] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h4]
    have h2' : P[fun ω => ρ * z (t + n) ω | ℱ t] ω = ρ * P[z (t + n) | ℱ t] ω := by
      have e2 : (fun ω => ρ * z (t + n) ω) = ρ • z (t + n) := rfl
      rw [e2, h2]
      rfl
    rw [h2', h3]
    simp only [Pi.zero_apply]
    ring

/-- Hayashi, (9.1.9), p. 561: for `y_t = α + δ t + z_t`,
`E(y_{t+s} | ℱ_t) = α + δ(t + s) + ρ^s (y_t − α − δ t)`. -/
theorem eq_9_1_9 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε y : ℕ → Ω → ℝ}
    {ρ α δ : ℝ} (h : ∀ t ω, z (t + 1) ω = ρ * z t ω + ε (t + 1) ω)
    (hy : ∀ t ω, y t ω = α + δ * t + z t ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[y (t + s) | ℱ t] =ᵐ[P]
      fun ω => α + δ * ((t : ℝ) + s) + ρ ^ s * (y t ω - α - δ * t) := by
  have hint : Integrable (z (t + s)) P := trends_integrable_iter h hzi hεi s
  have e : y (t + s) = (fun _ => α + δ * ((t : ℝ) + s)) + z (t + s) := by
    funext ω; rw [hy]; push_cast; simp only [Pi.add_apply]
  rw [e]
  filter_upwards [condExp_add (integrable_const _) hint (ℱ t), eq_9_1_8 h hzm hzi hεi hε s]
    with ω h1 h2
  rw [h1, Pi.add_apply, h2, condExp_const (ℱ.le t), hy]
  ring

/-- Hayashi, (9.1.10), p. 561: for `|ρ| < 1` the forecast error relative to the trend,
`ρ^s z_t`, tends to zero in mean square: `E[(ρ^s z_t)²] → 0` as `s → ∞`. -/
theorem eq_9_1_10 {z : Ω → ℝ} {ρ : ℝ} (hρ : |ρ| < 1) :
    Tendsto (fun s : ℕ => ∫ ω, (ρ ^ s * z ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have e : ∀ s : ℕ, ∫ ω, (ρ ^ s * z ω) ^ 2 ∂P = (ρ ^ 2) ^ s * ∫ ω, z ω ^ 2 ∂P := fun s => by
    rw [← integral_const_mul]
    congr 1; funext ω; ring
  simp only [e]
  have h2 : |ρ ^ 2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hρ two_ne_zero
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h2).mul_const (∫ ω, z ω ^ 2 ∂P)

/-- Hayashi, (9.1.13), p. 561: for `ρ = 1` (a random walk with drift),
`E(y_{t+s} | ℱ_t) = δ s + y_t`. -/
theorem eq_9_1_13 [IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ mΩ} {z ε y : ℕ → Ω → ℝ}
    {α δ : ℝ} (h : ∀ t ω, z (t + 1) ω = 1 * z t ω + ε (t + 1) ω)
    (hy : ∀ t ω, y t ω = α + δ * t + z t ω) {t : ℕ}
    (hzm : StronglyMeasurable[ℱ t] (z t)) (hzi : Integrable (z t) P)
    (hεi : ∀ k, Integrable (ε k) P) (hε : ∀ j, 1 ≤ j → P[ε (t + j) | ℱ t] =ᵐ[P] 0) (s : ℕ) :
    P[y (t + s) | ℱ t] =ᵐ[P] fun ω => δ * s + y t ω := by
  filter_upwards [eq_9_1_9 h hy hzm hzi hεi hε s] with ω hω
  rw [hω, one_pow]
  ring


/-! ### The AR(1) models of §9.3 -/

/-- Hayashi, (9.3.10)–(9.3.12), p. 578: eliminating `z` from `y_t = α + z_t`,
`z_t = ρ z_{t−1} + ε_t` gives `y_t = α* + ρ y_{t−1} + ε_t` with `α* = (1 − ρ)α`. -/
theorem eq_9_3_12 {α ρ yt ylag zt zlag εt : ℝ} (hy : yt = α + zt) (hylag : ylag = α + zlag)
    (hz : zt = ρ * zlag + εt) : yt = (1 - ρ) * α + ρ * ylag + εt := by
  rw [hy, hylag, hz]; ring

/-- Hayashi, (9.3.15)–(9.3.18), p. 581: eliminating `z` from `y_t = α + δ t + z_t`,
`z_t = ρ z_{t−1} + ε_t` gives `y_t = α* + δ* t + ρ y_{t−1} + ε_t` with
`α* = (1 − ρ)α + ρδ`, `δ* = (1 − ρ)δ`. -/
theorem eq_9_3_18 {α δ ρ t yt ylag zt zlag εt : ℝ} (hy : yt = α + δ * t + zt)
    (hylag : ylag = α + δ * (t - 1) + zlag) (hz : zt = ρ * zlag + εt) :
    yt = ((1 - ρ) * α + ρ * δ) + (1 - ρ) * δ * t + ρ * ylag + εt := by
  rw [hy, hylag, hz]; ring

end Hayashi.UnitRoots
