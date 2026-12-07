/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.SplineApprox

/-!
# Splines (§20.5)

Hansen, *Econometrics* (2022), §20.5, pp. 711–712.

* Linear spline with one knot `m_K(x) = β₀ + β₁x + β₂(x − τ)1{x ≥ τ}`: linear with slope `β₁`
  left of `τ` and slope `β₁ + β₂` right of `τ`, and continuous at `τ` (`spline_linear_left`,
  `spline_linear_right`, `spline_linear_continuous`, `spline_linear_slope_left`,
  `spline_linear_slope_right`).
* The printed linear spline with two knots, `β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₂} + β₃(x − τ₂)1{x ≥ τ₂}`,
  is not a linear spline: it jumps at `τ₂` (`spline_two_knot_printed_false`); the intended
  `β₂(x − τ₁)1{x ≥ τ₁}` gives a continuous function (`spline_two_knot_continuous`).
* Quadratic spline with one knot `β₀ + β₁x + β₂x² + β₃(x − τ)²1{x ≥ τ}`: first derivative
  `β₁ + 2β₂x + 2β₃(x − τ)1{x ≥ τ}`, continuous, equal to `β₁ + 2β₂τ` at `τ`; second derivative
  `2β₂` left of `τ` and `2(β₂ + β₃)` right of `τ` (`spline_quadratic_hasDerivAt`,
  `spline_quadratic_deriv_at_knot`, `spline_quadratic_second_left`,
  `spline_quadratic_second_right`).
* A spline of order `p ≥ 1` with `N` knots has `K = N + p + 1` coefficients and is `C^{p−1}`
  (`spline_card`, `spline_contDiff`), from `splapx_truncPow_contDiff`.
-/

open Matrix Filter Topology

namespace Hansen.SeriesRegression

/-- Hansen, §20.5, p. 711: the linear spline with one knot
`m_K(x) = β₀ + β₁x + β₂(x − τ)1{x ≥ τ}`. -/
noncomputable def linSpline1 (β₀ β₁ β₂ τ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * truncPow 1 τ x

/-- Hansen, §20.5, p. 711: for `x ≤ τ`, `m_K(x) = β₀ + β₁x`. -/
theorem spline_linear_left (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : x ≤ τ) :
    linSpline1 β₀ β₁ β₂ τ x = β₀ + β₁ * x := by
  rcases hx.lt_or_eq with h | h
  · simp [linSpline1, truncPow, not_le.mpr h]
  · subst h; simp [linSpline1, truncPow]

/-- Hansen, §20.5, p. 711: for `x ≥ τ`, `m_K(x) = (β₀ − β₂τ) + (β₁ + β₂)x`, linear with slope
`β₁ + β₂`. -/
theorem spline_linear_right (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : τ ≤ x) :
    linSpline1 β₀ β₁ β₂ τ x = (β₀ - β₂ * τ) + (β₁ + β₂) * x := by
  simp only [linSpline1, truncPow, hx, ↓reduceIte, pow_one]
  ring

/-- Hansen, §20.5, p. 711: the linear spline is continuous (in particular at `x = τ`). -/
theorem spline_linear_continuous (β₀ β₁ β₂ τ : ℝ) : Continuous (linSpline1 β₀ β₁ β₂ τ) := by
  have := splapx_truncPow_continuous 0 τ
  unfold linSpline1
  fun_prop

/-- Hansen, §20.5, p. 711: left of the knot the slope is `β₁`. -/
theorem spline_linear_slope_left (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : x < τ) :
    HasDerivAt (linSpline1 β₀ β₁ β₂ τ) β₁ x := by
  have hev : (fun y => β₀ + β₁ * y) =ᶠ[𝓝 x] linSpline1 β₀ β₁ β₂ τ := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (spline_linear_left β₀ β₁ β₂ (le_of_lt hy)).symm
  have h : HasDerivAt (fun y => β₀ + β₁ * y) β₁ x := by
    simpa using ((hasDerivAt_id x).const_mul β₁).const_add β₀
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711: right of the knot the slope is `β₁ + β₂`; `β₂` is the change in
slope at `τ`. -/
theorem spline_linear_slope_right (β₀ β₁ β₂ : ℝ) {τ x : ℝ} (hx : τ < x) :
    HasDerivAt (linSpline1 β₀ β₁ β₂ τ) (β₁ + β₂) x := by
  have hev : (fun y => (β₀ - β₂ * τ) + (β₁ + β₂) * y) =ᶠ[𝓝 x] linSpline1 β₀ β₁ β₂ τ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (spline_linear_right β₀ β₁ β₂ (le_of_lt hy)).symm
  have h : HasDerivAt (fun y => (β₀ - β₂ * τ) + (β₁ + β₂) * y) (β₁ + β₂) x := by
    simpa using ((hasDerivAt_id x).const_mul (β₁ + β₂)).const_add (β₀ - β₂ * τ)
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711, as printed: the "linear spline with two knots"
`β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₂} + β₃(x − τ₂)1{x ≥ τ₂}`. -/
noncomputable def linSpline2Printed (β₀ β₁ β₂ β₃ τ₁ τ₂ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * (if τ₂ ≤ x then x - τ₁ else 0) + β₃ * (if τ₂ ≤ x then x - τ₂ else 0)

/-- Hansen, §20.5, p. 711 (misprint): the printed two-knot function is not continuous, so it is
not a linear spline: with `β = (0, 0, 1, 0)`, `τ₁ = 0`, `τ₂ = 1` it jumps from `0` to `1` at
`x = 1`. -/
theorem spline_two_knot_printed_false :
    ¬ Continuous (linSpline2Printed 0 0 1 0 0 1) := by
  intro hc
  have hlim : Tendsto (linSpline2Printed 0 0 1 0 0 1) (𝓝[<] 1)
      (𝓝 (linSpline2Printed 0 0 1 0 0 1 1)) := hc.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hval : linSpline2Printed 0 0 1 0 0 1 1 = 1 := by norm_num [linSpline2Printed]
  have hev : linSpline2Printed 0 0 1 0 0 1 =ᶠ[𝓝[<] 1] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : ¬ (1 : ℝ) ≤ y := not_le.mpr hy
    simp [linSpline2Printed, this]
  rw [hval] at hlim
  have h0 := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  norm_num at h0

/-- Hansen, §20.5, p. 711 (corrected): the linear spline with two knots
`β₀ + β₁x + β₂(x − τ₁)1{x ≥ τ₁} + β₃(x − τ₂)1{x ≥ τ₂}` is continuous. -/
theorem spline_two_knot_continuous (β₀ β₁ β₂ β₃ τ₁ τ₂ : ℝ) :
    Continuous fun x => β₀ + β₁ * x + β₂ * truncPow 1 τ₁ x + β₃ * truncPow 1 τ₂ x := by
  have h1 := splapx_truncPow_continuous 0 τ₁
  have h2 := splapx_truncPow_continuous 0 τ₂
  fun_prop

/-- Hansen, §20.5, p. 711: the quadratic spline with one knot
`m_K(x) = β₀ + β₁x + β₂x² + β₃(x − τ)²1{x ≥ τ}`. -/
noncomputable def quadSpline1 (β₀ β₁ β₂ β₃ τ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * x ^ 2 + β₃ * truncPow 2 τ x

/-- Hansen, §20.5, pp. 711–712: the quadratic spline is differentiable with derivative
`β₁ + 2β₂x + 2β₃(x − τ)1{x ≥ τ}`, a continuous function. -/
theorem spline_quadratic_hasDerivAt (β₀ β₁ β₂ β₃ τ x : ℝ) :
    HasDerivAt (quadSpline1 β₀ β₁ β₂ β₃ τ)
      (β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x) x := by
  have h := splapx_truncPow_hasDerivAt 0 τ x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have := ((((hasDerivAt_id x).const_mul β₁).const_add β₀).add (hp.const_mul β₂)).add
    (h.const_mul β₃)
  convert this using 1
  · ext y; simp [quadSpline1]
  · simp; ring

/-- Hansen, §20.5, p. 712: the first derivative at the knot is `m_K′(τ) = β₁ + 2β₂τ`, and the
derivative is continuous. -/
theorem spline_quadratic_deriv_at_knot (β₀ β₁ β₂ β₃ τ : ℝ) :
    deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) τ = β₁ + 2 * β₂ * τ ∧
      Continuous (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  refine ⟨by simp [hd, truncPow], ?_⟩
  rw [hd]
  have := splapx_truncPow_continuous 0 τ
  fun_prop

/-- Hansen, §20.5, p. 711: for `x < τ` the second derivative is `2β₂`. -/
theorem spline_quadratic_second_left (β₀ β₁ β₂ β₃ : ℝ) {τ x : ℝ} (hx : x < τ) :
    HasDerivAt (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) (2 * β₂) x := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  rw [hd]
  have hev : (fun y => β₁ + 2 * β₂ * y) =ᶠ[𝓝 x]
      fun y => β₁ + 2 * β₂ * y + 2 * β₃ * truncPow 1 τ y := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [truncPow, not_le.mpr (Set.mem_Iio.mp hy)]
  have h : HasDerivAt (fun y => β₁ + 2 * β₂ * y) (2 * β₂) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * β₂)).const_add β₁
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 711: for `x > τ` the second derivative is `2(β₂ + β₃)`, so `2β₃` is the
change in the second derivative at `τ`. -/
theorem spline_quadratic_second_right (β₀ β₁ β₂ β₃ : ℝ) {τ x : ℝ} (hx : τ < x) :
    HasDerivAt (deriv (quadSpline1 β₀ β₁ β₂ β₃ τ)) (2 * (β₂ + β₃)) x := by
  have hd : deriv (quadSpline1 β₀ β₁ β₂ β₃ τ) =
      fun x => β₁ + 2 * β₂ * x + 2 * β₃ * truncPow 1 τ x :=
    funext fun x => (spline_quadratic_hasDerivAt β₀ β₁ β₂ β₃ τ x).deriv
  rw [hd]
  have hev : (fun y => (β₁ - 2 * β₃ * τ) + 2 * (β₂ + β₃) * y) =ᶠ[𝓝 x]
      fun y => β₁ + 2 * β₂ * y + 2 * β₃ * truncPow 1 τ y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [truncPow, le_of_lt (Set.mem_Ioi.mp hy), ↓reduceIte, pow_one]
    ring
  have h : HasDerivAt (fun y => (β₁ - 2 * β₃ * τ) + 2 * (β₂ + β₃) * y) (2 * (β₂ + β₃)) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * (β₂ + β₃))).const_add (β₁ - 2 * β₃ * τ)
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, §20.5, p. 712: a `p`-th order spline with `N` knots has `K = N + p + 1`
coefficients. -/
theorem spline_card (p N : ℕ) : Fintype.card (Fin (p + 1 + N)) = N + p + 1 := by
  simp only [Fintype.card_fin]; ring

/-- Hansen, §20.5, p. 711: a spline of order `p + 1` (any knots, any coefficients) has
continuous derivatives up to order `p` (a linear spline is continuous, a quadratic spline has
a continuous first derivative, a cubic spline continuous first and second derivatives). -/
theorem spline_contDiff (p N : ℕ) (τ : Fin N → ℝ) (β : Fin (p + 1 + 1 + N) → ℝ) :
    ContDiff ℝ p fun x => splineBasis (p + 1) N τ x ⬝ᵥ β := by
  have e : (fun x => splineBasis (p + 1) N τ x ⬝ᵥ β) = fun x =>
      ∑ j : Fin (p + 1 + 1), x ^ (j : ℕ) * β (Fin.castAdd N j) +
        ∑ k : Fin N, truncPow (p + 1) (τ k) x * β (Fin.natAdd (p + 1 + 1) k) :=
    funext fun x => splapx_splineBasis_dot (p + 1) N τ x β
  rw [e]
  refine ContDiff.add (ContDiff.sum fun j _ => ?_) (ContDiff.sum fun k _ => ?_)
  · exact (contDiff_id.pow _).mul contDiff_const
  · exact (splapx_truncPow_contDiff p (τ k)).mul contDiff_const

end Hansen.SeriesRegression
