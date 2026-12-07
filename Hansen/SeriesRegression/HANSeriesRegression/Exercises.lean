/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANSeriesRegression.Splines
import HANSeriesRegression.SeriesLeastSquares
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Exercises 20.1–20.8

Hansen, *Econometrics* (2022), §20.32, pp. 743–745. Exercises 20.9–20.18 are empirical.

* Ex 20.1: the marginal effect at `X = 3` of `−1 + 2X + 5(X − 1)1{X ≥ 1} − 3(X − 2)1{X ≥ 2}` is
  `4` (`exercise_20_1`).
* Ex 20.2: a linear spline with three knots is non-decreasing iff `β₁`, `β₁ + β₂`,
  `β₁ + β₂ + β₃`, `β₁ + ⋯ + β₄` are all `≥ 0` (`exercise_20_2`).
* Ex 20.3: it is concave iff `β₂, β₃, β₄ ≤ 0` (`exercise_20_3`).
* Ex 20.4: the quadratic spline with three knots is concave iff `β₂`, `β₂ + β₃`,
  `β₂ + β₃ + β₄`, `β₂ + ⋯ + β₅` are all `≤ 0` (`exercise_20_4`), for the corrected basis
  `β₂x²`; the printed `β₂x³` is not piecewise quadratic (`exercise_20_4_printed_false`).
* Ex 20.5: a knot outside the sample support makes `X′X` singular: below every observation the
  truncated column is zero, above every observation it is collinear with `(1, x)`
  (`exercise_20_5_below`, `exercise_20_5_above`).
* Ex 20.6: the derivative estimator `m̂_K′(x) = Σ_{j ≥ 1} jβ̂ⱼx^{j−1} = a_K(x)′β̂` is linear in
  `β̂` (`exercise_20_6`); its asymptotic distribution is Theorem 20.8 with `a_K = X_K′(x)`.
* Ex 20.7: rescaling `Y` by `c` multiplies `CV(K)` by `c²` (`exercise_20_7_y`); rescaling `X`
  by `c ≠ 0` leaves `CV(K)` of a polynomial regression unchanged (`exercise_20_7_x`); neither
  changes the minimising `K` (`exercise_20_7_argmin`).
* Ex 20.8: (a) `E[e_K | Z] = E[r_K(X) | Z]`, not zero in general (`exercise_20_8_a`); (b) with
  `L = K` and `E[Z_K X_K′]` nonsingular, `β_K` can be chosen with `E[Z_K e_K] = 0`
  (`exercise_20_8_b`); (c) with `L > K` this can fail (`exercise_20_8_c`).
-/

open Matrix Filter Topology MeasureTheory Hayashi.FiniteSampleOLS

namespace Hansen.SeriesRegression

/-- Hansen, Exercise 20.1, p. 743: the estimated model. -/
noncomputable def ex1Model (x : ℝ) : ℝ :=
  -1 + 2 * x + 5 * truncPow 1 1 x - 3 * truncPow 1 2 x

/-- Hansen, Exercise 20.1, p. 743: the marginal effect at `X = 3` is `2 + 5 − 3 = 4`. -/
theorem exercise_20_1 : HasDerivAt ex1Model 4 3 := by
  have hev : (fun x : ℝ => 0 + 4 * x) =ᶠ[𝓝 3] ex1Model := by
    filter_upwards [Ioi_mem_nhds (show (2 : ℝ) < 3 by norm_num)] with y hy
    have h1 : (1 : ℝ) ≤ y := by have := Set.mem_Ioi.mp hy; linarith
    have h2 : (2 : ℝ) ≤ y := (Set.mem_Ioi.mp hy).le
    simp only [ex1Model, truncPow, h1, h2, ↓reduceIte, pow_one]
    ring
  have h : HasDerivAt (fun x : ℝ => 0 + 4 * x) 4 3 := by
    simpa using ((hasDerivAt_id (3 : ℝ)).const_mul 4).const_add 0
  exact h.congr_of_eventuallyEq hev.symm

/-- Hansen, Exercise 20.2, p. 743: the linear spline with three knots
`β₀ + β₁x + β₂(x − τ₁)₊ + β₃(x − τ₂)₊ + β₄(x − τ₃)₊`. -/
noncomputable def linSpline3 (β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * truncPow 1 τ₁ x + β₃ * truncPow 1 τ₂ x + β₄ * truncPow 1 τ₃ x

/-- Hansen, Exercise 20.2, p. 743 (proof step): increments of truncated linear functions over
`[x, y]` are nonnegative, at most `y − x`, and decrease as the knot moves right. -/
theorem ex_tp_incr {x y τ τ' : ℝ} (hxy : x ≤ y) (hτ : τ ≤ τ') :
    0 ≤ truncPow 1 τ' y - truncPow 1 τ' x ∧
      truncPow 1 τ' y - truncPow 1 τ' x ≤ truncPow 1 τ y - truncPow 1 τ x ∧
      truncPow 1 τ y - truncPow 1 τ x ≤ y - x := by
  simp only [truncPow, pow_one]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> linarith

/-- Hansen, Exercise 20.2, p. 743 (proof step): `m(y) − m(x)` for the three-knot spline. -/
theorem ex_lin3_sub (β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x y : ℝ) :
    linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x =
      β₁ * (y - x) + β₂ * (truncPow 1 τ₁ y - truncPow 1 τ₁ x) +
        β₃ * (truncPow 1 τ₂ y - truncPow 1 τ₂ x) + β₄ * (truncPow 1 τ₃ y - truncPow 1 τ₃ x) := by
  simp only [linSpline3]; ring

/-- Hansen, Exercise 20.2, p. 743 (proof step): on an interval between consecutive knots the
spline is linear; `truncPow 1 τ y − truncPow 1 τ x` for the three positions of `τ`. -/
theorem ex_tp_sub_of_le {x y τ : ℝ} (hxy : x ≤ y) :
    (τ ≤ x → truncPow 1 τ y - truncPow 1 τ x = y - x) ∧
      (y ≤ τ → truncPow 1 τ y - truncPow 1 τ x = 0) := by
  simp only [truncPow, pow_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [h, hxy.trans' h, ↓reduceIte]; ring
  · rcases h.lt_or_eq with h | h
    · simp [not_le.mpr h, not_le.mpr (lt_of_le_of_lt hxy h)]
    · subst h
      by_cases hx : y ≤ x
      · have : x = y := le_antisymm hxy hx
        subst this; simp
      · simp [hx]

/-- **Exercise 20.2** (Hansen, p. 743): for knots `τ₁ < τ₂ < τ₃` the linear spline is
non-decreasing iff `β₁ ≥ 0`, `β₁ + β₂ ≥ 0`, `β₁ + β₂ + β₃ ≥ 0` and `β₁ + β₂ + β₃ + β₄ ≥ 0`. -/
theorem exercise_20_2 (β₀ β₁ β₂ β₃ β₄ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂) (h₂₃ : τ₂ < τ₃) :
    Monotone (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃) ↔
      0 ≤ β₁ ∧ 0 ≤ β₁ + β₂ ∧ 0 ≤ β₁ + β₂ + β₃ ∧ 0 ≤ β₁ + β₂ + β₃ + β₄ := by
  constructor
  · intro hm
    have seg : ∀ x y, x < y → linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y -
        linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x ≥ 0 := fun x y h => sub_nonneg.mpr (hm h.le)
    have d1 := seg (τ₁ - 1) τ₁ (by linarith)
    have d2 := seg τ₁ τ₂ h₁₂
    have d3 := seg τ₂ τ₃ h₂₃
    have d4 := seg τ₃ (τ₃ + 1) (by linarith)
    rw [ex_lin3_sub] at d1 d2 d3 d4
    rw [(ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 h₁₂.le,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 (h₁₂.trans h₂₃).le] at d1
    rw [(ex_tp_sub_of_le h₁₂.le).1 le_rfl, (ex_tp_sub_of_le h₁₂.le).2 le_rfl,
      (ex_tp_sub_of_le h₁₂.le).2 h₂₃.le] at d2
    rw [(ex_tp_sub_of_le h₂₃.le).1 h₁₂.le, (ex_tp_sub_of_le h₂₃.le).1 le_rfl,
      (ex_tp_sub_of_le h₂₃.le).2 le_rfl] at d3
    rw [(ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 h₂₃.le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 le_rfl] at d4
    have p2 : 0 < τ₂ - τ₁ := by linarith
    have p3 : 0 < τ₃ - τ₂ := by linarith
    refine ⟨by linarith, ?_, ?_, by linarith⟩
    · have : 0 ≤ (β₁ + β₂) * (τ₂ - τ₁) := by linarith
      exact nonneg_of_mul_nonneg_left this p2
    · have : 0 ≤ (β₁ + β₂ + β₃) * (τ₃ - τ₂) := by linarith
      exact nonneg_of_mul_nonneg_left this p3
  · rintro ⟨s1, s2, s3, s4⟩ x y hxy
    rw [← sub_nonneg, ex_lin3_sub]
    obtain ⟨a1, b1, c1⟩ := ex_tp_incr (τ := τ₁) (τ' := τ₁) hxy le_rfl
    obtain ⟨a2, b2, -⟩ := ex_tp_incr (τ := τ₁) (τ' := τ₂) hxy h₁₂.le
    obtain ⟨a3, b3, -⟩ := ex_tp_incr (τ := τ₂) (τ' := τ₃) hxy h₂₃.le
    set L1 := truncPow 1 τ₁ y - truncPow 1 τ₁ x
    set L2 := truncPow 1 τ₂ y - truncPow 1 τ₂ x
    set L3 := truncPow 1 τ₃ y - truncPow 1 τ₃ x
    have e : β₁ * (y - x) + β₂ * L1 + β₃ * L2 + β₄ * L3 =
        β₁ * ((y - x) - L1) + (β₁ + β₂) * (L1 - L2) + (β₁ + β₂ + β₃) * (L2 - L3) +
          (β₁ + β₂ + β₃ + β₄) * L3 := by ring
    rw [e]
    have := mul_nonneg s1 (sub_nonneg.mpr c1)
    have := mul_nonneg s2 (sub_nonneg.mpr b2)
    have := mul_nonneg s3 (sub_nonneg.mpr b3)
    have := mul_nonneg s4 a3
    linarith

/-- Hansen, Exercise 20.3, p. 743 (proof step): `x ↦ (x − τ)1{x ≥ τ} = max (x − τ) 0` is convex. -/
theorem ex_tp_convex (τ : ℝ) : ConvexOn ℝ Set.univ (truncPow 1 τ) := by
  have e : truncPow 1 τ = fun x => max (x - τ) 0 := by
    funext x
    simp only [truncPow, pow_one]
    split_ifs with h
    · exact (max_eq_left (by linarith)).symm
    · exact (max_eq_right (by linarith)).symm
  rw [e]
  exact (convexOn_id convex_univ |>.sub (concaveOn_const _ convex_univ)).sup
    (convexOn_const _ convex_univ)

/-- **Exercise 20.3** (Hansen, p. 743): for knots `τ₁ < τ₂ < τ₃` the linear spline is concave
iff `β₂ ≤ 0`, `β₃ ≤ 0` and `β₄ ≤ 0`. -/
theorem exercise_20_3 (β₀ β₁ β₂ β₃ β₄ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂) (h₂₃ : τ₂ < τ₃) :
    ConcaveOn ℝ Set.univ (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃) ↔ β₂ ≤ 0 ∧ β₃ ≤ 0 ∧ β₄ ≤ 0 := by
  constructor
  · intro hc
    have key : ∀ x y z, x < y → y < z →
        (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ z - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y) / (z - y) ≤
        (linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ y - linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ x) / (y - x) :=
      fun x y z hxy hyz => hc.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) hxy hyz
    set a := (τ₁ + τ₂) / 2
    set c := (τ₂ + τ₃) / 2
    have ha1 : τ₁ < a := by simp only [a]; linarith
    have ha2 : a < τ₂ := by simp only [a]; linarith
    have hc1 : τ₂ < c := by simp only [c]; linarith
    have hc2 : c < τ₃ := by simp only [c]; linarith
    have k1 := key (τ₁ - 1) τ₁ a (by linarith) ha1
    have k2 := key a τ₂ c ha2 hc1
    have k3 := key c τ₃ (τ₃ + 1) hc2 (by linarith)
    rw [ex_lin3_sub, ex_lin3_sub] at k1 k2 k3
    rw [(ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 h₁₂.le,
      (ex_tp_sub_of_le (by linarith : τ₁ - 1 ≤ τ₁)).2 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le ha1.le).1 le_rfl, (ex_tp_sub_of_le ha1.le).2 ha2.le,
      (ex_tp_sub_of_le ha1.le).2 (ha2.trans h₂₃).le] at k1
    rw [(ex_tp_sub_of_le ha2.le).1 ha1.le, (ex_tp_sub_of_le ha2.le).2 le_rfl,
      (ex_tp_sub_of_le ha2.le).2 h₂₃.le, (ex_tp_sub_of_le hc1.le).1 h₁₂.le,
      (ex_tp_sub_of_le hc1.le).1 le_rfl, (ex_tp_sub_of_le hc1.le).2 hc2.le] at k2
    rw [(ex_tp_sub_of_le hc2.le).1 (h₁₂.trans hc1).le, (ex_tp_sub_of_le hc2.le).1 hc1.le,
      (ex_tp_sub_of_le hc2.le).2 le_rfl,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 (h₁₂.trans h₂₃).le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 h₂₃.le,
      (ex_tp_sub_of_le (by linarith : τ₃ ≤ τ₃ + 1)).1 le_rfl] at k3
    have e1 : ∀ s t : ℝ, t ≠ 0 → s * t / t = s := fun s t ht => by field_simp
    have n1 : a - τ₁ ≠ 0 := by linarith
    have n2 : τ₂ - a ≠ 0 := by linarith
    have n3 : c - τ₂ ≠ 0 := by linarith
    have n4 : τ₃ - c ≠ 0 := by linarith
    have r1 : (β₁ * (a - τ₁) + β₂ * (a - τ₁) + β₃ * 0 + β₄ * 0) / (a - τ₁) = β₁ + β₂ := by
      rw [show β₁ * (a - τ₁) + β₂ * (a - τ₁) + β₃ * 0 + β₄ * 0 = (β₁ + β₂) * (a - τ₁) by ring,
        e1 _ _ n1]
    have r2 : (β₁ * (τ₂ - a) + β₂ * (τ₂ - a) + β₃ * 0 + β₄ * 0) / (τ₂ - a) = β₁ + β₂ := by
      rw [show β₁ * (τ₂ - a) + β₂ * (τ₂ - a) + β₃ * 0 + β₄ * 0 = (β₁ + β₂) * (τ₂ - a) by ring,
        e1 _ _ n2]
    have r3 : (β₁ * (c - τ₂) + β₂ * (c - τ₂) + β₃ * (c - τ₂) + β₄ * 0) / (c - τ₂) =
        β₁ + β₂ + β₃ := by
      rw [show β₁ * (c - τ₂) + β₂ * (c - τ₂) + β₃ * (c - τ₂) + β₄ * 0 =
        (β₁ + β₂ + β₃) * (c - τ₂) by ring, e1 _ _ n3]
    have r4 : (β₁ * (τ₃ - c) + β₂ * (τ₃ - c) + β₃ * (τ₃ - c) + β₄ * 0) / (τ₃ - c) =
        β₁ + β₂ + β₃ := by
      rw [show β₁ * (τ₃ - c) + β₂ * (τ₃ - c) + β₃ * (τ₃ - c) + β₄ * 0 =
        (β₁ + β₂ + β₃) * (τ₃ - c) by ring, e1 _ _ n4]
    rw [r1] at k1
    rw [r2, r3] at k2
    rw [r4] at k3
    have r0 : (β₁ * (τ₁ - (τ₁ - 1)) + β₂ * 0 + β₃ * 0 + β₄ * 0) / (τ₁ - (τ₁ - 1)) = β₁ := by
      field_simp; ring
    have r5 : (β₁ * (τ₃ + 1 - τ₃) + β₂ * (τ₃ + 1 - τ₃) + β₃ * (τ₃ + 1 - τ₃) +
        β₄ * (τ₃ + 1 - τ₃)) / (τ₃ + 1 - τ₃) = β₁ + β₂ + β₃ + β₄ := by
      field_simp
    rw [r0] at k1
    rw [r5] at k3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h2, h3, h4⟩
    have hconv := fun τ => ex_tp_convex τ
    have c2 := ((hconv τ₁).smul (neg_nonneg.mpr h2)).neg
    have c3 := ((hconv τ₂).smul (neg_nonneg.mpr h3)).neg
    have c4 := ((hconv τ₃).smul (neg_nonneg.mpr h4)).neg
    have caff : ConcaveOn ℝ Set.univ (fun x : ℝ => β₀ + β₁ * x) :=
      (LinearMap.mulLeft ℝ β₁).concaveOn convex_univ |>.add_const β₀ |>.congr
        (fun x _ => by simp [add_comm])
    have e : linSpline3 β₀ β₁ β₂ β₃ β₄ τ₁ τ₂ τ₃ =
        (fun x => β₀ + β₁ * x) + -(-β₂ • truncPow 1 τ₁) + -(-β₃ • truncPow 1 τ₂) +
          -(-β₄ • truncPow 1 τ₃) := by
      funext x; simp [linSpline3]
    rw [e]
    exact ((caff.add c2).add c3).add c4

/-- Hansen, Exercise 20.4, p. 743 (corrected): the quadratic spline with three knots
`β₀ + β₁x + β₂x² + β₃(x − τ₁)²₊ + β₄(x − τ₂)²₊ + β₅(x − τ₃)²₊`. -/
noncomputable def quadSpline3 (β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x : ℝ) : ℝ :=
  β₀ + β₁ * x + β₂ * x ^ 2 + β₃ * truncPow 2 τ₁ x + β₄ * truncPow 2 τ₂ x +
    β₅ * truncPow 2 τ₃ x

/-- Hansen, Exercise 20.4, p. 743 (proof step): the derivative of the quadratic spline is the
linear spline `β₁ + 2β₂x + 2β₃(x − τ₁)₊ + 2β₄(x − τ₂)₊ + 2β₅(x − τ₃)₊`. -/
theorem ex_quad3_hasDerivAt (β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x : ℝ) :
    HasDerivAt (quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃)
      (linSpline3 β₁ (2 * β₂) (2 * β₃) (2 * β₄) (2 * β₅) τ₁ τ₂ τ₃ x) x := by
  have h1 := splapx_truncPow_hasDerivAt 0 τ₁ x
  have h2 := splapx_truncPow_hasDerivAt 0 τ₂ x
  have h3 := splapx_truncPow_hasDerivAt 0 τ₃ x
  have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have := (((((hasDerivAt_id x).const_mul β₁).const_add β₀).add (hp.const_mul β₂)).add
    (h1.const_mul β₃)).add (h2.const_mul β₄) |>.add (h3.const_mul β₅)
  convert this using 1
  · ext y; simp [quadSpline3]
  · simp [linSpline3]; ring

/-- **Exercise 20.4** (Hansen, p. 743, with the corrected basis `β₂x²`): for knots
`τ₁ < τ₂ < τ₃` the quadratic spline is concave iff `β₂ ≤ 0`, `β₂ + β₃ ≤ 0`,
`β₂ + β₃ + β₄ ≤ 0` and `β₂ + β₃ + β₄ + β₅ ≤ 0`. -/
theorem exercise_20_4 (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {τ₁ τ₂ τ₃ : ℝ} (h₁₂ : τ₁ < τ₂)
    (h₂₃ : τ₂ < τ₃) :
    ConcaveOn ℝ Set.univ (quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃) ↔
      β₂ ≤ 0 ∧ β₂ + β₃ ≤ 0 ∧ β₂ + β₃ + β₄ ≤ 0 ∧ β₂ + β₃ + β₄ + β₅ ≤ 0 := by
  set f := quadSpline3 β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃
  set g := linSpline3 β₁ (2 * β₂) (2 * β₃) (2 * β₄) (2 * β₅) τ₁ τ₂ τ₃
  have hd : deriv f = g := funext fun x => (ex_quad3_hasDerivAt β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x).deriv
  have hdiff : Differentiable ℝ f := fun x =>
    (ex_quad3_hasDerivAt β₀ β₁ β₂ β₃ β₄ β₅ τ₁ τ₂ τ₃ x).differentiableAt
  have hneg : (fun x => -g x) = linSpline3 (-β₁) (-(2 * β₂)) (-(2 * β₃)) (-(2 * β₄))
      (-(2 * β₅)) τ₁ τ₂ τ₃ := by
    funext x; simp only [g, linSpline3]; ring
  have hiff : ConcaveOn ℝ Set.univ f ↔ Antitone g := by
    constructor
    · intro hc x y hxy
      have := hc.antitoneOn_deriv (fun x _ => hdiff x) (Set.mem_univ x) (Set.mem_univ y) hxy
      rwa [hd] at this
    · intro ha
      exact AntitoneOn.concaveOn_of_deriv convex_univ hdiff.continuous.continuousOn
        hdiff.differentiableOn (by rw [interior_univ, hd]; exact ha.antitoneOn _)
  rw [hiff]
  constructor
  · intro ha
    have hm : Monotone fun x => -g x := fun x y h => neg_le_neg (ha h)
    rw [hneg, exercise_20_2 _ _ _ _ _ h₁₂ h₂₃] at hm
    obtain ⟨a, b, c, d⟩ := hm
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩ x y hxy
    have hm : Monotone fun x => -g x := by
      rw [hneg, exercise_20_2 _ _ _ _ _ h₁₂ h₂₃]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact neg_le_neg_iff.mp (hm hxy)

/-- Hansen, Exercise 20.4, p. 743 (misprint): the printed "quadratic spline"
`β₀ + β₁x + β₂x³ + ⋯` is not piecewise quadratic: with `β₂ = 1` and the other coefficients zero
it equals `x³` left of `τ₁`, which no quadratic matches there. -/
theorem exercise_20_4_printed_false (τ₁ : ℝ) :
    ¬ ∃ a b c : ℝ, ∀ x < τ₁, x ^ 3 = a + b * x + c * x ^ 2 := by
  rintro ⟨a, b, c, h⟩
  have h0 := h (τ₁ - 1) (by linarith)
  have h1 := h (τ₁ - 2) (by linarith)
  have h2 := h (τ₁ - 3) (by linarith)
  have h3 := h (τ₁ - 4) (by linarith)
  nlinarith [h0, h1, h2, h3]

/-- Hansen, Exercise 20.5, p. 743: the design row of the one-knot linear spline,
`(1, x, (x − τ)1{x ≥ τ})`. -/
noncomputable def ex5Row (τ x : ℝ) : Fin 3 → ℝ := ![1, x, truncPow 1 τ x]

/-- **Exercise 20.5** (Hansen, p. 743): a knot above every observation gives a zero regressor,
so `X′X` is singular and the coefficient on it is not identified. -/
theorem exercise_20_5_below {n : ℕ} (τ : ℝ) (xs : Fin n → ℝ) (h : ∀ i, xs i < τ) :
    ((seriesDesign (ex5Row τ) xs)ᵀ * seriesDesign (ex5Row τ) xs).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![0, 0, 1], by simp, ?_⟩
  have hX : seriesDesign (ex5Row τ) xs *ᵥ ![0, 0, 1] = 0 := by
    funext i
    simp [seriesDesign, ex5Row, mulVec, dotProduct, Fin.sum_univ_three, truncPow,
      not_le.mpr (h i)]
  rw [← mulVec_mulVec, hX, mulVec_zero]

/-- **Exercise 20.5** (Hansen, p. 743): a knot below every observation makes
`(x − τ)1{x ≥ τ} = x − τ` collinear with the constant and `x`, so `X′X` is singular. -/
theorem exercise_20_5_above {n : ℕ} (τ : ℝ) (xs : Fin n → ℝ) (h : ∀ i, τ ≤ xs i) :
    ((seriesDesign (ex5Row τ) xs)ᵀ * seriesDesign (ex5Row τ) xs).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨![τ, -1, 1], fun h0 => by simpa using congrFun h0 2, ?_⟩
  have hX : seriesDesign (ex5Row τ) xs *ᵥ ![τ, -1, 1] = 0 := by
    funext i
    simp only [seriesDesign, ex5Row, mulVec, dotProduct, Fin.sum_univ_three, truncPow, h i,
      ↓reduceIte, pow_one, Pi.zero_apply]
    simp
    ring
  rw [← mulVec_mulVec, hX, mulVec_zero]

/-- Hansen, Exercise 20.6, p. 744: the derivative basis
`a_K(x) = X_K′(x) = (0, 1, 2x, …, (K − 1)x^{K−2})`. -/
noncomputable def derivBasis (K : ℕ) (x : ℝ) : Fin K → ℝ :=
  fun j => (j : ℝ) * x ^ ((j : ℕ) - 1)

/-- **Exercise 20.6** (Hansen, p. 744): (a)–(b) the derivative estimator is
`m̂_K′(x) = Σⱼ jβ̂ⱼx^{j−1} = a_K(x)′β̂`, a linear function of the coefficient estimates, so
Theorem 20.8 applies with `a_K = X_K′(x)`. -/
theorem exercise_20_6 (K : ℕ) (β : Fin K → ℝ) (x : ℝ) :
    HasDerivAt (fun y => powerBasis K y ⬝ᵥ β) (derivBasis K x ⬝ᵥ β) x := by
  simp only [dotProduct, powerBasis, derivBasis]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have := (hasDerivAt_pow (j : ℕ) x).mul_const (β j)
  simpa using this

/-- Hansen, Exercise 20.7, p. 744 (proof step): least squares is linear in `Y`. -/
theorem ex_olsCoef_smul {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) (c : ℝ) (y : m → ℝ) : olsCoef X (c • y) = c • olsCoef X y := by
  simp only [olsCoef, mulVec_smul]

/-- **Exercise 20.7** (Hansen, p. 744): rescaling `Y` by `c` multiplies `CV(K)` by `c²`. -/
theorem exercise_20_7_y {S : Type*} {n K : ℕ} (b : S → Fin K → ℝ) (xs : Fin n → S)
    (c : ℝ) (y : Fin n → ℝ) : cvK b xs (c • y) = c ^ 2 * cvK b xs y := by
  unfold cvK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Hansen.LeastSquaresAlgebra.looResid, Hansen.LeastSquaresAlgebra.looCoef]
  have : (fun j : {j // j ≠ i} => (c • y) j.1) = c • fun j : {j // j ≠ i} => y j.1 := rfl
  rw [this, ex_olsCoef_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Exercise 20.7** (Hansen, p. 744): for a polynomial regression, rescaling `X` by `c ≠ 0`
does not change `CV(K)` (the regressors become `D X_K` with `D = diag(cʲ)` nonsingular). -/
theorem exercise_20_7_x {n K : ℕ} (xs : Fin n → ℝ)
    (hX : ((seriesDesign (powerBasis K) xs)ᵀ * seriesDesign (powerBasis K) xs).det ≠ 0)
    (hi : ∀ i, leverage (seriesDesign (powerBasis K) xs) i < 1) {c : ℝ} (hc : c ≠ 0)
    (y : Fin n → ℝ) : cvK (powerBasis K) (fun i => c * xs i) y = cvK (powerBasis K) xs y := by
  set D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun j => c ^ (j : ℕ)
  have hD : D.det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ hc
  have hb : seriesDesign (powerBasis K) (fun i => c * xs i) =
      seriesDesign (fun x => D *ᵥ powerBasis K x) xs := by
    ext i j
    simp [seriesDesign, powerBasis, D, mulVec_diagonal, mul_pow]
  have hX' : ((seriesDesign (fun x => D *ᵥ powerBasis K x) xs)ᵀ *
      seriesDesign (fun x => D *ᵥ powerBasis K x) xs).det ≠ 0 := by
    rw [sls_design_reparam, transpose_mul, show Dᵀᵀ = D from transpose_transpose D]
    rw [show D * (seriesDesign (powerBasis K) xs)ᵀ * (seriesDesign (powerBasis K) xs * Dᵀ) =
      D * ((seriesDesign (powerBasis K) xs)ᵀ * seriesDesign (powerBasis K) xs) * Dᵀ by
        simp only [Matrix.mul_assoc]]
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hD hX) hD
  have hi' : ∀ i, leverage (seriesDesign (fun x => D *ᵥ powerBasis K x) xs) i < 1 := fun i => by
    rw [sls_leverage_reparam D hD]; exact hi i
  have hcv : cvK (powerBasis K) (fun i => c * xs i) y =
      cvK (fun x => D *ᵥ powerBasis K x) xs y := by
    unfold cvK; rw [hb]
  rw [hcv, eq_20_30 _ _ hX' y hi', eq_20_30 _ _ hX y hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sls_resid_reparam D hD _ _ hX, sls_leverage_reparam D hD]

/-- **Exercise 20.7** (Hansen, p. 744): multiplying `CV` by `c² > 0` does not change which `K`
minimises it. -/
theorem exercise_20_7_argmin {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    c ^ 2 * a ≤ c ^ 2 * b ↔ a ≤ b :=
  mul_le_mul_iff_of_pos_left (by positivity)

/-- **Exercise 20.8(a)** (Hansen, p. 744): in the NPIV approximating equation (20.35),
`e_K = e + r_K(X)` with `E[e | Z] = 0`, so `E[e_K | Z] = E[r_K(X) | Z]`, which is not zero in
general. -/
theorem exercise_20_8_a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (mZ : MeasurableSpace Ω) {e r : Ω → ℝ} (he : Integrable e P) (hr : Integrable r P)
    (hz : P[e | mZ] =ᵐ[P] 0) : P[e + r | mZ] =ᵐ[P] P[r | mZ] := by
  filter_upwards [condExp_add he hr mZ, hz] with ω h1 h2
  rw [h1, Pi.add_apply, h2, Pi.zero_apply, zero_add]

/-- **Exercise 20.8(b)** (Hansen, p. 744): with `L = K` and `A = E[Z_K X_K′]` nonsingular,
`β_K = A⁻¹E[Z_K Y]` gives `E[Z_K e_K] = E[Z_K Y] − Aβ_K = 0`. -/
theorem exercise_20_8_b {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : A.det ≠ 0)
    (c : Fin K → ℝ) : c - A *ᵥ (A⁻¹ *ᵥ c) = 0 := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec, sub_self]

/-- **Exercise 20.8(c)** (Hansen, p. 744): with `L > K` the `L` moment conditions
`E[Z_L e_K] = E[Z_L Y] − E[Z_L X_K′]β = 0` need not have a solution: `L = 2`, `K = 1`,
`E[Z X′] = (1, 0)′`, `E[Z Y] = (0, 1)′`. -/
theorem exercise_20_8_c :
    ¬ ∃ β : Fin 1 → ℝ, (![0, 1] : Fin 2 → ℝ) - (Matrix.of ![![1], ![0]]) *ᵥ β = 0 := by
  rintro ⟨β, h⟩
  have := congrFun h 1
  simp [dotProduct] at this

end Hansen.SeriesRegression
