/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.AIMSE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exercises 19.1–19.6

Hansen, *Econometrics* (2022), §19.27, pp. 704–705. Exercises 19.7–19.11 are empirical and
not formalised.

* Exercise 19.1 (`exercise_19_1_*`): replacing `Y` by `cY` (`c ≠ 0`) scales `m` and the bias
  functions by `c`, `σ²(x)`, `B̄` and `σ̄²` by `c²`, and leaves the optimal bandwidth `h₀`
  unchanged.
* Exercise 19.2 (`exercise_19_2`): (19.6) minimises (19.5) (Theorem 19.3).
* Exercise 19.3 (`exercise_19_3`): the local linear bias `h²m''(x)/2` has the sign of `m''(x)`:
  upward bias where `m` is convex (`m'' > 0`), downward where it is concave.
* Exercise 19.4 (`exercise_19_4`): for `m(x) = α + βx`, `B_nw(x) = βf'(x)/f(x)`, positive
  exactly where `β` and `f'(x)` have the same sign.
* Exercise 19.5 (`exercise_19_5`): for constant `m`, `B_nw = 0` so the AIMSE
  `R_Kσ̄²/(nh)` is strictly decreasing in `h` and has no minimiser (`h₀ = ∞`).
* Exercise 19.6 (`exercise_19_6`): Theorem 19.11.
-/

open MeasureTheory Real

namespace Hansen.NonparametricRegression

/-- Exercise 19.1 (p. 704): rescaling `Y ↦ cY` multiplies `m`, `m'`, `m''` by `c`, hence
`B_nw` and `B_LL` by `c`. -/
theorem exercise_19_1_bias (c m1 m2 f0 f1 : ℝ) :
    biasNW (c * m1) (c * m2) f0 f1 = c * biasNW m1 m2 f0 f1 ∧ biasLL (c * m2) = c * biasLL m2 := by
  unfold biasNW biasLL
  constructor <;> ring

/-- Exercise 19.1 (p. 704): the AIMSE constants scale as `B̄ ↦ c²B̄` (`B̄ = ∫ B(x)²f(x)w(x)dx`)
and `σ̄² ↦ c²σ̄²` (`σ̄² = ∫ σ²(x)w(x)dx`, with `σ²(x) ↦ c²σ²(x)`). -/
theorem exercise_19_1_constants (c : ℝ) (B f w σ2 : ℝ → ℝ) :
    ∫ x, (c * B x) ^ 2 * f x * w x = c ^ 2 * ∫ x, B x ^ 2 * f x * w x ∧
      ∫ x, c ^ 2 * σ2 x * w x = c ^ 2 * ∫ x, σ2 x * w x := by
  constructor
  · rw [← integral_const_mul]; congr 1; funext x; ring
  · rw [← integral_const_mul]; congr 1; funext x; ring

/-- Exercise 19.1 (p. 704): the optimal bandwidth (19.6) is invariant to rescaling `Y`:
`h₀(c²B̄, c²σ̄²) = h₀(B̄, σ̄²)` for `c ≠ 0`. -/
theorem exercise_19_1 {c : ℝ} (hc : c ≠ 0) (B R S n : ℝ) :
    hOpt (c ^ 2 * B) R (c ^ 2 * S) n = hOpt B R S n := by
  unfold hOpt
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  congr 2
  field_simp

/-- Exercise 19.2 (p. 704): (19.6) minimises (19.5); this is Theorem 19.3. -/
theorem exercise_19_2 {B R S n : ℝ} (hB : 0 < B) (hRS : 0 < R * S) (hn : 0 < n) (h : ℝ)
    (hh : 0 < h) : aimse B R S n (hOpt B R S n) ≤ aimse B R S n h :=
  (theorem_19_3 hB hRS hn).2.1 h hh

/-- Exercise 19.3 (p. 704): the local linear asymptotic bias `h²B_LL(x) = h²m''(x)/2` is
positive where `m'' > 0` (convex regions), negative where `m'' < 0` (concave regions), for any
`h ≠ 0`. -/
theorem exercise_19_3 (m2 : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (0 < h ^ 2 * biasLL m2 ↔ 0 < m2) ∧ (h ^ 2 * biasLL m2 < 0 ↔ m2 < 0) := by
  have hp : 0 < h ^ 2 := by positivity
  unfold biasLL
  constructor
  · constructor
    · intro h1; nlinarith
    · intro h1; positivity
  · constructor
    · intro h1; nlinarith
    · intro h1; nlinarith

/-- Exercise 19.4 (p. 704): for the linear regression function `m(x) = α + βx`,
`m' = β`, `m'' = 0`, so `B_nw(x) = βf'(x)/f(x)`; with `f(x) > 0`, `B_nw(x) > 0` iff
`βf'(x) > 0` (for `β > 0`: where `f` is increasing; for `β < 0`: where `f` is decreasing). -/
theorem exercise_19_4 (α β x f0 f1 : ℝ) (hf : 0 < f0) :
    let m : ℝ → ℝ := fun v => α + β * v
    biasNW (deriv m x) (deriv (deriv m) x) f0 f1 = β * f1 / f0 ∧
      (0 < biasNW (deriv m x) (deriv (deriv m) x) f0 f1 ↔ 0 < β * f1) := by
  intro m
  have h1 : deriv m = fun _ => β := by
    funext v; simp only [m]
    rw [deriv_const_add, deriv_const_mul_field', deriv_id'']; simp
  have h2 : deriv (deriv m) x = 0 := by rw [h1]; simp
  have hB : biasNW (deriv m x) (deriv (deriv m) x) f0 f1 = β * f1 / f0 := by
    rw [h2, h1]; unfold biasNW; ring
  exact ⟨hB, by rw [hB]; exact div_pos_iff_of_pos_right hf⟩

/-- Exercise 19.5 (p. 705): for a constant regression function `B_nw = 0`, so the AIMSE is
`R_Kσ̄²/(nh)`, strictly decreasing in `h`; it has no minimiser over `h > 0` (the optimal
bandwidth is `h₀ = ∞`). -/
theorem exercise_19_5 (f0 f1 : ℝ) {R S n : ℝ} (hRS : 0 < R * S) (hn : 0 < n) :
    biasNW 0 0 f0 f1 = 0 ∧ StrictAntiOn (aimse 0 R S n) (Set.Ioi 0) ∧
      ∀ h, 0 < h → ∃ h', 0 < h' ∧ aimse 0 R S n h' < aimse 0 R S n h := by
  have hanti : StrictAntiOn (aimse 0 R S n) (Set.Ioi 0) := by
    intro a ha b _ hab
    simp only [aimse, mul_zero, zero_add]
    exact div_lt_div_of_pos_left hRS (mul_pos hn ha) (mul_lt_mul_of_pos_left hab hn)
  refine ⟨by simp [biasNW], hanti, fun h hh => ⟨2 * h, by positivity, ?_⟩⟩
  exact hanti hh (show (0 : ℝ) < 2 * h by positivity) (by linarith)

/-- Exercise 19.6 (p. 705): Theorem 19.11 — with `d ≥ 1` regressors the AIMSE-optimal
bandwidth is `h₀ = c n^{−1/(4+d)}` and the AIMSE at `h = c n^{−1/(4+d)}` is
`O(n^{−4/(4+d)})`. -/
theorem exercise_19_6 (d : ℕ) (hd : 1 ≤ d) {B C n : ℝ} (hB : 0 < B) (hC : 0 < C) (hn : 0 < n)
    (h : ℝ) (hh : 0 < h) :
    aimseD d B C n ((d * C / (4 * B)) ^ ((1 : ℝ) / (4 + d)) * n ^ (-(1 : ℝ) / (4 + d))) ≤
      aimseD d B C n h :=
  (theorem_19_11 d hd hB hC hn).2 h hh

end Hansen.NonparametricRegression
