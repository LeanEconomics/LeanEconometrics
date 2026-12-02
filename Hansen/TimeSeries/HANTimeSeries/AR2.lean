/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.ARMA
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# The AR(2) process and impulse responses (Hansen §§14.24, 14.26, pp. 471–476, 506)

Bruce E. Hansen, *Econometrics* (2022).

* (14.33)–(14.34): the companion matrix `A = [[α₁, α₂], [1, 0]]` has
  `det(A − λI) = λ² − α₁λ − α₂` (`eq_14_33_det`).
* **Theorem 14.22** and its proof (p. 506): both roots of `λ² − α₁λ − α₂` lie inside the unit
  circle iff `α₁ + α₂ < 1`, `α₂ − α₁ < 1`, `α₂ > −1` ((14.35)–(14.37), `theorem_14_22_iff`); this
  is the stability condition of the lag polynomial `1 − α₁z − α₂z²` (`ar2_isStableAR_iff`), so an
  AR(2) inside the triangle is absolutely convergent, strictly stationary and ergodic
  (`theorem_14_22`, a corollary of F5's `theorem_14_23`). The real/complex split along the
  parabola `α₁² + 4α₂ = 0` is the case analysis of the proof.
* (14.32), p. 472: the Samuelson multiplier–accelerator model `α₁ = b(1 + d)`, `α₂ = −bd` is
  stationary for `0 ≤ b < 1`, `0 ≤ d ≤ 1` (`eq_14_32_stationary`); its eigenvalues are real iff
  `b ≥ 4d/(1 + d)²` for `b > 0` (`samuelson_real_iff`). As printed ("if `b ≥ 0`") the
  equivalence fails at `b = 0 < d` (`samuelson_real_printed_false`).
* §14.26, Exercises 14.9(a), 14.10(a): impulse responses `b_j` of AR(1) and AR(2)
  (`exercise_14_9_a`, `exercise_14_10_a`), from F5's recursion `eq_6_1_16`–`eq_6_1_17`.
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

/-- The AR(2) coefficient sequence `(φ₁, φ₂) = (α₁, α₂)`, `φ_i = 0` otherwise. -/
def ar2Coef (α₁ α₂ : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then α₁ else if i = 2 then α₂ else 0

/-- Hansen, (14.33)–(14.34), p. 471: `det(A − I₂λ) = λ² − λα₁ − α₂` for the companion matrix
`A = [[α₁, α₂], [1, 0]]`. -/
theorem eq_14_33_det (α₁ α₂ l : ℝ) :
    (!![α₁, α₂; 1, 0] - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = l ^ 2 - l * α₁ - α₂ := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The roots of `λ² − α₁λ − α₂` inside the unit circle imply the triangle. -/
theorem ar2_triangle_of_roots {α₁ α₂ : ℝ}
    (h : ∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1) :
    α₁ + α₂ < 1 ∧ α₂ - α₁ < 1 ∧ -1 < α₂ := by
  set D := α₁ ^ 2 + 4 * α₂ with hD
  rcases le_or_gt 0 D with hD0 | hD0
  · -- real roots `(α₁ ± √D)/2`
    set s := √D with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s ^ 2 = D := Real.sq_sqrt hD0
    have hroot : ∀ x : ℝ, x ^ 2 - α₁ * x - α₂ = 0 → |x| < 1 := fun x hx => by
      have := h (x : ℂ) (by exact_mod_cast hx)
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have h1 := hroot ((α₁ + s) / 2) (by nlinarith)
    have h2 := hroot ((α₁ - s) / 2) (by nlinarith)
    rw [abs_lt] at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · -- complex roots `α₁/2 ± i√(−D)/2`
    set s := √(-D) with hs
    have hss : s ^ 2 = -D := Real.sq_sqrt (by linarith)
    have hl := h ⟨α₁ / 2, s / 2⟩ (by
      apply Complex.ext
      · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        nlinarith
      · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im]
        ring)
    have hn : ‖(⟨α₁ / 2, s / 2⟩ : ℂ)‖ ^ 2 = α₁ ^ 2 / 4 + s ^ 2 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : α₁ ^ 2 / 4 + s ^ 2 / 4 < 1 := by
      rw [← hn]
      have := norm_nonneg (⟨α₁ / 2, s / 2⟩ : ℂ)
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_nonneg (α₁ / 2 - 1)]
    · nlinarith [sq_nonneg (α₁ / 2 + 1)]
    · nlinarith

/-- The triangle implies that the roots of `λ² − α₁λ − α₂` lie inside the unit circle. -/
theorem ar2_roots_of_triangle {α₁ α₂ : ℝ} (h1 : α₁ + α₂ < 1) (h2 : α₂ - α₁ < 1)
    (h3 : -1 < α₂) (l : ℂ) (hl : l ^ 2 - α₁ * l - α₂ = 0) : ‖l‖ < 1 := by
  have hre := congrArg Complex.re hl
  have him := congrArg Complex.im hl
  simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.sub_im, Complex.mul_im, Complex.zero_im] at hre him
  set x := l.re
  set y := l.im
  have hn : ‖l‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : x ^ 2 + y ^ 2 < 1 := by
    have hy : y * (2 * x - α₁) = 0 := by linarith
    rcases mul_eq_zero.1 hy with hy0 | hx
    · rw [hy0] at hre ⊢
      have hq : x ^ 2 - α₁ * x - α₂ = 0 := by linarith
      by_contra hc
      push Not at hc
      rcases le_or_gt 1 x with hx1 | hx1
      · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hx1)]
      · rcases le_or_gt x (-1) with hx2 | hx2
        · nlinarith [mul_nonneg (sub_nonneg.2 hx2) (sub_nonneg.2 hx2)]
        · nlinarith
    · have hx' : α₁ = 2 * x := by linarith
      rw [hx'] at hre
      nlinarith
  have hl0 := norm_nonneg l
  nlinarith

/-- Hansen, **Theorem 14.22** and its proof (p. 506): both roots `λ_j` of (14.34) satisfy
`|λ_j| < 1` iff (14.35)–(14.37) hold: `α₁ + α₂ < 1`, `α₂ − α₁ < 1`, `α₂ > −1`. -/
theorem theorem_14_22_iff (α₁ α₂ : ℝ) :
    (∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1) ↔ (α₁ + α₂ < 1 ∧ α₂ - α₁ < 1 ∧ -1 < α₂) :=
  ⟨ar2_triangle_of_roots, fun ⟨h1, h2, h3⟩ => ar2_roots_of_triangle h1 h2 h3⟩

/-- The sum defining the AR(2) polynomial. -/
theorem ar2_sum (α₁ α₂ : ℝ) (z : ℂ) :
    ∑ i ∈ Finset.Icc 1 2, (ar2Coef α₁ α₂ i : ℂ) * z ^ i = α₁ * z + α₂ * z ^ 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_pair (by norm_num)]
  simp [ar2Coef]

/-- Hansen, p. 472: the roots of `α(z) = 1 − α₁z − α₂z²` lie outside the unit circle iff the
roots `λ` of `λ² − α₁λ − α₂` (the reciprocals) lie inside it. -/
theorem ar2_isStableAR_iff (α₁ α₂ : ℝ) :
    IsStableAR 2 (ar2Coef α₁ α₂) ↔ ∀ l : ℂ, l ^ 2 - α₁ * l - α₂ = 0 → ‖l‖ < 1 := by
  unfold IsStableAR
  simp only [ar2_sum]
  constructor
  · intro h l hl
    rcases eq_or_ne l 0 with h0 | h0
    · simp [h0]
    · have hz := h l⁻¹ (by
        field_simp
        linear_combination hl)
      rw [norm_inv] at hz
      have hpos : 0 < ‖l‖ := norm_pos_iff.2 h0
      rw [lt_inv_comm₀ one_pos hpos, inv_one] at hz
      exact hz
  · intro h z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hl := h z⁻¹ (by
      field_simp
      linear_combination hz)
    rw [norm_inv] at hl
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rwa [inv_lt_comm₀ hpos one_pos, inv_one] at hl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hansen, **Theorem 14.22** (p. 473): if `e_t` is a strictly stationary ergodic white noise and
(14.35)–(14.37) hold, the AR(2) process (14.31) has the absolutely convergent representation
`μ + Σ_j b_j e_{t−j}`, which is strictly stationary, ergodic and solves (14.31) (F5's
`theorem_14_23` with `p = 2`). -/
theorem theorem_14_22 {ε : ℤ → Ω → ℝ} (hε : ∀ t, Measurable (ε t))
    (hstat : IsStrictlyStationary P ε) (herg : IsErgodicProc P ε) (hwn : IsWhiteNoise P ε)
    {α₁ α₂ : ℝ} (h1 : α₁ + α₂ < 1) (h2 : α₂ - α₁ < 1) (h3 : -1 < α₂) (α₀ : ℝ) :
    (∀ t, ∀ᵐ ω ∂P, Summable fun j : ℕ =>
        |filtInv (arLag 2 (ar2Coef α₁ α₂)) j * ε (t - j) ω|) ∧
      IsStrictlyStationary P (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
        asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) ∧
      IsErgodicProc P (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
        asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) ∧
      IsARMASolution P 2 0 (ar2Coef α₁ α₂) 0 α₀ ε
        (fun t ω => α₀ / (1 - ∑ i ∈ Finset.range 2, ar2Coef α₁ α₂ (i + 1)) +
          asFilt (filtInv (arLag 2 (ar2Coef α₁ α₂))) ε t ω) :=
  theorem_14_23 hε hstat herg hwn
    ((ar2_isStableAR_iff α₁ α₂).2 ((theorem_14_22_iff α₁ α₂).2 ⟨h1, h2, h3⟩)) α₀

/-- Hansen, (14.32), p. 472: the Samuelson model `α₁ = b(1 + d)`, `α₂ = −bd` satisfies
(14.35)–(14.37) when `0 ≤ b < 1` and `0 ≤ d ≤ 1`. -/
theorem eq_14_32_stationary {b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    b * (1 + d) + -(b * d) < 1 ∧ -(b * d) - b * (1 + d) < 1 ∧ -1 < -(b * d) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Hansen, p. 473: for `b > 0` (and `d ≥ 0`) the Samuelson model has real eigenvalues
(`α₁² + 4α₂ ≥ 0`) iff `b ≥ 4d/(1 + d)²`. -/
theorem samuelson_real_iff {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    0 ≤ (b * (1 + d)) ^ 2 + 4 * -(b * d) ↔ 4 * d / (1 + d) ^ 2 ≤ b := by
  have hpos : 0 < (1 + d) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Hansen, p. 473, as printed ("if `b ≥ 0`, real eigenvalues iff `b ≥ 4d/(1 + d)²`") fails at
`b = 0`, `d = 1`: the eigenvalues are real (`α₁ = α₂ = 0`) but `4d/(1 + d)² = 1 > 0`. -/
theorem samuelson_real_printed_false :
    ¬ ∀ b d : ℝ, 0 ≤ b → 0 ≤ d →
      (0 ≤ (b * (1 + d)) ^ 2 + 4 * -(b * d) ↔ 4 * d / (1 + d) ^ 2 ≤ b) := by
  intro h
  have := (h 0 1 le_rfl zero_le_one).1 (by norm_num)
  norm_num at this

/-- Hansen, **Exercise 14.9(a)** (p. 508): the impulse responses of the AR(1)
`Y_t = α₁Y_{t−1} + e_t` are `b_j = α₁^j` (F5's `eq_6_1_20`). -/
theorem exercise_14_9_a (α₁ : ℝ) (j : ℕ) : filtInv (arLag 1 fun _ => α₁) j = α₁ ^ j := by
  rw [eq_6_1_20]

/-- Hansen, **Exercise 14.10(a)** (p. 508, with the second lag `Y_{t−2}`, see the corrections):
the impulse responses of the AR(2) are `b₁ = α₁`, `b₂ = α₁² + α₂`, `b₃ = α₁³ + 2α₁α₂`,
`b₄ = α₁⁴ + 3α₁²α₂ + α₂²`. -/
theorem exercise_14_10_a (α₁ α₂ : ℝ) :
    filtInv (arLag 2 (ar2Coef α₁ α₂)) 1 = α₁ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 2 = α₁ ^ 2 + α₂ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 3 = α₁ ^ 3 + 2 * α₁ * α₂ ∧
      filtInv (arLag 2 (ar2Coef α₁ α₂)) 4 = α₁ ^ 4 + 3 * α₁ ^ 2 * α₂ + α₂ ^ 2 := by
  obtain ⟨-, -, h1, h2⟩ := eq_6_1_16 2 (ar2Coef α₁ α₂)
  have e1 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 1 = α₁ := by
    rw [h1 (by norm_num)]
    simp [ar2Coef]
  have e2 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 2 = α₁ ^ 2 + α₂ := by
    rw [h2 le_rfl]
    simp [ar2Coef]
    ring
  have e3 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 3 = α₁ ^ 3 + 2 * α₁ * α₂ := by
    rw [eq_6_1_17 2 _ (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ, ar2Coef, e1, e2]
    ring
  have e4 : filtInv (arLag 2 (ar2Coef α₁ α₂)) 4 = α₁ ^ 4 + 3 * α₁ ^ 2 * α₂ + α₂ ^ 2 := by
    rw [eq_6_1_17 2 _ (by norm_num) (by norm_num)]
    simp [Finset.sum_range_succ, ar2Coef, e2, e3]
    ring
  exact ⟨e1, e2, e3, e4⟩

end Hansen.TimeSeries
