/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANResampling.Basic
import EMFAsymptotics.Slutsky

/-!
# Exercises 10.10 and 10.16 (Hansen §10.32, pp. 302–303)

* **Exercise 10.10** (a)–(b) (`exercise_10_10`): for a positive estimator `μ̂` of `μ = E μ̂ > 0`,
  `θ̂ = μ̂⁻¹` has `E θ̂ ≥ μ⁻¹ = θ` (Jensen's inequality via the tangent line of `x ↦ 1/x`), with
  equality only if `μ̂ = μ` almost surely: `θ̂` is biased upward. (Part (c) is discursive.)
* **Exercise 10.16** (b) (`exercise_10_16_b`, `exb_bootCoef`): in the normal regression model the
  parametric bootstrap draws `Y* = Xβ̂ + e*`, `e* ~ N(0, σ̂²I)` (part (a), by construction); the
  bootstrap least squares estimator is `β̂* = β̂ + (X'X)⁻¹X'e*`, so
  `β̂* − β̂ ~ N(0, σ̂²(X'X)⁻¹)`. Part (c) (`T* ~ t_{n−k}`) is the finite-sample normal regression
  theory of Chapter 5 applied in the bootstrap universe; not formalised here.

Exercises 10.7–10.9 ask for the proofs of Theorems 10.6–10.8: `theorem_10_6`, `theorem_10_7`,
`theorem_10_8` (module `Delta`).
-/

namespace Hansen.Resampling

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.Asymptotics

/-- The tangent-line identity behind Exercise 10.10: for `x, μ > 0`,
`1/x − 2/μ + x/μ² = (x − μ)²/(xμ²) ≥ 0`. -/
theorem exb_tangent {x μ : ℝ} (hx : 0 < x) (hμ : 0 < μ) :
    x⁻¹ - 2 / μ + x / μ ^ 2 = (x - μ) ^ 2 / (x * μ ^ 2) := by
  field_simp
  ring

/-- Hansen, **Exercise 10.10** (a)–(b), p. 302: if `μ̂ > 0` with `E μ̂ = μ > 0` and `E μ̂⁻¹`
finite, then `θ̂ = μ̂⁻¹` satisfies `E θ̂ ≥ θ = μ⁻¹`, with equality only if `μ̂ = μ` almost surely;
so `θ̂` is biased, upward, unless `μ̂` is degenerate. -/
theorem exercise_10_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < X ω) (hX : Integrable X P)
    (hXi : Integrable (fun ω => (X ω)⁻¹) P) (hμ : 0 < ∫ ω, X ω ∂P) :
    (∫ ω, X ω ∂P)⁻¹ ≤ ∫ ω, (X ω)⁻¹ ∂P ∧
      (∫ ω, (X ω)⁻¹ ∂P = (∫ ω, X ω ∂P)⁻¹ → ∀ᵐ ω ∂P, X ω = ∫ ω, X ω ∂P) := by
  set μ := ∫ ω, X ω ∂P with hμdef
  set D : Ω → ℝ := fun ω => (X ω)⁻¹ - 2 / μ + X ω / μ ^ 2 with hD
  have h1 : Integrable (fun ω => (X ω)⁻¹ - 2 / μ) P := hXi.sub (integrable_const _)
  have h2 : Integrable (fun ω => X ω / μ ^ 2) P := hX.div_const _
  have hDi : Integrable D P := h1.add h2
  have hDint : ∫ ω, D ω ∂P = ∫ ω, (X ω)⁻¹ ∂P - μ⁻¹ := by
    rw [hD]
    simp only []
    rw [integral_add h1 h2, integral_sub hXi (integrable_const _), integral_const, integral_div,
      ← hμdef]
    simp only [probReal_univ, one_smul]
    field_simp
    ring
  have hD0 : 0 ≤ᵐ[P] D := by
    filter_upwards [hpos] with ω hω
    simp only [Pi.zero_apply, hD]
    rw [exb_tangent hω hμ]
    positivity
  have hpos' : 0 ≤ ∫ ω, D ω ∂P := integral_nonneg_of_ae hD0
  refine ⟨by linarith, fun heq => ?_⟩
  have hz : ∫ ω, D ω ∂P = 0 := by rw [hDint, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg_ae hD0 hDi).1 hz
  filter_upwards [hae, hpos] with ω hω hpω
  simp only [Pi.zero_apply, hD] at hω
  rw [exb_tangent hpω hμ, div_eq_zero_iff] at hω
  rcases hω with h | h
  · nlinarith [sq_nonneg (X ω - μ), pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h]
  · exact absurd h (by positivity)

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

omit [DecidableEq m] in
/-- Hansen, Exercise 10.16 (b), p. 303: in the parametric bootstrap `Y* = Xβ̂ + e*`, the bootstrap
least squares estimator is `β̂* = (X'X)⁻¹X'Y* = β̂ + (X'X)⁻¹X'e*` when `X'X` is invertible. -/
theorem exb_bootCoef (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : EuclideanSpace ℝ k)
    (e : EuclideanSpace ℝ m) :
    mulVecE ((Xᵀ * X)⁻¹ * Xᵀ) (mulVecE X β + e) = β + mulVecE ((Xᵀ * X)⁻¹ * Xᵀ) e := by
  ext a
  simp only [mulVecE, PiLp.add_apply, WithLp.ofLp_toLp, WithLp.ofLp_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Pi.add_apply]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX), Matrix.one_mulVec]

/-- Hansen, **Exercise 10.16** (b), p. 303: if `e* ~ N(0, σ̂²I)` then
`β̂* − β̂ = (X'X)⁻¹X'e* ~ N(0, σ̂²(X'X)⁻¹)`. -/
theorem exercise_10_16_b (X : Matrix m k ℝ) (hX : (Xᵀ * X).det ≠ 0) {s2 : ℝ} (hs2 : 0 ≤ s2) :
    (multivariateGaussian 0 (s2 • (1 : Matrix m m ℝ))).map (mulVecE ((Xᵀ * X)⁻¹ * Xᵀ)) =
      multivariateGaussian 0 (s2 • (Xᵀ * X)⁻¹) := by
  have hS : (s2 • (1 : Matrix m m ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs2
  rw [slutsky_map_multivariateGaussian_mulVecE _ hS]
  congr 1
  have hsym : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hsym, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX), Matrix.mul_one]

end Hansen.Resampling
