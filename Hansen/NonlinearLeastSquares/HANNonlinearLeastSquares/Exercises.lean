/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonlinearLeastSquares.Covariance
import HANNonlinearLeastSquares.Threshold
import EMFAsymptotics.DeltaMethod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Exercises (Hansen §23.11)

Hansen, *Econometrics* (2022), Exercises 23.1–23.10, pp. 787–788 (analytic parts).

* **23.1** `Y = exp(θ) + e`: the CEF is nonlinear in `θ` (`exercise_23_1_a`); with `μ = e^θ` the
  model is linear and least squares gives `μ̂ = Ȳ`, `θ̂ = log Ȳ` (`exercise_23_1_b`); NLLS gives the
  same `θ̂` when `Ȳ > 0` (unique minimiser), and has no minimiser when `Ȳ ≤ 0`
  (`exercise_23_1_c`, `exercise_23_1_c_none`).
* **23.2** `Y^(λ) = β₀ + β₁X + e`: not a nonlinear regression for `Y`. With `λ = 0` and a
  Rademacher error, `E[Y | X] = cosh(1) e^{β₀+β₁X} ≠ e^{β₀+β₁X}` (`exercise_23_2_jensen`); and the
  least-squares criterion in `(λ, β)` is degenerate: when all `Yᵢ > 1`,
  `Σ (Yᵢ^(λ))² → 0` as `λ → −∞`, so `inf = 0` whatever the data (`exercise_23_2_degenerate`).
* **23.3** `β₁/(β₂ + β₃X)`: not identified (scale invariance, `exercise_23_3_a`); identified are
  `γ = (β₁/β₂, β₃/β₂)` (`exercise_23_3_b_reparam`, `exercise_23_3_b`).
* **23.4** `β₁ exp(β₂X)`: identified when `β₁ ≠ 0` and `X` takes two values
  (`exercise_23_4_a`), not when `β₁ = 0` (`exercise_23_4_a_zero`); `m_θ = (e^{β₂X}, β₁Xe^{β₂X})`
  (`exercise_23_4_b`), so `V = Q⁻¹ΩQ⁻¹` of Theorem 23.2 with this `m_θ`.
* **23.5** normal errors: the log density (`exercise_23_5_logpdf`); the concentrated likelihood
  (`exercise_23_5_profile`); the MLE is `θ̂ = argmin Sₙ` (NLLS) and `σ̂² = Sₙ(θ̂)`
  (`exercise_23_5`).
* **23.6** GMM for `exp(X'θ)` with `E[Ze] = 0`: the order condition `ℓ ≥ k` is necessary for the
  rank condition (`exercise_23_6_a`); estimation and covariance are F6's GMM (`gmmObjective`,
  `prop_7_10`, `eq_7_3_36`; not restated).
* **23.7** the delta method for `m(x, θ̂)` (`exercise_23_7`, F4 `theorem_6_8_gaussian`) and the
  interval `m(x, θ̂) ± 1.96 s(x)` (`exercise_23_7_ci`).
* **23.8–23.9** empirical (not formalised). **23.10** the smooth threshold model (23.11): the
  slope in `log Q` tends to `β₂` below and `β₂ + β₄` above `γ` (`exercise_23_10_deriv`,
  `exercise_23_10_below`, `exercise_23_10_above`); printed "`β₇`" should be `γ`; parts (a)–(d)
  are empirical.
-/

namespace Hansen.NonlinearLeastSquares

open Filter Topology MeasureTheory ProbabilityTheory
open Econometrics.Asymptotics (mulVecE)

/-! ### Exercise 23.1 -/

/-- Hansen, Exercise 23.1(a), p. 787: the CEF `E[Y] = exp(θ)` is nonlinear in `θ`: it is not of
the form `a + bθ`. -/
theorem exercise_23_1_a : ¬ ∃ a b : ℝ, ∀ θ, Real.exp θ = a + b * θ := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Real.exp_zero] at h0
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have : (Real.exp 1 - 1) ^ 2 = 0 := by nlinarith
  have h1' : Real.exp 1 - 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  have : (0 : ℝ) < 1 := one_pos
  have := Real.add_one_lt_exp (x := 1) one_ne_zero
  linarith

/-- The sum of squares about `μ`: `Σ (yᵢ − μ)² = Σ (yᵢ − ȳ)² + n(ȳ − μ)²`. -/
theorem exercise_23_1_decomp {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (μ : ℝ) :
    ∑ i, (y i - μ) ^ 2 =
      ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 + n * ((n : ℝ)⁻¹ * ∑ j, y j - μ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set ybar := (n : ℝ)⁻¹ * ∑ j, y j with hy
  have hs : ∑ j, y j = n * ybar := by rw [hy]; field_simp
  have e : ∀ i, (y i - μ) ^ 2 = (y i - ybar) ^ 2 + 2 * (ybar - μ) * (y i - ybar) +
      (ybar - μ) ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs]
  ring

/-- Hansen, Exercise 23.1(b), p. 787: with `μ = exp(θ)` the model `Y = μ + e` is linear; least
squares gives `μ̂ = Ȳ` (the unique minimiser of `Σ(Yᵢ − μ)²`), and `θ̂ = log Ȳ` when `Ȳ > 0`
(`exp θ̂ = μ̂`). -/
theorem exercise_23_1_b {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    (∀ μ, ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 ≤ ∑ i, (y i - μ) ^ 2) ∧
      (∀ μ, ∑ i, (y i - μ) ^ 2 = ∑ i, (y i - (n : ℝ)⁻¹ * ∑ j, y j) ^ 2 →
        μ = (n : ℝ)⁻¹ * ∑ j, y j) ∧
      (0 < (n : ℝ)⁻¹ * ∑ j, y j →
        Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j)) = (n : ℝ)⁻¹ * ∑ j, y j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun μ => ?_, fun μ h => ?_, fun h => Real.exp_log h⟩
  · rw [exercise_23_1_decomp hn y μ]
    have := sq_nonneg ((n : ℝ)⁻¹ * ∑ j, y j - μ)
    nlinarith
  · rw [exercise_23_1_decomp hn y μ] at h
    have h0 : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j, y j - μ) ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h0).resolve_left hn'.ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

/-- Hansen, Exercise 23.1(c), p. 787: when `Ȳ > 0` the NLLS estimator exists, is unique and equals
the estimator of part (b): `θ̂ = log Ȳ` minimises `Σ(Yᵢ − exp θ)²`, and no other `θ` does. -/
theorem exercise_23_1_c {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hpos : 0 < (n : ℝ)⁻¹ * ∑ j, y j) :
    (∀ θ, ∑ i, (y i - Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j))) ^ 2 ≤
      ∑ i, (y i - Real.exp θ) ^ 2) ∧
      ∀ θ, ∑ i, (y i - Real.exp θ) ^ 2 =
        ∑ i, (y i - Real.exp (Real.log ((n : ℝ)⁻¹ * ∑ j, y j))) ^ 2 →
          θ = Real.log ((n : ℝ)⁻¹ * ∑ j, y j) := by
  obtain ⟨h1, h2, h3⟩ := exercise_23_1_b hn y
  rw [h3 hpos]
  refine ⟨fun θ => h1 _, fun θ h => ?_⟩
  have := h2 _ h
  rw [← this, Real.log_exp]

/-- Hansen, Exercise 23.1(c): when `Ȳ ≤ 0` the NLLS criterion `Σ(Yᵢ − exp θ)²` has no
minimiser (it decreases as `θ` decreases), while `log Ȳ` is undefined: the two estimators differ
on this event. -/
theorem exercise_23_1_c_none {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (hneg : (n : ℝ)⁻¹ * ∑ j, y j ≤ 0) (θ : ℝ) :
    ∑ i, (y i - Real.exp (θ - 1)) ^ 2 < ∑ i, (y i - Real.exp θ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [exercise_23_1_decomp hn y (Real.exp (θ - 1)), exercise_23_1_decomp hn y (Real.exp θ)]
  have h1 : Real.exp (θ - 1) < Real.exp θ := Real.exp_lt_exp.2 (by linarith)
  have h2 := Real.exp_pos (θ - 1)
  have : ((n : ℝ)⁻¹ * ∑ j, y j - Real.exp (θ - 1)) ^ 2 <
      ((n : ℝ)⁻¹ * ∑ j, y j - Real.exp θ) ^ 2 := by nlinarith
  nlinarith

/-! ### Exercise 23.2 -/

/-- Hansen, Exercise 23.2, p. 787 ("careful, this is tricky"): `Y^(λ) = β₀ + β₁X + e` with
`E[e | X] = 0` is not a regression model `E[Y | X] = m(X, θ)` with
`m = (1 + λ(β₀ + β₁X))^{1/λ}`. At `λ = 0` (`log Y = v + e`, `v = β₀ + β₁X`) with a Rademacher
error `e = ±1`, `E[Y | X] = (e^{v+1} + e^{v−1})/2 = cosh(1)e^v ≠ e^v` (Jensen). -/
theorem exercise_23_2_jensen (v : ℝ) :
    (Real.exp (v + 1) + Real.exp (v - 1)) / 2 = Real.cosh 1 * Real.exp v ∧
      Real.cosh 1 * Real.exp v ≠ Real.exp v := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Real.cosh_eq, Real.exp_add, Real.exp_sub]
    field_simp
    rw [Real.exp_neg]
    field_simp
  · have h1 : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
    have h2 := Real.exp_pos v
    nlinarith

/-- `x^(λ) → 0` as `λ → −∞` for `x > 1`. -/
theorem boxCox_tendsto_atBot {x : ℝ} (hx : 1 < x) :
    Tendsto (fun lam => boxCox lam x) atBot (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ => (x ^ lam - 1) * lam⁻¹) atBot (𝓝 ((0 - 1) * 0)) :=
    ((tendsto_rpow_atBot_of_base_gt_one x hx).sub_const 1).mul tendsto_inv_atBot_zero
  rw [zero_sub, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot 0] with lam hl
  rw [boxCox_of_ne hl.ne, div_eq_mul_inv]

/-- Hansen, Exercise 23.2: least squares in `(λ, β₀, β₁)` is degenerate. If every `Yᵢ > 1`, then
with `β₀ = β₁ = 0`, `Σᵢ (Yᵢ^(λ))² → 0` as `λ → −∞`, so the infimum of the criterion over `λ`
is `0` whatever the data: the criterion is not comparable across `λ`. -/
theorem exercise_23_2_degenerate {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, 1 < y i) :
    Tendsto (fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) atBot (𝓝 0) ∧
      ⨅ lam : ℝ, ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2 = 0 := by
  have ht : Tendsto (fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) atBot (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      ((boxCox_tendsto_atBot (hy i)).sub_const 0 |>.sub_const (0 * 0)).pow 2
    simpa using this
  refine ⟨ht, le_antisymm ?_ ?_⟩
  · have hb : BddBelow (Set.range fun lam => ∑ i, (boxCox lam (y i) - 0 - 0 * 0) ^ 2) :=
      ⟨0, by rintro _ ⟨lam, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
    exact ge_of_tendsto ht (Eventually.of_forall fun lam => ciInf_le hb lam)
  · exact le_ciInf fun lam => Finset.sum_nonneg fun i _ => sq_nonneg _

/-! ### Exercise 23.3 -/

/-- Hansen, Exercise 23.3(a), p. 788: `(β₁, β₂, β₃)` is not identified: `(cβ₁, cβ₂, cβ₃)`, `c ≠ 0`,
gives the same regression function `β₁/(β₂ + β₃X)`. -/
theorem exercise_23_3_a (β₁ β₂ β₃ : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    β₁ / (β₂ + β₃ * x) = (c * β₁) / (c * β₂ + c * β₃ * x) := by
  rw [mul_assoc, ← mul_add, mul_div_mul_left _ _ hc]

/-- Hansen, Exercise 23.3(b): for `β₂ ≠ 0` the regression function depends on `β` only through
`γ = (β₁/β₂, β₃/β₂)`: `β₁/(β₂ + β₃X) = γ₁/(1 + γ₂X)`. -/
theorem exercise_23_3_b_reparam {β₁ β₂ β₃ : ℝ} (h : β₂ ≠ 0) (x : ℝ) :
    β₁ / (β₂ + β₃ * x) = (β₁ / β₂) / (1 + β₃ / β₂ * x) := by
  have e : 1 + β₃ / β₂ * x = (β₂ + β₃ * x) / β₂ := by field_simp
  rw [e, div_div_div_cancel_right₀ h]

/-- Hansen, Exercise 23.3(b): `γ = (γ₁, γ₂)` is identified (for `γ₁ ≠ 0`) when `X` takes the
values `0` and `x₁ ≠ 0` (at which the regression function is defined): equal regression
functions `γ₁/(1 + γ₂X)` force equal `γ`. It is estimated by NLLS in `γ`. -/
theorem exercise_23_3_b {γ₁ γ₂ γ₁' γ₂' x₁ : ℝ} (hγ : γ₁ ≠ 0) (hx : x₁ ≠ 0)
    (hd : 1 + γ₂ * x₁ ≠ 0) (hd' : 1 + γ₂' * x₁ ≠ 0)
    (h0 : γ₁ / (1 + γ₂ * 0) = γ₁' / (1 + γ₂' * 0))
    (h1 : γ₁ / (1 + γ₂ * x₁) = γ₁' / (1 + γ₂' * x₁)) : γ₁ = γ₁' ∧ γ₂ = γ₂' := by
  simp only [mul_zero, add_zero, div_one] at h0
  subst h0
  rw [div_eq_div_iff hd hd'] at h1
  have : γ₁ * (x₁ * (γ₂' - γ₂)) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left hγ
  have := (mul_eq_zero.1 this).resolve_left hx
  exact ⟨rfl, by linarith⟩

/-! ### Exercise 23.4 -/

/-- Hansen, Exercise 23.4(a), p. 788: `(β₁, β₂)` is identified when `β₁ ≠ 0` and `X` takes two
distinct values `a ≠ b`: `β₁e^{β₂X} = β₁'e^{β₂'X}` at `a` and `b` forces `β = β'`. -/
theorem exercise_23_4_a {β₁ β₂ β₁' β₂' a b : ℝ} (hβ : β₁ ≠ 0) (hab : a ≠ b)
    (ha : β₁ * Real.exp (β₂ * a) = β₁' * Real.exp (β₂' * a))
    (hb : β₁ * Real.exp (β₂ * b) = β₁' * Real.exp (β₂' * b)) : β₁ = β₁' ∧ β₂ = β₂' := by
  have hβ' : β₁' ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ha
    exact hβ ((mul_eq_zero.1 ha).resolve_right (Real.exp_pos _).ne')
  -- dividing the two equations
  have h1 : Real.exp (β₂ * a) * Real.exp (β₂' * b) = Real.exp (β₂' * a) * Real.exp (β₂ * b) := by
    have := congrArg₂ (· * ·) ha hb.symm
    have e : β₁ * Real.exp (β₂ * a) * (β₁' * Real.exp (β₂' * b)) =
        β₁' * Real.exp (β₂' * a) * (β₁ * Real.exp (β₂ * b)) := this
    have hp : β₁ * β₁' ≠ 0 := mul_ne_zero hβ hβ'
    have e' : (β₁ * β₁') * (Real.exp (β₂ * a) * Real.exp (β₂' * b)) =
        (β₁ * β₁') * (Real.exp (β₂' * a) * Real.exp (β₂ * b)) := by
      calc (β₁ * β₁') * (Real.exp (β₂ * a) * Real.exp (β₂' * b))
          = β₁ * Real.exp (β₂ * a) * (β₁' * Real.exp (β₂' * b)) := by ring
        _ = β₁' * Real.exp (β₂' * a) * (β₁ * Real.exp (β₂ * b)) := e
        _ = (β₁ * β₁') * (Real.exp (β₂' * a) * Real.exp (β₂ * b)) := by ring
    exact mul_left_cancel₀ hp e'
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp] at h1
  have h2 : (β₂ - β₂') * (a - b) = 0 := by linarith
  have hb2 : β₂ = β₂' := by
    have := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hab)
    linarith
  subst hb2
  exact ⟨mul_right_cancel₀ (Real.exp_pos _).ne' ha, rfl⟩

/-- Hansen, Exercise 23.4(a): with `β₁ = 0`, `β₂` is not identified (every `β₂` gives the zero
regression function). -/
theorem exercise_23_4_a_zero (β₂ β₂' x : ℝ) :
    0 * Real.exp (β₂ * x) = 0 * Real.exp (β₂' * x) := by
  rw [zero_mul, zero_mul]

/-- Hansen, Exercise 23.4(b), p. 788: the linearised regressor of `m = β₁ exp(β₂X)` is
`m_θ = (e^{β₂X}, β₁Xe^{β₂X})`; the covariance matrix of `(β̂₁, β̂₂)` is then `V = Q⁻¹ΩQ⁻¹`
(Theorem 23.2, `theorem_23_2`) with `Q = E[m_θm_θ']`, `Ω = E[m_θm_θ'e²]`, estimated by (23.6). -/
theorem exercise_23_4_b (β₁ β₂ x : ℝ) :
    HasDerivAt (fun b => b * Real.exp (β₂ * x)) (Real.exp (β₂ * x)) β₁ ∧
      HasDerivAt (fun b => β₁ * Real.exp (b * x)) (β₁ * x * Real.exp (β₂ * x)) β₂ := by
  refine ⟨by simpa using (hasDerivAt_id β₁).mul_const (Real.exp (β₂ * x)), ?_⟩
  have h := (((hasDerivAt_id β₂).mul_const x).exp).const_mul β₁
  refine h.congr_deriv ?_
  simp only [id, one_mul]
  ring

/-! ### Exercise 23.5 -/

/-- Hansen, Exercise 23.5, p. 788: for `e | X ∼ N(0, σ²)` the log density of `Y` given `X` is
`−½ log(2πσ²) − (Y − m(X, θ))²/(2σ²)`. -/
theorem exercise_23_5_logpdf {σ2 : ℝ} (hσ : 0 < σ2) (μ y : ℝ) :
    Real.log (gaussianPDFReal μ (Real.toNNReal σ2) y) =
      -(1 / 2) * Real.log (2 * Real.pi * σ2) - (y - μ) ^ 2 / (2 * σ2) := by
  have hv : ((Real.toNNReal σ2 : NNReal) : ℝ) = σ2 := Real.coe_toNNReal _ hσ.le
  have h2 : 0 < 2 * Real.pi * σ2 := by positivity
  rw [gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt h2.le, Real.log_exp]
  ring

/-- The concentration step of Exercise 23.5: for `a > 0`, `s ↦ −log s − a/s` is maximised over
`s > 0` uniquely at `s = a`: `log s + a/s ≥ log a + 1`, with equality iff `s = a`. -/
theorem exercise_23_5_profile {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Real.log a + 1 ≤ Real.log s + a / s ∧ (Real.log s + a / s = Real.log a + 1 → s = a) := by
  have hx : 0 < a / s := div_pos ha hs
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div ha.ne' hs.ne'] at h1
  refine ⟨by linarith, fun h => ?_⟩
  by_contra hne
  have hx1 : a / s ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hs.ne'] at h1
    exact hne h1.symm
  have h2 := Real.log_lt_sub_one_of_pos hx hx1
  rw [Real.log_div ha.ne' hs.ne'] at h2
  linarith

/-- The normal log likelihood of `n` observations as a function of `(θ, σ²)`:
`ℓₙ(θ, σ²) = −(n/2) log(2πσ²) − nSₙ(θ)/(2σ²)`, `Sₙ(θ) = (1/n) Σ (Yᵢ − m(Xᵢ, θ))²`
(the sum of `exercise_23_5_logpdf`). -/
noncomputable def nllsLogLik {T : Type*} (n : ℝ) (Sn : T → ℝ) (θ : T) (σ2 : ℝ) : ℝ :=
  -(n / 2) * Real.log (2 * Real.pi * σ2) - n * Sn θ / (2 * σ2)

/-- Hansen, Exercise 23.5, p. 788: with normal errors, `(θ̂, σ̂²)` maximises the likelihood over
`Θ × (0, ∞)` iff `θ̂` is the NLLS estimator (minimises `Sₙ` on `Θ`) and `σ̂² = Sₙ(θ̂)` (for
`n > 0` and `Sₙ > 0` on `Θ`). -/
theorem exercise_23_5 {T : Type*} {n : ℝ} (hn : 0 < n) {Sn : T → ℝ} {Θ : Set T}
    (hS : ∀ θ ∈ Θ, 0 < Sn θ) {θh : T} (hθh : θh ∈ Θ) {s : ℝ} (hs : 0 < s) :
    (∀ θ ∈ Θ, ∀ σ2, 0 < σ2 → nllsLogLik n Sn θ σ2 ≤ nllsLogLik n Sn θh s) ↔
      (∀ θ ∈ Θ, Sn θh ≤ Sn θ) ∧ s = Sn θh := by
  have hπ : 0 < 2 * Real.pi := by positivity
  -- `ℓ(θ, σ²) = −(n/2)(log(2π) + log σ² + Sₙ(θ)/σ²)`
  have e : ∀ θ σ2, 0 < σ2 → nllsLogLik n Sn θ σ2 =
      -(n / 2) * (Real.log (2 * Real.pi) + (Real.log σ2 + Sn θ / σ2)) := by
    intro θ σ2 hσ
    unfold nllsLogLik
    rw [Real.log_mul hπ.ne' hσ.ne']
    field_simp
    ring
  have hn2 : 0 < n / 2 := half_pos hn
  constructor
  · intro h
    have hle : ∀ θ ∈ Θ, ∀ σ2, 0 < σ2 →
        Real.log s + Sn θh / s ≤ Real.log σ2 + Sn θ / σ2 := by
      intro θ hθ σ2 hσ
      have := h θ hθ σ2 hσ
      rw [e θ σ2 hσ, e θh s hs] at this
      nlinarith
    have hpθh := hS θh hθh
    have hs_eq : s = Sn θh := by
      have h1 := hle θh hθh (Sn θh) hpθh
      have h2 := (exercise_23_5_profile hpθh hs).1
      rw [div_self hpθh.ne'] at h1
      exact (exercise_23_5_profile hpθh hs).2 (by linarith)
    refine ⟨fun θ hθ => ?_, hs_eq⟩
    have h1 := hle θ hθ (Sn θ) (hS θ hθ)
    rw [hs_eq, div_self hpθh.ne', div_self (hS θ hθ).ne'] at h1
    have := Real.log_le_log_iff hpθh (hS θ hθ) |>.1 (by linarith)
    exact this
  · rintro ⟨hmin, rfl⟩ θ hθ σ2 hσ
    rw [e θ σ2 hσ, e θh (Sn θh) hs]
    have h1 := (exercise_23_5_profile (hS θ hθ) hσ).1
    have h2 : Real.log (Sn θh) ≤ Real.log (Sn θ) := Real.log_le_log hs (hmin θ hθ)
    rw [div_self hs.ne']
    nlinarith

/-! ### Exercise 23.6 -/

/-- Hansen, Exercise 23.6(a), p. 788: with `ℓ < k` moments the `ℓ × k` Jacobian
`G = E[Z X' exp(X'θ)]` cannot have full column rank `k` (`Gv = 0` for some `v ≠ 0`), so `θ` is
not (locally) identified: `ℓ ≥ k` is necessary. -/
theorem exercise_23_6_a {ℓ k : ℕ} (hlk : ℓ < k) (G : Matrix (Fin ℓ) (Fin k) ℝ) :
    ¬ Function.Injective G.mulVec := by
  intro h
  have := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin G) h
  simp only [Module.finrank_fin_fun] at this
  omega

/-! ### Exercise 23.7 -/

/-- Hansen, Exercise 23.7, p. 788: by the delta method (F4 `theorem_6_8_gaussian`), if
`√n(θ̂ − θ₀) →d N(0, V)` (Theorem 23.2) and `g = m(x, ·)` (as a map into `ℝ¹`) is differentiable at
`θ₀` with Jacobian `m_θ(x, θ₀)'` (`Gt`), then `√n(m(x, θ̂) − m(x, θ₀)) →d N(0, m_θ'Vm_θ)`. With
`V̂` consistent, the asymptotic 95% interval is `m(x, θ̂) ± 1.96 √(m̂_θ'V̂m̂_θ/n)`
(`exercise_23_7_ci`). -/
theorem exercise_23_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V.PosSemidef)
    (h : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 V))
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin 1)}
    {G : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hg : HasFDerivAt g G (WithLp.toLp 2 θ₀)) {Gt : Matrix (Fin 1) (Fin p) ℝ}
    (hG : ∀ x, G x = mulVecE Gt x)
    (hm : ∀ n, AEMeasurable (fun ω => g (WithLp.toLp 2 (θh n ω))) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.sqrt n • (g (WithLp.toLp 2 (θh n ω)) - g (WithLp.toLp 2 θ₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 (Gt * V * Gt.transpose)) :=
  Econometrics.Asymptotics.theorem_6_8_gaussian hV h hg hG hm

/-- Hansen, Exercise 23.7: the interval `m(x, θ̂) ± 1.96 s` contains `m(x)` iff
`|m(x, θ̂) − m(x)| ≤ 1.96 s`. -/
theorem exercise_23_7_ci (mhat mx s : ℝ) :
    mx ∈ Set.Icc (mhat - 1.96 * s) (mhat + 1.96 * s) ↔ |mhat - mx| ≤ 1.96 * s := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Exercise 23.10: the smooth threshold model (23.11) -/

/-- Hansen, (23.11), p. 788: the logistic transition `G(q) = 1/(1 + exp(−(q − γ)))`. -/
noncomputable def stLogistic (γ q : ℝ) : ℝ := 1 / (1 + Real.exp (-(q - γ)))

/-- `G' = G(1 − G)`. -/
theorem stLogistic_hasDerivAt (γ q : ℝ) :
    HasDerivAt (stLogistic γ) (stLogistic γ q * (1 - stLogistic γ q)) q := by
  have hd : 0 < 1 + Real.exp (-(q - γ)) := by positivity
  have h1 : HasDerivAt (fun q => 1 + Real.exp (-(q - γ))) (Real.exp (-(q - γ)) * (-1)) q := by
    have := (((hasDerivAt_id q).sub_const γ).neg).exp.const_add 1
    simpa using this
  have h2 := (hasDerivAt_const q (1 : ℝ)).div h1 hd.ne'
  refine h2.congr_deriv ?_
  unfold stLogistic
  field_simp
  ring

/-- Hansen, Exercise 23.10, (23.11): the slope of `β₂ log Q + β₄ log Q · G(log Q)` in `q = log Q`
is `β₂ + β₄(G(q) + q G(q)(1 − G(q)))`. -/
theorem exercise_23_10_deriv (β₂ β₄ γ q : ℝ) :
    HasDerivAt (fun q => β₂ * q + β₄ * (q * stLogistic γ q))
      (β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q)))) q := by
  have h := ((hasDerivAt_id q).const_mul β₂).add
    (((hasDerivAt_id q).mul (stLogistic_hasDerivAt γ q)).const_mul β₄)
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- `0 < G < 1` and `G(1 − G) ≤ e^{−|q − γ|}`. -/
theorem stLogistic_bounds (γ q : ℝ) :
    0 < stLogistic γ q ∧ stLogistic γ q < 1 ∧
      stLogistic γ q * (1 - stLogistic γ q) ≤ Real.exp (-|q - γ|) := by
  set u := q - γ
  have he := Real.exp_pos (-u)
  have hG : stLogistic γ q = 1 / (1 + Real.exp (-u)) := rfl
  have h1G : 1 - stLogistic γ q = Real.exp (-u) / (1 + Real.exp (-u)) := by
    rw [hG]
    field_simp
    ring
  refine ⟨by rw [hG]; positivity, ?_, ?_⟩
  · rw [hG, div_lt_one (by positivity)]
    linarith
  · rw [h1G, hG]
    have hprod : 1 / (1 + Real.exp (-u)) * (Real.exp (-u) / (1 + Real.exp (-u))) =
        Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by
      field_simp
    rw [hprod, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (1 + Real.exp (-u)) ^ 2 := by nlinarith
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      exact le_mul_of_one_le_right he.le h1
    · rw [abs_of_nonpos hu, neg_neg]
      have hm : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp (-u) = Real.exp u * Real.exp (-u) ^ 2 := by
            rw [sq, ← mul_assoc, hm, one_mul]
        _ ≤ Real.exp u * (1 + Real.exp (-u)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le (by linarith) 2)
              (Real.exp_pos u).le

/-- `|q| e^{−|q − γ|} → 0` as `q → ±∞`. -/
theorem stLogistic_decay (γ : ℝ) :
    Tendsto (fun q : ℝ => q * Real.exp (-|q - γ|)) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ => q * Real.exp (-|q - γ|)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun q : ℝ => q * Real.exp (-q)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hpos : Tendsto (fun q : ℝ => Real.exp γ * (q * Real.exp (-q))) atTop
      (𝓝 (Real.exp γ * 0)) := h1.const_mul (Real.exp γ)
  rw [mul_zero] at hpos
  constructor
  · refine hpos.congr' ?_
    filter_upwards [eventually_ge_atTop γ] with q hq
    rw [abs_of_nonneg (by linarith), neg_sub, sub_eq_add_neg, Real.exp_add]
    ring
  · have hneg : Tendsto (fun q : ℝ => -(Real.exp (-γ) * (-q * Real.exp (-(-q))))) atBot
        (𝓝 (-(Real.exp (-γ) * 0))) := by
      have h2 : Tendsto (fun q : ℝ => -q * Real.exp (-(-q))) atBot (𝓝 0) := by
        have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
        simpa [Function.comp_def] using this
      exact (h2.const_mul (Real.exp (-γ))).neg
    rw [mul_zero, neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_le_atBot γ] with q hq
    rw [abs_of_nonpos (by linarith), neg_neg, neg_neg, sub_eq_add_neg, Real.exp_add]
    ring

/-- Hansen, Exercise 23.10, p. 788: "for values of `log Q` much below `γ`, the variable `log Q`
has a regression slope of `β₂`": the slope tends to `β₂` as `log Q → −∞`. -/
theorem exercise_23_10_below (β₂ β₄ γ : ℝ) :
    Tendsto (fun q => β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q))))
      atBot (𝓝 (β₂ + β₄ * (0 + 0))) := by
  have hG : Tendsto (stLogistic γ) atBot (𝓝 0) := by
    have h : Tendsto (fun q => 1 + Real.exp (-(q - γ))) atBot atTop := by
      refine tendsto_atTop_add_const_left _ 1 ?_
      refine Real.tendsto_exp_atTop.comp ?_
      exact tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-γ) tendsto_id)
    have e : stLogistic γ = fun q => (1 + Real.exp (-(q - γ)))⁻¹ := funext fun q => one_div _
    rw [e]
    exact h.inv_tendsto_atTop
  have hq : Tendsto (fun q => q * (stLogistic γ q * (1 - stLogistic γ q))) atBot (𝓝 0) := by
    have hn : Tendsto (fun q : ℝ => |q| * Real.exp (-|q - γ|)) atBot (𝓝 0) := by
      have := (stLogistic_decay γ).2.abs
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun q => ?_) hn
    obtain ⟨h0, h1, h2⟩ := stLogistic_bounds γ q
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact tendsto_const_nhds.add ((hG.add hq).const_mul β₄)

/-- Hansen, Exercise 23.10, p. 788, "for values much above `β₇` [read: `γ`], the regression slope
is `β₂ + β₄`": the slope tends to `β₂ + β₄` as `log Q → ∞`. -/
theorem exercise_23_10_above (β₂ β₄ γ : ℝ) :
    Tendsto (fun q => β₂ + β₄ * (stLogistic γ q + q * (stLogistic γ q * (1 - stLogistic γ q))))
      atTop (𝓝 (β₂ + β₄ * (1 + 0))) := by
  have hG : Tendsto (stLogistic γ) atTop (𝓝 1) := by
    have h : Tendsto (fun q => Real.exp (-(q - γ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-γ) tendsto_id))
    have := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add h)
      (by norm_num)
    rw [add_zero, div_one] at this
    exact this
  have hq : Tendsto (fun q => q * (stLogistic γ q * (1 - stLogistic γ q))) atTop (𝓝 0) := by
    have hn : Tendsto (fun q : ℝ => |q| * Real.exp (-|q - γ|)) atTop (𝓝 0) := by
      have := (stLogistic_decay γ).1.abs
      simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using this
    refine squeeze_zero_norm' (Eventually.of_forall fun q => ?_) hn
    obtain ⟨h0, h1, h2⟩ := stLogistic_bounds γ q
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact tendsto_const_nhds.add ((hG.add hq).const_mul β₄)

end Hansen.NonlinearLeastSquares
