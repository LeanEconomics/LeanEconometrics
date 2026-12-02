/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANTimeSeries.AR2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Moving averages, identification and the exercises of Hansen Chapter 14 (pp. 464–479, 508–510)

Bruce E. Hansen, *Econometrics* (2022).

* p. 465: MA(q) autocorrelations `ρ(k) = Σ_{j=0}^{q−k} θ_{j+k}θ_j / Σ_{j=0}^q θ_j²`, `ρ(k) = 0`
  for `k > q` (`eq_maq_rho`), from F5's `eq_6_1_2`; **Exercise 14.6** `ρ(1) = θ/(1 + θ²)`.
* **Exercise 14.7** (corrected): for an MA(∞), `ρ(k) = Σ_j θ_{j+k}θ_j / Σ_j θ_j²` with both
  sums to `∞` (`exercise_14_7`, from F5's `prop_6_1_b`); the printed denominator `Σ_{j=0}^q`
  gives another value (`exercise_14_7_printed_false`).
* p. 478, identification: `θ` and `1/θ` give the same MA(1) autocorrelation (`ma1_rho_inv`,
  with `θ = 1/2`, `ω = 2`: `2/5`, `ma1_rho_example`); inverting a factor of an MA(2) leaves
  `ρ(1)`, `ρ(2)` unchanged (`ma2_rho_inv`); with `α = −θ` the ARMA(1,1) reduces to `Y_t = e_t`
  (`arma11_cancel`).
* **Exercise 14.10**: as printed (`Y_{t−1}` twice) the model is an AR(1) in `α₁ + α₂`, whose
  `b₂ = (α₁ + α₂)²` differs from the AR(2) answer `α₁² + α₂` (`exercise_14_10_printed`).
* **Exercise 14.11**: `α(L)(μ + u_t) = α(1)μ + α(L)u_t`, so the two models coincide with
  `α₀ = α(1)μ`, `μ = α₀/α(1)` (`exercise_14_11`, `exercise_14_11_mu`).
* **Exercise 14.12**: `β(L)α(L)` has order `p + q` (`exercise_14_12`); that applying `β(L)` to
  `α(L)Y_t = u_t` gives `(βα)(L)Y_t = e_t` is F5's `eq_6_1_13`.
* **Exercise 14.13(b)–(c)**: the MA(1) coefficient `ψ` of `e_t + u_t + θu_{t−1}` solves
  `ψ/(1 + ψ²) = θ/(2 + θ²)` (`exercise_14_13_b`); for `θ = 1`, `ψ = (3 − √5)/2`
  (`exercise_14_13_c`).
* **Exercise 14.16**: the moments `(μ, σ_Y², κ = 3σ_Y⁴)` of a Gaussian AR(1) do not identify
  `(α₀, α₁, σ²)` (`exercise_14_16`).
-/

namespace Hansen.TimeSeries

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The MA(q) process `Y_t = μ + θ₀e_t + θ₁e_{t−1} + ⋯ + θ_qe_{t−q}` (Hansen, p. 465). -/
noncomputable def maqProc (μ : ℝ) (θ : ℕ → ℝ) (q : ℕ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  μ + ∑ k ∈ Finset.range (q + 1), θ k * ε (t - k) ω

/-- Hansen, p. 465: MA(q) autocovariances `γ(k) = σ² Σ_{j=0}^{q−k} θ_{j+k}θ_j`, `0` for
`k > q` (F5's `eq_6_1_2`). -/
theorem eq_maq_autocov {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (μ : ℝ) (θ : ℕ → ℝ) (q k : ℕ) :
    autocov P (maqProc μ θ q ε) k =
      if k ≤ q then autocov P ε 0 * ∑ j ∈ Finset.range (q - k + 1), θ (k + j) * θ j else 0 := by
  have h := eq_6_1_2 hwn μ θ q 0 k
  simp only [zero_add] at h
  exact h

/-- Hansen, p. 465: MA(q) autocorrelations `ρ(k) = Σ_{j=0}^{q−k} θ_{j+k}θ_j / Σ_{j=0}^q θ_j²`
(`k ≤ q`), `ρ(k) = 0` (`k > q`), when `σ² > 0`. -/
theorem eq_maq_rho {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0) (μ : ℝ)
    (θ : ℕ → ℝ) (q k : ℕ) :
    autocorr P (maqProc μ θ q ε) k =
      if k ≤ q then (∑ j ∈ Finset.range (q - k + 1), θ (k + j) * θ j) /
        ∑ j ∈ Finset.range (q + 1), θ j ^ 2 else 0 := by
  have h0 := eq_maq_autocov hwn μ θ q 0
  rw [Nat.cast_zero] at h0
  simp only [Nat.zero_le, ite_true, Nat.sub_zero, zero_add] at h0
  rw [autocorr, eq_maq_autocov hwn μ θ q k, h0]
  split_ifs with hk
  · simp only [sq]
    rw [mul_div_mul_left _ _ hσ]
  · simp

/-- Hansen, **Exercise 14.6** (p. 508): the MA(1) `Y_t = μ + e_t + θe_{t−1}` has
`ρ(1) = θ/(1 + θ²)`. -/
theorem exercise_14_6 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0)
    (μ θ : ℝ) :
    autocorr P (maqProc μ (fun k => if k = 0 then 1 else θ) 1 ε) 1 = θ / (1 + θ ^ 2) := by
  have h := eq_maq_rho hwn hσ μ (fun k => if k = 0 then 1 else θ) 1 1
  rw [Nat.cast_one] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- Hansen, **Exercise 14.7** (p. 508), corrected: an MA(∞) `Y_t = μ + Σ_j θ_je_{t−j}` with
absolutely summable `θ_j` has `ρ(k) = Σ_{j=0}^∞ θ_{j+k}θ_j / Σ_{j=0}^∞ θ_j²` (F5's
`prop_6_1_b`). -/
theorem exercise_14_7 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : autocov P ε 0 ≠ 0)
    {θ : ℕ → ℝ} (hθ : Summable fun j => |θ j|) (μ : ℝ) (k : ℕ) :
    autocorr P (maInf P μ θ ε hwn.1.1) k = (∑' j, θ (k + j) * θ j) / ∑' j, θ j ^ 2 := by
  have h := (prop_6_1_b hwn hθ μ).2
  have h0 := h 0
  rw [Nat.cast_zero] at h0
  rw [autocorr, h k, h0]
  simp only [zero_add, sq]
  rw [mul_div_mul_left _ _ hσ]

/-- Hansen, Exercise 14.7 as printed (denominator `Σ_{j=0}^q θ_j²`) gives a different value:
for `θ_j = 2^{−j}` the MA(∞) has `ρ(1) = 1/2`, while the printed formula with `q = 0` gives
`2/3`. -/
theorem exercise_14_7_printed_false :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) / (∑' j : ℕ, ((1 / 2 : ℝ) ^ j) ^ 2) = 1 / 2 ∧
      (∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) /
        (∑ j ∈ Finset.range (0 + 1), ((1 / 2 : ℝ) ^ j) ^ 2) = 2 / 3 := by
  have hnum : ∑' j : ℕ, (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j = 2 / 3 := by
    have e : (fun j : ℕ => (1 / 2 : ℝ) ^ (1 + j) * (1 / 2) ^ j) =
        fun j => (1 / 2 : ℝ) * (1 / 4) ^ j := by
      funext j
      rw [pow_add, pow_one, mul_assoc, ← mul_pow]
      norm_num
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hden : ∑' j : ℕ, ((1 / 2 : ℝ) ^ j) ^ 2 = 4 / 3 := by
    have e : (fun j : ℕ => ((1 / 2 : ℝ) ^ j) ^ 2) = fun j => (1 / 4 : ℝ) ^ j := by
      funext j
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hnum, hden]
  norm_num

/-- Hansen, p. 478: the MA(1) coefficients `θ` and `ω = 1/θ` give the same first
autocorrelation `ρ(1) = θ/(1 + θ²)`. -/
theorem ma1_rho_inv {θ : ℝ} (hθ : θ ≠ 0) : (1 / θ) / (1 + (1 / θ) ^ 2) = θ / (1 + θ ^ 2) := by
  have h1 : 0 < 1 + θ ^ 2 := by positivity
  field_simp
  ring

/-- Hansen, p. 478: `θ = 1/2` and `ω = 2` each yield `ρ(1) = 2/5`. -/
theorem ma1_rho_example : (1 / 2 : ℝ) / (1 + (1 / 2) ^ 2) = 2 / 5 ∧ (2 : ℝ) / (1 + 2 ^ 2) = 2 / 5 :=
  ⟨by norm_num, by norm_num⟩

/-- Hansen, p. 478: in the MA(2) `θ(z) = (1 − β₁z)(1 − β₂z)` (`θ₁ = −(β₁ + β₂)`, `θ₂ = β₁β₂`),
replacing `β₁` by `1/β₁` leaves `ρ(1) = (θ₁ + θ₁θ₂)/(1 + θ₁² + θ₂²)` and
`ρ(2) = θ₂/(1 + θ₁² + θ₂²)` unchanged. -/
theorem ma2_rho_inv {β₁ : ℝ} (β₂ : ℝ) (hβ : β₁ ≠ 0) :
    (-(1 / β₁ + β₂) + -(1 / β₁ + β₂) * (β₂ / β₁)) /
        (1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2) =
      (-(β₁ + β₂) + -(β₁ + β₂) * (β₁ * β₂)) / (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) ∧
    (β₂ / β₁) / (1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2) =
      (β₁ * β₂) / (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) := by
  have hD : 0 < 1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2 := by positivity
  have hD' : 1 + (-(1 / β₁ + β₂)) ^ 2 + (β₂ / β₁) ^ 2 =
      (1 + (-(β₁ + β₂)) ^ 2 + (β₁ * β₂) ^ 2) / β₁ ^ 2 := by
    field_simp
    ring
  constructor
  · rw [hD']
    field_simp
    ring
  · rw [hD']
    field_simp

/-- Hansen, p. 479: with `α = −θ` the ARMA(1,1) `Y_t = αY_{t−1} + e_t + θe_{t−1}` is solved by
`Y_t = e_t` (cancelling roots). -/
theorem arma11_cancel (θ : ℝ) (e : ℤ → ℝ) (t : ℤ) : e t = -θ * e (t - 1) + e t + θ * e (t - 1) := by
  ring

/-- Hansen, **Exercise 14.10** (p. 508), as printed: `Y_t = α₁Y_{t−1} + α₂Y_{t−1} + e_t` is the
AR(1) with coefficient `α₁ + α₂`, whose `b₂ = (α₁ + α₂)²`; with `α₁ = α₂ = 1` this is `4`, not
the AR(2) value `α₁² + α₂ = 2` of `exercise_14_10_a`. -/
theorem exercise_14_10_printed :
    filtInv (arLag 1 fun _ => (1 : ℝ) + 1) 2 = 4 ∧
      filtInv (arLag 2 (ar2Coef 1 1)) 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [eq_6_1_20]
    norm_num
  · rw [(exercise_14_10_a 1 1).2.1]
    norm_num

/-- Hansen, **Exercise 14.11** (p. 509): for `Y_t = μ + u_t`,
`α(L)Y_t = α(1)μ + α(L)u_t`, so `α(L)Y_t = α₀ + e_t` and `{Y_t = μ + u_t, α(L)u_t = e_t}` are the
same model when `α₀ = α(1)μ`. -/
theorem exercise_14_11 (p : ℕ) (φ : ℕ → ℝ) (μ : ℝ) (u : ℤ → ℝ) (t : ℤ) :
    ∑ i ∈ Finset.range (p + 1), arLag p φ i * (μ + u (t - i)) =
      (∑ i ∈ Finset.range (p + 1), arLag p φ i) * μ +
        ∑ i ∈ Finset.range (p + 1), arLag p φ i * u (t - i) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Hansen, **Exercise 14.11** (p. 509): `μ = α₀/α(1)` (when `α(1) ≠ 0`, e.g. for a stable
polynomial, F5's `arma_phi_one_ne_zero`). -/
theorem exercise_14_11_mu {a1 α₀ : ℝ} (h : a1 ≠ 0) : a1 * (α₀ / a1) = α₀ := by
  field_simp

/-- Hansen, **Exercise 14.12** (p. 509): the product of lag polynomials of orders `p` and `q`
(nonzero leading coefficients) has order `p + q`. -/
theorem exercise_14_12 {A B : Polynomial ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (B * A).natDegree = B.natDegree + A.natDegree :=
  Polynomial.natDegree_mul hB hA

/-- Hansen, **Exercise 14.13(b)** (p. 509): for `θ ≠ 0` the invertible MA(1) coefficient
`ψ = ((2 + θ²) − √((2 + θ²)² − 4θ²))/(2θ)` solves `ψ/(1 + ψ²) = θ/(2 + θ²)`, the first
autocorrelation of `Y_t = e_t + u_t + θu_{t−1}` (`γ(0) = 2 + θ²`, `γ(1) = θ`). -/
theorem exercise_14_13_b {θ : ℝ} (hθ : θ ≠ 0) :
    ((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ) /
        (1 + (((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ)) ^ 2) =
      θ / (2 + θ ^ 2) := by
  have key : ∀ A s : ℝ, s ^ 2 = A ^ 2 - 4 * θ ^ 2 →
      θ * ((A - s) / (2 * θ)) ^ 2 - A * ((A - s) / (2 * θ)) + θ = 0 := by
    intro A s hs
    have e : θ * ((A - s) / (2 * θ)) ^ 2 - A * ((A - s) / (2 * θ)) + θ =
        (s ^ 2 - A ^ 2 + 4 * θ ^ 2) / (4 * θ) := by
      field_simp
      ring
    rw [e, hs]
    ring
  have hD : 0 ≤ (2 + θ ^ 2) ^ 2 - 4 * θ ^ 2 := by
    nlinarith [sq_nonneg (θ - 1), sq_nonneg (θ + 1)]
  have hq := key (2 + θ ^ 2) (√((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) (Real.sq_sqrt hD)
  generalize ((2 + θ ^ 2) - √((2 + θ ^ 2) ^ 2 - 4 * θ ^ 2)) / (2 * θ) = ψ at hq ⊢
  have h1 : 0 < 1 + ψ ^ 2 := by positivity
  have hA0 : (0 : ℝ) < 2 + θ ^ 2 := by positivity
  rw [div_eq_div_iff h1.ne' hA0.ne']
  linear_combination -hq

/-- Hansen, **Exercise 14.13(c)** (p. 509): for `θ = 1`, `ψ = (3 − √5)/2`, which satisfies
`ψ/(1 + ψ²) = 1/3` and `0 < ψ < 1` (invertible). -/
theorem exercise_14_13_c :
    (3 - √5) / 2 / (1 + ((3 - √5) / 2) ^ 2) = (1 : ℝ) / (2 + 1 ^ 2) ∧
      0 < (3 - √5) / 2 ∧ (3 - √5) / 2 < (1 : ℝ) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith, by linarith⟩
  have hpos : 0 < 1 + ((3 - √5) / 2) ^ 2 := by positivity
  rw [div_eq_div_iff hpos.ne' (by norm_num)]
  nlinarith

/-- Hansen, **Exercise 14.16** (p. 510): the moment map of the Gaussian AR(1)
`(α₀, α₁, σ²) ↦ (μ, σ_Y², κ) = (α₀/(1 − α₁), σ²/(1 − α₁²), 3σ_Y⁴)` is not injective: the third
moment equation is implied by the second, so `(0, 0, 1)` and `(0, 1/2, 3/4)` give the same
moments and GMM on these three moments does not identify the parameters. -/
theorem exercise_14_16 :
    let m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
      (v.1 / (1 - v.2.1), v.2.2 / (1 - v.2.1 ^ 2), 3 * (v.2.2 / (1 - v.2.1 ^ 2)) ^ 2)
    m (0, 0, 1) = m (0, 1 / 2, 3 / 4) ∧ ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ≠ (0, 1 / 2, 3 / 4) := by
  refine ⟨?_, ?_⟩
  · simp only [Prod.mk.injEq]
    norm_num
  · simp only [ne_eq, Prod.mk.injEq]
    norm_num

end Hansen.TimeSeries
