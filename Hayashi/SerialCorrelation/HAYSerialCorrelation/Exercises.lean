/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYSerialCorrelation.UnitRoot
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Chapter 6 Analytical Exercises

Hayashi, *Econometrics* (2000), Chapter 6, Analytical Exercises, pp. 428–438. Exercises 1, 2,
3, 4(c), 4(d), 9 and 10 are proved in F5 (`Econometrics.ErgodicStationary`: `exercise_6_1`,
`prop_6_1_a`–`prop_6_1_c`, `exercise_6_3_a`, `exercise_6_3_b`, `exercise_6_4_c`, `prop_6_3`,
`exercise_6_9_a`, `prop_6_8_a`, `exercise_6_10_a`, `prop_6_8_b`). Here:

* Exercise 4(a), (b): the solutions (8) and (6) of second-order homogeneous difference
  equations, and the initial conditions (`exercise_6_4_a`, `exercise_6_4_a_init`,
  `exercise_6_4_b`, `exercise_6_4_b_factor`).
* Exercise 5 (Yule–Walker for AR(1)): (a) `γ_j − φγ_{j−1} = E[ε_t(y_{t−j} − μ)]`
  (`exercise_6_5_a`); (b) this is `σ²` for `j = 0` and `0` for `j ≥ 1`, for any
  covariance-stationary solution with `|φ| < 1` (`exercise_6_5_b`); (c) the Yule–Walker
  equations (`exercise_6_5_c`); (d) `γ₀ = σ²/(1 − φ²)`, `γ_j = φ^jγ₀` (`exercise_6_5_d`).
* Exercise 6 (AR(1) without filters): (a) `x_t = x_{t,n} + φⁿx_{t−n}` (`unit_subst`); (b)
  `x_{t,n} → x_t` in mean square (`exercise_6_6`).
* Exercise 7 (companion form): (a) successive substitution (`exercise_6_7_a`); (b) for `p = 2`,
  `|F − λI| = λ² − φ₁λ − φ₂` (`exercise_6_7_b`); (c) `Fⁿ = TΛⁿT⁻¹` (`exercise_6_7_c`).
  **Correction:** the text claims `|F − λI_p| = λ^p − φ₁λ^{p−1} − ⋯ − φ_p`; this holds only for
  even `p`; for `p = 3` the determinant is `−(λ³ − φ₁λ² − φ₂λ − φ₃)` (`exercise_6_7_p3`) and the
  printed claim fails (`exercise_6_7_sign`); the root equation (14) is unaffected.
  Parts (d), (e) (mean-square convergence via `Fⁿ → 0`) are covered by F5's companion-form
  results (`varCompanion`, `var_psi_summable`) and are not restated.
* Exercise 8 (AR(1) started at `t = 0`): the moment recursions, their closed forms and limits
  (`exercise_6_8_a`), and covariance stationarity when the initial moments are the stationary
  ones (`exercise_6_8_b`).
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

/-! ### Exercise 4 -/

/-- Hayashi, **Analytical Exercise 4(a)** (p. 432): if `λ₁, λ₂` are (nonzero) roots of
`1 − φ₁z − φ₂z² = 0`, then `y_j = c₁λ₁^{−j} + c₂λ₂^{−j}` (8) solves
`y_j − φ₁y_{j−1} − φ₂y_{j−2} = 0` for all `j ≥ 2`. -/
theorem exercise_6_4_a {K : Type*} [Field K] {φ₁ φ₂ l₁ l₂ : K} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (hr₁ : 1 - φ₁ * l₁ - φ₂ * l₁ ^ 2 = 0) (hr₂ : 1 - φ₁ * l₂ - φ₂ * l₂ ^ 2 = 0) (c₁ c₂ : K)
    (j : ℕ) :
    (c₁ * l₁⁻¹ ^ (j + 2) + c₂ * l₂⁻¹ ^ (j + 2)) - φ₁ * (c₁ * l₁⁻¹ ^ (j + 1) + c₂ * l₂⁻¹ ^ (j + 1))
      - φ₂ * (c₁ * l₁⁻¹ ^ j + c₂ * l₂⁻¹ ^ j) = 0 := by
  have hu₁ : l₁⁻¹ * l₁ = 1 := inv_mul_cancel₀ h₁
  have hu₂ : l₂⁻¹ * l₂ = 1 := inv_mul_cancel₀ h₂
  linear_combination (c₁ * l₁⁻¹ ^ (j + 2)) * hr₁ + (c₂ * l₂⁻¹ ^ (j + 2)) * hr₂ +
    (φ₁ * c₁ * l₁⁻¹ ^ (j + 1) + φ₂ * c₁ * l₁⁻¹ ^ j * (l₁⁻¹ * l₁ + 1)) * hu₁ +
    (φ₁ * c₂ * l₂⁻¹ ^ (j + 1) + φ₂ * c₂ * l₂⁻¹ ^ j * (l₂⁻¹ * l₂ + 1)) * hu₂

/-- Hayashi, Analytical Exercise 4(a) (p. 432), second part: with distinct nonzero roots, the
coefficients are determined by the initial conditions: `c₁ + c₂ = y₀`, `c₁/λ₁ + c₂/λ₂ = y₁` for
`c₁ = (y₁ − y₀/λ₂)/(1/λ₁ − 1/λ₂)`, `c₂ = y₀ − c₁`. -/
theorem exercise_6_4_a_init {K : Type*} [Field K] {l₁ l₂ : K} (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0)
    (h12 : l₁ ≠ l₂) (y₀ y₁ : K) :
    let c₁ := (y₁ - y₀ / l₂) / (1 / l₁ - 1 / l₂)
    let c₂ := y₀ - c₁
    c₁ + c₂ = y₀ ∧ c₁ * l₁⁻¹ + c₂ * l₂⁻¹ = y₁ := by
  intro c₁ c₂
  refine ⟨by simp [c₂], ?_⟩
  have hd : 1 / l₁ - 1 / l₂ ≠ 0 := by
    rw [div_sub_div _ _ h₁ h₂, div_ne_zero_iff]
    exact ⟨by intro h; apply h12; linear_combination -h, mul_ne_zero h₁ h₂⟩
  simp only [c₂, c₁]
  field_simp
  ring

/-- Hayashi, Analytical Exercise 4, example (4) (p. 431): `1 − z + z²/4 = (1 − z/2)²`, a double
root at `2`. -/
theorem exercise_6_4_b_factor (z : ℝ) :
    1 - z + z ^ 2 / 4 = (1 - z / 2) ^ 2 := by
  ring

/-- Hayashi, **Analytical Exercise 4(b)** (p. 432): `y_j = (c₁₀ + c₁₁j)2^{−j}` (6) solves the
second-order equation `y_j − y_{j−1} + y_{j−2}/4 = 0` (double root `2`). -/
theorem exercise_6_4_b {K : Type*} [Field K] [CharZero K] (c₁₀ c₁₁ : K) (j : ℕ) :
    (c₁₀ + c₁₁ * (j + 2)) * (2 : K)⁻¹ ^ (j + 2) - (c₁₀ + c₁₁ * (j + 1)) * (2 : K)⁻¹ ^ (j + 1) +
      (c₁₀ + c₁₁ * j) * (2 : K)⁻¹ ^ j / 4 = 0 := by
  have e : (2 : K)⁻¹ ^ (j + 2) = (2 : K)⁻¹ ^ j / 4 := by
    rw [pow_add]
    norm_num
    ring
  have e1 : (2 : K)⁻¹ ^ (j + 1) = (2 : K)⁻¹ ^ j / 2 := by
    rw [pow_succ]
    ring
  rw [e, e1]
  ring

/-! ### Exercise 5 (Yule–Walker) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **Analytical Exercise 5(a)** (p. 433): from `y_t − μ = φ(y_{t−1} − μ) + ε_t`,
`γ_j − φγ_{j−1} = E[ε_t(y_{t−j} − μ)]` (in `L²`: `⟪ε̃_t, ỹ_{t−j}⟫`). -/
theorem exercise_6_5_a {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) (j : ℤ) :
    autocov P y j - φ * autocov P y (j - 1) =
      inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) := by
  have h := congrArg (fun v => inner ℝ v (centLift P y hy.1 (t - j))) (unit_centred hwn hy hsol t)
  simp only [inner_add_left, real_inner_smul_left, linproc_gram hy] at h
  have e1 : t - (t - j) = j := by ring
  have e2 : t - 1 - (t - j) = j - 1 := by ring
  rw [e1, e2] at h
  linarith

/-- Hayashi, **Analytical Exercise 5(b)** (p. 433): for any covariance-stationary solution of the
AR(1) equation with `|φ| < 1`, `E[ε_t(y_{t−j} − μ)] = σ²` for `j = 0` and `0` for `j ≥ 1`
(derived here from successive substitution, `ỹ_{t−j} = φⁿỹ_{t−j−n} + Σ_{i<n}φ^iε̃_{t−j−i}`, and
`φⁿ → 0`). -/
theorem exercise_6_5_b {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) (j : ℕ) :
    inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) =
      if j = 0 then autocov P ε 0 else 0 := by
  have hpast : ∀ j : ℕ, 1 ≤ j →
      inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) = 0 := by
    intro j hj
    have hrep : ∀ n : ℕ, inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j)) =
        φ ^ n * inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n)) := by
      intro n
      rw [unit_subst hwn hy hsol (t - j) n, inner_add_right, real_inner_smul_right,
        inner_sum]
      have hz : ∀ i ∈ Finset.range n, inner ℝ (centLift P ε hwn.1.1 t)
          (φ ^ i • centLift P ε hwn.1.1 (t - j - i)) = 0 := by
        intro i _
        rw [real_inner_smul_right, linproc_gram hwn.1, hwn.2.2 _ (by omega), mul_zero]
      rw [Finset.sum_eq_zero hz, add_zero]
    have hbd : ∀ n : ℕ, |inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n))| ≤
        √(autocov P ε 0) * √(autocov P y 0) := fun n => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [linproc_norm_centLift hwn.1, linproc_norm_centLift hy]
    have hlim : Tendsto (fun n : ℕ => φ ^ n *
        inner ℝ (centLift P ε hwn.1.1 t) (centLift P y hy.1 (t - j - n))) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ).mul_const
          (√(autocov P ε 0) * √(autocov P y 0))
      rw [zero_mul] at h0
      refine squeeze_zero_norm (fun n => ?_) h0
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hbd n) (pow_nonneg (abs_nonneg _) _)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hrep) hlim
  split_ifs with hj0
  · subst hj0
    rw [Nat.cast_zero, sub_zero, unit_centred hwn hy hsol t, inner_add_right,
      real_inner_smul_right, linproc_gram hwn.1, sub_self]
    have := hpast 1 le_rfl
    rw [Nat.cast_one] at this
    rw [this, mul_zero, zero_add]
  · exact hpast j (by omega)

/-- Hayashi, **Analytical Exercise 5(c)** (p. 433): the Yule–Walker equations (9)–(10),
`γ₀ − φγ₁ = σ²` and `γ_j − φγ_{j−1} = 0` for `j ≥ 1`. -/
theorem exercise_6_5_c {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) :
    autocov P y 0 - φ * autocov P y 1 = autocov P ε 0 ∧
      ∀ j : ℕ, 1 ≤ j → autocov P y j - φ * autocov P y ((j : ℤ) - 1) = 0 := by
  refine ⟨?_, fun j hj => ?_⟩
  · have h := exercise_6_5_a hwn hy hsol 0 0
    have hb : inner ℝ (centLift P ε hwn.1.1 0) (centLift P y hy.1 (0 - 0)) = autocov P ε 0 :=
      exercise_6_5_b hwn hy hφ hsol 0 0
    rw [hb] at h
    have e : autocov P y (0 - 1) = autocov P y 1 := by rw [zero_sub, eq_2_2_2 hy]
    rw [e] at h
    exact h
  · have h := exercise_6_5_a hwn hy hsol 0 j
    have hb : inner ℝ (centLift P ε hwn.1.1 0) (centLift P y hy.1 (0 - j)) = 0 := by
      have := exercise_6_5_b hwn hy hφ hsol 0 j
      rw [this]
      exact ite_eq_right_iff.2 fun h => absurd h (by omega)
    rw [hb] at h
    exact h

/-- Hayashi, **Analytical Exercise 5(d)** (p. 434): from the Yule–Walker equations,
`γ₀ = σ²/(1 − φ²)` and `γ_j = φ^jγ₀`. -/
theorem exercise_6_5_d {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) :
    autocov P y 0 = autocov P ε 0 / (1 - φ ^ 2) ∧
      ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := by
  obtain ⟨h0, hj⟩ := exercise_6_5_c hwn hy hφ hsol
  have hrec : ∀ j : ℕ, autocov P y j = φ ^ j * autocov P y 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hj (j + 1) (by omega)
      push_cast at this
      rw [add_sub_cancel_right, ih] at this
      push_cast
      rw [pow_succ]
      linarith
  have h1 := hrec 1
  rw [Nat.cast_one, pow_one] at h1
  have hφ2 : 1 - φ ^ 2 ≠ 0 := by nlinarith [abs_nonneg φ, sq_abs φ]
  refine ⟨?_, hrec⟩
  rw [eq_div_iff hφ2]
  rw [h1] at h0
  linarith

/-! ### Exercise 6 -/

/-- Hayashi, **Analytical Exercise 6(b)** (p. 434): for a covariance-stationary solution of the
AR(1) equation with `|φ| < 1`, `x_{t,n} = Σ_{i<n}φ^iε_{t−i} → x_t = y_t − μ` in mean square
(`‖x_t − x_{t,n}‖ = |φ|ⁿ√γ₀ → 0`); part (a) is `unit_subst`. -/
theorem exercise_6_6 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hφ : |φ| < 1) (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω)
    (t : ℤ) :
    Tendsto (fun n : ℕ => ‖centLift P y hy.1 t -
      ∑ i ∈ Finset.range n, φ ^ i • centLift P ε hwn.1.1 (t - i)‖) atTop (𝓝 0) := by
  have e : ∀ n : ℕ, ‖centLift P y hy.1 t -
      ∑ i ∈ Finset.range n, φ ^ i • centLift P ε hwn.1.1 (t - i)‖ =
      |φ| ^ n * √(autocov P y 0) := fun n => by
    rw [unit_subst hwn hy hsol t n, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_pow,
      linproc_norm_centLift hy]
  simp only [e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ).mul_const
    (√(autocov P y 0))

/-! ### Exercise 7 (companion form) -/

open Matrix in
/-- Hayashi, **Analytical Exercise 7(a)** (p. 435): if `ξ_t = Fξ_{t−1} + v_t` for all `t`, then
`ξ_t = v_t + Fv_{t−1} + ⋯ + F^{n−1}v_{t−n+1} + Fⁿξ_{t−n}` (12). -/
theorem exercise_6_7_a {p : ℕ} (F : Matrix (Fin p) (Fin p) ℝ) (ξ v : ℤ → Fin p → ℝ)
    (h : ∀ t, ξ t = F *ᵥ ξ (t - 1) + v t) (t : ℤ) (n : ℕ) :
    ξ t = ∑ i ∈ Finset.range n, (F ^ i) *ᵥ v (t - i) + (F ^ n) *ᵥ ξ (t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, h (t - n), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ,
      Finset.sum_range_succ]
    have e : t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    abel

/-- Hayashi, **Analytical Exercise 7(b)** (p. 435): for `p = 2` the companion matrix
`F = [[φ₁, φ₂], [1, 0]]` has `|F − λI| = λ² − φ₁λ − φ₂`. -/
theorem exercise_6_7_b (φ₁ φ₂ lam : ℝ) :
    (!![φ₁, φ₂; 1, 0] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 - φ₁ * lam - φ₂ := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- Hayashi, Analytical Exercise 7, corrected for `p = 3` (p. 435): for the companion matrix
`F = [[φ₁, φ₂, φ₃], [1, 0, 0], [0, 1, 0]]`, `|F − λI| = −(λ³ − φ₁λ² − φ₂λ − φ₃)`. -/
theorem exercise_6_7_p3 (φ₁ φ₂ φ₃ lam : ℝ) :
    (!![φ₁, φ₂, φ₃; 1, 0, 0; 0, 1, 0] - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      -(lam ^ 3 - φ₁ * lam ^ 2 - φ₂ * lam - φ₃) := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Correction to Hayashi, Analytical Exercise 7 (p. 435): the printed claim
`|F − λI_p| = λ^p − φ₁λ^{p−1} − ⋯ − φ_p` fails for `p = 3`
(`φ = (0, 0, 1)`, `λ = 0`: the determinant is `1`, the polynomial `−1`). -/
theorem exercise_6_7_sign :
    (!![0, 0, 1; 1, 0, 0; 0, 1, 0] - (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det ≠
      (0 : ℝ) ^ 3 - 0 * 0 ^ 2 - 0 * 0 - 1 := by
  rw [exercise_6_7_p3]
  norm_num

/-- Hayashi, **Analytical Exercise 7(c)** (p. 436): if `F = TΛT⁻¹` then `F³ = TΛ³T⁻¹`. -/
theorem exercise_6_7_c {p : ℕ} {F T Λ : Matrix (Fin p) (Fin p) ℝ} (hT : IsUnit T.det)
    (hF : F = T * Λ * T⁻¹) : F ^ 3 = T * Λ ^ 3 * T⁻¹ := by
  have hTT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  subst hF
  simp only [pow_succ, pow_zero, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T⁻¹ T, hTT, Matrix.one_mul, ← Matrix.mul_assoc T⁻¹ T, hTT,
    Matrix.one_mul]

/-! ### Exercise 8 (AR(1) started at `t = 0`) -/

/-- Hayashi, **Analytical Exercise 8(a)** (pp. 436–437): for the AR(1) started at `t = 0` with
`|φ| < 1` and `y₀` uncorrelated with the subsequent white noise, the mean and variance follow
`m_t = c + φm_{t−1}`, `v_t = φ²v_{t−1} + σ²`, and `Cov(y_t, y_{t−j}) = φ^jv_{t−j}`; hence
`m_t = μ + φ^t(m₀ − μ) → μ`, `v_t = γ₀ + φ^{2t}(v₀ − γ₀) → γ₀` and
`Cov(y_t, y_{t−j}) → φ^jγ₀ = γ_j` (`μ = c/(1 − φ)`, `γ₀ = σ²/(1 − φ²)`). -/
theorem exercise_6_8_a {c φ σ2 : ℝ} (hφ : |φ| < 1) {m v : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = c + φ * m t) (hv : ∀ t, v (t + 1) = φ ^ 2 * v t + σ2) :
    (∀ t, m t = c / (1 - φ) + φ ^ t * (m 0 - c / (1 - φ))) ∧
      (∀ t, v t = σ2 / (1 - φ ^ 2) + (φ ^ 2) ^ t * (v 0 - σ2 / (1 - φ ^ 2))) ∧
      Tendsto m atTop (𝓝 (c / (1 - φ))) ∧ Tendsto v atTop (𝓝 (σ2 / (1 - φ ^ 2))) ∧
      ∀ j : ℕ, Tendsto (fun t => φ ^ j * v t) atTop (𝓝 (φ ^ j * (σ2 / (1 - φ ^ 2)))) := by
  have h1 : 1 - φ ≠ 0 := by
    intro h
    have : φ = 1 := by linarith
    rw [this, abs_one] at hφ
    exact lt_irrefl _ hφ
  have h2 : 1 - φ ^ 2 ≠ 0 := by nlinarith [abs_nonneg φ, sq_abs φ]
  have hmc : ∀ t, m t = c / (1 - φ) + φ ^ t * (m 0 - c / (1 - φ)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hm, ih, pow_succ]
      field_simp
      ring
  have hvc : ∀ t, v t = σ2 / (1 - φ ^ 2) + (φ ^ 2) ^ t * (v 0 - σ2 / (1 - φ ^ 2)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hv, ih, pow_succ]
      field_simp
      ring
  have hφ2 : |φ ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg φ]
  have hp1 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg φ) hφ
  have hp1' : Tendsto (fun t : ℕ => φ ^ t) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs, abs_pow]) hp1
  have hp2 : Tendsto (fun t : ℕ => (φ ^ 2) ^ t) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs, abs_pow])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hφ2)
  have hmT : Tendsto m atTop (𝓝 (c / (1 - φ))) := by
    have := tendsto_const_nhds (x := c / (1 - φ)).add (hp1'.mul_const (m 0 - c / (1 - φ)))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t => (hmc t).symm
  have hvT : Tendsto v atTop (𝓝 (σ2 / (1 - φ ^ 2))) := by
    have := tendsto_const_nhds (x := σ2 / (1 - φ ^ 2)).add
      (hp2.mul_const (v 0 - σ2 / (1 - φ ^ 2)))
    simp only [zero_mul, add_zero] at this
    exact this.congr fun t => (hvc t).symm
  exact ⟨hmc, hvc, hmT, hvT, fun j => hvT.const_mul _⟩

/-- Hayashi, **Analytical Exercise 8(b)** (p. 437): if `E(y₀) = μ` and `Var(y₀) = γ₀`, the
moments are those of the stationary process at every date: `m_t = μ`, `v_t = γ₀` and
`Cov(y_t, y_{t−j}) = φ^jγ₀ = γ_j` (the process is covariance stationary). -/
theorem exercise_6_8_b {c φ σ2 : ℝ} (hφ : |φ| < 1) {m v : ℕ → ℝ}
    (hm : ∀ t, m (t + 1) = c + φ * m t) (hv : ∀ t, v (t + 1) = φ ^ 2 * v t + σ2)
    (hm0 : m 0 = c / (1 - φ)) (hv0 : v 0 = σ2 / (1 - φ ^ 2)) :
    ∀ t, m t = c / (1 - φ) ∧ v t = σ2 / (1 - φ ^ 2) := by
  obtain ⟨hmc, hvc, -⟩ := exercise_6_8_a hφ hm hv
  intro t
  rw [hmc, hvc, hm0, hv0]
  simp

end Hayashi.SerialCorrelation
