/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.LinearProcess

/-!
# AR(1) with `|φ| = 1`: no covariance-stationary solution

Hayashi, *Econometrics* (2000), §6.2, pp. 377–378 (Case 3) and Review Question 6.2.2 (p. 386).
If `y_t = c + φy_{t−1} + ε_t` with `|φ| = 1` and white noise `ε` with `σ² > 0`, successive
substitution gives `y_t − φ^jy_{t−j} = (const) + Σ_{i<j} φ^iε_{t−i}`. For a covariance-stationary
`y` the left side has variance at most `4γ₀`, the right side `jσ²`, a contradiction for large
`j` (the book phrases this as `ρ_j = 1 − σ²j/(2γ₀) < −1`; for `φ = −1` as
`(−1)^jρ_j = 1 − σ²j/(2γ₀)`).

The argument is carried out in `L²` with the centred classes `ỹ_t`, `ε̃_t` (F5's `centLift`):
taking expectations forces the constant to vanish, `ỹ_t = φỹ_{t−1} + ε̃_t` (`unit_centred`),
hence `ỹ_t − φ^jỹ_{t−j} = Σ_{i<j}φ^iε̃_{t−i}` (`unit_subst`), whose squared norm is `jσ²`
(`unit_norm_sum`).

* `unit_root_not_covStat`: no covariance-stationary solution for any `φ` with `φ² = 1`;
* `ar1_unit_root` (p. 378, `φ = 1`) and `review_6_2_2` (`φ = −1`, `c = 0`).

The white-noise variance must be positive (as in Hayashi's definition, p. 365): with `σ² = 0`
and `c = 0` a constant process solves `y_t = y_{t−1} + ε_t`.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.ErgodicStationary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The centred form of the AR(1) equation in `L²`: `ỹ_t = φỹ_{t−1} + ε̃_t`. -/
theorem unit_centred {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ}
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) :
    centLift P y hy.1 t = φ • centLift P y hy.1 (t - 1) + centLift P ε hwn.1.1 t := by
  have hint : ∀ s, Integrable (y s) P := fun s => (hy.1 s).integrable one_le_two
  have hmean : ∀ s, ∫ ω, y s ω ∂P = ∫ ω, y 0 ω ∂P := fun s => hy.2.1 s
  have hμ : ∫ ω, y 0 ω ∂P = c + φ * ∫ ω, y 0 ω ∂P := by
    have h := integral_congr_ae (hsol t)
    rw [integral_add (f := fun ω => c + φ * y (t - 1) ω)
      ((integrable_const c).add ((hint _).const_mul φ)) ((hwn.1.1 t).integrable one_le_two),
      integral_add (f := fun _ => c) (integrable_const c) ((hint _).const_mul φ),
      integral_const_mul, hwn.2.1 t, hmean t, hmean (t - 1)] at h
    simpa using h
  refine Lp.ext ?_
  filter_upwards [linproc_centLift_ae hy.1 t, linproc_centLift_ae hy.1 (t - 1),
    linproc_wn_centLift hwn t, Lp.coeFn_add (φ • centLift P y hy.1 (t - 1))
      (centLift P ε hwn.1.1 t), Lp.coeFn_smul φ (centLift P y hy.1 (t - 1)), hsol t]
    with ω h1 h2 h3 h4 h5 h6
  rw [h4, Pi.add_apply, h5, Pi.smul_apply, h1, h2, h3, h6, smul_eq_mul]
  linear_combination (-1 : ℝ) * hμ

/-- Successive substitution: `ỹ_t = φ^jỹ_{t−j} + Σ_{i<j} φ^iε̃_{t−i}`. -/
theorem unit_subst {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hy : IsCovStationary P y)
    {c φ : ℝ} (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) (t : ℤ) (j : ℕ) :
    centLift P y hy.1 t = φ ^ j • centLift P y hy.1 (t - j) +
      ∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (t - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ih, unit_centred hwn hy hsol (t - j), Finset.sum_range_succ,
      smul_add, smul_smul, ← pow_succ]
    have e : t - (j : ℤ) - 1 = t - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    abel

/-- `‖Σ_{i<j} φ^iε̃_{t−i}‖² = jσ²` when `φ² = 1` (the `ε̃_s` are orthogonal with norm `σ`). -/
theorem unit_norm_sum {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {φ : ℝ} (hφ : φ ^ 2 = 1)
    (t : ℤ) (j : ℕ) :
    ‖∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (t - i)‖ ^ 2 =
      j * autocov P ε 0 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    linproc_gram hwn.1]
  have hg : ∀ i k : ℕ, autocov P ε (t - i - (t - k)) = if i = k then autocov P ε 0 else 0 := by
    intro i k
    split_ifs with h
    · rw [h, sub_self]
    · exact hwn.2.2 _ (by omega)
  simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.1 hi)]
  have : ∀ i : ℕ, φ ^ i * (φ ^ i * autocov P ε 0) = autocov P ε 0 := fun i => by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, hφ, one_pow, one_mul]
  simp [this]

/-- Hayashi, p. 378 (Case 3) and Review Question 6.2.2, in general: if `φ² = 1` and `ε` is white
noise with `σ² > 0`, the AR(1) equation `y_t = c + φy_{t−1} + ε_t` has no covariance-stationary
solution. -/
theorem unit_root_not_covStat {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε)
    (hσ : 0 < autocov P ε 0) (hy : IsCovStationary P y) {c φ : ℝ} (hφ : φ ^ 2 = 1)
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + φ * y (t - 1) ω + ε t ω) : False := by
  have hφ1 : |φ| = 1 := by
    have := sq_abs φ
    nlinarith [abs_nonneg φ]
  have hbound : ∀ j : ℕ, (j : ℝ) * autocov P ε 0 ≤ 4 * autocov P y 0 := by
    intro j
    have hs := unit_subst hwn hy hsol 0 j
    have e : ∑ i ∈ Finset.range j, φ ^ i • centLift P ε hwn.1.1 (0 - i) =
        centLift P y hy.1 0 - φ ^ j • centLift P y hy.1 (0 - j) := by
      rw [eq_sub_iff_add_eq']
      exact hs.symm
    have hn := unit_norm_sum hwn hφ 0 j
    rw [e] at hn
    have hle : ‖centLift P y hy.1 0 - φ ^ j • centLift P y hy.1 (0 - j)‖ ≤
        2 * √(autocov P y 0) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, hφ1, one_pow, one_mul,
        linproc_norm_centLift hy, linproc_norm_centLift hy]
      linarith
    have hγ : 0 ≤ autocov P y 0 := by
      have h0 := linproc_gram hy 0 0
      rw [sub_self] at h0
      rw [← h0]
      exact real_inner_self_nonneg
    have hsq : (2 * √(autocov P y 0)) ^ 2 = 4 * autocov P y 0 := by
      rw [mul_pow, Real.sq_sqrt hγ]
      norm_num
    rw [← hn, ← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  obtain ⟨j, hj⟩ := exists_nat_gt (4 * autocov P y 0 / autocov P ε 0)
  have := hbound j
  rw [div_lt_iff₀ hσ] at hj
  linarith

/-- Hayashi, p. 378 (Case 3, `φ = 1`): `y_t = c + y_{t−1} + ε_t` has no covariance-stationary
solution (white noise with `σ² > 0`). -/
theorem ar1_unit_root {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0)
    (hy : IsCovStationary P y) {c : ℝ}
    (hsol : ∀ t, y t =ᵐ[P] fun ω => c + 1 * y (t - 1) ω + ε t ω) : False :=
  unit_root_not_covStat hwn hσ hy (by norm_num) hsol

/-- Hayashi, **Review Question 6.2.2** (p. 386): the AR(1) equation with `φ = −1` (and `c = 0`)
has no covariance-stationary solution. -/
theorem review_6_2_2 {ε y : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) (hσ : 0 < autocov P ε 0)
    (hy : IsCovStationary P y)
    (hsol : ∀ t, y t =ᵐ[P] fun ω => 0 + (-1) * y (t - 1) ω + ε t ω) : False :=
  unit_root_not_covStat hwn hσ hy (by norm_num) hsol

end Hayashi.SerialCorrelation
