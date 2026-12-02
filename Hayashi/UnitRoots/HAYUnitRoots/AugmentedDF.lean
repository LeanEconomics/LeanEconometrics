/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.ReviewQuestions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Augmented Dickey–Fuller tests: the algebra

Hayashi, *Econometrics*, §9.4, pp. 585–601: the augmented autoregression (9.4.3)–(9.4.5), the
scaling-matrix algebra (9.4.10)–(9.4.13), (9.4.18), the passage (9.4.20)–(9.4.22), and Review
Questions 9.4.1–9.4.3 and 9.4.5.

* (9.4.4)–(9.4.5): with `ρ = φ_1 + ⋯ + φ_{p+1}` and `ζ_j = −(φ_{j+1} + ⋯ + φ_{p+1})`,
  `ρ y_{t−1} + Σ_j ζ_j Δy_{t−j} = Σ_i φ_i y_{t−i}` for every sequence (`eq_9_4_5`); the `φ` are
  recovered from `(ρ, ζ)` (`eq_9_4_5_recover`), so (9.4.3) and (9.4.4) are the same model.
* Review Question 9.4.1 (`review_9_4_1`), 9.4.2 (`review_9_4_2`: `ρ > 1` gives a real root of
  `φ(z) = 0` in `(0, 1)`), and its converse used in 9.4.5: under the stationarity condition
  `φ(1) > 0`, so `ψ(1) = 1/φ(1) > 0` and `√(ψ(1)²) = ψ(1)` (`adf_phi_one_pos`,
  `review_9_4_5`).
* (9.4.10)–(9.4.13): `Υ(b − β) = A⁻¹c` with `A = Υ⁻¹(X'X)Υ⁻¹`, `c = Υ⁻¹X'ε` for any
  nonsingular `Υ` (`eq_9_4_10`), and the entries of `A_T` for `Υ_T = diag(T, √T)`
  (`eq_9_4_13`).
* (9.2.11): geometrically bounded MA coefficients are one-summable (`eq_9_2_11`).
* (9.4.18) `ψ(1) = 1/(1 − ζ_1)` (`eq_9_4_18`); (9.4.20)–(9.4.22): `λ²/(σ²ψ(1)) = ψ(1)`
  (`eq_9_4_22_ratio`).
* Review Question 9.4.3: `T⁻¹ Σ Δy_t y_t ⇒ (λ²/2) W(1)² + γ₀/2` (`review_9_4_3`), the hint's
  form of the limit of (9.4.14).

The limiting distributions of Propositions 9.6–9.8, (9.4.16), (9.4.19), (9.4.21), (9.4.27) and
Review Questions 9.4.4 and 9.4.6 are not formalised here (see the source map).
-/

namespace Hayashi.UnitRoots

open MeasureTheory ProbabilityTheory Filter Topology MeynTweedie.LimitTheorems Finset
open Econometrics.Asymptotics
open scoped NNReal ENNReal

/-- Hayashi, (9.4.5), p. 586: `ζ_j = −(φ_{j+1} + ⋯ + φ_{p+1})`; here `φ k` is the coefficient of
`y_{t−1−k}` (`k = 0, …, p`) and `adfZeta φ p j` the coefficient of `Δy_{t−1−j}`
(`j = 0, …, p − 1`). -/
noncomputable def adfZeta (φ : ℕ → ℝ) (p j : ℕ) : ℝ := -∑ k ∈ Ico (j + 1) (p + 1), φ k

/-- `ζ` for order `p + 1` from `ζ` for order `p`. -/
theorem adfZeta_succ (φ : ℕ → ℝ) {p j : ℕ} (hj : j ≤ p) :
    adfZeta φ (p + 1) j = adfZeta φ p j - φ (p + 1) := by
  unfold adfZeta
  rw [sum_Ico_succ_top (by omega)]
  ring

/-- Hayashi, (9.4.4)–(9.4.5), p. 586: the augmented autoregression and the AR(p+1) agree:
`ρ x_0 + Σ_{j<p} ζ_j (x_j − x_{j+1}) = Σ_{k ≤ p} φ_k x_k` for `x_k = y_{t−1−k}`,
`ρ = Σ_{k ≤ p} φ_k`. -/
theorem eq_9_4_5 (φ : ℕ → ℝ) (p : ℕ) (x : ℕ → ℝ) :
    (∑ k ∈ range (p + 1), φ k) * x 0 + ∑ j ∈ range p, adfZeta φ p j * (x j - x (j + 1)) =
      ∑ k ∈ range (p + 1), φ k * x k := by
  induction p with
  | zero => simp
  | succ n ih =>
    have hz : adfZeta φ n n = 0 := by simp [adfZeta]
    have hζ : ∀ j ∈ range (n + 1), adfZeta φ (n + 1) j * (x j - x (j + 1)) =
        adfZeta φ n j * (x j - x (j + 1)) - φ (n + 1) * (x j - x (j + 1)) := fun j hj => by
      rw [adfZeta_succ φ (by have := mem_range.1 hj; omega)]; ring
    rw [sum_congr rfl hζ, sum_sub_distrib, ← mul_sum, sum_range_sub' (fun j => x j),
      sum_range_succ (fun j => adfZeta φ n j * (x j - x (j + 1))) n, hz, zero_mul, add_zero,
      sum_range_succ φ (n + 1), sum_range_succ (fun k => φ k * x k) (n + 1), ← ih]
    ring

/-- Hayashi, (9.4.5), p. 586, the inverse map: `φ_0 = ρ + ζ_0` and
`φ_{j+1} = ζ_{j+1} − ζ_j` (`j + 1 < p`), `φ_p = −ζ_{p−1}`; so `(ρ, ζ)` determines `φ`. -/
theorem eq_9_4_5_recover (φ : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    φ 0 = ∑ k ∈ range (p + 1), φ k + adfZeta φ p 0 ∧
      (∀ j, j + 1 < p → φ (j + 1) = adfZeta φ p (j + 1) - adfZeta φ p j) ∧
      φ p = -adfZeta φ p (p - 1) := by
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · unfold adfZeta
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    ring
  · unfold adfZeta
    rw [sum_eq_sum_Ico_succ_bot (show j + 1 < p + 1 by omega)]
    ring
  · unfold adfZeta
    rw [show p - 1 + 1 = p by omega, sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    ring

/-- Hayashi, **Review Question 9.4.1** (p. 600): for `p = 2`,
`a_1 y_{t−1} + a_2(y_{t−1} − y_{t−2}) + a_3(y_{t−1} − y_{t−3}) = φ_1 y_{t−1} + φ_2 y_{t−2} +
φ_3 y_{t−3}` with `a_1 = φ_1 + φ_2 + φ_3 = ρ`, `a_2 = −φ_2`, `a_3 = −φ_3`: the
reparameterisation is invertible, `y_{t−1}` is the driftless I(1) regressor and the differences
are zero-mean I(0). -/
theorem review_9_4_1 (φ1 φ2 φ3 y1 y2 y3 : ℝ) :
    (φ1 + φ2 + φ3) * y1 + (-φ2) * (y1 - y2) + (-φ3) * (y1 - y3) =
      φ1 * y1 + φ2 * y2 + φ3 * y3 := by ring

/-- The AR polynomial `φ(z) = 1 − φ_1 z − ⋯ − φ_{p+1} z^{p+1}`. -/
noncomputable def adfPoly (φ : ℕ → ℝ) (p : ℕ) (z : ℝ) : ℝ :=
  1 - ∑ k ∈ range (p + 1), φ k * z ^ (k + 1)

/-- `φ(1) = 1 − ρ`. -/
theorem adfPoly_one (φ : ℕ → ℝ) (p : ℕ) : adfPoly φ p 1 = 1 - ∑ k ∈ range (p + 1), φ k := by
  simp [adfPoly]

/-- The AR polynomial is continuous. -/
theorem continuous_adfPoly (φ : ℕ → ℝ) (p : ℕ) : Continuous (adfPoly φ p) := by
  unfold adfPoly; fun_prop

/-- Hayashi, **Review Question 9.4.2** (p. 600): if `ρ = φ_1 + ⋯ + φ_{p+1} > 1` then
`φ(z) = 0` has a real root in `(0, 1)`, inside the unit circle (`φ(0) = 1 > 0 > φ(1)`). -/
theorem review_9_4_2 (φ : ℕ → ℝ) (p : ℕ) (hρ : 1 < ∑ k ∈ range (p + 1), φ k) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, adfPoly φ p z = 0 := by
  have h := intermediate_value_Ioo' (zero_le_one' ℝ) (continuous_adfPoly φ p).continuousOn
  have h0 : adfPoly φ p 0 = 1 := by simp [adfPoly]
  rw [h0, adfPoly_one] at h
  obtain ⟨z, hz, hz0⟩ := h ⟨by linarith, zero_lt_one⟩
  exact ⟨z, hz, hz0⟩

/-- The stationarity condition (no root of `φ` on `[0, 1]`) gives `φ(1) = 1 − ρ > 0`. -/
theorem adf_phi_one_pos (φ : ℕ → ℝ) (p : ℕ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, adfPoly φ p z ≠ 0) :
    0 < adfPoly φ p 1 := by
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · have := intermediate_value_Ioo' (zero_le_one' ℝ) (continuous_adfPoly φ p).continuousOn
    have h0 : adfPoly φ p 0 = 1 := by simp [adfPoly]
    rw [h0] at this
    obtain ⟨z, hz, hz0⟩ := this ⟨hlt, zero_lt_one⟩
    exact h z (Set.Ioo_subset_Icc_self hz) hz0
  · exact h 1 ⟨zero_le_one, le_rfl⟩ heq

/-- Hayashi, **Review Question 9.4.5** (p. 601): under the stationarity condition
`ψ(1) = 1/φ(1) > 0`, so `√(ψ(1)²) = ψ(1)`; then the limit of the `t`-value,
`(ψ(1)⁻¹ N/w)/(1/√(ψ(1)² w)) = N/√w`, is `DF_t` (9.4.24) (`w = ∫W² > 0`). -/
theorem review_9_4_5 (φ : ℕ → ℝ) (p : ℕ) (h : ∀ z ∈ Set.Icc (0 : ℝ) 1, adfPoly φ p z ≠ 0)
    (N : ℝ) {w : ℝ} (hw : 0 < w) :
    0 < 1 / adfPoly φ p 1 ∧ √((1 / adfPoly φ p 1) ^ 2) = 1 / adfPoly φ p 1 ∧
      ((1 / adfPoly φ p 1)⁻¹ * N / w) / (1 / √((1 / adfPoly φ p 1) ^ 2 * w)) = N / √w := by
  have hpos := one_div_pos.2 (adf_phi_one_pos φ p h)
  set ψ1 := 1 / adfPoly φ p 1
  refine ⟨hpos, Real.sqrt_sq hpos.le, ?_⟩
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
  have hsw : 0 < √w := Real.sqrt_pos.2 hw
  set r := √w with hr
  have hsw2 : w = r ^ 2 := (Real.sq_sqrt hw.le).symm
  rw [hsw2]
  field_simp

/-- Hayashi, (9.4.18), p. 589: for `Δy_t = ζ_1 Δy_{t−1} + ε_t`, `|ζ_1| < 1`,
`ψ(L) = (1 − ζ_1 L)⁻¹` and `ψ(1) = 1/(1 − ζ_1)`. -/
theorem eq_9_4_18 {ζ1 : ℝ} (h : |ζ1| < 1) : psiOne (fun j => ζ1 ^ j) = 1 / (1 - ζ1) :=
  (review_9_2_1_ar1 h).1

/-- Hayashi, (9.4.20)–(9.4.22), p. 590: with `λ² = σ²ψ(1)²` (9.2.4), the correction factor
`λ²/(σ²ψ(1))` equals `ψ(1)`, estimated by `1/(1 − ζ̂_1)`. -/
theorem eq_9_4_22_ratio {σ2 ψ1 : ℝ} (hσ : σ2 ≠ 0) (hψ : ψ1 ≠ 0) :
    (σ2 * ψ1 ^ 2) / (σ2 * ψ1) = ψ1 := by
  field_simp

/-- Hayashi, (9.4.10)–(9.4.11), p. 587: for a nonsingular scaling matrix `Υ` and nonsingular
`X'X = M` (the identity needs only `Υ` nonsingular),
`Υ (M⁻¹ v) = (Υ⁻¹ M Υ⁻¹)⁻¹ (Υ⁻¹ v)`, i.e. `Υ_T(b − β) = A_T⁻¹ c_T` with
`A_T = Υ⁻¹(X'X)Υ⁻¹`, `c_T = Υ⁻¹ Σ x_t ε_t`. -/
theorem eq_9_4_10 {n : Type*} [Fintype n] [DecidableEq n] (M Υ : Matrix n n ℝ)
    (hΥ : IsUnit Υ.det) (v : n → ℝ) :
    Υ.mulVec (M⁻¹.mulVec v) = ((Υ⁻¹ * M * Υ⁻¹)⁻¹).mulVec (Υ⁻¹.mulVec v) := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hΥ,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hΥ, Matrix.mul_one]

/-- Hayashi, (9.4.12)–(9.4.13), p. 588: with the diagonal scaling `Υ_T = diag(d)`
(`d = (T, √T)`), the entries of `A_T = Υ_T⁻¹(X'X)Υ_T⁻¹` are `(X'X)_{ij}/(d_i d_j)`. -/
theorem eq_9_4_13 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (d : n → ℝ)
    (hd : ∀ i, d i ≠ 0) (i j : n) :
    ((Matrix.diagonal d)⁻¹ * M * (Matrix.diagonal d)⁻¹) i j = M i j / (d i * d j) := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
    rw [Matrix.inv_diagonal]
    have : IsUnit d := Pi.isUnit_iff.2 fun i => (hd i).isUnit
    simp [Ring.inverse, this, Pi.inv_def]
  rw [hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [hd i, hd j]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 9.4.3** (p. 600), in the hint's form: for a driftless I(1) process
satisfying the FCLT, `T⁻¹ Σ_{t=1}^T Δy_t y_t ⇒ (λ²/2) W(1)² + γ₀/2` (since
`Δy_t y_t = Δy_t y_{t−1} + (Δy_t)²` and Proposition 9.2(b)); this is the limit of (9.4.14). -/
theorem review_9_4_3 [MeasurableSpace C(unitInterval, ℝ)] [BorelSpace C(unitInterval, ℝ)]
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ k, Measurable (ξ k)) (lam γ0 : ℝ)
    (hF : haveI := isProbabilityMeasure_wienerMeasure
      TendstoInDistribution (fun (T : ℕ) ω => polygonal T (fun k => ξ k ω / √(T : ℝ)))
      atTop (fun f => lam • f) (fun _ => P) wienerMeasure)
    (hq : TendstoInMeasure P (fun (T : ℕ) ω => incrSq T (fun k => ξ k ω)) atTop
      (fun _ => γ0)) :
    haveI := isProbabilityMeasure_wienerMeasure
    TendstoInDistribution (fun (T : ℕ) ω => (1 / (T : ℝ)) *
        ∑ k ∈ range T, (ξ (k + 1) ω - ξ k ω) * ξ (k + 1) ω) atTop
      (fun f => lam ^ 2 / 2 * f 1 ^ 2 + γ0 / 2) (fun _ => P) wienerMeasure := by
  have : IsProbabilityMeasure (wienerMeasure : Measure C(unitInterval, ℝ)) :=
    isProbabilityMeasure_wienerMeasure
  have hY := prop92_base_of_fclt hξm lam γ0 hF hq
  have hH : Continuous fun v : DFSpace => (prop92Map v).2.1 + v.2.1 :=
    (continuous_fst.comp (continuous_snd.comp continuous_prop92Map)).add
      (continuous_fst.comp continuous_snd)
  have hM := hY.continuous_comp hH
  refine p92_congr_eventually (hM.congr (fun _ => ae_of_all _ fun _ => rfl) ?_) (fun T => ?_) ?_
  · filter_upwards [def_9_3_zero] with f hf0
    simp only [Function.comp_apply]
    rw [prop92Map_limit]
    simp only [nuisLimit, hf0]
    ring
  · have hc : Continuous fun y : ℕ → ℝ =>
        (1 / (T : ℝ)) * ∑ k ∈ range T, (y (k + 1) - y k) * y (k + 1) := by fun_prop
    exact (hc.measurable.comp (measurable_pi_iff.2 hξm)).aemeasurable
  · filter_upwards [eventually_ge_atTop 2] with T hT
    funext ω
    simp only [Function.comp_apply]
    rw [← prop92Stats_eq_map hT]
    simp only [prop92Stats, nuisStat, urCross, incrSq]
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by ring


/-- Hayashi, (9.2.10)–(9.2.11), p. 566: MA coefficients bounded by a geometric sequence,
`|ψ_j| ≤ C bʲ` with `0 ≤ b < 1` (as for a stationary ARMA process, Proposition 6.4(a)), are
one-summable, so the ARMA process is a linear I(0) process when `θ(1) ≠ 0`. -/
theorem eq_9_2_11 {ψ : ℕ → ℝ} {C b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1)
    (h : ∀ j, |ψ j| ≤ C * b ^ j) : IsOneSummable ψ := by
  unfold IsOneSummable
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := b)
    (by rw [Real.norm_of_nonneg hb0]; exact hb)).mul_left C
  refine hs.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _))
    fun j => ?_
  calc (j : ℝ) * |ψ j| ≤ (j : ℝ) * (C * b ^ j) :=
        mul_le_mul_of_nonneg_left (h j) (Nat.cast_nonneg j)
    _ = C * ((j : ℝ) ^ 1 * b ^ j) := by ring

end Hayashi.UnitRoots
