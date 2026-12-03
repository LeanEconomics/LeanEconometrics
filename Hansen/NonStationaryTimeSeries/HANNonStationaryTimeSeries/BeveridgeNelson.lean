/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYUnitRoots.BeveridgeNelson
import HAYCointegration.BNVector
import EMFErgodicStationary.CovarianceStationary
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Beveridge–Nelson decomposition

Hansen, *Econometrics*, §16.3, pp. 551–553: Assumption 16.1, the factorisation (16.2)–(16.4)
`Θ(z) = Θ(1) + (1 − z)Θ*(z)` with `Θ*_j = −Σ_{ℓ > j} Θ_ℓ`, and Theorem 16.2.

Hansen's coefficient condition (16.1), `Σ_j ‖Σ_{ℓ>j} Θ_ℓ‖ < ∞`, is the absolute summability of
the Beveridge–Nelson coefficients `Θ*_j`; it presupposes that `Θ(1) = Σ Θ_ℓ` converges. It is
`IsBNSummable` here, and it is weaker than Hayashi's one-summability `Σ j|ψ_j| < ∞`
(`bns_of_oneSummable`, via Hayashi's Analytical Exercise 9.7). Theorem 16.2 is proved under
(16.1) itself: the pathwise identity is Hayashi's (9.2.6) (`eq_9_2_6`), which needs only the
convergence of the three series, and they converge absolutely almost surely for a strictly
stationary integrable `e` (F5's `theorem_14_3`, Hansen's Theorem 14.3).

* (16.2)–(16.4): `eq_16_2` (formal power series), `eq_16_2_coeff` (coefficients); vector version
  is Hayashi's (10.1.14) (`eq_10_1_14`, `lagBN`).
* Theorem 16.2: `theorem_16_2` (scalar, almost surely, every `t`), `theorem_16_2_white` (the
  permanent innovation `ξ_t = Θ(1)e_t` is white noise with variance `Θ(1)²σ²`),
  `theorem_16_2_vec` (vector: Hayashi's (10.1.16), `eq_10_1_16`).
* The MA(1) example, p. 553: `bn_ma1` (`ΔY_t = (I + Θ₁)e_t − Θ₁(e_t − e_{t−1})`, `U_t = −Θ₁e_t`).
-/

namespace Hansen.NonStationaryTimeSeries

open MeasureTheory ProbabilityTheory Filter Finset
open Econometrics.ErgodicStationary Hayashi.UnitRoots Matrix
open scoped NNReal ENNReal

/-- Hansen, **Assumption 16.1**, condition (16.1) (p. 552): `Θ(1) = Σ_ℓ Θ_ℓ` converges and the
Beveridge–Nelson coefficients `Θ*_j = −Σ_{ℓ>j} Θ_ℓ` are absolutely summable,
`Σ_j |Σ_{ℓ>j} Θ_ℓ| < ∞`. -/
def IsBNSummable (θ : ℕ → ℝ) : Prop :=
  Summable θ ∧ Summable fun j => |bnAlpha θ j|

/-- Hansen, p. 552: "(16.1) is the same as `Σ_j ‖Θ*_j‖ < ∞`" (by definition of `Θ*`). -/
theorem bns_iff (θ : ℕ → ℝ) (hθ : Summable θ) :
    IsBNSummable θ ↔ Summable fun j => |∑' ℓ, θ (ℓ + (j + 1))| := by
  unfold IsBNSummable bnAlpha
  simp only [abs_neg]
  exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩

/-- Hayashi's one-summability `Σ j|θ_j| < ∞` implies Hansen's (16.1) (Hayashi, Analytical
Exercise 9.7, `exercise_9_7`). -/
theorem bns_of_oneSummable {θ : ℕ → ℝ} (h : IsOneSummable θ) : IsBNSummable θ :=
  ⟨(bn_abs_summable h).of_abs, (exercise_9_7 h).1⟩

/-- (16.1) implies absolute summability of `Θ` (Hansen, p. 552: "(16.1) is stronger than
absolute summability"): `Θ_0 = Θ(1) + Θ*_0` and `Θ_{j+1} = Θ*_{j+1} − Θ*_j`. -/
theorem bns_abs_summable {θ : ℕ → ℝ} (h : IsBNSummable θ) : Summable fun j => |θ j| := by
  have h5 := eq_9_2_5 h.1
  refine (summable_nat_add_iff 1).1 ?_
  refine (((summable_nat_add_iff 1).2 h.2).add h.2).of_nonneg_of_le (fun _ => abs_nonneg _)
    fun j => ?_
  rw [h5.2 j]
  exact abs_sub _ _

/-- Hansen, **(16.2)–(16.4)** (p. 552), coefficientwise: `Θ_0 = Θ(1) + Θ*_0` and
`Θ_{j+1} = Θ*_{j+1} − Θ*_j`, i.e. the coefficients of `Θ(1) + (1 − z)Θ*(z)` (Hayashi's (9.2.5)). -/
theorem eq_16_2_coeff {θ : ℕ → ℝ} (hθ : Summable θ) :
    θ 0 = psiOne θ + bnAlpha θ 0 ∧ ∀ j, θ (j + 1) = bnAlpha θ (j + 1) - bnAlpha θ j :=
  eq_9_2_5 hθ

/-- Hansen, **(16.2)–(16.4)** (p. 552), as an identity of formal power series:
`Θ(z) = Θ(1) + (1 − z)Θ*(z)` with `Θ*(z) = Σ_j Θ*_j z^j`, `Θ*_j = −Σ_{ℓ>j} Θ_ℓ`. -/
theorem eq_16_2 {θ : ℕ → ℝ} (hθ : Summable θ) :
    PowerSeries.mk θ = PowerSeries.C (psiOne θ) +
      (1 - PowerSeries.X) * PowerSeries.mk (bnAlpha θ) := by
  have h := eq_9_2_5 hθ
  ext n
  rcases n with _ | j
  · simp [h.1, PowerSeries.coeff_zero_eq_constantCoeff]
  · simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add, sub_mul,
      one_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, h.2 j]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Hansen, **Theorem 16.2** (p. 552): under Assumption 16.1 (`e` strictly stationary and
integrable, (16.1)), almost surely, for every `t`,
`ΔY_t = ξ_t + U_t − U_{t−1}` with `ξ_t = Θ(1)e_t` and `U_t = Θ*(L)e_t`, and for `Y_t = Y_0 + ΔY_1 +
⋯ + ΔY_t`, `Y_t = S_t + U_t + V_0` with the random walk `S_t = ξ_1 + ⋯ + ξ_t` and the initial
condition `V_0 = Y_0 − U_0`; the transitory component `U_t` is strictly stationary (and ergodic
if `e` is). -/
theorem theorem_16_2 [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he : ∀ t, Measurable (e t))
    (hst : IsStrictlyStationary P e) (hint : Integrable (e 0) P) {θ : ℕ → ℝ}
    (hθ : IsBNSummable θ) {Y : ℕ → Ω → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, asFilt θ e ((s : ℤ) + 1) ω) :
    (∀ᵐ ω ∂P, ∀ t : ℤ, asFilt θ e t ω = psiOne θ * e t ω + asFilt (bnAlpha θ) e t ω -
      asFilt (bnAlpha θ) e (t - 1) ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = psiOne θ * ∑ s ∈ range t, e ((s : ℤ) + 1) ω +
      asFilt (bnAlpha θ) e t ω + (Y 0 ω - asFilt (bnAlpha θ) e 0 ω)) ∧
    IsStrictlyStationary P (asFilt (bnAlpha θ) e) := by
  have h1 := (theorem_14_3 he hst hint (bns_abs_summable hθ)).1
  have h2 := (theorem_14_3 he hst hint hθ.2).1
  have hU : ∀ᵐ ω ∂P, ∀ t : ℤ, asFilt θ e t ω = psiOne θ * e t ω + asFilt (bnAlpha θ) e t ω -
      asFilt (bnAlpha θ) e (t - 1) ω := by
    filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with ω hω1 hω2 t
    exact eq_9_2_6 hθ.1 e t ω (hω1 t).of_abs (hω2 t).of_abs (hω2 (t - 1)).of_abs
  refine ⟨hU, ?_, (theorem_14_3 he hst hint hθ.2).2⟩
  filter_upwards [hU] with ω hω t
  have hsum : ∀ t : ℕ, ∑ s ∈ range t, asFilt θ e ((s : ℤ) + 1) ω =
      psiOne θ * ∑ s ∈ range t, e ((s : ℤ) + 1) ω + asFilt (bnAlpha θ) e t ω -
        asFilt (bnAlpha θ) e 0 ω := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, sum_range_succ, ih, hω]
      push_cast
      have e1 : (t : ℤ) + 1 - 1 = t := by ring
      rw [e1]
      ring
  rw [hY t ω, hsum t]
  ring

/-- Hansen, **Theorem 16.2** (p. 552): if `e` is white noise with variance `σ²`, the innovation
`ξ_t = Θ(1)e_t` of the random-walk component is white noise with variance `Θ(1)²σ²`. -/
theorem theorem_16_2_white {T : Type*} [AddZeroClass T] {e : T → Ω → ℝ} (hwn : IsWhiteNoise P e)
    (c : ℝ) :
    IsWhiteNoise P (fun t ω => c * e t ω) ∧
      autocov P (fun t ω => c * e t ω) 0 = c ^ 2 * autocov P e 0 := by
  have hcov : ∀ j t, cov[fun ω => c * e (t + j) ω, fun ω => c * e t ω; P] =
      c ^ 2 * cov[e (t + j), e t; P] := by
    intro j t
    rw [show (fun ω => c * e (t + j) ω) = c • e (t + j) from rfl,
      show (fun ω => c * e t ω) = c • e t from rfl,
      covariance_smul_left, covariance_smul_right]
    ring
  have hcov0 : ∀ j, cov[fun ω => c * e j ω, fun ω => c * e 0 ω; P] =
      c ^ 2 * cov[e j, e 0; P] := fun j => by simpa using hcov j 0
  refine ⟨⟨⟨fun t => (hwn.1.1 t).const_mul c, fun t => ?_, fun t j => ?_⟩, fun t => ?_,
    fun j hj => ?_⟩, ?_⟩
  · rw [integral_const_mul, integral_const_mul, hwn.1.2.1 t]
  · rw [hcov j t, hcov0 j, hwn.1.2.2 t j]
  · rw [integral_const_mul, hwn.2.1 t, mul_zero]
  · unfold autocov
    rw [hcov0 j]
    have := hwn.2.2 j hj
    unfold autocov at this
    rw [this, mul_zero]
  · unfold autocov
    exact hcov0 0

/-- Hansen, **Theorem 16.2** (p. 552), vector version: for `ΔY_t = Θ(L)e_t` with one-summable
`Θ`, almost surely `Y_t = Θ(1)S_t + U_t + V_0` with `S_t = e_1 + ⋯ + e_t`, `U_t = Θ*(L)e_t` and
`V_0 = Y_0 − U_0` (Hayashi's (10.1.16), `eq_10_1_16`, with no drift). -/
theorem theorem_16_2_vec {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {e : ℤ → Ω → ι → ℝ} (he : ∀ t, Measurable (e t)) (hst : IsStrictlyStationary P e)
    (hint : ∀ l, Integrable (fun ω => e 0 ω l) P) {Θ : Matrix ι ι (PowerSeries ℝ)}
    (hΘ : Hayashi.Cointegration.LagOneSummable Θ) {Y : ℕ → Ω → ι → ℝ}
    (hY : ∀ t ω, Y t ω = Y 0 ω + ∑ s ∈ range t, Hayashi.Cointegration.vmaPath Θ e ((s : ℤ) + 1) ω) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, Y t ω = Hayashi.Cointegration.lagOne Θ *ᵥ ∑ s ∈ range t, e ((s : ℤ) + 1) ω +
      Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) e t ω +
      (Y 0 ω - Hayashi.Cointegration.vmaPath (Hayashi.Cointegration.lagBN Θ) e 0 ω) := by
  classical
  have h := Hayashi.Cointegration.eq_10_1_16 he hst hint hΘ 0 (y := Y)
    (fun t ω => by rw [hY t ω]; simp)
  filter_upwards [h] with ω hω t
  rw [hω t]
  simp

/-- Hansen, p. 553, the MA(1) example: `ΔY_t = e_t + Θ₁e_{t−1}` has the decomposition
`ΔY_t = (I + Θ₁)e_t − Θ₁(e_t − e_{t−1})`, i.e. `Θ(1) = I + Θ₁` and `U_t = −Θ₁e_t`. -/
theorem bn_ma1 {ι : Type*} [Fintype ι] [DecidableEq ι] (Θ₁ : Matrix ι ι ℝ) (e : ℤ → ι → ℝ)
    (t : ℤ) :
    e t + Θ₁ *ᵥ e (t - 1) = (1 + Θ₁) *ᵥ e t + ((-Θ₁) *ᵥ e t - (-Θ₁) *ᵥ e (t - 1)) := by
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]
  abel

end Hansen.NonStationaryTimeSeries
