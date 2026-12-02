/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFErgodicStationary.ARMA

/-!
# Common roots and invertibility of ARMA processes

Hayashi, *Econometrics* (2000), §6.2, pp. 382–383, as formal power-series algebra on F5's filters
(`filtConv`, `filtInv`, `armaCoeff`).

* (6.2.12) and footnote 3: if `φ(z) = α(z)φ*(z)` and `θ(z) = α(z)θ*(z)` with `α₀ ≠ 0` and
  then `φ(L)⁻¹θ(L) = φ*(L)⁻¹θ*(L)` (`eq_6_2_12`): the ARMA(p, q) equation and the
  ARMA(p − 1, q − 1) equation with the common factor removed have the same MA(∞) coefficients and
  hence the same covariance-stationary solution (`eq_6_2_12_arma`).
* (6.2.13): the AR(∞) coefficients `π(L) = θ(L)⁻¹φ(L)` invert the MA(∞) coefficients,
  `π(L)ψ(L) = 1` (`arma_ar_inf_inv`); under the invertibility condition (`θ(z)` stable) they are
  absolutely summable (`arma_ar_inf_summable`), and `π(L)` applied to the centred solution
  `ψ(L)ε_t` returns `ε_t` (`eq_6_2_13`). As the book notes, the stationarity of `φ` is not needed
  for the coefficient identities.
-/

namespace Hayashi.SerialCorrelation

open MeasureTheory ProbabilityTheory Econometrics.ErgodicStationary

/-- The power series of the inverse filter is the inverse power series. -/
theorem armaalg_mk_inv (a : ℕ → ℝ) : PowerSeries.mk (filtInv a) = (PowerSeries.mk a)⁻¹ := by
  ext n
  simp [filtInv]

/-- Hayashi, **(6.2.12)**, p. 382: common factors cancel,
`(αφ*)(L)⁻¹(αθ*)(L) = φ*(L)⁻¹θ*(L)` when `α₀ ≠ 0`. -/
theorem eq_6_2_12 {α φs θs : ℕ → ℝ} (hα : α 0 ≠ 0) :
    filtConv (filtInv (filtConv α φs)) (filtConv α θs) = filtConv (filtInv φs) θs := by
  have hinj : Function.Injective (PowerSeries.mk (R := ℝ)) := fun a b h => by
    funext n
    simpa using congrArg (PowerSeries.coeff n) h
  apply hinj
  simp only [filt_mk_conv, armaalg_mk_inv, PowerSeries.mul_inv_rev, mul_assoc]
  rw [← mul_assoc (PowerSeries.mk α)⁻¹, PowerSeries.inv_mul_cancel _ (by simpa using hα),
    one_mul]

/-- Hayashi, (6.2.12) for ARMA: if `φ(L) = α(L)φ*(L)` and `θ(L) = α(L)θ*(L)` with `α₀ = 1`,
the MA(∞) coefficients of the ARMA(p, q) process are those of `φ*(L)⁻¹θ*(L)`. -/
theorem eq_6_2_12_arma {p q : ℕ} {φ θ α φs θs : ℕ → ℝ} (hα : α 0 = 1)
    (hφ : arLag p φ = filtConv α φs) (hθ : maLag q θ = filtConv α θs) :
    armaCoeff p q φ θ = filtConv (filtInv φs) θs := by
  rw [armaCoeff, hφ, hθ]
  exact eq_6_2_12 (by rw [hα]; norm_num)

/-- The AR(∞) coefficients `π(L) = θ(L)⁻¹φ(L)` of an ARMA(p, q). -/
noncomputable def arInfCoeff (p q : ℕ) (φ θ : ℕ → ℝ) : ℕ → ℝ :=
  filtConv (filtInv (maLag q θ)) (arLag p φ)

/-- Hayashi, (6.2.13), p. 383: `π(L)ψ(L) = θ(L)⁻¹φ(L)φ(L)⁻¹θ(L) = 1`. -/
theorem arma_ar_inf_inv (p q : ℕ) (φ θ : ℕ → ℝ) :
    filtConv (arInfCoeff p q φ θ) (armaCoeff p q φ θ) = filtOne := by
  have hinj : Function.Injective (PowerSeries.mk (R := ℝ)) := fun a b h => by
    funext n
    simpa using congrArg (PowerSeries.coeff n) h
  apply hinj
  have h1 : PowerSeries.constantCoeff (PowerSeries.mk (arLag p φ)) ≠ 0 := by simp [arLag]
  have h2 : PowerSeries.constantCoeff (PowerSeries.mk (maLag q θ)) ≠ 0 := by simp [maLag]
  simp only [arInfCoeff, armaCoeff, filt_mk_conv, armaalg_mk_inv, filt_mk_one]
  calc (PowerSeries.mk (maLag q θ))⁻¹ * PowerSeries.mk (arLag p φ) *
        ((PowerSeries.mk (arLag p φ))⁻¹ * PowerSeries.mk (maLag q θ))
      = (PowerSeries.mk (maLag q θ))⁻¹ * (PowerSeries.mk (arLag p φ) *
          (PowerSeries.mk (arLag p φ))⁻¹) * PowerSeries.mk (maLag q θ) := by ring
    _ = 1 := by rw [PowerSeries.mul_inv_cancel _ h1, mul_one, PowerSeries.inv_mul_cancel _ h2]

/-- `θ(z) = 1 + θ₁z + ⋯ + θ_qz^q` is the AR lag polynomial of `−θ`. -/
theorem armaalg_maLag_eq (q : ℕ) (θ : ℕ → ℝ) : maLag q θ = arLag q fun i => -θ i := by
  funext j
  simp [maLag, arLag]

/-- Hayashi, p. 383 and footnote 4: under the invertibility condition (`θ(z)` satisfies the
stability condition) the AR(∞) coefficients are absolutely summable. -/
theorem arma_ar_inf_summable {p q : ℕ} (φ : ℕ → ℝ) {θ : ℕ → ℝ}
    (hinv : IsStableAR q fun i => -θ i) : Summable fun j => |arInfCoeff p q φ θ j| := by
  obtain ⟨-, -, -, -, -, -, h1⟩ := prop_6_3 hinv
  have h1' : Summable fun j => |filtInv (maLag q θ) j| := by
    rw [armaalg_maLag_eq]
    exact h1
  refine filt_summable_conv h1' ?_
  exact arma_summable_of_finite (N := p + 1) fun k hk => by
    simp [arLag, show k ≠ 0 by omega, show ¬ k ≤ p by omega]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Hayashi, **(6.2.13)**, p. 383: for the stationary ARMA solution `y_t − μ = ψ(L)ε_t`
(`ψ = φ(L)⁻¹θ(L)`, F5's `prop_6_5_a`) and an invertible `θ`, the AR(∞) representation holds:
`θ(L)⁻¹φ(L)(y_t − μ) = ε_t` (in `L²`, on the centred classes). -/
theorem eq_6_2_13 {ε : ℤ → Ω → ℝ} (hwn : IsWhiteNoise P ε) {p q : ℕ} {φ θ : ℕ → ℝ}
    (hst : IsStableAR p φ) (hinv : IsStableAR q fun i => -θ i) (t : ℤ) :
    linFilt (arInfCoeff p q φ θ) (linFilt (armaCoeff p q φ θ) (centLift P ε hwn.1.1)) t =
      centLift P ε hwn.1.1 t := by
  rw [eq_6_1_13 (arma_ar_inf_summable φ hinv) (arma_summable_coeff hst)
    (C := √(autocov P ε 0)) (fun s => (linproc_norm_centLift hwn.1 s).le), arma_ar_inf_inv,
    arma_linFilt_one]

end Hayashi.SerialCorrelation
