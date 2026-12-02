/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation
import EMFMatrixAlgebra.Loewner

/-!
# Application: international differences in growth rates

Hayashi, *Econometrics* (2000), §5.4, pp. 342–346, with footnote 6 and Review Questions 5.4.1–
5.4.2.

Proved:
* (5.4.1)–(5.4.3): every solution of `d log q/dt = λ(log q* − log q)` satisfies
  `log q(tₘ) = (1 − ρ)log q* + ρ log q(tₘ₋₁)` with `ρ = exp[−λ(tₘ − tₘ₋₁)]` (`eq_5_4_2`), and
  `ρ < 1` when `λ > 0` (`growth_rho_lt_one`);
* (5.4.5): with `A(t) = A(0)e^{gt}`, `log q(t) = log(Y/L) − log A(0) − gt` (`eq_5_4_5`);
* (5.4.6)–(5.4.7) and (5.4.6′) (`eq_5_4_6`, `eq_5_4_6'`); (5.4.8)–(5.4.9) (`eq_5_4_8`);
* footnote 6: measurement error turns the error into the moving average `ηᵢₘ − ρηᵢ,ₘ₋₁`
  (`growth_footnote_6`); (5.4.11): first differences (`eq_5_4_11`);
* **Review Question 5.4.1**: the growth rate need not be constant over time (`review_5_4_1`);
* **Review Question 5.4.2**: (a) the two-equation system in the common-coefficient form
  (`review_5_4_2_a`); (b) if `Cov(sᵢₘ, yᵢₘ − yᵢ,ₘ₋₁) = 0` for both `m`, `Σ_xz` does not have full
  column rank (`review_5_4_2_b`).
The empirical work (Penn World Table, the estimates of `λ`) is not formalised.
-/

namespace Hayashi.PanelData

open Real Matrix

/-- Hayashi, **(5.4.1)–(5.4.3)**, p. 342: if `u = log q` solves `u' = λ(c − u)` (`c = log q*`),
then for any two dates `log q(tₘ) = (1 − ρ)c + ρ log q(tₘ₋₁)` with `ρ = exp[−λ(tₘ − tₘ₋₁)]`. -/
theorem eq_5_4_2 {u : ℝ → ℝ} {lam c : ℝ} (hu : ∀ t, HasDerivAt u (lam * (c - u t)) t)
    (s t : ℝ) :
    u t = (1 - Real.exp (-lam * (t - s))) * c + Real.exp (-lam * (t - s)) * u s := by
  have hdw : ∀ t, HasDerivAt (fun t => (u t - c) * Real.exp (lam * t)) 0 t := fun t => by
    have h1 := ((hu t).sub_const c).mul (((hasDerivAt_id' t).const_mul lam).exp)
    convert h1 using 1
    ring
  have hconst : (u t - c) * Real.exp (lam * t) = (u s - c) * Real.exp (lam * s) :=
    is_const_of_deriv_eq_zero (fun t => (hdw t).differentiableAt)
      (fun t => (hdw t).deriv) t s
  have hexp : Real.exp (-lam * (t - s)) * Real.exp (lam * t) = Real.exp (lam * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < Real.exp (lam * t) := Real.exp_pos _
  have key : u t - c = Real.exp (-lam * (t - s)) * (u s - c) := by
    apply mul_right_cancel₀ hpos.ne'
    rw [hconst, show Real.exp (-lam * (t - s)) * (u s - c) * Real.exp (lam * t) =
      (u s - c) * (Real.exp (-lam * (t - s)) * Real.exp (lam * t)) by ring, hexp]
  linarith [key]

/-- Hayashi, (5.4.3), p. 342: `ρ = exp[−λ(tₘ − tₘ₋₁)] < 1` when `λ > 0` and `tₘ > tₘ₋₁` (so the
level of output has a negative effect on subsequent growth, p. 343). -/
theorem growth_rho_lt_one {lam s t : ℝ} (hlam : 0 < lam) (hst : s < t) :
    Real.exp (-lam * (t - s)) < 1 ∧ 0 < Real.exp (-lam * (t - s)) := by
  refine ⟨?_, Real.exp_pos _⟩
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- Hayashi, **(5.4.4)–(5.4.5)**, p. 342: with `q = Y/(AL)` and `A(t) = A(0)e^{gt}`,
`log q(t) = log(Y(t)/L(t)) − log A(0) − gt`. -/
theorem eq_5_4_5 {Y L A0 g t : ℝ} (hY : 0 < Y) (hL : 0 < L) (hA : 0 < A0) :
    Real.log (Y / (A0 * Real.exp (g * t) * L)) = Real.log (Y / L) - Real.log A0 - g * t := by
  rw [Real.log_div hY.ne' (by positivity), Real.log_mul (by positivity) hL.ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hY.ne' hL.ne']
  ring

/-- Hayashi, **(5.4.6)–(5.4.7)**, p. 343: substituting (5.4.5) into (5.4.2):
`log(Y/L)(tₘ) = ρ·log(Y/L)(tₘ₋₁) + (1 − ρ)[log q* + log A(0)] + φₘ` with
`φₘ = g(tₘ − ρtₘ₋₁)`; here `r(t) = log(Y(t)/L(t)) = log q(t) + log A(0) + gt`. -/
theorem eq_5_4_6 {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = ρ * r s + (1 - ρ) * (c + a) + g * (t - ρ * s) := by
  rw [hr, hr, hu]
  ring

/-- Hayashi, **(5.4.6′)**, p. 343: the growth form,
`log(Y/L)(tₘ) − log(Y/L)(tₘ₋₁) = (ρ − 1)log(Y/L)(tₘ₋₁) + (1 − ρ)[log q* + log A(0)] + φₘ`. -/
theorem eq_5_4_6' {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t - r s = (ρ - 1) * r s + (1 - ρ) * (c + a) + g * (t - ρ * s) := by
  rw [eq_5_4_6 hr hu]
  ring

/-- Hayashi, **(5.4.8)–(5.4.9)**, p. 343: with common `λ` and `g`, (5.4.6) for country `i` is
`yᵢₘ = φₘ + ρyᵢ,ₘ₋₁ + αᵢ` with `αᵢ = (1 − ρ)(log q*ᵢ + log Aᵢ(0))`. -/
theorem eq_5_4_8 {u r : ℝ → ℝ} {c a g ρ s t : ℝ} (hr : ∀ t, r t = u t + a + g * t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = g * (t - ρ * s) + ρ * r s + (1 - ρ) * (c + a) := by
  rw [eq_5_4_6 hr hu]
  ring

/-- Hayashi, footnote 6, p. 344: if log potential output `xᵢₘ` satisfies (5.4.8) and log actual
output is `yᵢₘ = xᵢₘ + ηᵢₘ`, then `yᵢₘ = φₘ + ρyᵢ,ₘ₋₁ + αᵢ + (ηᵢₘ − ρηᵢ,ₘ₋₁)`: (5.4.10) with a
moving-average error (and the regressor `yᵢ,ₘ₋₁` correlated with it). -/
theorem growth_footnote_6 {x η : ℕ → ℝ} {φ : ℕ → ℝ} {ρ α : ℝ}
    (hx : ∀ m, x (m + 1) = φ (m + 1) + ρ * x m + α) (m : ℕ) :
    x (m + 1) + η (m + 1) =
      φ (m + 1) + ρ * (x m + η m) + α + (η (m + 1) - ρ * η m) := by
  rw [hx]
  ring

/-- Hayashi, **(5.4.11)**, p. 345: first differencing (5.4.10) removes `αᵢ`:
`yᵢ,ₘ₊₁ − yᵢₘ = μₘ + (yᵢₘ − yᵢ,ₘ₋₁)ρ + (ηᵢ,ₘ₊₁ − ηᵢₘ)` with `μₘ = φₘ₊₁ − φₘ`. -/
theorem eq_5_4_11 {y η φ : ℕ → ℝ} {ρ α : ℝ}
    (hy : ∀ m, y (m + 1) = φ (m + 1) + ρ * y m + α + η (m + 1)) (m : ℕ) :
    y (m + 2) - y (m + 1) =
      (φ (m + 2) - φ (m + 1)) + (y (m + 1) - y m) * ρ + (η (m + 2) - η (m + 1)) := by
  rw [hy (m + 1), hy m]
  ring

/-- Hayashi, **Review Question 5.4.1**, p. 346: the growth rate of technical progress need not be
constant over time: with `A(t) = A(0)e^{G(t)}` for any `G`, (5.4.6) holds with
`φₘ = G(tₘ) − ρG(tₘ₋₁)`. -/
theorem review_5_4_1 {u r G : ℝ → ℝ} {c a ρ s t : ℝ} (hr : ∀ t, r t = u t + a + G t)
    (hu : u t = (1 - ρ) * c + ρ * u s) :
    r t = ρ * r s + (1 - ρ) * (c + a) + (G t - ρ * G s) := by
  rw [hr, hr, hu]
  ring

/-- Hayashi, **Review Question 5.4.2(a)**, p. 346: with `M = 3`, (5.4.11) is the two-equation
common-coefficient system `yᵢₘ' = zᵢₘ'δ + εᵢₘ` with `yᵢ₁' = yᵢ₂ − yᵢ₁`, `yᵢ₂' = yᵢ₃ − yᵢ₂`,
`zᵢ₁ = (1, 0, yᵢ₁ − yᵢ₀)'`, `zᵢ₂ = (0, 1, yᵢ₂ − yᵢ₁)'`, `δ = (μ₁, μ₂, ρ)'`. -/
theorem review_5_4_2_a {y η φ : ℕ → ℝ} {ρ α : ℝ}
    (hy : ∀ m, y (m + 1) = φ (m + 1) + ρ * y m + α + η (m + 1)) :
    y 2 - y 1 = ![1, 0, y 1 - y 0] ⬝ᵥ ![φ 2 - φ 1, φ 3 - φ 2, ρ] + (η 2 - η 1) ∧
      y 3 - y 2 = ![0, 1, y 2 - y 1] ⬝ᵥ ![φ 2 - φ 1, φ 3 - φ 2, ρ] + (η 3 - η 2) := by
  refine ⟨?_, ?_⟩
  · have := eq_5_4_11 hy 0
    norm_num [dotProduct, Fin.sum_univ_three] at this ⊢
    linarith
  · have := eq_5_4_11 hy 1
    norm_num [dotProduct, Fin.sum_univ_three] at this ⊢
    linarith

/-- Hayashi, **Review Question 5.4.2(b)**, p. 346: with the instruments `xᵢₘ = (1, sᵢₘ)'`, if
`Cov(sᵢₘ, yᵢₘ − yᵢ,ₘ₋₁) = 0` (`E[sᵢₘΔyᵢₘ] = E(sᵢₘ)E(Δyᵢₘ)`) for `m = 1, 2`, the `4 × 3` matrix
`Σ_xz` of the hint has the nonzero null vector `(E Δyᵢ₁, E Δyᵢ₂, −1)'`, so it does not have full
column rank and the system is not identified. -/
theorem review_5_4_2_b (e₁ e₂ s₁ s₂ : ℝ) :
    let Sxz : Matrix (Fin 4) (Fin 3) ℝ :=
      !![1, 0, e₁; s₁, 0, s₁ * e₁; 0, 1, e₂; 0, s₂, s₂ * e₂]
    Sxz *ᵥ ![e₁, e₂, -1] = 0 ∧ Sxz.rank < 3 := by
  intro Sxz
  have hker : Sxz *ᵥ ![e₁, e₂, -1] = 0 := by
    ext i; fin_cases i <;> simp [Sxz, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨hker, ?_⟩
  have hle := Sxz.rank_le_card_width
  simp only [Fintype.card_fin] at hle
  refine lt_of_le_of_ne hle fun heq => ?_
  have hinj : Function.Injective Sxz.mulVec :=
    (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective Sxz).1 (by simpa using heq)
  have := hinj (hker.trans (Matrix.mulVec_zero _).symm)
  have h3 := congrFun this 2
  simp at h3

end Hayashi.PanelData
