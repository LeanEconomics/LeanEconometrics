/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.CramerRao
import HANNormalRegression.Likelihood

/-!
# The information bound for normal regression

Hansen, *Econometrics* (2022), §5.14, p. 153: the likelihood scores, the information matrix
(5.20), the Cramér–Rao lower bound `𝓘⁻¹ = diag(σ²(X'X)⁻¹, 2σ⁴/n)`, and the comparison of
`var[s²] = 2σ⁴/(n − k)` with the bound `2σ⁴/n`.

The scores and the information matrix are Hayashi's (1.5.13) and (1.5.15) (`eq_1_5_13a`,
`eq_1_5_13b`, `eq_1_5_15`), the bound is Hayashi's (1.5.16) (`eq_1_5_16`), and the Cramér–Rao
inequalities themselves are Hayashi's `prop_1_6` (for `β`) and `cr_sigma2_bound` (for `σ²`).
This module states Hansen's forms of the scores and corrects (5.20).

Correction: (5.20) prints the lower-right entry of the information matrix as `2σ⁴/n`; it is
`n/(2σ⁴)` (`eq_5_20`); the printed entry is false whenever `n ≠ 2σ⁴` (`eq_5_20_printed_false`).
The printed inverse `𝓘⁻¹` and the conclusions drawn from it are correct.
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] [DecidableEq k] in
/-- Hansen, p. 153, the likelihood scores at the true parameter (`Y = Xβ + e`): in every direction
`d` of `β`, `∂ℓₙ/∂β = σ⁻² Σᵢ Xᵢeᵢ` (as `σ⁻²(X'e)'d`), and
`∂ℓₙ/∂σ² = −n/(2σ²) + (2σ⁴)⁻¹ Σᵢ (Yᵢ − Xᵢ'β)² = (2σ⁴)⁻¹ Σᵢ (eᵢ² − σ²)`. -/
theorem ib_scores (X : Matrix n k ℝ) (β d : k → ℝ) (e : n → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    HasDerivAt (fun t : ℝ => logLik X (X *ᵥ β + e) (β + t • d) σ2)
        (σ2⁻¹ * ((Xᵀ *ᵥ e) ⬝ᵥ d)) 0 ∧
      HasDerivAt (fun g : ℝ => logLik X (X *ᵥ β + e) β g)
        ((2 * σ2 ^ 2)⁻¹ * ∑ i, (e i ^ 2 - σ2)) σ2 := by
  refine ⟨?_, ?_⟩
  · have h := eq_1_5_13a X (X *ᵥ β + e) β d σ2
    rwa [add_sub_cancel_left] at h
  · refine (eq_1_5_13b X (X *ᵥ β + e) β hσ).congr_deriv ?_
    rw [ssr, add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [dotProduct, ← sq]
    field_simp
    ring

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (5.20), p. 153 (corrected; Exercise 5.11): in the normal regression model the
scores have mean zero and the information matrix
`𝓘 = var[(∂ℓ/∂β, ∂ℓ/∂σ²) | X]` is `diag(X'X/σ², n/(2σ⁴))`: `E[s_β s_β'] = X'X/σ²`,
`E[s_β s_σ²] = 0`, `E[s_σ²²] = n/(2σ⁴)`. The book prints the lower-right entry as `2σ⁴/n`.
Corollary of Hayashi's (1.5.15) (`eq_1_5_15`). -/
theorem eq_5_20 [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ) :
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j ∂P = 0) ∧ ∫ ω, scoreGamma n σ (ofLp (ε ω)) ∂P = 0 ∧
    (∀ j l, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreBeta X σ (ofLp (ε ω)) l ∂P =
      ((σ ^ 2)⁻¹ • (Xᵀ * X)) j l) ∧
    (∀ j, ∫ ω, scoreBeta X σ (ofLp (ε ω)) j * scoreGamma n σ (ofLp (ε ω)) ∂P = 0) ∧
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P = Fintype.card n / (2 * σ ^ 4) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eq_1_5_15 hσ hε X
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h5]
  ring

/-- Hansen, (5.20), p. 153, as printed, is false: the lower-right entry of the information matrix
is `n/(2σ⁴)`, which differs from the printed `2σ⁴/n` whenever `n ≠ 2σ⁴` (for instance `n = 1`,
`σ = 1`). -/
theorem eq_5_20_printed_false [Nonempty n] {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P)
    (hne : (Fintype.card n : ℝ) ≠ 2 * σ ^ 4) :
    ∫ ω, scoreGamma n σ (ofLp (ε ω)) ^ 2 ∂P ≠ 2 * σ ^ 4 / Fintype.card n := by
  rw [(eq_5_20 hσ hε (0 : Matrix n Unit ℝ)).2.2.2.2]
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hs : 0 < 2 * σ ^ 4 := by positivity
  intro h
  rw [div_eq_div_iff hs.ne' hm.ne'] at h
  have h' : ((Fintype.card n : ℝ) - 2 * σ ^ 4) * ((Fintype.card n : ℝ) + 2 * σ ^ 4) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact hne (by linarith)
  · linarith

/-- The hypotheses of `eq_5_20_printed_false` are satisfiable: with `n = 1` and `σ = 1`,
`n = 1 ≠ 2 = 2σ⁴`, and `e ~ N(0, 1)` is the identity on `(ℝ¹, N(0, 1))`. -/
theorem eq_5_20_printed_false_instance :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 1) => x)
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (Fintype.card (Fin 1) : ℝ) ≠ 2 * (1 : ℝ) ^ 4 :=
  ⟨HasLaw.id, by norm_num⟩

end Hansen.NormalRegression
