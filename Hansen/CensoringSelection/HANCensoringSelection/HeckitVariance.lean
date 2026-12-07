/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Heckman
import HAYSingleEquationGMM.Setup
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Heckit two-step estimator as a generated-regressor GMM estimator
(Hansen, §27.10, p. 864, with §12.26 and §13.25)

The two-step estimator (probit `γ̂`, then least squares of `Y` on `(X, λ(Z'γ̂))` over the selected
sample) solves the stacked, just-identified moment equations
`ḡₙ(γ, b) = (probit score; S·W(γ)(Y − W(γ)'b)) = 0`, so it is a GMM estimator (Hansen Ch 13,
`prop_13_1`), and its asymptotic variance is the sandwich `Q⁻¹ΩQ⁻¹'` with a block lower-triangular
`Q` (the probit score does not involve `b`). This module proves the algebra that turns that
sandwich into the generated-regressor variance:

* `heckit_sandwich_just`: for a square nonsingular Jacobian, the GMM sandwich
  `(Q'WQ)⁻¹Q'WΩWQ(Q'WQ)⁻¹` (Hayashi's `sandwich`) equals `Q⁻¹ΩQ⁻¹'` for every nonsingular weight.
* `heckit_avar_block`: with `Q = [[A, 0], [C, D]]`, the `b`-block of `Q⁻¹ΩQ⁻¹'` is
  `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'`, `G = −CA⁻¹`: the first-step estimation error enters
  through `G` (the generated regressor, Hansen §12.26), so the conventional least squares variance
  `D⁻¹Ω₂₂D⁻¹'` is in general wrong.
* `heckit_avar_exog`: if `C = 0` the generated-regressor terms vanish.
* `heckit_exog_moment`: under exogenous selection (`σ₂₁ = 0`), `E[Se | X, Z] = 0`, the property
  that makes the cross-derivative block `C` vanish at `σ₂₁ = 0`, so the `t`-statistic for
  `σ̂₂₁` can be computed with the conventional variance under the null (Hansen, p. 864).

Not formalised (open item): verifying the regularity conditions of `prop_13_1` (consistency,
dominance of the Jacobian, CLT) for the Heckman moment function, i.e. Heckman's consistency and
asymptotic normality theorem itself, which the text cites.
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Matrix
open Econometrics.SamplingDistributions

/-- **Hansen, §13.25 and §27.10**: for a just-identified GMM problem (square, nonsingular
Jacobian `Q`) the sandwich `(Q'WQ)⁻¹(Q'WΩWQ)(Q'WQ)⁻¹` equals `Q⁻¹ΩQ⁻¹'` for every nonsingular
weight `W`. -/
theorem heckit_sandwich_just {p : ℕ} (Q W Om : Matrix (Fin p) (Fin p) ℝ) (hQ : IsUnit Q.det)
    (hW : IsUnit W.det) :
    Hayashi.SingleEquationGMM.sandwich Q W Om = Q⁻¹ * Om * Q⁻¹ᵀ := by
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  unfold Hayashi.SingleEquationGMM.sandwich
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv]
  have h1 : Q⁻¹ * (W⁻¹ * Qᵀ⁻¹) * (Qᵀ * W * Om * W * Q) * (Q⁻¹ * (W⁻¹ * Qᵀ⁻¹)) =
      Q⁻¹ * (W⁻¹ * (Qᵀ⁻¹ * Qᵀ) * W) * Om * (W * (Q * Q⁻¹) * W⁻¹) * Qᵀ⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h1, nonsing_inv_mul _ hQt, mul_nonsing_inv _ hQ, Matrix.mul_one, Matrix.mul_one,
    nonsing_inv_mul _ hW, mul_nonsing_inv _ hW, Matrix.mul_one, Matrix.mul_one]

/-- **Hansen, §27.10 with §12.26**, the generated-regressor variance: if the Jacobian of the
stacked moments is block lower-triangular, `Q = [[A, 0], [C, D]]` (first step `γ`, second step
`b`), then the `b`-block of `Q⁻¹ΩQ⁻¹'` is `D⁻¹(Ω₂₂ + GΩ₁₂ + Ω₂₁G' + GΩ₁₁G')D⁻¹'` with
`G = −CA⁻¹`. -/
theorem heckit_avar_block {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) (hA : IsUnit A)
    (hD : IsUnit D) (O₁₁ : Matrix (Fin p) (Fin p) ℝ) (O₁₂ : Matrix (Fin p) (Fin q) ℝ)
    (O₂₁ : Matrix (Fin q) (Fin p) ℝ) (O₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    ((fromBlocks A 0 C D)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * (fromBlocks A 0 C D)⁻¹ᵀ).toBlocks₂₂ =
      D⁻¹ * (O₂₂ + (-(C * A⁻¹)) * O₁₂ + O₂₁ * (-(C * A⁻¹))ᵀ +
        (-(C * A⁻¹)) * O₁₁ * (-(C * A⁻¹))ᵀ) * D⁻¹ᵀ := by
  rw [inv_fromBlocks_zero₁₂_of_isUnit_iff A C D ⟨fun _ ↦ hD, fun _ ↦ hA⟩, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₂]
  simp only [transpose_neg, transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **Hansen, §27.10**, p. 864: if the cross-derivative block vanishes (`C = 0`), the
generated-regressor terms drop out and the `b`-block of the variance is the conventional
`D⁻¹Ω₂₂D⁻¹'`. -/
theorem heckit_avar_exog {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (D : Matrix (Fin q) (Fin q) ℝ) (hA : IsUnit A) (hD : IsUnit D)
    (O₁₁ : Matrix (Fin p) (Fin p) ℝ) (O₁₂ : Matrix (Fin p) (Fin q) ℝ)
    (O₂₁ : Matrix (Fin q) (Fin p) ℝ) (O₂₂ : Matrix (Fin q) (Fin q) ℝ) :
    ((fromBlocks A 0 0 D)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * (fromBlocks A 0 0 D)⁻¹ᵀ).toBlocks₂₂ =
      D⁻¹ * O₂₂ * D⁻¹ᵀ := by
  rw [heckit_avar_block A 0 D hA hD]
  simp

/-- **Hansen, §27.10**, p. 864: under exogenous selection (`σ₂₁ = cov(e, u) = 0`),
`E[Se | X = x, Z = z] = 0` with `S = 1{z'γ + u > 0}`: the selection term `σ₂₁λ(z'γ)` is zero and
the derivative of the second-step moment with respect to `γ` has mean zero at `σ₂₁ = 0`. -/
theorem heckit_exog_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : ℕ}
    {e u : Ω → ℝ} (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P)
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hem : Measurable e)
    (he0 : ∫ ω, e ω ∂P = 0) (hexo : cov[e, u; P] = 0) (z γ : Fin l → ℝ) :
    ∫ ω, (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))).indicator e ω ∂P = 0 := by
  have h := sel_h1_normal hJ hu hum hem he0 (z ⬝ᵥ γ)
  rw [hexo, zero_mul, selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at h
  have hP := hJ.isProbabilityMeasure
  have hPA : P (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [integral_indicator (hum measurableSet_Ioi)]
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top _ _),
      ENNReal.inv_ne_top.2 hPA⟩)
  · exact h1

end Hansen.CensoringSelection
