/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.Algebra
import EMFMatrixAlgebra.Decompositions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Schwarz's theorem for the normal regression (Hansen, Theorem 28.1)

Hansen, *Econometrics* (2022), §28.3, pp. 872–873 (Theorem 28.1) and the proof for the normal
linear regression with known `σ²` and a diffuse prior on pp. 913–914.

Proved:
* the Gaussian integral `∫_{ℝ^K} exp(−v'Av/2) dv = (2π)^{K/2}/√(det A)` for `A > 0`, by the
  Cholesky factor `A = LL'` (F1 `decomp_cholesky`), the change of variables `w = L'v` (Mathlib
  `map_matrix_volume_pi_eq_smul_volume_pi`) and the product of one-dimensional Gaussian integrals
  (`schwarz_gauss_integral`);
* **Theorem 28.1** in the normal regression with known `σ²` and the flat prior `π(β) = C`:
  the marginal likelihood `p(Y) = ∫ Lₙ(β)C dβ` satisfies, exactly,
  `−2 log p(Y) = −2ℓₙ(β̂) + K log n − K log(2πσ²) + log det(n⁻¹X'X) − 2 log C`
  (`theorem_28_1_normal`; Hansen's display has `+ log C`, corrections), so
  `−2 log p(Y) = −2ℓₙ(β̂) + K log n + O(1)` whenever `det(n⁻¹X'X)` converges to a positive limit
  (`theorem_28_1_normal_bounded`).

The general Schwarz theorem (a Laplace approximation for regular likelihoods and diffuse priors)
is not formalised (see the source map).
-/

namespace Hansen.ModelSelection

open MeasureTheory Matrix Real Hayashi.FiniteSampleOLS Filter Topology

/-- The Gaussian integral over `ℝ^K`: for a positive definite `A`,
`∫ exp(−v'Av/2) dv = (√(2π))^K/√(det A)`. -/
theorem schwarz_gauss_integral {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.PosDef) :
    ∫ v : Fin K → ℝ, Real.exp (-(v ⬝ᵥ (A *ᵥ v)) / 2) = √(2 * π) ^ K / √A.det := by
  obtain ⟨L, hlow, hdiag, hLL⟩ := Econometrics.MatrixAlgebra.decomp_cholesky hA
  have hdetL : L.det = ∏ i, L i i := Matrix.det_of_isLowerTriangular L hlow
  have hdetLpos : 0 < L.det := by rw [hdetL]; exact Finset.prod_pos fun i _ => hdiag i
  have hdetA : A.det = L.det ^ 2 := by rw [hLL, det_mul, det_transpose]; ring
  have hM : (Lᵀ).det ≠ 0 := by rw [det_transpose]; exact hdetLpos.ne'
  -- v'Av = ‖L'v‖²
  have hq : ∀ v : Fin K → ℝ, v ⬝ᵥ (A *ᵥ v) = (Lᵀ *ᵥ v) ⬝ᵥ (Lᵀ *ᵥ v) := by
    intro v
    rw [hLL, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  set f : (Fin K → ℝ) → ℝ := fun w => Real.exp (-(w ⬝ᵥ w) / 2)
  have hcomp : (fun v : Fin K → ℝ => Real.exp (-(v ⬝ᵥ (A *ᵥ v)) / 2)) =
      fun v => f (Matrix.toLin' Lᵀ v) := by
    funext v; simp only [f, hq, Matrix.toLin'_apply]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  have hmeas : Measurable (Matrix.toLin' Lᵀ) :=
    (Matrix.toLin' Lᵀ).continuous_of_finiteDimensional.measurable
  have hfm : AEStronglyMeasurable f (Measure.map (Matrix.toLin' Lᵀ) volume) := by
    have : Continuous f := by fun_prop
    exact this.aestronglyMeasurable
  rw [hcomp, ← integral_map hmeas.aemeasurable hfm, hmap, integral_smul_measure]
  -- the standard Gaussian integral on ℝ^K
  have hprod : ∀ w : Fin K → ℝ, f w = ∏ i, Real.exp (-(1 / 2) * w i ^ 2) := by
    intro w
    simp only [f, dotProduct, ← Real.exp_sum]
    congr 1
    have e : ∀ x, -(1 / 2) * w x ^ 2 = -(w x * w x) / 2 := fun x => by ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hint : ∫ w : Fin K → ℝ, f w = √(2 * π) ^ K := by
    simp_rw [hprod]
    rw [integral_fintype_prod_volume_eq_prod (fun _ (x : ℝ) => Real.exp (-(1 / 2) * x ^ 2))]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; congr 1; field_simp
  rw [hint, det_transpose, abs_inv, abs_of_pos hdetLpos, hdetA, Real.sqrt_sq hdetLpos.le,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp

/-- The normal regression likelihood with known `σ²`, `Lₙ(β) = (2πσ²)^{−n/2}exp(−SSE(β)/(2σ²))`
(Hansen, p. 913). -/
noncomputable def schwarzLik {n K : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (y : Fin n → ℝ) (σ2 : ℝ)
    (β : Fin K → ℝ) : ℝ :=
  (2 * π * σ2) ^ (-(n : ℝ) / 2) * Real.exp (-ssr X y β / (2 * σ2))

/-- **Theorem 28.1** (Hansen, p. 872), the normal linear regression with known `σ²` and the
diffuse prior `π(β) = C` (proof on pp. 913–914): the marginal likelihood
`p(Y) = ∫ Lₙ(β)C dβ` satisfies
`−2 log p(Y) = −2 log Lₙ(β̂) + K log n − K log(2πσ²) + log det(n⁻¹X'X) − 2 log C`. -/
theorem theorem_28_1_normal {n K : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) {σ2 C : ℝ} (hσ : 0 < σ2) (hC : 0 < C) :
    -2 * Real.log (∫ β, schwarzLik X y σ2 β * C) =
      -2 * Real.log (schwarzLik X y σ2 (olsCoef X y)) + K * Real.log n -
        K * Real.log (2 * π * σ2) + Real.log (((n : ℝ)⁻¹ • (Xᵀ * X)).det) - 2 * Real.log C := by
  set A := Xᵀ * X
  have hApd : A.PosDef := (alg_gram_posDef_iff X).mpr hX
  have hApd' : (σ2⁻¹ • A).PosDef := hApd.smul (inv_pos.2 hσ)
  set bh := olsCoef X y
  -- SSE(β) = SSE(β̂) + (β − β̂)'A(β − β̂)
  have hssr : ∀ β, ssr X y β = ssr X y bh + (β - bh) ⬝ᵥ (A *ᵥ (β - bh)) := by
    intro β
    rw [(eq_1_2_1 X hX y β).1]
    congr 1
    rw [← neg_sub β bh, mulVec_neg, neg_dotProduct_neg]
  have hpt : ∀ β, schwarzLik X y σ2 β * C = (schwarzLik X y σ2 bh * C) *
      Real.exp (-((β - bh) ⬝ᵥ ((σ2⁻¹ • A) *ᵥ (β - bh))) / 2) := by
    intro β
    unfold schwarzLik
    rw [hssr β, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [show -(ssr X y bh + (β - bh) ⬝ᵥ (A *ᵥ (β - bh))) / (2 * σ2) =
      -ssr X y bh / (2 * σ2) + -(σ2⁻¹ * ((β - bh) ⬝ᵥ (A *ᵥ (β - bh)))) / 2 by field_simp; ring,
      Real.exp_add]
    ring
  have hfun : (fun β => schwarzLik X y σ2 β * C) = fun β => (schwarzLik X y σ2 bh * C) *
      Real.exp (-((β - bh) ⬝ᵥ ((σ2⁻¹ • A) *ᵥ (β - bh))) / 2) := funext hpt
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (fun v : Fin K → ℝ =>
      Real.exp (-(v ⬝ᵥ ((σ2⁻¹ • A) *ᵥ v)) / 2)) bh, schwarz_gauss_integral hApd']
  have hL : 0 < schwarzLik X y σ2 bh := by unfold schwarzLik; positivity
  have hdA : 0 < A.det := hApd.det_pos
  have hdet1 : (σ2⁻¹ • A).det = (σ2⁻¹) ^ K * A.det := by
    rw [det_smul, Fintype.card_fin]
  have hdet2 : ((n : ℝ)⁻¹ • A).det = ((n : ℝ)⁻¹) ^ K * A.det := by
    rw [det_smul, Fintype.card_fin]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2pi : 0 < 2 * π := by positivity
  rw [hdet2, hdet1]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hL.ne' hC.ne',
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) hdA.ne', Real.log_pow, Real.log_inv,
    Real.log_mul (by positivity) hdA.ne', Real.log_pow, Real.log_inv,
    Real.log_mul h2pi.ne' hσ.ne']
  ring

/-- Hansen, Theorem 28.1: the remainder `−K log(2πσ²) + log det(n⁻¹X'X) − 2 log C` is `O(1)`:
along a sequence of designs with `det(n⁻¹Xₙ'Xₙ) → d > 0` it converges. -/
theorem theorem_28_1_normal_bounded (K : ℕ) {σ2 C d : ℝ} (hd : 0 < d) (D : ℕ → ℝ)
    (hD : Tendsto D atTop (𝓝 d)) :
    Tendsto (fun m => -(K * Real.log (2 * π * σ2)) + Real.log (D m) - 2 * Real.log C) atTop
      (𝓝 (-(K * Real.log (2 * π * σ2)) + Real.log d - 2 * Real.log C)) :=
  ((tendsto_const_nhds.add ((Real.continuousAt_log hd.ne').tendsto.comp hD)).sub
    tendsto_const_nhds)

end Hansen.ModelSelection
