/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.MaximumLikelihood
import HAYFiniteSampleOLS.NormalTheory
import HANLeastSquaresAlgebra.Residuals

/-!
# The normal regression model and its likelihood

Hansen, *Econometrics* (2022), §5.5, pp. 142–144: the normal regression model (5.1), its
likelihood and log-likelihood (5.2), the maximum likelihood estimator (5.3), the first-order
conditions (5.4)–(5.5), `β̂_mle = β̂_ols`, `σ̂²_mle = σ̂²`, and the maximised log-likelihood
(5.6). Exercise 5.4 is in `Exercises`.

As in Hayashi's Chapter 1 and Hansen's Chapter 4 projects, the model is stated conditionally on a
fixed regressor matrix `X` (`n × k`, `X'X` nonsingular): `Y = Xβ + e` with `e ~ N(0, Iₙσ²)`.
The log-likelihood is Hayashi's `logLik` (with `γ = σ²`), and the maximisation is Hayashi's
Proposition 1.5 (`prop_1_5`); this module adds the density-product form of `Lₙ` and the
statements in Hansen's notation.

Departure: the maximiser (5.3) exists only when the residual vector is nonzero; with a perfect fit
`ê = 0` the log-likelihood is unbounded above (`lik_unbounded_of_resid_zero`). Under the normal
regression model with `n > k` this happens with probability zero (`lik_resid_pos_ae`).
-/

namespace Hansen.NormalRegression

open Matrix MeasureTheory ProbabilityTheory WithLp Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Econometrics.MatrixAlgebra Econometrics.SamplingDistributions

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `SSE(β) = Σᵢ (Yᵢ − Xᵢ'β)²`. -/
theorem lik_ssr_sum (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) :
    ssr X y β = ∑ i, (y i - X i ⬝ᵥ β) ^ 2 := by
  simp only [ssr, dotProduct, Pi.sub_apply, mulVec, sq]

omit [DecidableEq k] in
/-- Hansen, p. 143: the conditional density of `(Y₁, …, Yₙ)` given `(X₁, …, Xₙ)` in the normal
regression model is the product of the `N(Xᵢ'β, σ²)` densities,
`∏ᵢ f(yᵢ | xᵢ) = (2πσ²)^{−n/2} exp(−(2σ²)⁻¹ Σᵢ (yᵢ − xᵢ'β)²) = Lₙ(β, σ²)`. -/
theorem lik_density_product (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    ∏ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i) =
      (2 * Real.pi * σ2) ^ (-(Fintype.card n : ℝ) / 2) *
        Real.exp (-(∑ i, (y i - X i ⬝ᵥ β) ^ 2) / (2 * σ2)) := by
  have hv : ((σ2.toNNReal : NNReal) : ℝ) = σ2 := Real.coe_toNNReal _ hσ.le
  have hc : 0 < 2 * Real.pi * σ2 := by positivity
  have hfac : ∀ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i) =
      (2 * Real.pi * σ2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(y i - X i ⬝ᵥ β) ^ 2 / (2 * σ2)) := by
    intro i
    rw [gaussianPDFReal, hv, Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le]
    ring_nf
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
  congr 1
  · congr 1
    ring
  · rw [← Finset.sum_div, Finset.sum_neg_distrib]

omit [DecidableEq k] in
/-- Hansen, (5.2), p. 143: the log-likelihood
`ℓₙ(β, σ²) = log Lₙ(β, σ²) = −(n/2) log(2πσ²) − (2σ²)⁻¹ Σᵢ (Yᵢ − Xᵢ'β)²`, which is Hayashi's
`logLik` with `γ = σ²`. -/
theorem eq_5_2 (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ) {σ2 : ℝ} (hσ : 0 < σ2) :
    Real.log (∏ i, gaussianPDFReal (X i ⬝ᵥ β) σ2.toNNReal (y i)) =
        -(Fintype.card n / 2) * Real.log (2 * Real.pi * σ2) -
          1 / (2 * σ2) * ∑ i, (y i - X i ⬝ᵥ β) ^ 2 ∧
      -(Fintype.card n / 2) * Real.log (2 * Real.pi * σ2) -
          1 / (2 * σ2) * ∑ i, (y i - X i ⬝ᵥ β) ^ 2 = logLik X y β σ2 := by
  have hc : 0 < 2 * Real.pi * σ2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lik_density_product X y β hσ, Real.log_mul (Real.rpow_pos_of_pos hc _).ne'
      (Real.exp_pos _).ne', Real.log_rpow hc, Real.log_exp]
    ring
  · rw [logLik, lik_ssr_sum, Real.log_mul (by positivity) hσ.ne']
    ring

/-- `σ̂² = ê'ê/n`. -/
theorem lik_sigmaHat2_eq (X : Matrix n k ℝ) (y : n → ℝ) :
    sigmaHat2 X y = olsResid X y ⬝ᵥ olsResid X y / Fintype.card n := by
  rw [sigmaHat2, inv_mul_eq_div]

/-- Hansen, (5.3), p. 143, with the conclusions of p. 143: if the residual vector is nonzero, the
log-likelihood is maximised over `β ∈ ℝᵏ`, `σ² > 0` at `(β̂_mle, σ̂²_mle) = (β̂_ols, σ̂²)`, and this
maximiser is unique; so `β̂_mle = β̂_ols = (X'X)⁻¹X'Y` and `σ̂²_mle = n⁻¹Σ êᵢ² = σ̂²` ((3.26)).
Corollary of Hayashi's `prop_1_5`. -/
theorem eq_5_3 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (∀ β σ2, 0 < σ2 → logLik X y β σ2 ≤ logLik X y (olsCoef X y) (sigmaHat2 X y)) ∧
      ∀ β σ2, 0 < σ2 → logLik X y β σ2 = logLik X y (olsCoef X y) (sigmaHat2 X y) →
        β = olsCoef X y ∧ σ2 = sigmaHat2 X y := by
  rw [lik_sigmaHat2_eq]
  exact prop_1_5 X hX y hS

/-- Hansen, (5.4)–(5.5), p. 143: the first-order conditions. At `(β̂, σ̂²)` the derivative of
`ℓₙ` in every direction `d` of `β` is `σ̂⁻² Σᵢ (Xᵢ'd)(Yᵢ − Xᵢ'β̂) = 0`, and the derivative in `σ²`
is `−n/(2σ̂²) + (2σ̂⁴)⁻¹ Σᵢ (Yᵢ − Xᵢ'β̂)² = 0` (Hayashi's `eq_1_5_13a`, `eq_1_5_13b`,
`review_1_5_5`). -/
theorem eq_5_4_5_5 [Nonempty n] (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) (d : k → ℝ) :
    HasDerivAt (fun t : ℝ => logLik X y (olsCoef X y + t • d) (sigmaHat2 X y)) 0 0 ∧
      HasDerivAt (fun g : ℝ => logLik X y (olsCoef X y) g) 0 (sigmaHat2 X y) := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < sigmaHat2 X y := by rw [lik_sigmaHat2_eq]; positivity
  obtain ⟨h1, h2⟩ := review_1_5_5 X hX y hS
  rw [← lik_sigmaHat2_eq] at h1 h2
  refine ⟨?_, ?_⟩
  · refine (eq_1_5_13a X y (olsCoef X y) d (sigmaHat2 X y)).congr_deriv ?_
    rw [show y - X *ᵥ olsCoef X y = olsResid X y from rfl, (eq_1_2_3 X hX y).2]
    simp
  · exact (eq_1_5_13b X y (olsCoef X y) hpos).congr_deriv h2

/-- Hansen, (5.6), p. 144: the maximised log-likelihood is
`ℓₙ(β̂_mle, σ̂²_mle) = −(n/2) log(2πσ̂²_mle) − n/2`. -/
theorem eq_5_6 [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ)
    (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    logLik X y (olsCoef X y) (sigmaHat2 X y) =
      -(Fintype.card n / 2) * Real.log (2 * Real.pi * sigmaHat2 X y) - Fintype.card n / 2 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < sigmaHat2 X y := by rw [lik_sigmaHat2_eq]; positivity
  rw [logLik, Real.log_mul (by positivity) hpos.ne', show ssr X y (olsCoef X y) =
    olsResid X y ⬝ᵥ olsResid X y from rfl, lik_sigmaHat2_eq]
  field_simp
  ring

omit [DecidableEq k] in
/-- Departure from (5.3): with a perfect fit (`ê = 0`, `SSE(β̂) = 0`) the log-likelihood is
unbounded above in `σ² > 0`, so no maximiser exists. -/
theorem lik_unbounded_of_resid_zero [Nonempty n] (X : Matrix n k ℝ) (y : n → ℝ) (β : k → ℝ)
    (h0 : ssr X y β = 0) (M : ℝ) : ∃ σ2, 0 < σ2 ∧ M < logLik X y β σ2 := by
  have hm : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set c := -(Fintype.card n / 2 : ℝ) * Real.log (2 * Real.pi)
  refine ⟨Real.exp (-(2 / Fintype.card n) * (|M| + |c| + 1)), Real.exp_pos _, ?_⟩
  rw [logLik, h0, Real.log_exp, zero_div, sub_zero]
  have : -(Fintype.card n / 2 : ℝ) * (-(2 / Fintype.card n) * (|M| + |c| + 1)) =
      |M| + |c| + 1 := by field_simp
  have hM := le_abs_self M
  have hc := neg_abs_le c
  change M < c - (Fintype.card n / 2 : ℝ) * (-(2 / Fintype.card n) * (|M| + |c| + 1))
  linarith

/-- In the normal regression model with `n > k`, the residual vector is nonzero almost surely
(`ê'ê/σ² ~ χ²_{n−k}` has no atom at zero), so the maximiser (5.3) exists almost surely. -/
theorem lik_resid_pos_ae [DecidableEq n] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ n}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix n n ℝ))) P) (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hnk : Fintype.card k < Fintype.card n) (β : k → ℝ) :
    ∀ᵐ ω ∂P, 0 < olsResid X (X *ᵥ β + ofLp (ε ω)) ⬝ᵥ olsResid X (X *ᵥ β + ofLp (ε ω)) := by
  have hpos := (normal_q_chiSq hσ hε X hX hnk β).ae_iff (p := fun x => 0 < x)
    (measurableSet_Ioi.mem)
  have hae := hpos.mpr (chisq_ae_pos _)
  filter_upwards [hae] with ω hω
  have h2 : 0 < σ ^ 2 := by positivity
  have := mul_pos hω h2
  rwa [div_mul_cancel₀ _ h2.ne'] at this

end Hansen.NormalRegression
