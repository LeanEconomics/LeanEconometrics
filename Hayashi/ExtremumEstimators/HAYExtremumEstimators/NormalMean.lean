/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYFiniteSampleOLS.MaximumLikelihood
import EMFExtremumEstimators.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Estimating the mean of a normal distribution (Hayashi, Example 7.1, pp. 449–450)

The data `w_1, …, w_n` are i.i.d. `N(μ, σ²)`, `θ = (μ, σ²)`, `Θ = ℝ × ℝ₊₊`.

* `eq_7_1_8` ((7.1.8)): `(1/n) Σ log f(w_t; μ, σ²) = −½log(2π) − ½log(σ²) − (1/n)Σ(w_t − μ)²/(2σ²)`,
  with `f` Mathlib's `gaussianPDFReal`.
* `example_7_1_ml`: the ML estimator of `(μ₀, σ₀²)` is `(w̄, (1/n)Σ(w_t − w̄)²)`, the unique
  maximiser of the average log likelihood (when the data are not all equal).
* `example_7_1_gmm`: the GMM estimator from `E(w_t − μ₀) = 0` ((7.1.7) with `μ(θ) = μ`, any
  weight `Ŵ > 0`) is the sample mean `w̄`, the unique maximiser of F6's `gmmObjective`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory ProbabilityTheory Finset Econometrics.ExtremumEstimators
open Hayashi.FiniteSampleOLS
open scoped NNReal

variable {Ω : Type*}

/-- The sample mean `w̄ = (1/n) Σ_{t<n} w_t`. -/
noncomputable def nmMean (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, W t ω

/-- The sum of squared deviations `Σ_{t<n} (w_t − w̄)²`. -/
noncomputable def nmSS (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, (W t ω - nmMean W n ω) ^ 2

/-- The normal log density `log f(w; μ, σ²)`, `θ = (μ, σ²)`. -/
noncomputable def nmLogF (w : ℝ) (θ : ℝ × ℝ) : ℝ :=
  Real.log (gaussianPDFReal θ.1 (Real.toNNReal θ.2) w)

/-- The log density of `N(μ, σ²)`: `−½log(2π) − ½log σ² − (w − μ)²/(2σ²)`. -/
theorem nm_logF_eq (w : ℝ) {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    nmLogF w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (w - θ.1) ^ 2 / (2 * θ.2) := by
  have hv : ((Real.toNNReal θ.2 : ℝ≥0) : ℝ) = θ.2 := Real.coe_toNNReal _ hσ.le
  have h2 : (0 : ℝ) < 2 * Real.pi * θ.2 := by positivity
  rw [nmLogF, gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt h2.le,
    Real.log_mul (by positivity) hσ.ne']
  ring

/-- **Hayashi, (7.1.8)**, p. 449: the average log likelihood of `(w_1, …, w_n)` is
`−½log(2π) − ½log(σ²) − (1/n) Σ (w_t − μ)²/(2σ²)`. -/
theorem eq_7_1_8 (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    mObjective nmLogF W n ω θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (n : ℝ)⁻¹ * ∑ t ∈ range n, (W t ω - θ.1) ^ 2 / (2 * θ.2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mObjective, nm_logF_eq _ hσ, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The variance decomposition `Σ(w_t − μ)² = Σ(w_t − w̄)² + n(w̄ − μ)²`. -/
theorem nm_ss_decomp (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) (μ : ℝ) :
    ∑ t ∈ range n, (W t ω - μ) ^ 2 = nmSS W n ω + n * (nmMean W n ω - μ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ t ∈ range n, W t ω = n * nmMean W n ω := by
    simp only [nmMean]
    field_simp
  simp only [nmSS, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const,
    card_range, nsmul_eq_mul]
  simp only [mul_assoc, ← mul_sum, hsum]
  ring

/-- **Hayashi, Example 7.1** (p. 450), ML: "the ML estimator of `μ₀` is the sample mean"; with
`Θ = ℝ × ℝ₊₊`, `n ≥ 1` and `S = Σ(w_t − w̄)² > 0`, `(w̄, S/n)` is the unique maximiser of the
average log likelihood (7.1.8) (Hayashi Ch 1's `ml_conc_max` for the variance). -/
theorem example_7_1_ml (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) (hS : 0 < nmSS W n ω) :
    IsMaxOn (mObjective nmLogF W n ω) {θ : ℝ × ℝ | 0 < θ.2}
        (nmMean W n ω, nmSS W n ω / n) ∧
      ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ =
        mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) →
        θ = (nmMean W n ω, nmSS W n ω / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ =
      (n : ℝ)⁻¹ * concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 := by
    intro θ hθ
    rw [eq_7_1_8 W hn ω hθ, ← sum_div, nm_ss_decomp W hn ω θ.1, concLogLik]
    field_simp
  have hv : 0 < nmSS W n ω / n := div_pos hS hn'
  have hQ0 : mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) =
      (n : ℝ)⁻¹ * concLogLik n (nmSS W n ω) (nmSS W n ω / n) := by
    rw [hQ _ hv]
    simp
  have hmax : ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ ≤
      mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) := by
    intro θ hθ
    rw [hQ θ hθ, hQ0]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn'.le)
    calc concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2
        ≤ concLogLik n (nmSS W n ω) θ.2 := by
          simp only [concLogLik]
          have : 0 ≤ n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) := by positivity
          rw [add_div]
          linarith
      _ ≤ concLogLik n (nmSS W n ω) (nmSS W n ω / n) := (ml_conc_max hn' hS hθ).1
  refine ⟨fun θ hθ => hmax θ hθ, fun θ hθ he => ?_⟩
  rw [hQ θ hθ, hQ0] at he
  have he' := mul_left_cancel₀ (inv_ne_zero hn'.ne') he
  have h1 : concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 ≤
      concLogLik n (nmSS W n ω) θ.2 := by
    simp only [concLogLik]
    have : 0 ≤ n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) := by positivity
    rw [add_div]
    linarith
  have h2 := (ml_conc_max hn' hS hθ).1
  have hc : concLogLik n (nmSS W n ω) θ.2 = concLogLik n (nmSS W n ω) (nmSS W n ω / n) := by
    linarith
  have hσ := (ml_conc_max hn' hS hθ).2 hc
  have hμ : (nmMean W n ω - θ.1) ^ 2 = 0 := by
    have : concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 =
        concLogLik n (nmSS W n ω) θ.2 := by linarith
    simp only [concLogLik, add_div] at this
    have h3 : n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) = 0 := by linarith
    rcases div_eq_zero_iff.1 h3 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hn'.ne'
    · exact absurd h (by positivity)
  exact Prod.ext (by nlinarith [sq_nonneg (nmMean W n ω - θ.1)]) hσ

/-- Hayashi, (7.1.7), p. 449: the moment function `g(w; μ) = w − μ` for the mean. -/
def nmG (w : ℝ) (μ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => w - μ 0

/-- **Hayashi, Example 7.1** (p. 450), GMM: with the moment function `g(w; μ) = w − μ`
(`E(w_t − μ₀) = 0`, (7.1.7)) and any weight `Ŵ > 0`, the GMM objective `−½ Ŵ (w̄ − μ)²` is
uniquely maximised at the sample mean `w̄`. -/
theorem example_7_1_gmm (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (Wh : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ) (hW : 0 < Wh n ω 0 0) :
    IsMaxOn (gmmObjective W nmG Wh n ω) Set.univ
        (fun _ => nmMean W n ω) ∧
      ∀ μ : Fin 1 → ℝ, gmmObjective W nmG Wh n ω μ =
        gmmObjective W nmG Wh n ω (fun _ => nmMean W n ω) →
        μ = fun _ => nmMean W n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hQ : ∀ μ : Fin 1 → ℝ, gmmObjective W nmG Wh n ω μ =
      -(1 / 2) * Wh n ω 0 0 * (nmMean W n ω - μ 0) ^ 2 := by
    intro μ
    simp only [gmmObjective, nmG, Miao.StructuralEstimation.gm_quadForm,
      Miao.StructuralEstimation.gm_sampleMoment, Fin.sum_univ_one, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, nmMean]
    field_simp
  refine ⟨fun μ _ => ?_, fun μ he => ?_⟩
  · simp only [Set.mem_ofPred_eq, hQ, sub_self]
    nlinarith [sq_nonneg (nmMean W n ω - μ 0)]
  · rw [hQ, hQ, sub_self] at he
    have h : (nmMean W n ω - μ 0) ^ 2 = 0 := by
      have : Wh n ω 0 0 * (nmMean W n ω - μ 0) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hW.ne'
    funext i
    rw [Subsingleton.elim i 0]
    nlinarith [sq_nonneg (nmMean W n ω - μ 0)]

end Hayashi.ExtremumEstimators
