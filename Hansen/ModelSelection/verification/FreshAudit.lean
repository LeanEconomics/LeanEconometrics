import EMFSamplingDistributions.MillsRatio
import EMFSamplingDistributions.TruncatedNormal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Powerset
import HAYFiniteSampleOLS.Algebra
import EMFMatrixAlgebra.Decompositions
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import HAYFiniteSampleOLS.Moments
import EMFExtremumEstimators.Identification
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import EMFMatrixAlgebra.Idempotent
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import HANLeastSquaresRegression.Moments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EMFAsymptotics.CDF
import EMFAsymptotics.StochasticOrder
import EMFSamplingDistributions.CriticalValues
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import EMFSamplingDistributions.SteinLemma
import EMFSamplingDistributions.Noncentral
import Mathlib.MeasureTheory.Integral.Layercake
import EMFInequalities.Symmetrization
import EMFInequalities.WhittleQuadratic
import EMFInequalities.Rosenthal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exponential
import HANMultipleChoice.Logit
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import HAYFiniteSampleOLS.Restricted
import HANLeastSquaresAlgebra.Partitioned
import EMFSamplingDistributions.NoncentralMixture
import EMFMatrixAlgebra.Eigen
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Selection criteria and their algebra (Hansen, §§28.2–28.4, 28.10–28.11, 28.15)

Hansen, *Econometrics* (2022), §28.2, pp. 871–872 ((28.3)–(28.7)), §28.3, pp. 872–873 (Bayes
selection), §28.4, p. 875 (`log n > 2` iff `n ≥ 8`), §28.10, pp. 881–882 (Shibata, FPE, GCV),
§28.11, p. 882 (relation with likelihood ratio testing) and §28.15, pp. 889–890 (best subset and
stepwise regression).

Proved:
* the criteria (28.3)–(28.7) and the identity "regression BIC/AIC = likelihood BIC/AIC at the
  normal maximised log likelihood" (`crit_bic_normal`, `crit_aic_normal`);
* Bayes selection with equal prior probabilities picks the model with the larger marginal
  likelihood, equivalently the smaller `−2 log p(Y)` (`crit_bayes_post_sum`,
  `crit_bayes_select`);
* `2 < log n ↔ n ≥ 8` for natural `n` (`crit_two_lt_log_iff`), so the BIC penalty exceeds the
  AIC penalty exactly from `n = 8` on (`crit_bic_penalty_gt`);
* §28.11: AIC selects the smaller of two nested models iff `LR < 2r`, iff `F < 2`; for one
  coefficient iff `|t| < √2` (`crit_aic_lr`, `crit_aic_F`, `crit_aic_t`), and BIC iff
  `LR < r log n` (`crit_bic_lr`); `1.41 < √2 < 1.42` (`crit_sqrt_two_bounds`);
* the AIC significance level for one coefficient is `2(1 − Φ(√2))`, which lies in
  `(0.14, 0.21)` (`crit_aic_pvalue_bounds`): the printed `p = 0.32` (p. 890, the `pr(.32)`
  and `pe(.32)` options) is wrong (`crit_aic_pvalue_ne_printed`; corrections);
* §28.15: there are `2^K` subset models, `2^10 = 1024`, `2^20 ≥ 10⁶`, `2^40 > 10¹²`
  (`crit_card_subsets`, `crit_subset_counts`);
* §28.10: with `x = K/n < 1`, Shibata `σ̂²(1 + 2x)` ≤ FPE `σ̂²(1 + x)/(1 − x)` ≤ `n·GCV`
  `= σ̂²/(1 − x)²`, the gap being `σ̂²x²(3 − 2x)/(1 − x)²` (`crit_shibata_fpe_gcv`,
  `crit_gcv_sub_shibata`), and `2Kn/(n + 2K) ≤ n log(1 + 2K/n) ≤ 2K`, so
  `n log Shibata = n log σ̂² + 2K + O(K²/n)` (`crit_log_shibata`).
-/

namespace Hansen.ModelSelection

open Real Econometrics.SamplingDistributions

/-- Hansen, (28.3), p. 871: the regression BIC `n + n log(2πσ̂²) + K log n`. -/
noncomputable def bicReg (n : ℕ) (s2 : ℝ) (K : ℕ) : ℝ :=
  n + n * Real.log (2 * Real.pi * s2) + K * Real.log n

/-- Hansen, (28.4), p. 871: the regression AIC `n + n log(2πσ̂²) + 2K`. -/
noncomputable def aicReg (n : ℕ) (s2 : ℝ) (K : ℕ) : ℝ :=
  n + n * Real.log (2 * Real.pi * s2) + 2 * K

/-- Hansen, (28.6), p. 872: the likelihood BIC `−2ℓₙ(θ̂) + K log n`. -/
noncomputable def bicLik (ell : ℝ) (K n : ℕ) : ℝ := -2 * ell + K * Real.log n

/-- Hansen, (28.7), p. 872: the likelihood AIC `−2ℓₙ(θ̂) + 2K`. -/
noncomputable def aicLik (ell : ℝ) (K : ℕ) : ℝ := -2 * ell + 2 * K

/-- Hansen, p. 873: with the normal maximised log likelihood
`ℓₙ(θ̂) = −(n/2)(log(2πσ̂²) + 1)` ((5.6)), the likelihood BIC (28.6) is the regression BIC
(28.3). -/
theorem crit_bic_normal (n K : ℕ) (s2 : ℝ) :
    bicLik (-(n / 2 : ℝ) * (Real.log (2 * Real.pi * s2) + 1)) K n = bicReg n s2 K := by
  unfold bicLik bicReg; ring

/-- Hansen, p. 875: the likelihood AIC (28.7) at the normal maximised log likelihood is the
regression AIC (28.4). -/
theorem crit_aic_normal (n K : ℕ) (s2 : ℝ) :
    aicLik (-(n / 2 : ℝ) * (Real.log (2 * Real.pi * s2) + 1)) K = aicReg n s2 K := by
  unfold aicLik aicReg; ring

/-- Hansen, §28.3, p. 873: with equal prior probabilities the posterior model probabilities
`P[M₁ | Y] = p₁/(p₁ + p₂)`, `P[M₂ | Y] = p₂/(p₁ + p₂)` sum to one. -/
theorem crit_bayes_post_sum {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) :
    p₁ / (p₁ + p₂) + p₂ / (p₁ + p₂) = 1 := by
  field_simp

/-- Hansen, §28.3, p. 873: Bayes selection picks `M₁` (higher posterior probability) iff
`p₁(Y) > p₂(Y)`, iff `−2 log p₁(Y) < −2 log p₂(Y)`. -/
theorem crit_bayes_select {p₁ p₂ : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) :
    (p₂ / (p₁ + p₂) < p₁ / (p₁ + p₂) ↔ p₂ < p₁) ∧
      (p₂ < p₁ ↔ -2 * Real.log p₁ < -2 * Real.log p₂) := by
  have hs : 0 < p₁ + p₂ := by linarith
  refine ⟨div_lt_div_iff_of_pos_right hs, ?_⟩
  constructor
  · intro h; have := Real.log_lt_log h₂ h; linarith
  · intro h
    have h' : Real.log p₂ < Real.log p₁ := by linarith
    exact (Real.log_lt_log_iff h₂ h₁).1 h'

/-- `7 < e² < 8`. -/
theorem crit_exp_two_bounds : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  rw [h2]
  constructor <;> nlinarith

/-- Hansen, p. 875: "`2 < log(n)` if `n ≥ 8`" — and only then: for a natural number `n`,
`2 < log n ↔ 8 ≤ n`. -/
theorem crit_two_lt_log_iff (n : ℕ) : 2 < Real.log n ↔ 8 ≤ n := by
  obtain ⟨h7, h8⟩ := crit_exp_two_bounds
  constructor
  · intro h
    have hn : (0 : ℝ) < n := by
      by_contra hc
      have : (n : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg n)
      rw [this, Real.log_zero] at h; linarith
    have : Real.exp 2 < n := by
      rw [← Real.exp_log hn]; exact Real.exp_lt_exp.2 h
    have : (7 : ℝ) < n := by linarith
    exact_mod_cast (show 7 < n by exact_mod_cast this)
  · intro h
    have hn : (8 : ℝ) ≤ n := by exact_mod_cast h
    have : Real.exp 2 < n := by linarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) this

/-- Hansen, p. 875: the BIC penalty `K log n` exceeds the AIC penalty `2K` (for `K ≥ 1`) exactly
when `n ≥ 8`. -/
theorem crit_bic_penalty_gt (n K : ℕ) (hK : 0 < K) :
    2 * (K : ℝ) < K * Real.log n ↔ 8 ≤ n := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← crit_two_lt_log_iff, mul_comm (2 : ℝ)]
  exact mul_lt_mul_iff_of_pos_left hK'

/-- Hansen, §28.11, p. 882: for nested models with log likelihoods `ℓ₁ = ℓ₁ₙ(θ̂₁)`,
`ℓ₂ = ℓ₂ₙ(θ̂₂)` and `K₁ < K₂` parameters, AIC selects `M₁` (`AIC(K₁) < AIC(K₂)`) iff
`LR = 2(ℓ₂ − ℓ₁) < 2r`, `r = K₂ − K₁`. -/
theorem crit_aic_lr (ell₁ ell₂ : ℝ) (K₁ K₂ : ℕ) :
    aicLik ell₁ K₁ < aicLik ell₂ K₂ ↔ 2 * (ell₂ - ell₁) < 2 * ((K₂ : ℝ) - K₁) := by
  unfold aicLik; constructor <;> intro h <;> linarith

/-- Hansen, §28.11, p. 882: in `F` form (`F = LR/r`, `r > 0`) AIC selects the restricted model
iff `F < 2`. -/
theorem crit_aic_F {LR r : ℝ} (hr : 0 < r) : LR < 2 * r ↔ LR / r < 2 := by
  rw [div_lt_iff₀ hr]

/-- Hansen, §28.11, p. 882: for one coefficient (`r = 1`, `LR = t²`) AIC selects the larger
model iff `LR > 2`, iff `|t| > √2`. -/
theorem crit_aic_t (t : ℝ) : 2 < t ^ 2 ↔ √2 < |t| := by
  rw [← Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs]

/-- Hansen, p. 882: "the t-ratio exceeds 1.41": `1.41 < √2 < 1.42`. -/
theorem crit_sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Hansen, §28.11, p. 882: BIC selects `M₁` iff `LR < r log n`. -/
theorem crit_bic_lr (ell₁ ell₂ : ℝ) (K₁ K₂ n : ℕ) :
    bicLik ell₁ K₁ n < bicLik ell₂ K₂ n ↔
      2 * (ell₂ - ell₁) < ((K₂ : ℝ) - K₁) * Real.log n := by
  unfold bicLik; constructor <;> intro h <;> linarith

/-- The value `φ(√2) = e⁻¹/√(2π)`. -/
theorem crit_pdf_sqrt_two : normPDF √2 = Real.exp (-1) / √(2 * Real.pi) := by
  rw [ncdf_pdf_eq, Real.sq_sqrt (by norm_num), show -(2 : ℝ) / 2 = -1 by norm_num]
  ring

/-- Hansen, §28.15, p. 890 (corrected): AIC adds a single coefficient iff `|t| > √2`
(`crit_aic_t`), i.e. at the significance level `p = P[|Z| > √2] = 2(1 − Φ(√2))`, and
`0.14 < 2(1 − Φ(√2)) < 0.21` (the value is `0.157`). The bounds are the Mills-ratio bounds
`v < φ(v)/(1 − Φ(v)) ≤ (v + √(v² + 4))/2` of F3 at `v = √2`. -/
theorem crit_aic_pvalue_bounds :
    0.14 < 2 * (1 - normCDF √2) ∧ 2 * (1 - normCDF √2) < 0.21 := by
  have hQ : 0 < 1 - normCDF √2 := by linarith [ncdf_lt_one √2]
  have hup := tn_millsUpper_gt √2
  have hlo := mills_upper_le √2
  rw [millsUpper, crit_pdf_sqrt_two] at hup hlo
  rw [lt_div_iff₀ hQ] at hup
  rw [div_le_iff₀ hQ] at hlo
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hem : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d4
  have hs2 : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq6 : √((√2) ^ 2 + 4) < 2.4495 := by
    rw [Real.sq_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2pi1 : (2.5066 : ℝ) < √(2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hs2pi2 : √(2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hpos : 0 < √(2 * Real.pi) := by positivity
  have he_lo : (0.3678 : ℝ) < Real.exp (-1) := by
    rw [hem, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; norm_num; linarith
  have he_hi : Real.exp (-1) < 0.3679 := by
    rw [hem, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
  set q := 1 - normCDF √2
  set e := Real.exp (-1)
  set s := √(2 * Real.pi)
  have hphi_hi : e / s < 0.1468 := by rw [div_lt_iff₀ hpos]; nlinarith
  have hphi_lo : 0.1467 < e / s := by rw [lt_div_iff₀ hpos]; nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Hansen, §28.15, p. 890: the printed claim that AIC stepwise selection is
`stepwise, pr(.32)` (significance level `p = 0.32`) is false: the AIC level `2(1 − Φ(√2))` is
below `0.21` (0.32 is the level of the `|t| > 1` rule). -/
theorem crit_aic_pvalue_ne_printed : 2 * (1 - normCDF √2) ≠ 0.32 := by
  have := crit_aic_pvalue_bounds.2
  intro h; rw [h] at this; norm_num at this

/-- Hansen, §28.15, p. 889: with `K` potential regressors there are `M = 2^K` subset models. -/
theorem crit_card_subsets (K : ℕ) : Fintype.card (Finset (Fin K)) = 2 ^ K := by
  simp [Fintype.card_finset]

/-- Hansen, p. 889: `K = 10` gives `M = 1024`, `K = 20` gives `M ≥ 1,000,000`, and `K = 40`
gives more than one trillion subsets. -/
theorem crit_subset_counts :
    Fintype.card (Finset (Fin 10)) = 1024 ∧ 1000000 ≤ Fintype.card (Finset (Fin 20)) ∧
      10 ^ 12 < Fintype.card (Finset (Fin 40)) := by
  simp only [crit_card_subsets]; norm_num

/-- Hansen, §28.10, pp. 881–882: with `x = K/n ∈ [0, 1)` and `σ̂² ≥ 0`, Shibata
`σ̂²(1 + 2x)` ≤ FPE `σ̂²(1 + x)/(1 − x)` ≤ `n·GCV = σ̂²/(1 − x)²`. -/
theorem crit_shibata_fpe_gcv {s2 x : ℝ} (hs : 0 ≤ s2) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    s2 * (1 + 2 * x) ≤ s2 * ((1 + x) / (1 - x)) ∧
      s2 * ((1 + x) / (1 - x)) ≤ s2 / (1 - x) ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  constructor
  · apply mul_le_mul_of_nonneg_left _ hs
    rw [le_div_iff₀ h1]; nlinarith
  · have h2 : (1 + x) / (1 - x) ≤ 1 / (1 - x) ^ 2 := by
      rw [div_le_div_iff₀ h1 (pow_pos h1 2)]; nlinarith [mul_nonneg h1.le (mul_nonneg hx0 hx0)]
    calc s2 * ((1 + x) / (1 - x)) ≤ s2 * (1 / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left h2 hs
      _ = s2 / (1 - x) ^ 2 := by ring

/-- Hansen, §28.10, p. 881: the GCV/Shibata gap is second order in `x = K/n`:
`σ̂²/(1 − x)² − σ̂²(1 + 2x) = σ̂²x²(3 − 2x)/(1 − x)²`. -/
theorem crit_gcv_sub_shibata (s2 : ℝ) {x : ℝ} (hx1 : x < 1) :
    s2 / (1 - x) ^ 2 - s2 * (1 + 2 * x) = s2 * x ^ 2 * (3 - 2 * x) / (1 - x) ^ 2 := by
  have h1 : (1 - x) ≠ 0 := by linarith
  field_simp
  ring

/-- Hansen, §28.10, p. 881: `n log Shibata = n log σ̂² + n log(1 + 2K/n)` with
`2Kn/(n + 2K) ≤ n log(1 + 2K/n) ≤ 2K`, so `n log Shibata = AIC + O(K²/n)`. -/
theorem crit_log_shibata {n K s2 : ℝ} (hn : 0 < n) (hK : 0 ≤ K) (hs : 0 < s2) :
    n * Real.log (s2 * (1 + 2 * K / n)) = n * Real.log s2 + n * Real.log (1 + 2 * K / n) ∧
      2 * K * n / (n + 2 * K) ≤ n * Real.log (1 + 2 * K / n) ∧
        n * Real.log (1 + 2 * K / n) ≤ 2 * K := by
  have hy : 0 ≤ 2 * K / n := by positivity
  have h1 : 0 < 1 + 2 * K / n := by linarith
  refine ⟨by rw [Real.log_mul hs.ne' h1.ne', mul_add], ?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
    rw [Real.log_inv] at h
    have e : (1 + 2 * K / n)⁻¹ - 1 = -(2 * K / (n + 2 * K)) := by
      field_simp; ring
    rw [e] at h
    have : 2 * K / (n + 2 * K) ≤ Real.log (1 + 2 * K / n) := by linarith
    calc 2 * K * n / (n + 2 * K) = n * (2 * K / (n + 2 * K)) := by ring
      _ ≤ n * Real.log (1 + 2 * K / n) := mul_le_mul_of_nonneg_left this hn.le
  · have h := Real.log_le_sub_one_of_pos h1
    calc n * Real.log (1 + 2 * K / n) ≤ n * (1 + 2 * K / n - 1) :=
          mul_le_mul_of_nonneg_left h hn.le
      _ = 2 * K := by field_simp; ring

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Weighted mean squared error, the selection rule `W > 2K` and linear shrinkage

Hansen, *Econometrics* (2022), §28.2, p. 871 ((28.1)–(28.2), the rule "use `θ̂` if `W > 2K`"),
§28.19, pp. 895–896 ((28.21)–(28.25), Theorem 28.11) and Exercises 28.1, 28.6 and 28.7 (p. 920).

**Setting.** "`θ̂ ~ (θ, V)`" (an estimator with expectation `θ` and covariance matrix `V`) is
`θ̂ = θ + u` with `u` an error vector satisfying Hayashi's `ErrorMoments k P u 1 V` (finite
second moments, mean zero, `var u = V`, `V` positive definite); no distributional assumption is
made. The weighted mean squared error is `wmse θ̃ = E[(θ̃ − θ)'W(θ̃ − θ)]` (`wmse`).

Proved:
* the moment identity `E[(a + cu)'A(a + cu)] = a'Aa + c²tr(AV)` (`wmse_affine_mean`), from
  Hayashi's `moments_quadForm`;
* (28.1) `wmse θ̂ = K` and, for any weight, `tr(WV)` (`eq_28_1`, `wmse_unbiased`); (28.2)
  `wmse 0 = θ'V⁻¹θ = λ` (`eq_28_2`); `E[λ̂] = λ + K` for `λ̂ = θ̂'V⁻¹θ̂` and the unbiased
  `λ̃ = λ̂ − K` (`wmse_lamHat_mean`, Exercise 28.7); the rule `λ̃ > K ↔ W > 2K`
  (`wmse_rule`);
* for `θ̃ = (1 − w)θ̂`: the bias (28.21), variance (28.22) and WMSE (28.23)
  `K(1 − w)² + w²λ` (`eq_28_21`, `eq_28_22`, `eq_28_23`);
* **Theorem 28.11**: `wmse θ̃ < wmse θ̂` iff `0 < w < 2K/(K + λ)`, the minimiser
  `w₀ = K/(K + λ)` and the minimum `Kλ/(K + λ)` (`theorem_28_11`, from the real-variable
  facts `wmse_shrink_lt_iff`, `wmse_shrink_min`); for `λ = K` the minimum is `K/2`;
* the Stein-rule weight (28.24) and estimator (28.25) (`steinWeight`, `steinRule`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The weighted mean squared error `wmse θ̃ = E[(θ̃ − θ)'W(θ̃ − θ)]` (Hansen, p. 871). -/
noncomputable def wmse (P : Measure Ω) (θt : Ω → k → ℝ) (θ : k → ℝ) (W : Matrix k k ℝ) : ℝ :=
  ∫ ω, (θt ω - θ) ⬝ᵥ (W *ᵥ (θt ω - θ)) ∂P

/-- The noncentrality `λ = θ'V⁻¹θ` (Hansen, (28.2), p. 871). -/
noncomputable def wmseLam (V : Matrix k k ℝ) (θ : k → ℝ) : ℝ := θ ⬝ᵥ (V⁻¹ *ᵥ θ)

/-- `λ = θ'V⁻¹θ ≥ 0` for `V > 0`. -/
theorem wmse_lam_nonneg {V : Matrix k k ℝ} (hV : V.PosDef) (θ : k → ℝ) : 0 ≤ wmseLam V θ := by
  have := hV.inv.posSemidef.dotProduct_mulVec_nonneg θ
  simpa [wmseLam] using this

omit [DecidableEq k] in
/-- A mean-zero error is centred along every direction: `E[b'u] = 0`. -/
theorem wmse_lin_mean {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (b : k → ℝ) : ∫ ω, b ⬝ᵥ u ω ∂P = 0 := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => ((hu.memLp i).integrable one_le_two).const_mul (b i)]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hu.mean_zero i, mul_zero]

omit [IsProbabilityMeasure P] [DecidableEq k] in
/-- `u'Au` is integrable when `u` has finite second moments. -/
theorem wmse_integrable_quad {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (A : Matrix k k ℝ) :
    Integrable (fun ω => u ω ⬝ᵥ (A *ᵥ u ω)) P := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  simpa [mul_left_comm] using ((hu.memLp i).integrable_mul (hu.memLp j)).const_mul (A i j)

omit [DecidableEq k] in
/-- `b'u` is integrable. -/
theorem wmse_integrable_lin {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (b : k → ℝ) : Integrable (fun ω => b ⬝ᵥ u ω) P := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ => ((hu.memLp i).integrable one_le_two).const_mul (b i)

omit [DecidableEq k] in
/-- The moment identity behind (28.1), (28.2) and (28.23):
`E[(a + cu)'A(a + cu)] = a'Aa + c²σ²tr(AV)` for a mean-zero `u` with `var u = σ²V`. -/
theorem wmse_affine_mean {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (a : k → ℝ) (c : ℝ) (A : Matrix k k ℝ) :
    ∫ ω, (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω)) ∂P =
      a ⬝ᵥ (A *ᵥ a) + c ^ 2 * (σ2 * (A * V).trace) := by
  have hpt : ∀ ω, (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω)) =
      a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω) + c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω)) := by
    intro ω
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec a A (u ω), dotProduct_comm (u ω) (A *ᵥ a)]
    ring
  simp_rw [hpt]
  have i1 : Integrable (fun ω => c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω)) P :=
    (wmse_integrable_lin hu (a ᵥ* A + A *ᵥ a)).const_mul c
  have i2 : Integrable (fun ω => c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω))) P :=
    (wmse_integrable_quad hu A).const_mul (c ^ 2)
  have i0 : Integrable (fun ω => a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω)) P :=
    (integrable_const _).add i1
  rw [integral_add i0 i2, integral_add (integrable_const _) i1,
    integral_const, integral_const_mul, integral_const_mul, wmse_lin_mean hu,
    moments_quadForm hu A]
  simp

omit [DecidableEq k] in
/-- `(a + cu)'A(a + cu)` is integrable. -/
theorem wmse_affine_integrable {u : Ω → k → ℝ} {σ2 : ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u σ2 V) (a : k → ℝ) (c : ℝ) (A : Matrix k k ℝ) :
    Integrable (fun ω => (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω))) P := by
  have hpt : (fun ω => (a + c • u ω) ⬝ᵥ (A *ᵥ (a + c • u ω))) = fun ω =>
      a ⬝ᵥ (A *ᵥ a) + c * ((a ᵥ* A + A *ᵥ a) ⬝ᵥ u ω) + c ^ 2 * (u ω ⬝ᵥ (A *ᵥ u ω)) := by
    funext ω
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec a A (u ω), dotProduct_comm (u ω) (A *ᵥ a)]
    ring
  rw [hpt]
  exact ((integrable_const _).add ((wmse_integrable_lin hu _).const_mul c)).add
    ((wmse_integrable_quad hu A).const_mul (c ^ 2))

omit [DecidableEq k] in
/-- `wmse θ̂ = tr(WV)` for the unbiased `θ̂ = θ + u` (Hansen, p. 871). -/
theorem wmse_unbiased {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (W : Matrix k k ℝ) : wmse P (fun ω => θ + u ω) θ W = (W * V).trace := by
  have h := wmse_affine_mean hu 0 1 W
  simp only [zero_add, one_smul, zero_dotProduct, one_pow, one_mul] at h
  simp only [wmse, add_sub_cancel_left, h]

/-- **(28.1)** (Hansen, p. 871): with `W = V⁻¹`, `wmse θ̂ = K`. -/
theorem eq_28_1 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) : wmse P (fun ω => θ + u ω) θ V⁻¹ = Fintype.card k := by
  rw [wmse_unbiased hu, nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one]

/-- **(28.2)** (Hansen, p. 871): `wmse` of the estimator `θ̃ = 0` is `θ'V⁻¹θ = λ`. -/
theorem eq_28_2 (θ : k → ℝ) (V : Matrix k k ℝ) :
    wmse P (fun _ => (0 : k → ℝ)) θ V⁻¹ = wmseLam V θ := by
  simp [wmse, wmseLam, integral_const, mulVec_neg]

/-- Hansen, p. 871, and **Exercise 28.7** (p. 920): `E[λ̂] = E[θ̂'V⁻¹θ̂] = λ + K`, so
`λ̃ = λ̂ − K` is unbiased for `λ`. -/
theorem wmse_lamHat_mean {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) :
    ∫ ω, (θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) ∂P = wmseLam V θ + Fintype.card k ∧
      ∫ ω, ((θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) - Fintype.card k) ∂P = wmseLam V θ := by
  have h := wmse_affine_mean hu θ 1 V⁻¹
  simp only [one_smul, one_pow, one_mul] at h
  rw [nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one] at h
  refine ⟨h, ?_⟩
  have hi : Integrable (fun ω => (θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω))) P := by
    simpa using wmse_affine_integrable hu θ 1 V⁻¹
  rw [integral_sub hi (integrable_const _), h, integral_const]
  simp [wmseLam]

/-- Hansen, p. 871: the feasible rule. With `W = θ̂'V⁻¹θ̂` (the Wald statistic) and the unbiased
`λ̃ = W − K`, "select `θ̂` when `λ̃ > K`" is "select `θ̂` when `W > 2K`". -/
theorem wmse_rule (W K : ℝ) : K < W - K ↔ 2 * K < W := by
  constructor <;> intro h <;> linarith

omit [Fintype k] [DecidableEq k] in
/-- **(28.21)** (Hansen, p. 895): `θ̃ = (1 − w)θ̂` has bias `E θ̃ − θ = −wθ`. -/
theorem eq_28_21 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    meanVec P (fun ω => (1 - w) • (θ + u ω)) - θ = -(w • θ) := by
  ext i
  simp only [meanVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.neg_apply]
  rw [integral_const_mul, integral_add (integrable_const _)
    ((hu.memLp i).integrable one_le_two), integral_const, hu.mean_zero i]
  simp; ring

/-- **(28.22)** (Hansen, p. 895): `var θ̃ = (1 − w)²V`. -/
theorem eq_28_22 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    varMat P (fun ω => (1 - w) • (θ + u ω)) =
        ((1 - w) • (1 : Matrix k k ℝ)) * V * ((1 - w) • (1 : Matrix k k ℝ))ᵀ ∧
      varMat P (fun ω => (1 - w) • (θ + u ω)) = (1 - w) ^ 2 • V := by
  have h := moments_varMat_affine hu.memLp ((1 - w) • θ) ((1 - w) • (1 : Matrix k k ℝ))
  have e : (fun ω => (1 - w) • (θ + u ω)) =
      fun ω => (1 - w) • θ + ((1 - w) • (1 : Matrix k k ℝ)) *ᵥ u ω := by
    funext ω; rw [smul_mulVec, one_mulVec, smul_add]
  rw [e, h, hu.var_eq, one_smul]
  refine ⟨rfl, ?_⟩
  simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  congr 1; ring

/-- **(28.23)** (Hansen, p. 895): `wmse θ̃ = K(1 − w)² + w²λ` for `θ̃ = (1 − w)θ̂`, `W = V⁻¹`. -/
theorem eq_28_23 {u : Ω → k → ℝ} {V : Matrix k k ℝ} (hu : ErrorMoments k P u 1 V)
    (θ : k → ℝ) (w : ℝ) :
    wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ =
      Fintype.card k * (1 - w) ^ 2 + w ^ 2 * wmseLam V θ := by
  have h := wmse_affine_mean hu (-(w • θ)) (1 - w) V⁻¹
  rw [nonsing_inv_mul _ (hu.posDef.isUnit.map detMonoidHom), trace_one] at h
  have e : ∀ ω, (1 - w) • (θ + u ω) - θ = -(w • θ) + (1 - w) • u ω := by
    intro ω; rw [smul_add, sub_smul, one_smul]; abel
  simp only [wmse, e, h, wmseLam, neg_dotProduct, mulVec_neg, dotProduct_neg,
    mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The real-variable content of Theorem 28.11.1: for `K > 0`, `λ ≥ 0`,
`K(1 − w)² + w²λ < K` iff `0 < w < 2K/(K + λ)`. -/
theorem wmse_shrink_lt_iff {K lam : ℝ} (hK : 0 < K) (hl : 0 ≤ lam) (w : ℝ) :
    K * (1 - w) ^ 2 + w ^ 2 * lam < K ↔ 0 < w ∧ w < 2 * K / (K + lam) := by
  have hKl : 0 < K + lam := by linarith
  have e : K * (1 - w) ^ 2 + w ^ 2 * lam - K = w * (w * (K + lam) - 2 * K) := by ring
  rw [lt_div_iff₀ hKl, ← sub_neg, e]
  constructor
  · intro h
    rcases lt_trichotomy w 0 with hw | hw | hw
    · have : w * (K + lam) - 2 * K < 0 := by nlinarith
      nlinarith
    · rw [hw] at h; simp at h
    · refine ⟨hw, ?_⟩
      by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨h0, h1⟩
    exact mul_neg_of_pos_of_neg h0 (by linarith)

/-- The real-variable content of Theorem 28.11.2–3: `w₀ = K/(K + λ)` minimises
`K(1 − w)² + w²λ`, with minimum `Kλ/(K + λ)`. -/
theorem wmse_shrink_min {K lam : ℝ} (hK : 0 < K) (hl : 0 ≤ lam) :
    (∀ w, K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam ≤
      K * (1 - w) ^ 2 + w ^ 2 * lam) ∧
      K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam = K * lam / (K + lam) := by
  have hKl : 0 < K + lam := by linarith
  have hval : K * (1 - K / (K + lam)) ^ 2 + (K / (K + lam)) ^ 2 * lam = K * lam / (K + lam) := by
    field_simp; ring
  refine ⟨fun w => ?_, hval⟩
  rw [hval]
  have e : K * (1 - w) ^ 2 + w ^ 2 * lam - K * lam / (K + lam) =
      (K + lam) * (w - K / (K + lam)) ^ 2 := by field_simp; ring
  nlinarith [sq_nonneg (w - K / (K + lam))]

/-- **Theorem 28.11** (Hansen, p. 896; Exercise 28.6): if `θ̂ ~ (θ, V)` and `θ̃ = (1 − w)θ̂`
(with `K ≥ 1`), then
1. `wmse θ̃ < wmse θ̂` iff `0 < w < 2K/(K + λ)` (Hansen states the "if");
2. `wmse θ̃` is minimised by `w₀ = K/(K + λ)`;
3. the minimised WMSE is `Kλ/(K + λ)`. -/
theorem theorem_28_11 [Nonempty k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    (∀ w : ℝ, wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ < wmse P (fun ω => θ + u ω) θ V⁻¹ ↔
      0 < w ∧ w < 2 * Fintype.card k / (Fintype.card k + wmseLam V θ)) ∧
    (∀ w : ℝ, wmse P (fun ω => (1 - Fintype.card k / (Fintype.card k + wmseLam V θ)) • (θ + u ω))
        θ V⁻¹ ≤ wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹) ∧
    wmse P (fun ω => (1 - Fintype.card k / (Fintype.card k + wmseLam V θ)) • (θ + u ω)) θ V⁻¹ =
      Fintype.card k * wmseLam V θ / (Fintype.card k + wmseLam V θ) := by
  have hK : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hl := wmse_lam_nonneg hu.posDef θ
  obtain ⟨hmin, hval⟩ := wmse_shrink_min hK hl
  refine ⟨fun w => ?_, fun w => ?_, ?_⟩
  · rw [eq_28_23 hu, eq_28_1 hu]; exact wmse_shrink_lt_iff hK hl w
  · rw [eq_28_23 hu θ, eq_28_23 hu θ w]; exact hmin w
  · rw [eq_28_23 hu]; exact hval

/-- Hansen, p. 896: "if `λ = K` then `wmse θ̃ = K/2`" at the optimal weight. -/
theorem wmse_shrink_lam_eq_K {K : ℝ} (hK : 0 < K) : K * K / (K + K) = K / 2 := by
  field_simp; ring

/-- Hansen, (28.24), p. 896: the estimated shrinkage weight `ŵ = K/(θ̂'V⁻¹θ̂)`, the optimal
weight `K/(K + λ)` with `K + λ` replaced by its unbiased estimator `θ̂'V⁻¹θ̂` (Exercise 28.7). -/
noncomputable def steinWeight (c : ℝ) (V : Matrix k k ℝ) (θh : k → ℝ) : ℝ :=
  c / (θh ⬝ᵥ (V⁻¹ *ᵥ θh))

/-- Hansen, (28.25), p. 896: the Stein-rule estimator `θ̃ = (1 − c/(θ̂'V⁻¹θ̂))θ̂`. -/
noncomputable def steinRule (c : ℝ) (V : Matrix k k ℝ) (θh : k → ℝ) : k → ℝ :=
  (1 - steinWeight c V θh) • θh

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Kullback–Leibler criterion and the AIC (Hansen, §§28.4–28.5)

Hansen, *Econometrics* (2022), §28.4, pp. 873–875 (KLIC, (28.8)–(28.11), Theorems 28.2–28.3),
§28.5, pp. 875–876 (Theorem 28.4) and the proofs on pp. 914–915.

**Setting of Theorems 28.2–28.3.** A fixed regressor matrix `X` (`n × K`, full column rank),
`Y = Xβ + e` with `e` mean zero and homoskedastic, `var e = σ²Iₙ` (Hayashi's
`ErrorMoments n P e σ2 1`; no normality), and the normal log density (28.11)
`log f(y; b) = −(n/2)log(2πσ²) − ‖y − Xb‖²/(2σ²)` with `σ²` known (`normLogLik`). The target
`T = −2E[∫ g(y) log f̂(y) dy]` (28.9)–(28.10) is the expected log likelihood of an independent copy
`Ỹ = Xβ + ẽ` evaluated at the estimate from `Y`; it is written as the iterated integral over the
two samples (`klicT`), which is the expectation under their product (independent) law.

Proved:
* the KLIC is non-negative (Hansen, p. 873, by Jensen), as `E[log(f/g)] ≤ E[f/g] − 1 ≤ 0`
  (`klic_nonneg`, from F6 `kl_integral_log_le`), and zero at `f = g` (`klic_self`);
* the inner integral for a fixed coefficient `b`: `n log(2πσ²) + n + ‖X(b − β)‖²/σ²`
  (`klic_inner`); `T₀ = n log(2πσ²) + n` at `b = β` (`klic_T0`);
* **Theorem 28.2**: (28.12) `T = T₀ + K` (`eq_28_12`) and (28.13) `E[−2ℓₙ(β̂)] = T₀ − K`
  (`eq_28_13`);
* **Theorem 28.3**: `E[AIC] = T` for `AIC = −2ℓₙ(β̂) + 2K` (`theorem_28_3`);
* Theorem 28.4 (sketch in the book): the cross-term identity of the proof with the corrected
  sign, `(a − b)'H(a − b) = a'Ha + b'Hb − 2a'Hb` (`klic_cross_term`), the printed `+2` refuted
  (`klic_cross_term_printed_false`); the assembly of the sketch with the corrected remainder
  `O(n^{−1/2})` (`theorem_28_4`), and the printed `O(n^{1/2})` shown uninformative (a bias of
  order `√n` satisfies it, `theorem_28_4_printed_rate_uninformative`). The regularity and
  uniform-integrability steps that the book leaves unidentified are hypotheses of
  `theorem_28_4` (Hansen calls the proof a sketch; corrections).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Asymptotics Filter

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Hansen, p. 873: the KLIC `∫ g log(g/f) ≥ 0`. Written as an expectation under the true law
`P` of the log density ratio `r = f/g`: if `r > 0` a.s., `r` and `log r` are integrable and
`E[r] = ∫_{g>0} f ≤ 1`, then `KLIC = −E[log r] ≥ 0` (Jensen, here via
`log r ≤ r − 1`, F6 `kl_integral_log_le`). -/
theorem klic_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {r : Ω → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < r ω)
    (hri : Integrable r P) (hli : Integrable (fun ω => Real.log (r ω)) P)
    (hle : ∫ ω, r ω ∂P ≤ 1) : 0 ≤ -∫ ω, Real.log (r ω) ∂P := by
  have h := (Econometrics.ExtremumEstimators.kl_integral_log_le hpos hri hli).1
  linarith

/-- Hansen, p. 873: `KLIC(g, f) = 0` when `f = g` (the ratio is one). -/
theorem klic_self {P : Measure Ω} [IsProbabilityMeasure P] :
    -∫ _ω, Real.log (1 : ℝ) ∂P = 0 := by simp

variable {n K : Type*} [Fintype n] [Fintype K] [DecidableEq n] [DecidableEq K]

/-- Hansen, (28.11), p. 874: the normal regression log density with known `σ²`,
`log f(y; b) = −(n/2)log(2πσ²) − ‖y − Xb‖²/(2σ²)`. -/
noncomputable def normLogLik (X : Matrix n K ℝ) (σ2 : ℝ) (b : K → ℝ) (y : n → ℝ) : ℝ :=
  -(Fintype.card n / 2 : ℝ) * Real.log (2 * Real.pi * σ2) -
    (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b) / (2 * σ2)

/-- Hansen, (28.9)–(28.10), p. 874: `T = −2E[log f̂(Ỹ)]` for the normal regression fitted by
least squares on `Y = Xβ + e` and evaluated at an independent copy `Ỹ = Xβ + ẽ`; the outer
integral is over the estimation sample, the inner over the copy. -/
noncomputable def klicT (P : Measure Ω) (P' : Measure Ω') (X : Matrix n K ℝ) (σ2 : ℝ)
    (β : K → ℝ) (e : Ω → n → ℝ) (e' : Ω' → n → ℝ) : ℝ :=
  -2 * ∫ ω, (∫ ω', normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e' ω') ∂P') ∂P

omit [DecidableEq K] in
/-- Hansen, proof of Theorem 28.2, p. 914: for a fixed coefficient `b` and a homoskedastic
copy `Ỹ = Xβ + ẽ`, `−2E[log f(Ỹ; b)] = n log(2πσ²) + n + ‖X(b − β)‖²/σ²`. -/
theorem klic_inner {P' : Measure Ω'} [IsProbabilityMeasure P'] {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ) (β b : K → ℝ) :
    -2 * ∫ ω', normLogLik X σ2 b (X *ᵥ β + e' ω') ∂P' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n +
        (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) / σ2 := by
  have hσ := he.σ2_pos
  have e1 : ∀ ω', X *ᵥ β + e' ω' - X *ᵥ b = X *ᵥ (β - b) + (1 : ℝ) • e' ω' := by
    intro ω'; rw [one_smul, mulVec_sub]; abel
  have hq := wmse_affine_mean he (X *ᵥ (β - b)) 1 1
  have hi := wmse_affine_integrable he (X *ᵥ (β - b)) 1 1
  simp only [one_mulVec, trace_one, one_pow, one_mul] at hq hi
  have hsym : (X *ᵥ (β - b)) ⬝ᵥ (X *ᵥ (β - b)) = (X *ᵥ (b - β)) ⬝ᵥ (X *ᵥ (b - β)) := by
    rw [← neg_sub b β, mulVec_neg, neg_dotProduct_neg]
  simp only [normLogLik, e1]
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div, hq, hsym]
  simp only [probReal_univ, smul_eq_mul, one_mul, one_smul] at *
  field_simp
  ring

omit [DecidableEq K] in
/-- Hansen, p. 874: the idealised value `T₀ = −2E[log f(Y; β)] = n log(2πσ²) + n`. -/
theorem klic_T0 {P' : Measure Ω'} [IsProbabilityMeasure P'] {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ) (β : K → ℝ) :
    -2 * ∫ ω', normLogLik X σ2 β (X *ᵥ β + e' ω') ∂P' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n := by
  rw [klic_inner he X β β]; simp

omit [DecidableEq n] in
/-- `‖X(β̂ − β)‖² = e'Pe` for `β̂ = (X'X)⁻¹X'Y`, `Y = Xβ + e`. -/
theorem klic_fit_sq (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) (e : n → ℝ) :
    (X *ᵥ (olsCoef X (X *ᵥ β + e) - β)) ⬝ᵥ (X *ᵥ (olsCoef X (X *ᵥ β + e) - β)) =
      e ⬝ᵥ (projMat X *ᵥ e) := by
  classical
  rw [eq_1_2_14 X hX β e, mulVec_mulVec, mulVec_mulVec]
  change (projMat X *ᵥ e) ⬝ᵥ (projMat X *ᵥ e) = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_projMat_transpose,
    mulVec_mulVec, idem_projMat_idempotent X hX, dotProduct_comm]

/-- **Theorem 28.2, (28.12)** (Hansen, p. 874): for the normal linear regression with `K`
regressors and known `σ²`, fitted by least squares, when the true model is a homoskedastic
regression with variance `σ²` (no normality needed), `T = n log(2πσ²) + n + K = T₀ + K`. -/
theorem eq_28_12 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    klicT P P' X σ2 β e e' =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n + Fintype.card K := by
  have hσ := he.σ2_pos
  have hin : ∀ ω, ∫ ω', normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e' ω') ∂P' =
      -(Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n) / 2 -
        e ω ⬝ᵥ (projMat X *ᵥ e ω) / (2 * σ2) := by
    intro ω
    have h := klic_inner he' X β (olsCoef X (X *ᵥ β + e ω))
    rw [klic_fit_sq X hX β] at h
    field_simp at h ⊢
    linarith
  have hq := moments_quadForm he (projMat X)
  rw [Matrix.mul_one, idem_trace_projMat X hX] at hq
  have hi : Integrable (fun ω => e ω ⬝ᵥ (projMat X *ᵥ e ω)) P := wmse_integrable_quad he _
  simp only [klicT, hin]
  rw [integral_sub (integrable_const _) (hi.div_const _), integral_const, integral_div, hq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- **Theorem 28.2, (28.13)** (Hansen, p. 874): `E[−2ℓₙ(β̂)] = n log(2πσ²) + n − K = T₀ − K`,
where `ℓₙ(β̂) = log f(Y; β̂)` is the in-sample maximised log likelihood. -/
theorem eq_28_13 {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    ∫ ω, -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) ∂P =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + Fintype.card n - Fintype.card K := by
  have hσ := he.σ2_pos
  have hpt : ∀ ω, -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) =
      Fintype.card n * Real.log (2 * Real.pi * σ2) + e ω ⬝ᵥ (annMat X *ᵥ e ω) / σ2 := by
    intro ω
    have hr : X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω) = annMat X *ᵥ e ω :=
      alg_resid_eq_ann_err X hX β (e ω)
    have hM : (annMat X *ᵥ e ω) ⬝ᵥ (annMat X *ᵥ e ω) = e ω ⬝ᵥ (annMat X *ᵥ e ω) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
        mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]
    simp only [normLogLik, hr, hM]
    field_simp
    ring
  have hq := moments_quadForm he (annMat X)
  rw [Matrix.mul_one, idem_trace_annMat X hX] at hq
  have hi : Integrable (fun ω => e ω ⬝ᵥ (annMat X *ᵥ e ω)) P := wmse_integrable_quad he _
  simp only [hpt]
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, integral_div, hq]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- **Theorem 28.3** (Hansen, p. 875): under the assumptions of Theorem 28.2,
`E[AIC] = T` for `AIC = −2ℓₙ(β̂) + 2K`: the AIC is an unbiased estimator of `T`. -/
theorem theorem_28_3 {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (X : Matrix n K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (β : K → ℝ) :
    ∫ ω, (-2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω) +
      2 * Fintype.card K) ∂P = klicT P P' X σ2 β e e' := by
  have hi : Integrable (fun ω => -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω))
      (X *ᵥ β + e ω)) P := by
    by_contra hni
    have h := eq_28_13 he X hX β
    rw [integral_undef hni] at h
    have hT := eq_28_12 he he' X hX β
    -- the integral is finite: the integrand is a constant plus an integrable quadratic form
    have hpt : (fun ω => -2 * normLogLik X σ2 (olsCoef X (X *ᵥ β + e ω)) (X *ᵥ β + e ω)) =
        fun ω => Fintype.card n * Real.log (2 * Real.pi * σ2) +
          (X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω)) ⬝ᵥ
            (X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω)) / σ2 := by
      funext ω
      have hσ := he.σ2_pos
      simp only [normLogLik]; field_simp; ring
    apply hni
    rw [hpt]
    refine (integrable_const _).add (Integrable.div_const ?_ _)
    have hr : ∀ ω, X *ᵥ β + e ω - X *ᵥ olsCoef X (X *ᵥ β + e ω) = annMat X *ᵥ e ω :=
      fun ω => alg_resid_eq_ann_err X hX β (e ω)
    simp only [hr]
    have hM : ∀ ω, (annMat X *ᵥ e ω) ⬝ᵥ (annMat X *ᵥ e ω) =
        e ω ⬝ᵥ (((annMat X)ᵀ * annMat X) *ᵥ e ω) := by
      intro ω
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec,
        dotProduct_comm]
    simp only [hM]
    exact wmse_integrable_quad he _
  rw [integral_add hi (integrable_const _), eq_28_13 he X hX β, eq_28_12 he he' X hX β,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

omit [DecidableEq K] in
/-- Hansen, proof of Theorem 28.4, p. 915 (corrected sign): with `a = θ̃ − θ`, `b = θ̂ − θ` and a
symmetric `H`, `(θ̃ − θ̂)'H(θ̃ − θ̂) = a'Ha + b'Hb − 2a'Hb`. -/
theorem klic_cross_term {H : Matrix K K ℝ} (hH : Hᵀ = H) (a b : K → ℝ) :
    (a - b) ⬝ᵥ (H *ᵥ (a - b)) = a ⬝ᵥ (H *ᵥ a) + b ⬝ᵥ (H *ᵥ b) - 2 * (a ⬝ᵥ (H *ᵥ b)) := by
  have hs : b ⬝ᵥ (H *ᵥ a) = a ⬝ᵥ (H *ᵥ b) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hs]
  ring

/-- Hansen, p. 915: the printed expansion with cross term `+2E[n(θ̃ − θ)'H(θ̂ − θ)]` is false
as an identity: with `K = 1`, `H = 1`, `a = b = 1` the left side is `0` and the printed right
side is `4`. -/
theorem klic_cross_term_printed_false :
    ¬ ∀ (H : Matrix (Fin 1) (Fin 1) ℝ) (a b : Fin 1 → ℝ), Hᵀ = H →
      (a - b) ⬝ᵥ (H *ᵥ (a - b)) = a ⬝ᵥ (H *ᵥ a) + b ⬝ᵥ (H *ᵥ b) + 2 * (a ⬝ᵥ (H *ᵥ b)) := by
  intro h
  have := h 1 (fun _ => 1) (fun _ => 1) (by simp)
  norm_num [dotProduct] at this

/-- **Theorem 28.4** (Hansen, p. 876, with the remainder of the proof, pp. 914–915). Hansen's
proof is a sketch whose inputs ("certain statistics identified in the proof are uniformly
integrable") are taken here as hypotheses along a sample-size index `n`: the expansion (28.34)
gives `T = E[−2ℓₙ(θ̂)] + E[W̃] + E[Ŵ] − 2E[C] + r` (with the corrected sign of the cross term,
`klic_cross_term`), the cross term has mean zero (`C = 0`: `θ̃` and `θ̂` are independent), and
the Wald statistics `n(θ̂ − θ)'H(θ̂ − θ)` (and the copy's) have means `K + O(n^{−1/2})` (from
(28.35) and uniform integrability), the expansion remainder being `O(n^{−1/2})`. Then
`E[AIC] = E[−2ℓₙ(θ̂)] + 2K = T + O(n^{−1/2})` — the corrected rate (printed `O(n^{1/2})`). -/
theorem theorem_28_4 (T L Wt Wh C r : ℕ → ℝ) (Kd : ℝ)
    (hT : ∀ m, T m = L m + Wt m + Wh m - 2 * C m + r m) (hC : ∀ m, C m = 0)
    (hWt : (fun m => Wt m - Kd) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)))
    (hWh : (fun m => Wh m - Kd) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)))
    (hr : r =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ))) :
    (fun m => (L m + 2 * Kd) - T m) =O[atTop] fun m : ℕ => (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have e : (fun m => (L m + 2 * Kd) - T m) =
      fun m => -((Wt m - Kd) + (Wh m - Kd) + r m) := by
    funext m; rw [hT m, hC m]; ring
  rw [e]
  exact ((hWt.add hWh).add hr).neg_left

/-- Hansen, Theorem 28.4 as printed, p. 876: the remainder `O(n^{1/2})` does not make the AIC
approximately unbiased — a bias `√n`, which diverges, satisfies it. -/
theorem theorem_28_4_printed_rate_uninformative :
    (fun m : ℕ => Real.sqrt m) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (1 / 2 : ℝ)) ∧
      Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun m => ?_)
    rw [Real.sqrt_eq_rpow]; simp
  · exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Mallows criterion and asymptotic selection optimality (Hansen, §§28.6, 28.13)

Hansen, *Econometrics* (2022), §28.6, pp. 876–877 ((28.14)–(28.15), Theorem 28.5), §28.13,
pp. 885–887 ((28.17)–(28.18), Assumption 28.1, Theorem 28.9) and the proofs on pp. 915–918.

**Setting.** Conditional on the regressors (as in Hansen Ch 4): a fixed regression vector
`m ∈ ℝⁿ`, `Y = m + e` with `e` mean zero and homoskedastic, `var e = σ²Iₙ`
(`ErrorMoments n P e σ2 1`), and a linear estimator `m̂ = AY` with a fixed `n × n` matrix `A`;
`ê = Y − m̂`. A new sample with the same regressors is `Ỹ = m + ẽ`, independent of `Y`
(iterated integrals).

Proved:
* `E[(a + Be)'(a + Be)] = a'a + σ²tr(B'B)` (`mallows_affine_mean`);
* the fit `R = E[(m̂ − m)'(m̂ − m)] = m'(I − A)'(I − A)m + σ²tr(A'A)` (`mallows_R`), and
  `MSFE − MSFE₀ = R` (`mallows_msfe`);
* **Theorem 28.5**: `E[C*ₚ] = R` for `C*ₚ = ê'ê + 2σ̃²tr A − e'e` whenever `E[σ̃²] = σ²`
  (`theorem_28_5`); for least squares `tr A = K`, (28.15) `Cₚ = nσ̂² + 2Kσ̃²` (`eq_28_15`);
* §28.13: `Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`), the identity
  `C*ₙ(K) − Rₙ(K) = 2m'M_Ke − e'P_Ke + σ²K` (`mallows_Cstar_sub_R`), and for a correctly
  specified `m ∈ col(X_K)`, `Rₙ(K) = σ²K` — Hansen's "`Rₙ(K) = Rₙ(K₀)`" (p. 887) is a slip
  (`mallows_Rn_correct`, `mallows_Rn_printed_false`);
* **Theorem 28.9**, final step: the uniform ratio convergence (28.36) implies the asymptotic
  optimality (28.18), `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1`, for any minimiser `K̂ₙ` of `C*ₙ`
  (`mallows_ratio_bound`, `theorem_28_9_of_unif`). The step (28.36) itself, from Whittle's
  inequalities (B.48)–(B.49), and the complete Theorem 28.9 are in `MallowsOptimality`.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Filter Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `E[(a + Be)'(a + Be)] = a'a + σ²tr(B'B)` for `e` mean zero with `var e = σ²I`, and the
integrand is integrable. -/
theorem mallows_affine_mean {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ}
    {σ2 : ℝ} [DecidableEq n] (he : ErrorMoments n P e σ2 1) (a : n → ℝ) (B : Matrix n n ℝ) :
    Integrable (fun ω => (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω)) P ∧
      ∫ ω, (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω) ∂P = a ⬝ᵥ a + σ2 * (Bᵀ * B).trace := by
  have hpt : ∀ ω, (a + B *ᵥ e ω) ⬝ᵥ (a + B *ᵥ e ω) =
      a ⬝ᵥ a + 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω) + e ω ⬝ᵥ ((Bᵀ * B) *ᵥ e ω) := by
    intro ω
    have h1 : a ⬝ᵥ (B *ᵥ e ω) = (Bᵀ *ᵥ a) ⬝ᵥ e ω := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have h2 : (B *ᵥ e ω) ⬝ᵥ (B *ᵥ e ω) = e ω ⬝ᵥ ((Bᵀ * B) *ᵥ e ω) := by
      rw [← mulVec_mulVec, dotProduct_mulVec (e ω) Bᵀ, vecMul_transpose]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, h2, dotProduct_comm (B *ᵥ e ω) a, h1]
    ring
  have i1 : Integrable (fun ω => 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω)) P :=
    (wmse_integrable_lin he _).const_mul 2
  have i2 := wmse_integrable_quad he (Bᵀ * B)
  have i0 : Integrable (fun ω => a ⬝ᵥ a + 2 * ((Bᵀ *ᵥ a) ⬝ᵥ e ω)) P :=
    (integrable_const _).add i1
  simp_rw [hpt]
  refine ⟨i0.add i2, ?_⟩
  rw [integral_add i0 i2, integral_add (integrable_const _) i1, integral_const,
    integral_const_mul, wmse_lin_mean he, moments_quadForm he, Matrix.mul_one]
  simp

/-- Hansen, p. 876: the fit `R = E[(m̂ − m)'(m̂ − m)]` of the linear estimator `m̂ = AY`. -/
noncomputable def mallowsR (P : Measure Ω) (A : Matrix n n ℝ) (m : n → ℝ) (e : Ω → n → ℝ) : ℝ :=
  ∫ ω, (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) ∂P

/-- Hansen, proof of Theorem 28.5, p. 915: `R = m'(I − A)'(I − A)m + σ²tr(A'A)`. -/
theorem mallows_R {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (A : Matrix n n ℝ) (m : n → ℝ) :
    mallowsR P A m e = ((1 - A) *ᵥ m) ⬝ᵥ ((1 - A) *ᵥ m) + σ2 * (Aᵀ * A).trace := by
  have e1 : ∀ ω, A *ᵥ (m + e ω) - m = -((1 - A) *ᵥ m) + A *ᵥ e ω := by
    intro ω; rw [mulVec_add, sub_mulVec, one_mulVec]; abel
  have h := (mallows_affine_mean he (-((1 - A) *ᵥ m)) A).2
  simp only [mallowsR, e1, h, neg_dotProduct_neg]

/-- Hansen, p. 877: with an independent sample `Ỹ = m + ẽ` at the same regressors,
`MSFE = E Σ(Ỹᵢ − m̂ᵢ)²` and `MSFE₀ = E Σ(Ỹᵢ − mᵢ)²` satisfy `MSFE − MSFE₀ = R`. -/
theorem mallows_msfe {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {e : Ω → n → ℝ} {e' : Ω' → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (he' : ErrorMoments n P' e' σ2 1) (A : Matrix n n ℝ)
    (m : n → ℝ) :
    (∫ ω, (∫ ω', (m + e' ω' - A *ᵥ (m + e ω)) ⬝ᵥ (m + e' ω' - A *ᵥ (m + e ω)) ∂P') ∂P) -
      ∫ ω', (m + e' ω' - m) ⬝ᵥ (m + e' ω' - m) ∂P' = mallowsR P A m e := by
  have hin : ∀ v : n → ℝ, ∫ ω', (v + e' ω') ⬝ᵥ (v + e' ω') ∂P' =
      v ⬝ᵥ v + σ2 * Fintype.card n := by
    intro v
    have h := (mallows_affine_mean he' v 1).2
    simpa [one_mulVec, trace_one] using h
  have e1 : ∀ ω ω', m + e' ω' - A *ᵥ (m + e ω) = (m - A *ᵥ (m + e ω)) + e' ω' := by
    intro ω ω'; abel
  have e2 : ∀ ω', m + e' ω' - m = 0 + e' ω' := by intro ω'; abel
  have e3 : ∀ ω, (m - A *ᵥ (m + e ω)) ⬝ᵥ (m - A *ᵥ (m + e ω)) =
      (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) := by
    intro ω; rw [← neg_sub, neg_dotProduct_neg]
  have hfun : ∀ ω, ∫ ω', (m + e' ω' - A *ᵥ (m + e ω)) ⬝ᵥ (m + e' ω' - A *ᵥ (m + e ω)) ∂P' =
      (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m) + σ2 * Fintype.card n := by
    intro ω; rw [← e3 ω, ← hin]; simp only [e1]
  have h0 : ∫ ω', (m + e' ω' - m) ⬝ᵥ (m + e' ω' - m) ∂P' = σ2 * Fintype.card n := by
    have := hin 0; simp only [e2, zero_dotProduct, zero_add] at this ⊢; exact this
  have hR : Integrable (fun ω => (A *ᵥ (m + e ω) - m) ⬝ᵥ (A *ᵥ (m + e ω) - m)) P := by
    have h := (mallows_affine_mean he (-((1 - A) *ᵥ m)) A).1
    refine h.congr (ae_of_all _ fun ω => ?_)
    have : A *ᵥ (m + e ω) - m = -((1 - A) *ᵥ m) + A *ᵥ e ω := by
      rw [mulVec_add, sub_mulVec, one_mulVec]; abel
    simp only [this]
  rw [integral_congr_ae (ae_of_all _ hfun), h0,
    integral_add hR (integrable_const (σ2 * Fintype.card n)), integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, mallowsR]
  ring

/-- Hansen, (28.14), p. 876: the Mallows criterion `Cₚ = ê'ê + 2σ̃²tr(A)`, `ê = (I − A)Y`. -/
noncomputable def mallowsCp (A : Matrix n n ℝ) (s2t : ℝ) (Y : n → ℝ) : ℝ :=
  (Y - A *ᵥ Y) ⬝ᵥ (Y - A *ᵥ Y) + 2 * s2t * A.trace

/-- **Theorem 28.5** (Hansen, p. 877): if `m̂ = AY` is linear, the error is mean zero and
homoskedastic, and `σ̃²` is unbiased for `σ²`, then the adjusted criterion
`C*ₚ = Cₚ − e'e` satisfies `E[C*ₚ] = R`. -/
theorem theorem_28_5 {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (A : Matrix n n ℝ) (m : n → ℝ) {s2t : Ω → ℝ}
    (hs : Integrable s2t P) (hs2 : ∫ ω, s2t ω ∂P = σ2) :
    ∫ ω, (mallowsCp A (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω) ∂P = mallowsR P A m e := by
  have e1 : ∀ ω, m + e ω - A *ᵥ (m + e ω) = (1 - A) *ᵥ m + (1 - A) *ᵥ e ω := by
    intro ω; rw [← mulVec_add, sub_mulVec, one_mulVec]
  have hres := mallows_affine_mean he ((1 - A) *ᵥ m) (1 - A)
  have hee := mallows_affine_mean he 0 1
  simp only [zero_add, one_mulVec, zero_dotProduct, transpose_one, Matrix.one_mul,
    trace_one] at hee
  have hpt : ∀ ω, mallowsCp A (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω =
      ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) ⬝ᵥ ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) +
        (2 * A.trace) * s2t ω - e ω ⬝ᵥ e ω := by
    intro ω; simp only [mallowsCp, e1]; ring
  simp only [hpt]
  have i1 : Integrable (fun ω => ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) ⬝ᵥ
      ((1 - A) *ᵥ m + (1 - A) *ᵥ e ω) + (2 * A.trace) * s2t ω) P :=
    hres.1.add (hs.const_mul _)
  rw [integral_sub i1 hee.1, integral_add hres.1 (hs.const_mul _),
    integral_const_mul, hres.2, hee.2, hs2, mallows_R he]
  have htr : ((1 - A)ᵀ * (1 - A)).trace =
      Fintype.card n - 2 * A.trace + (Aᵀ * A).trace := by
    simp only [transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, trace_sub, trace_one, trace_transpose]
    ring
  rw [htr]
  ring

omit [DecidableEq n] in
/-- Hansen, (28.15), p. 876: for least squares with `K` coefficients (`tr A = K`) and
`σ̂² = n⁻¹ê'ê`, `Cₚ = nσ̂² + 2Kσ̃²`. -/
theorem eq_28_15 {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (s2t : ℝ) (Y : n → ℝ) :
    mallowsCp (projMat X) s2t Y =
      Fintype.card n * ((Fintype.card n : ℝ)⁻¹ * ((Y - projMat X *ᵥ Y) ⬝ᵥ (Y - projMat X *ᵥ Y)))
        + 2 * Fintype.card k * s2t ∨ Fintype.card n = 0 := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h | h
  · right; exact h
  · left
    have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mallowsCp, idem_trace_projMat X hX, mul_inv_cancel_left₀ hn]
    ring

/-- Hansen, (28.17) and proof of Theorem 28.9, p. 916: for least squares on `X_K`,
`Rₙ(K) = m'M_Km + σ²K`. -/
theorem mallows_Rn {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (m : n → ℝ) :
    mallowsR P (projMat X) m e = m ⬝ᵥ (annMat X *ᵥ m) + σ2 * Fintype.card k := by
  rw [mallows_R he, idem_projMat_transpose, idem_projMat_idempotent X hX,
    idem_trace_projMat X hX]
  congr 1
  change (annMat X *ᵥ m) ⬝ᵥ (annMat X *ᵥ m) = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
    mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]

/-- Hansen, proof of Theorem 28.9, pp. 916–917: with `C*ₙ(K) = ê_K'ê_K + 2σ²K − e'e`,
`C*ₙ(K) = m'M_Km + 2m'M_Ke − e'P_Ke + 2σ²K`, hence
`C*ₙ(K) − Rₙ(K) = 2m'M_Ke − e'P_Ke + σ²K`. -/
theorem mallows_Cstar_sub_R {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (m e : n → ℝ) (σ2 : ℝ) :
    mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e =
        m ⬝ᵥ (annMat X *ᵥ m) + 2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) +
          2 * σ2 * Fintype.card k ∧
      mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e - (m ⬝ᵥ (annMat X *ᵥ m) + σ2 * Fintype.card k) =
        2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) + σ2 * Fintype.card k := by
  have hM : ∀ v : n → ℝ, v - projMat X *ᵥ v = annMat X *ᵥ v := fun v => by
    rw [annMat, sub_mulVec, one_mulVec]
  have hq : ∀ v w : n → ℝ, (annMat X *ᵥ v) ⬝ᵥ (annMat X *ᵥ w) = v ⬝ᵥ (annMat X *ᵥ w) := by
    intro v w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose,
      mulVec_mulVec, idem_annMat_idempotent X hX, dotProduct_comm]
  have hs : e ⬝ᵥ (annMat X *ᵥ m) = m ⬝ᵥ (annMat X *ᵥ e) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, idem_annMat_transpose, dotProduct_comm]
  have hP : e ⬝ᵥ (annMat X *ᵥ e) = e ⬝ᵥ e - e ⬝ᵥ (projMat X *ᵥ e) := by
    rw [annMat, sub_mulVec, one_mulVec, dotProduct_sub]
  have h1 : mallowsCp (projMat X) σ2 (m + e) - e ⬝ᵥ e =
      m ⬝ᵥ (annMat X *ᵥ m) + 2 * (m ⬝ᵥ (annMat X *ᵥ e)) - e ⬝ᵥ (projMat X *ᵥ e) +
        2 * σ2 * Fintype.card k := by
    rw [mallowsCp, hM, idem_trace_projMat X hX, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_add, hq, hq, hq, hq, hs, hP]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]; ring

/-- Hansen, p. 887 (corrected): if the model is correctly specified at `K₀ ≤ K`, i.e. `m` lies
in the column space of `X_K` (`m = X_Kb`), then `M_Km = 0` and `Rₙ(K) = σ²K`, which does not
grow with `n` (the point of the remark). -/
theorem mallows_Rn_correct {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (b : k → ℝ) :
    mallowsR P (projMat X) (X *ᵥ b) e = σ2 * Fintype.card k := by
  rw [mallows_Rn he X hX, mulVec_mulVec, idem_annMat_mul_self X hX, zero_mulVec,
    dotProduct_zero, zero_add]

/-- Hansen, p. 887: the printed "for `K ≥ K₀`, `Rₙ(K) = Rₙ(K₀)`" is false: for correctly
specified nested models `Rₙ(K) = σ²K`, so `Rₙ(K) ≠ Rₙ(K₀)` when `K > K₀` and `σ² > 0`. -/
theorem mallows_Rn_printed_false {σ2 : ℝ} (hσ : 0 < σ2) {K₀ K : ℕ} (hK : K₀ < K) :
    σ2 * K ≠ σ2 * K₀ := by
  have : (K₀ : ℝ) < K := by exact_mod_cast hK
  intro h; nlinarith

/-- The deterministic core of the last step of the proof of Theorem 28.9 (Hansen, p. 918): if
`|C(K) − R(K)| ≤ εR(K)` for every model `K` with `0 ≤ ε < 1`, `R > 0`, `K̂` minimises `C` and
`K°` minimises `R`, then `1 ≤ R(K̂)/R(K°) ≤ (1 + ε)/(1 − ε)`. -/
theorem mallows_ratio_bound {ι : Type*} (C R : ι → ℝ) (hR : ∀ i, 0 < R i) {ε : ℝ}
    (hε1 : ε < 1) (hCR : ∀ i, |C i - R i| ≤ ε * R i) {Kh Ko : ι}
    (hKh : ∀ i, C Kh ≤ C i) (hKo : ∀ i, R Ko ≤ R i) :
    1 ≤ R Kh / R Ko ∧ R Kh / R Ko ≤ (1 + ε) / (1 - ε) := by
  have hRo := hR Ko
  have hRh := hR Kh
  constructor
  · rw [le_div_iff₀ hRo, one_mul]; exact hKo Kh
  · have h1 := (abs_le.1 (hCR Kh)).1
    have h2 := (abs_le.1 (hCR Ko)).2
    have h3 := hKh Ko
    rw [div_le_div_iff₀ hRo (by linarith)]
    nlinarith

/-- **Theorem 28.9** (Hansen, p. 887), from (28.36): along a sample-size index `N`, let `Rₙ > 0`
be the risks of the candidate models, `C*ₙ` the (random) adjusted Mallows criteria, `K̂ₙ` a
minimiser of `C*ₙ` and `Kₙ^{opt}` a minimiser of `Rₙ`. If the uniform relative error
`Δₙ = sup_K |C*ₙ(K) − Rₙ(K)|/Rₙ(K)` (bounded here by `Δ`) converges to zero in probability
((28.36)), then `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1` ((28.18)). -/
theorem theorem_28_9_of_unif {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    (C : ℕ → Ω → ι → ℝ) (R : ℕ → ι → ℝ) (hR : ∀ N i, 0 < R N i) (Δ : ℕ → Ω → ℝ)
    (hΔ : ∀ N ω i, |C N ω i - R N i| ≤ Δ N ω * R N i)
    (hΔ0 : TendstoInMeasure P Δ atTop fun _ => 0)
    (Kh : ℕ → Ω → ι) (Ko : ℕ → ι) (hKh : ∀ N ω i, C N ω (Kh N ω) ≤ C N ω i)
    (hKo : ∀ N i, R N (Ko N) ≤ R N i) :
    TendstoInMeasure P (fun N ω => R N (Kh N ω) / R N (Ko N)) atTop fun _ => 1 := by
  rw [tendstoInMeasure_iff_dist] at hΔ0 ⊢
  intro δ hδ
  set η : ℝ := min (1 / 2) (δ / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hsub : ∀ N, {ω | δ ≤ dist (R N (Kh N ω) / R N (Ko N)) 1} ⊆
      {ω | η ≤ dist (Δ N ω) 0} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    rw [Real.dist_0_eq_abs] at hc
    have hD0 : 0 ≤ Δ N ω := by
      have := hΔ N ω (Ko N)
      have hp := hR N (Ko N)
      by_contra hneg; push Not at hneg
      have : Δ N ω * R N (Ko N) < 0 := mul_neg_of_neg_of_pos hneg hp
      linarith [abs_nonneg (C N ω (Ko N) - R N (Ko N))]
    have hDlt : Δ N ω < η := lt_of_abs_lt hc
    have hD1 : Δ N ω < 1 := lt_of_lt_of_le hDlt ((min_le_left _ _).trans (by norm_num))
    obtain ⟨b1, b2⟩ := mallows_ratio_bound (C N ω) (R N) (hR N) hD1 (hΔ N ω)
      (hKh N ω) (hKo N)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hω
    have hD2 : Δ N ω < 1 / 2 := lt_of_lt_of_le hDlt (min_le_left _ _)
    have hD4 : Δ N ω < δ / 4 := lt_of_lt_of_le hDlt (min_le_right _ _)
    have hg : (1 + Δ N ω) / (1 - Δ N ω) ≤ 1 + 4 * Δ N ω := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlim := hΔ0 η hη0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) (fun N => measure_mono (hsub N))

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hold-out and cross-validation criteria (Hansen, §§28.7–28.10)

Hansen, *Econometrics* (2022), §28.7, pp. 877–878 (hold-out), §28.8, pp. 878–879
(cross-validation), §28.9, pp. 880–881 (K-fold) and §28.10, pp. 881–882 (CV versus the other
criteria).

Proved:
* the hold-out estimator `σ̃²_{N,P} = P⁻¹Σ ẽ²_{N,i}` is unbiased for `MSFE_N` when every
  evaluation error has mean square `MSFE_N`, and so is the flipped average
  `(σ̃²_{N,P} + ω̃²_{N,P})/2` (`cv_holdout_unbiased`, `cv_flip_unbiased`);
* the least-squares CV criterion `CV = n⁻¹Σẽᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` (`cv_closed_form`, a
  corollary of Hansen Ch 3 `eq_3_46` and Theorem 3.7) and its unbiasedness for the average
  leave-one-out MSFE, `MSFE_{n−1}` (`cv_unbiased`, a corollary of Hansen Ch 4
  `theorem_4_6_loo`);
* K-fold CV (`kfoldCV`): with `K = n` singleton folds it is leave-one-out CV
  (`cv_kfold_singletons`); the standard error `s(CV)` (`kfoldSE`);
* §28.10: `(1 − h)⁻² ≥ 1 + 2h`, so `CV ≥ n⁻¹Σ(1 + 2hᵢᵢ)êᵢ²` (`cv_inv_sq_ge`, `cv_ge_shibata`),
  and `Σhᵢᵢêᵢ² = tr((X'X)⁻¹Σ XᵢXᵢ'êᵢ²)` (`cv_leverage_trace`), the steps of Hansen's
  first-order comparison of CV with Shibata's criterion.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS
  Hansen.LeastSquaresAlgebra Hansen.LeastSquaresRegression

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Hansen, §28.7, p. 878: the hold-out estimator `σ̃²_{N,P} = P⁻¹ Σ_{i ∈ eval} ẽ²_{N,i}` has
expectation `MSFE_N` when each evaluation error has `E[ẽ²_{N,i}] = MSFE_N`. -/
theorem cv_holdout_unbiased {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (r : ι → Ω → ℝ)
    (hr : ∀ i ∈ s, Integrable (r i) P) {msfe : ℝ} (hm : ∀ i ∈ s, ∫ ω, r i ω ∂P = msfe) :
    ∫ ω, (s.card : ℝ)⁻¹ * ∑ i ∈ s, r i ω ∂P = msfe := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [integral_const_mul, integral_finsetSum _ hr, Finset.sum_congr rfl hm,
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc]

omit [IsProbabilityMeasure P] in
/-- Hansen, §28.7, p. 878: with `N = P` the flipped estimator `ω̃²_{N,P}` and the average
`(σ̃²_{N,P} + ω̃²_{N,P})/2` are also unbiased for `MSFE_N`. -/
theorem cv_flip_unbiased {a b : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) {msfe : ℝ}
    (hma : ∫ ω, a ω ∂P = msfe) (hmb : ∫ ω, b ω ∂P = msfe) :
    ∫ ω, (a ω + b ω) / 2 ∂P = msfe := by
  rw [integral_div, integral_add ha hb, hma, hmb]; ring

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Hansen, §28.8, p. 879: the least-squares cross-validation criterion
`CV = n⁻¹Σẽᵢ² = n⁻¹Σ(1 − hᵢᵢ)⁻²êᵢ²` (with every `hᵢᵢ < 1`). Corollary of Hansen Ch 3
`eq_3_46` (Theorem 3.7). -/
theorem cv_closed_form (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) :
    looSigma2 X y = (Fintype.card n : ℝ)⁻¹ * ∑ i, looResid X y i ^ 2 ∧
      looSigma2 X y =
        (Fintype.card n : ℝ)⁻¹ * ∑ i, ((1 - leverage X i) ^ 2)⁻¹ * olsResid X y i ^ 2 :=
  ⟨rfl, eq_3_46 X hX y hlt⟩

/-- Hansen, §28.8, p. 879: the CV criterion is unbiased for `MSFE_{n−1}`, the average over `i` of
the mean squared prediction error `σᵢ² + Xᵢ'V_{β̂(−i)}Xᵢ` of the estimator computed without
observation `i` (Hansen Ch 4 `theorem_4_6_loo`, for independent observations, `D` diagonal). -/
theorem cv_unbiased (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (β : k → ℝ) {e : Ω → n → ℝ}
    (hL : ∀ i, MemLp (fun ω => e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0) {s : n → ℝ}
    (hD : varMat P e = diagonal s) (hlt : ∀ i, leverage X i < 1) :
    ∫ ω, looSigma2 X (X *ᵥ β + e ω) ∂P = (Fintype.card n : ℝ)⁻¹ *
      ∑ i, (s i + X i ⬝ᵥ (varMat P (fun ω => looCoef X (X *ᵥ β + e ω) i) *ᵥ X i)) :=
  theorem_4_6_loo X hX β hL h0 hD hlt

/-- Hansen, §28.9, p. 880: the K-fold criterion `CV = K⁻¹Σₖ CVₖ`, `CVₖ = nₖ⁻¹Σ_{i∈Iₖ} ẽᵢ²`, for a
fold assignment `fold : n → κ` and prediction errors `err` (each computed without its fold). -/
noncomputable def kfoldCV {κ : Type*} [Fintype κ] [DecidableEq κ] (fold : n → κ)
    (err : n → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((Finset.univ.filter fun i => fold i = j).card : ℝ)⁻¹ *
    ∑ i ∈ Finset.univ.filter (fun i => fold i = j), err i ^ 2

/-- Hansen, §28.9, p. 880: the standard error `s(CV) = (K(K − 1))^{−1/2}(Σₖ(CVₖ − CV)²)^{1/2}`. -/
noncomputable def kfoldSE {κ : Type*} [Fintype κ] (cvk : κ → ℝ) : ℝ :=
  Real.sqrt (((Fintype.card κ : ℝ) * (Fintype.card κ - 1))⁻¹ *
    ∑ j, (cvk j - (Fintype.card κ : ℝ)⁻¹ * ∑ j', cvk j') ^ 2)

omit [DecidableEq n] in
/-- Hansen, §28.9, p. 880: "If `K = n` the method is identical to leave-one-out cross
validation": with singleton folds (a bijective fold assignment) `kfoldCV = n⁻¹Σẽᵢ²`. -/
theorem cv_kfold_singletons {κ : Type*} [Fintype κ] [DecidableEq κ] (fold : n ≃ κ)
    (err : n → ℝ) : kfoldCV fold err = (Fintype.card n : ℝ)⁻¹ * ∑ i, err i ^ 2 := by
  unfold kfoldCV
  have hs : ∀ j, Finset.univ.filter (fun i => fold i = j) = {fold.symm j} := by
    intro j; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  simp only [hs, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton,
    Fintype.card_congr fold]
  congr 1
  exact Fintype.sum_equiv fold.symm _ _ fun _ => rfl

/-- Hansen, §28.10, p. 882: `(1 − h)⁻² ≥ 1 + 2h` for `0 ≤ h < 1` (the expansion
`(1 − x)⁻² ≃ 1 + 2x` is a lower bound). -/
theorem cv_inv_sq_ge {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : 1 + 2 * h ≤ ((1 - h) ^ 2)⁻¹ := by
  have hp : 0 < (1 - h) ^ 2 := by nlinarith
  rw [← one_div, le_div_iff₀ hp]
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 3 - 2 * h)]

/-- Hansen, §28.10, p. 882: `CV ≥ n⁻¹Σ(1 + 2hᵢᵢ)êᵢ²` (the first step of the comparison with
Shibata's criterion). -/
theorem cv_ge_shibata (X : Matrix n k ℝ) (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ)
    (hlt : ∀ i, leverage X i < 1) (h0 : ∀ i, 0 ≤ leverage X i) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, (1 + 2 * leverage X i) * olsResid X y i ^ 2 ≤
      looSigma2 X y := by
  rw [eq_3_46 X hX y hlt]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (cv_inv_sq_ge (h0 i) (hlt i)) (sq_nonneg _)) (by positivity)

omit [DecidableEq n] in
/-- Hansen, §28.10, p. 882: `Σhᵢᵢêᵢ² = Σ Xᵢ'(X'X)⁻¹Xᵢ êᵢ² = tr((X'X)⁻¹Σ XᵢXᵢ'êᵢ²)` (for any
weights `êᵢ²`). -/
theorem cv_leverage_trace (X : Matrix n k ℝ) (r : n → ℝ) :
    ∑ i, leverage X i * r i =
      ((Xᵀ * X)⁻¹ * ∑ i, r i • vecMulVec (X i) (X i)).trace := by
  simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, leverage, trace_mul_comm, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec,
    dotProduct_comm]

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistent selection (Hansen, §28.12)

Hansen, *Econometrics* (2022), §28.12, pp. 883–885 (Definitions 28.1–28.3, Theorems 28.6–28.8)
and the proofs on p. 916.

**Setting.** A finite set `ι` of models with `K m` parameters, maximised log likelihoods
`ℓₙ(m)` (random, indexed by the sample size `n`), a penalty `c(n, K)`, the information
criterion `ICₙ(m) = −2ℓₙ(m) + c(n, K_m)` and any selection `M̂ₙ` minimising it. For two models
the likelihood ratio statistic is `LR = 2(ℓₙ(m₂) − ℓₙ(m₁))`. Hansen's "standard regularity
conditions for maximum likelihood estimation" enter through what his proofs use: for a false
`M₁` and a true `M₂`, `n⁻¹LR →p` a positive constant (twice the KLIC gap); for nested true
models, `LR →d χ²_r` (Wilks, F6 `prop_7_11`) or just `LR = O_p(1)`.

Proved:
* Definitions 28.1–28.3 (`SelectionConsistent`, `OverSelects`, `ParsimoniousConsistent`);
* `ic_beaten_false`: a false model is beaten by a true one with probability tending to one
  when `c(n, K) = o(n)` — Hansen's proof of Theorem 28.6 corrected: the step "for any `α > 0`,
  `n^{−1+α}(c(n, K₁) − c(n, K₂)) → 0`" does not follow from `c = o(n)`
  (`theorem_28_6_proof_step_false`, `c(n, K) = Kn/log n`), the argument works with `α = 0`;
* **Theorem 28.6** (`theorem_28_6`) via the finite union bound `ic_select_union`;
* **Theorem 28.7** (`theorem_28_7`): for nested true models with `LR →d χ²_r` and bounded
  penalty gap (`c = O(1)`), the larger model is selected with probability bounded away from
  zero; the printed `B = limsup(c(n, K₁) − c(n, K₂))` must be `limsup(c(n, K₂) − c(n, K₁))`
  (`theorem_28_7_proof_printed_false`);
* **Theorem 28.8** (`ic_beaten_overfit`, `theorem_28_8`): with `c(n, K₂) − c(n, K₁) → ∞` and
  `LR = O_p(1)` the over-parameterised model is beaten, and selection is consistent for
  parsimonious models.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
  Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- **Definition 28.1** (Hansen, p. 883): a selection rule `M̂ₙ` is model selection consistent
for the set `T` of true models if `P[M̂ₙ ∈ T] → 1`. -/
def SelectionConsistent (P : Measure Ω) (Mhat : ℕ → Ω → ι) (T : Set ι) : Prop :=
  Tendsto (fun N => P {ω | Mhat N ω ∈ T}) atTop (𝓝 1)

/-- **Definition 28.2** (Hansen, p. 884): the rule asymptotically over-selects `M₂` (when the
smaller nested `M₁` is true) if `liminf P[M̂ₙ = M₂] > 0`, i.e. `P[M̂ₙ = M₂]` is eventually
bounded below by a positive constant. -/
def OverSelects (P : Measure Ω) (Mhat : ℕ → Ω → ι) (M₂ : ι) : Prop :=
  ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ P {ω | Mhat N ω = M₂}

/-- **Definition 28.3** (Hansen, p. 885): the rule is consistent for parsimonious models (the
set `M₀` of true models with the fewest parameters) if `P[M̂ₙ ∈ M₀] → 1`. -/
def ParsimoniousConsistent (P : Measure Ω) (Mhat : ℕ → Ω → ι) (M₀ : Set ι) : Prop :=
  Tendsto (fun N => P {ω | Mhat N ω ∈ M₀}) atTop (𝓝 1)

/-- The finite union bound behind Theorems 28.6 and 28.8: if every model outside `S` is beaten
(`IC(m') < IC(m)`) by some model with probability tending to one, then a minimiser of `IC`
lies in `S` with probability tending to one. -/
theorem ic_select_union [Finite ι] {P : Measure Ω} (IC : ℕ → Ω → ι → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, IC N ω (Mhat N ω) ≤ IC N ω m) (S : Set ι)
    (hbeat : ∀ m ∉ S, ∃ m', Tendsto (fun N => P {ω | IC N ω m ≤ IC N ω m'}) atTop (𝓝 0)) :
    Tendsto (fun N => P {ω | Mhat N ω ∉ S}) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite ι
  choose g hg using hbeat
  have hsub : ∀ N, {ω | Mhat N ω ∉ S} ⊆
      ⋃ m : {m // m ∉ S}, {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω
    exact Set.mem_iUnion.2 ⟨⟨Mhat N ω, hω⟩, hmin N ω _⟩
  have hle : ∀ N, P {ω | Mhat N ω ∉ S} ≤
      ∑ m : {m // m ∉ S}, P {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)} := fun N =>
    (measure_mono (hsub N)).trans (measure_iUnion_fintype_le _ _)
  have hsum : Tendsto (fun N => ∑ m : {m // m ∉ S}, P {ω | IC N ω m.1 ≤ IC N ω (g m.1 m.2)})
      atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset {m // m ∉ S})
      (fun m _ => hg m.1 m.2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    hle

/-- Hansen, proof of Theorem 28.6, p. 916 (corrected, `α = 0`): for a false model `m₁` and a
true model `m₂`, if `n⁻¹LR →p g > 0` and `(c(n, K₂) − c(n, K₁))/n → 0`, then
`P[IC(m₁) ≤ IC(m₂)] → 0`. -/
theorem ic_beaten_false {P : Measure Ω} (ell₁ ell₂ : ℕ → Ω → ℝ) (c₁ c₂ : ℕ → ℝ) {g : ℝ}
    (hg : 0 < g)
    (hLR : TendstoInMeasure P (fun N ω => 2 * (ell₂ N ω - ell₁ N ω) / N) atTop fun _ => g)
    (hc : Tendsto (fun N : ℕ => (c₂ N - c₁ N) / N) atTop (𝓝 0)) :
    Tendsto (fun N => P {ω | -2 * ell₁ N ω + c₁ N ≤ -2 * ell₂ N ω + c₂ N}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist] at hLR
  have hev : ∀ᶠ N : ℕ in atTop, (c₂ N - c₁ N) / N < g / 2 ∧ 0 < N := by
    refine ((hc.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < g / 2)))).and ?_
    exact eventually_gt_atTop 0
  have hle : ∀ᶠ N : ℕ in atTop, P {ω | -2 * ell₁ N ω + c₁ N ≤ -2 * ell₂ N ω + c₂ N} ≤
      P {ω | g / 2 ≤ dist (2 * (ell₂ N ω - ell₁ N ω) / N) g} := by
    filter_upwards [hev] with N hN
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.2
    have h1 : 2 * (ell₂ N ω - ell₁ N ω) / N ≤ (c₂ N - c₁ N) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    rw [Real.dist_eq, abs_of_neg (by linarith [hN.1])]
    linarith [hN.1]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hLR (g / 2) (by linarith)) (Eventually.of_forall fun N => zero_le) hle

/-- **Theorem 28.6** (Hansen, p. 884): selection by `IC = −2ℓₙ + c(n, K)` is model selection
consistent if `c(n, K) = o(n)`, given, for every false model `m₁`, a true model `m₂` whose
likelihood ratio satisfies `n⁻¹LR →p g > 0` (the misspecification input of the proof). The
conclusion is `P[M̂ₙ ∉ T] → 0`, and Definition 28.1 when the events are measurable. -/
theorem theorem_28_6 [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P] (ell : ℕ → Ω → ι → ℝ)
    (K : ι → ℕ) (c : ℕ → ℕ → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, -2 * ell N ω (Mhat N ω) + c N (K (Mhat N ω)) ≤ -2 * ell N ω m + c N (K m))
    (hc : ∀ q, Tendsto (fun N : ℕ => c N q / N) atTop (𝓝 0)) (T : Set ι)
    (hfalse : ∀ m₁ ∉ T, ∃ m₂ ∈ T, ∃ g : ℝ, 0 < g ∧ TendstoInMeasure P
      (fun N ω => 2 * (ell N ω m₂ - ell N ω m₁) / N) atTop fun _ => g)
    (hmeas : ∀ N, MeasurableSet {ω | Mhat N ω ∈ T}) :
    Tendsto (fun N => P {ω | Mhat N ω ∉ T}) atTop (𝓝 0) ∧ SelectionConsistent P Mhat T := by
  have h0 : Tendsto (fun N => P {ω | Mhat N ω ∉ T}) atTop (𝓝 0) := by
    refine ic_select_union (fun N ω m => -2 * ell N ω m + c N (K m)) Mhat hmin T ?_
    intro m₁ hm₁
    obtain ⟨m₂, -, g, hg, hLR⟩ := hfalse m₁ hm₁
    refine ⟨m₂, ic_beaten_false (fun N ω => ell N ω m₁) (fun N ω => ell N ω m₂)
      (fun N => c N (K m₁)) (fun N => c N (K m₂)) hg hLR ?_⟩
    have := (hc (K m₂)).sub (hc (K m₁))
    simpa [sub_div] using this
  refine ⟨h0, ?_⟩
  have hc' : ∀ N, P {ω | Mhat N ω ∈ T} = 1 - P {ω | Mhat N ω ∉ T} := by
    intro N
    have : {ω | Mhat N ω ∉ T} = {ω | Mhat N ω ∈ T}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (hmeas N), ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  unfold SelectionConsistent
  simp_rw [hc']
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)

/-- Hansen, proof of Theorem 28.6, p. 916: the printed step "for any `α > 0`,
`n^{−1+α}(c(n, K₁) − c(n, K₂)) → 0`" does not follow from `c(n, K) = o(n)`: with
`c(n, K) = Kn/log n` (which is `o(n)`), `K₁ = 1`, `K₂ = 2`, `α = 1`, the sequence is
`−n/log n`, which does not tend to `0`. -/
theorem theorem_28_6_proof_step_false :
    (∀ q : ℕ, Tendsto (fun N : ℕ => (q * N / Real.log N : ℝ) / N) atTop (𝓝 0)) ∧
      ¬ Tendsto (fun N : ℕ => (N : ℝ) ^ ((-1 : ℝ) + 1) *
        ((1 : ℝ) * N / Real.log N - 2 * N / Real.log N)) atTop (𝓝 0) := by
  constructor
  · intro q
    have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ => (q : ℝ) * (Real.log N)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hlog).const_mul (q : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · intro h
    have e : ∀ N : ℕ, (N : ℝ) ^ ((-1 : ℝ) + 1) * ((1 : ℝ) * N / Real.log N - 2 * N / Real.log N)
        = -((N : ℝ) / Real.log N) := by
      intro N; rw [show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]; ring
    simp_rw [e] at h
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) / Real.log N) atTop (𝓝 0) := by
      simpa using h.neg
    -- but `n/log n ≥ √n/2 → ∞`
    have hge : ∀ᶠ N : ℕ in atTop, Real.sqrt N / 2 ≤ (N : ℝ) / Real.log N := by
      filter_upwards [eventually_gt_atTop 1] with N hN
      have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
      have hlogpos : 0 < Real.log N := Real.log_pos hN1
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
      have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
      have hlog : Real.log N ≤ 2 * Real.sqrt N := by
        have h := Real.log_le_sub_one_of_pos hs0
        have : Real.log N = 2 * Real.log (Real.sqrt N) := by
          rw [← Real.log_rpow hs0, Real.rpow_two, Real.sq_sqrt (by linarith)]
        linarith
      rw [le_div_iff₀ hlogpos]
      nlinarith
    have htop : Tendsto (fun N : ℕ => Real.sqrt N / 2) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    have := tendsto_atTop_mono' atTop hge htop
    exact not_tendsto_atTop_of_tendsto_nhds h2 this

/-- **Theorem 28.7** (Hansen, p. 884; proof p. 916, corrected): for nested true models
`M₁ ⊂ M₂` (with `r = K₂ − K₁ > 0`), if `LR = 2(ℓₙ(m₂) − ℓₙ(m₁)) →d χ²_r` and the penalty gap
is bounded, `c(n, K₂) − c(n, K₁) ≤ B` eventually (`c = O(1)`, `B = limsup(c(n, K₂) − c(n, K₁))`),
then `M₂` is selected (`LR > c(n, K₂) − c(n, K₁)`) with probability eventually at least
`δ > 0`: IC selection over-selects. -/
theorem theorem_28_7 {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (LR : ℕ → Ω → ℝ) (hLRm : ∀ N, Measurable (LR N))
    {Z : Ω' → ℝ} {r : ℕ} (hr : 0 < r) (hZ : HasLaw Z (chiSq r) P')
    (hconv : TendstoInDistribution LR atTop Z (fun _ => P) P') (gap : ℕ → ℝ) {B : ℝ}
    (hB : ∀ᶠ N in atTop, gap N ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ P.real {ω | gap N < LR N ω} := by
  have := chisq_isProbabilityMeasure hr
  have hcdf : ∀ v, P'.real {ω | Z ω ≤ v} = cdf (chiSq r) v := by
    intro v
    rw [cdf_eq_real, ← hZ.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
    rfl
  have hlim := (cdf_tendstoInDistribution_iff (fun N => (hLRm N).aemeasurable)
    hZ.aemeasurable).1 hconv B (by simp_rw [hcdf]; exact (cv_chiSq_continuous hr).continuousAt)
  rw [hcdf] at hlim
  have hlt : cdf (chiSq r) B < 1 := by
    have h1 := cv_chiSq_cdf_lt hr (x := max B 0 + 1) (y := B) (by positivity)
      (by linarith [le_max_left B 0])
    have h2 : cdf (chiSq r) (max B 0 + 1) ≤ 1 := cdf_le_one _ _
    linarith
  set δ := (1 - cdf (chiSq r) B) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨δ, hδ0, ?_⟩
  have hev : ∀ᶠ N in atTop, P.real {ω | LR N ω ≤ B} < cdf (chiSq r) B + δ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, hB] with N hN hBN
  have hcomp : P.real {ω | B < LR N ω} = 1 - P.real {ω | LR N ω ≤ B} := by
    have : {ω | B < LR N ω} = {ω | LR N ω ≤ B}ᶜ := by ext ω; simp
    rw [this, probReal_compl_eq_one_sub (measurableSet_le (hLRm N) measurable_const)]
  have hmono : P.real {ω | B < LR N ω} ≤ P.real {ω | gap N < LR N ω} :=
    measureReal_mono fun ω (hω : B < LR N ω) => lt_of_le_of_lt hBN hω
  linarith

/-- Hansen, proof of Theorem 28.7, p. 916: with the printed `B = limsup(c(n, K₁) − c(n, K₂))`
the step `P[LR > c(n, K₂) − c(n, K₁)] ≥ P[LR > B]` fails. For AIC (`c = 2K`, `r = 1`) the
printed `B` is `−2`; with `LR ≡ 0` (any law concentrated at zero) the left side is
`P[0 > 2] = 0` and the right side `P[0 > −2] = 1`. -/
theorem theorem_28_7_proof_printed_false {P : Measure Ω} [IsProbabilityMeasure P] :
    ¬ (P.real {ω | (2 : ℝ) * 1 < (fun _ => (0 : ℝ)) ω} ≥
      P.real {ω | (2 * 0 - 2 * 1 : ℝ) < (fun _ => (0 : ℝ)) ω}) := by
  norm_num

/-- Hansen, proof of Theorem 28.8, p. 916: for nested true models `m₁ ⊂ m₂`, if
`LR = 2(ℓₙ(m₂) − ℓₙ(m₁)) = O_p(1)` and `c(n, K₂) − c(n, K₁) → ∞` ((28.16)), then
`P[IC(m₂) ≤ IC(m₁)] → 0`. -/
theorem ic_beaten_overfit {P : Measure Ω} (ell₁ ell₂ : ℕ → Ω → ℝ) (c₁ c₂ : ℕ → ℝ)
    (hLR : IsOpOne P fun N ω => 2 * (ell₂ N ω - ell₁ N ω))
    (hc : Tendsto (fun N => c₂ N - c₁ N) atTop atTop) :
    Tendsto (fun N => P {ω | -2 * ell₂ N ω + c₂ N ≤ -2 * ell₁ N ω + c₁ N}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨M, hM⟩ := hLR ε hε
  filter_upwards [hM, hc.eventually_gt_atTop M] with N hN hcN
  refine le_trans (measure_mono fun ω hω => ?_) hN
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- **Theorem 28.8** (Hansen, p. 885): selection by `IC` is consistent for parsimonious models
if `c(n, K) = o(n)` and `c(n, K₂) − c(n, K₁) → ∞` for `K₂ > K₁` ((28.16)), given the inputs of
Theorem 28.6 for false models and, for every over-parameterised true model `m ∈ T \ M₀`, a
parsimonious model `m₀ ∈ M₀` with `K_{m₀} < K_m` and `LR = 2(ℓₙ(m) − ℓₙ(m₀)) = O_p(1)`. -/
theorem theorem_28_8 [Finite ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (ell : ℕ → Ω → ι → ℝ) (K : ι → ℕ) (c : ℕ → ℕ → ℝ) (Mhat : ℕ → Ω → ι)
    (hmin : ∀ N ω m, -2 * ell N ω (Mhat N ω) + c N (K (Mhat N ω)) ≤ -2 * ell N ω m + c N (K m))
    (hc : ∀ q, Tendsto (fun N : ℕ => c N q / N) atTop (𝓝 0))
    (hgap : ∀ q₁ q₂, q₁ < q₂ → Tendsto (fun N => c N q₂ - c N q₁) atTop atTop)
    (T M₀ : Set ι)
    (hfalse : ∀ m₁ ∉ T, ∃ m₂ ∈ T, ∃ g : ℝ, 0 < g ∧ TendstoInMeasure P
      (fun N ω => 2 * (ell N ω m₂ - ell N ω m₁) / N) atTop fun _ => g)
    (hover : ∀ m ∈ T, m ∉ M₀ → ∃ m₀ ∈ M₀, K m₀ < K m ∧
      IsOpOne P fun N ω => 2 * (ell N ω m - ell N ω m₀))
    (hmeas : ∀ N, MeasurableSet {ω | Mhat N ω ∈ M₀}) :
    ParsimoniousConsistent P Mhat M₀ := by
  have h0 : Tendsto (fun N => P {ω | Mhat N ω ∉ M₀}) atTop (𝓝 0) := by
    refine ic_select_union (fun N ω m => -2 * ell N ω m + c N (K m)) Mhat hmin M₀ ?_
    intro m hm
    by_cases hT : m ∈ T
    · obtain ⟨m₀, -, hK, hLR⟩ := hover m hT hm
      exact ⟨m₀, ic_beaten_overfit (fun N ω => ell N ω m₀) (fun N ω => ell N ω m)
        (fun N => c N (K m₀)) (fun N => c N (K m)) hLR (hgap _ _ hK)⟩
    · obtain ⟨m₂, -, g, hg, hLR⟩ := hfalse m hT
      refine ⟨m₂, ic_beaten_false (fun N ω => ell N ω m) (fun N ω => ell N ω m₂)
        (fun N => c N (K m)) (fun N => c N (K m₂)) hg hLR ?_⟩
      have := (hc (K m₂)).sub (hc (K m))
      simpa [sub_div] using this
  have hc' : ∀ N, P {ω | Mhat N ω ∈ M₀} = 1 - P {ω | Mhat N ω ∉ M₀} := by
    intro N
    have : {ω | Mhat N ω ∉ M₀} = {ω | Mhat N ω ∈ M₀}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (hmeas N), ENNReal.sub_sub_cancel ENNReal.one_ne_top
      prob_le_one]
  unfold ParsimoniousConsistent
  simp_rw [hc']
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)

/-- Hansen, p. 885: BIC satisfies (28.16), `c(n, K₂) − c(n, K₁) = (K₂ − K₁)log n → ∞`, and
`c(n, K) = K log n = o(n)`. -/
theorem ic_bic_conditions :
    (∀ q₁ q₂ : ℕ, q₁ < q₂ →
      Tendsto (fun N : ℕ => (q₂ : ℝ) * Real.log N - q₁ * Real.log N) atTop atTop) ∧
    ∀ q : ℕ, Tendsto (fun N : ℕ => (q : ℝ) * Real.log N / N) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
  · have hpos : (0 : ℝ) < q₂ - q₁ := by
      have : (q₁ : ℝ) < q₂ := by exact_mod_cast h
      linarith
    have := hlog.const_mul_atTop hpos
    refine this.congr fun N => ?_
    ring
  · have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (q : ℝ)
    simp only [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp [Function.comp, mul_div_assoc]

/-- Non-vacuity of Theorem 28.6: two models, the true `M₂` (log likelihood `n`) and the false
`M₁` (log likelihood `0`), zero penalty; every hypothesis holds and the minimiser `M̂ₙ = M₂`
is model selection consistent. -/
theorem theorem_28_6_instance :
    SelectionConsistent (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => true) {true} := by
  have h := theorem_28_6 (P := Measure.dirac ()) (fun N _ b => if b then (N : ℝ) else 0)
    (fun _ => 0) (fun _ _ => 0) (fun _ _ => true) ?_ ?_ {true} ?_ ?_
  · exact h.2
  · intro N ω m; cases m <;> simp
  · intro q; simp
  · intro m₁ hm₁
    have hf : m₁ = false := by simpa using hm₁
    subst hf
    refine ⟨true, rfl, 2, two_pos, ?_⟩
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have : {x : Unit | ε ≤ dist (2 * ((if true = true then (N : ℝ) else 0) -
        if false = true then (N : ℝ) else 0) / N) 2} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      simp [hN', hε]
    rw [this, measure_empty]
  · intro N; exact MeasurableSet.of_discrete

/-- Non-vacuity of Theorem 28.7: on the `χ²₁` probability space, `LRₙ = Z ~ χ²₁` for every `n`
and AIC's penalty gap `2`; the larger model is selected with probability eventually at least
some `δ > 0`. -/
theorem theorem_28_7_instance :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, δ ≤ (chiSq 1).real {x | (fun _ : ℕ => (2 : ℝ)) N <
      (fun (_ : ℕ) (x : ℝ) => x) N x} := by
  have := chisq_isProbabilityMeasure (k := 1) one_pos
  refine theorem_28_7 (P := chiSq 1) (P' := chiSq 1) (fun _ x => x) (fun _ => measurable_id)
    one_pos (HasLaw.id) ?_ (fun _ => 2) (Eventually.of_forall fun _ => le_rfl)
  exact ⟨fun _ => aemeasurable_id, aemeasurable_id, by simpa using tendsto_const_nhds⟩

/-- Non-vacuity of Theorem 28.8: two true nested models with equal fit (`ℓ = 0`), `K = 1, 2`,
and the BIC penalty `K log n`; every hypothesis holds and BIC selects the parsimonious model. -/
theorem theorem_28_8_instance :
    ParsimoniousConsistent (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) => false) {false} := by
  obtain ⟨hgap, hc⟩ := ic_bic_conditions
  refine theorem_28_8 (P := Measure.dirac ()) (fun _ _ _ => 0) (fun b => if b then 2 else 1)
    (fun N q => q * Real.log N) (fun _ _ => false) ?_ hc ?_ {false, true} {false} ?_ ?_ ?_
  · intro N ω m
    have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    cases m
    · simp
    · simp; linarith
  · intro q₁ q₂ h; simpa [sub_mul] using hgap q₁ q₂ h
  · intro m₁ hm₁; cases m₁ <;> simp at hm₁
  · intro m _ hm
    have hm' : m = true := by simpa using hm
    subst hm'
    refine ⟨false, rfl, by simp, fun ε hε => ⟨0, Eventually.of_forall fun N => ?_⟩⟩
    simp
  · intro N; exact MeasurableSet.of_discrete

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The focused information criterion (Hansen, §28.14)

Hansen, *Econometrics* (2022), §28.14, pp. 887–889: the Claeskens–Hjort FIC for a scalar focus
`μ = g(θ)` under restrictions `r(θ) = 0`, its least-squares form, the adjusted FIC*
(28.19)–(28.20) and the two-model rule; the heuristic derivation on p. 889.

Proved:
* the FIC (`fic`), and the least-squares formula is the FIC with `V̂ = σ̂²(X'X)⁻¹` and the
  constrained least-squares estimator `β̃ = β̂ − (X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'β̂` (`fic_ls`);
* the restricted variance `V̂_μ̃ = G'(V − VR(R'VR)⁻¹R'V)G` and
  `V̂_μ̂ − V̂_μ̃ = (R'VG)'(R'VR)⁻¹(R'VG) ≥ 0` (`fic_var_diff`, `fic_var_diff_nonneg`);
* the adjusted focus `F* = n(F + 2 mse μ̂) = n(mse μ̃ + mse μ̂)` (`fic_adjusted_focus`) and
  FIC* (28.19) = (28.20) (`eq_28_19_28_20`);
* the two-model rule, corrected: comparing FIC* of the two models, the restricted model is
  selected iff `(μ̃ − μ̂)² + 2V̂_μ̃ < 2V̂_μ̂`, iff `(μ̃ − μ̂)²/(V̂_μ̂ − V̂_μ̃) < 2`
  (`fic_two_model_rule`); the printed condition `(μ̃ − μ̂)² + 2V̂_μ̃ < 0` is impossible
  (`fic_printed_rule_impossible`) and the printed ratio `(μ̃ − μ̂)²/V̂_μ̃ < 2` is not equivalent
  (`fic_printed_ratio_false`);
* the bias of the plug-in `B̂ = (μ̂ − μ̃)²`: `E[B̂] = (E[μ̂ − μ̃])² + var(μ̂ − μ̃)`
  (`fic_bias_plugin`), the step of the heuristic derivation on p. 889.
-/

namespace Hansen.ModelSelection

open Matrix MeasureTheory

variable {k q : Type*} [Fintype k] [Fintype q] [DecidableEq k] [DecidableEq q]

/-- Hansen, p. 887: the Claeskens–Hjort FIC `(μ̃ − μ̂)² − 2Ĝ'V̂R̂(R̂'V̂R̂)⁻¹R̂'V̂Ĝ`, with
`d = μ̃ − μ̂`. -/
noncomputable def fic (d : ℝ) (G : k → ℝ) (V : Matrix k k ℝ) (R : Matrix k q ℝ) : ℝ :=
  d ^ 2 - 2 * (G ⬝ᵥ ((V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ G))

/-- Hansen, p. 888: the restricted-model variance `V̂_μ̃ = G'(I − VR(R'VR)⁻¹R')VG`. -/
noncomputable def ficVarR (G : k → ℝ) (V : Matrix k k ℝ) (R : Matrix k q ℝ) : ℝ :=
  G ⬝ᵥ ((V - V * R * (Rᵀ * V * R)⁻¹ * Rᵀ * V) *ᵥ G)

omit [DecidableEq k] in
/-- Hansen, pp. 888–889: `V̂_μ̂ − V̂_μ̃ = G'VR(R'VR)⁻¹R'VG = (R'VG)'(R'VR)⁻¹(R'VG)` for a
symmetric `V`. -/
theorem fic_var_diff (G : k → ℝ) {V : Matrix k k ℝ} (hV : Vᵀ = V) (R : Matrix k q ℝ) :
    G ⬝ᵥ (V *ᵥ G) - ficVarR G V R =
      (Rᵀ *ᵥ (V *ᵥ G)) ⬝ᵥ ((Rᵀ * V * R)⁻¹ *ᵥ (Rᵀ *ᵥ (V *ᵥ G))) := by
  rw [ficVarR, sub_mulVec, dotProduct_sub, sub_sub_cancel]
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec G V, ← mulVec_transpose, hV, dotProduct_mulVec _ R,
    ← mulVec_transpose]

omit [DecidableEq k] in
/-- Hansen, p. 889: restricting reduces the variance, `V̂_μ̂ − V̂_μ̃ ≥ 0`, for `V > 0` and `R` of
full column rank. -/
theorem fic_var_diff_nonneg (G : k → ℝ) {V : Matrix k k ℝ} (hV : V.PosDef) {R : Matrix k q ℝ}
    (hR : Function.Injective R.mulVec) : 0 ≤ G ⬝ᵥ (V *ᵥ G) - ficVarR G V R := by
  have hVt : Vᵀ = V := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  rw [fic_var_diff G hVt R]
  have hpd : (Rᵀ * V * R).PosDef := by
    have := hV.conjTranspose_mul_mul_same hR
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (Rᵀ *ᵥ (V *ᵥ G))
  simpa using this

omit [DecidableEq k] in
/-- Hansen, p. 888: the least-squares FIC
`(G'(X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'β̂)² − 2σ̂²G'(X'X)⁻¹R(R'(X'X)⁻¹R)⁻¹R'(X'X)⁻¹G` is the FIC with
`V̂ = σ̂²(X'X)⁻¹` and `μ̃ − μ̂ = G'(β̃ − β̂)`, `β̃` the constrained least-squares estimator under
`R'β = 0`. Here `A = (X'X)⁻¹`. -/
theorem fic_ls (G : k → ℝ) (A : Matrix k k ℝ) (R : Matrix k q ℝ)
    (hRA : (Rᵀ * A * R).det ≠ 0) (bh : k → ℝ) {s2 : ℝ} (hs : s2 ≠ 0) :
    fic (G ⬝ᵥ ((bh - (A * R * (Rᵀ * A * R)⁻¹ * Rᵀ) *ᵥ bh) - bh)) G (s2 • A) R =
      (G ⬝ᵥ ((A * R * (Rᵀ * A * R)⁻¹ * Rᵀ) *ᵥ bh)) ^ 2 -
        2 * s2 * (G ⬝ᵥ ((A * R * (Rᵀ * A * R)⁻¹ * Rᵀ * A) *ᵥ G)) := by
  have := invertibleOfNonzero hs
  have hinv : (Rᵀ * (s2 • A) * R)⁻¹ = s2⁻¹ • (Rᵀ * A * R)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.inv_smul _ s2 (isUnit_iff_ne_zero.mpr hRA),
      invOf_eq_inv]
  have hmat : s2 • A * R * (Rᵀ * (s2 • A) * R)⁻¹ * Rᵀ * (s2 • A) =
      s2 • (A * R * (Rᵀ * A * R)⁻¹ * Rᵀ * A) := by
    rw [hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; field_simp
  rw [fic, hmat, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_sub_cancel_left,
    dotProduct_neg, neg_sq]
  ring

/-- Hansen, p. 888: the adjusted focus `F* = n(F + 2 mse μ̂) = n(mse μ̃ + mse μ̂)` with
`F = mse μ̃ − mse μ̂`. -/
theorem fic_adjusted_focus (n mt mh : ℝ) : n * ((mt - mh) + 2 * mh) = n * (mt + mh) := by ring

/-- Hansen, (28.19)–(28.20), p. 888: `FIC* = n(μ̃ − μ̂)² + 2nV̂_μ̃ = n(μ̃ − μ̂)² + 2ns(μ̃)²` with
the
standard error `s(μ̃) = V̂_μ̃^{1/2}` (`V̂_μ̃ ≥ 0`). -/
theorem eq_28_19_28_20 (n d Vt : ℝ) (hV : 0 ≤ Vt) :
    n * d ^ 2 + 2 * n * Vt = n * d ^ 2 + 2 * n * Real.sqrt Vt ^ 2 := by
  rw [Real.sq_sqrt hV]

/-- Hansen, p. 888 (corrected): comparing two models, the unrestricted one has
`FIC* = 2nV̂_μ̂` (there `μ̃ = μ̂`) and the restricted one `n(μ̃ − μ̂)² + 2nV̂_μ̃`. For `n > 0` FIC
selects the restricted model iff `(μ̃ − μ̂)² + 2V̂_μ̃ < 2V̂_μ̂`, and when `V̂_μ̂ > V̂_μ̃` iff
`(μ̃ − μ̂)²/(V̂_μ̂ − V̂_μ̃) < 2` — a squared t-ratio using the variance of the difference. -/
theorem fic_two_model_rule {n d Vt Vh : ℝ} (hn : 0 < n) :
    (n * d ^ 2 + 2 * n * Vt < n * (0 : ℝ) ^ 2 + 2 * n * Vh ↔ d ^ 2 + 2 * Vt < 2 * Vh) ∧
      (Vt < Vh → (d ^ 2 + 2 * Vt < 2 * Vh ↔ d ^ 2 / (Vh - Vt) < 2)) := by
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro hlt
    rw [div_lt_iff₀ (by linarith)]
    constructor <;> intro h <;> linarith

/-- Hansen, p. 888: the printed rule "FIC selects the restricted model if
`(μ̃ − μ̂)² + 2V̂_μ̃ < 0`" can never hold (`V̂_μ̃ ≥ 0`). -/
theorem fic_printed_rule_impossible (d Vt : ℝ) (hV : 0 ≤ Vt) : ¬ (d ^ 2 + 2 * Vt < 0) := by
  intro h; nlinarith [sq_nonneg d]

/-- Hansen, p. 888: the printed "same as `(μ̃ − μ̂)²/V̂_μ̃ < 2`" is not the FIC choice: with
`μ̃ − μ̂ = 1`, `V̂_μ̃ = 1`, `V̂_μ̂ = 6/5` the printed ratio is `1 < 2` but FIC prefers the
unrestricted model (`1 + 2 > 12/5`). -/
theorem fic_printed_ratio_false :
    (1 : ℝ) ^ 2 / 1 < 2 ∧ ¬ ((1 : ℝ) ^ 2 + 2 * 1 < 2 * (6 / 5)) := by norm_num

/-- Hansen, p. 889: the plug-in `B̂ = (μ̂ − μ̃)²` is biased:
`E[B̂] = (E[μ̂ − μ̃])² + var(μ̂ − μ̃)` for a square-integrable difference `D = μ̂ − μ̃`. -/
theorem fic_bias_plugin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} (hD : Integrable D P) (hD2 : Integrable (fun ω => D ω ^ 2) P) :
    ∫ ω, D ω ^ 2 ∂P = (∫ ω, D ω ∂P) ^ 2 + ∫ ω, (D ω - ∫ ω', D ω' ∂P) ^ 2 ∂P := by
  set m := ∫ ω, D ω ∂P
  have hpt : ∀ ω, (D ω - m) ^ 2 = D ω ^ 2 - 2 * m * D ω + m ^ 2 := fun ω => by ring
  simp_rw [hpt]
  have i1 : Integrable (fun ω => D ω ^ 2 - 2 * m * D ω) P := hD2.sub (hD.const_mul _)
  rw [integral_add i1 (integrable_const _),
    integral_sub hD2 (hD.const_mul _), integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The James–Stein estimator (Hansen, §§28.20, 28.24)

Hansen, *Econometrics* (2022), §28.20, pp. 896–897 (Theorem 28.12, proof deferred to
*Probability and Statistics for Economists*, Theorem 15.3), §28.24, p. 901 (group James–Stein) and
Exercise 28.8 (p. 920).

**Setting.** `X ~ N(θ, I_K)` is the product law `jsGauss θ` of independent `N(θₖ, 1)`
coordinates on `ℝ^K` (`K = n + 1`), the form in which F3 proves Stein's lemma. `S(x) = Σₖxₖ²`
(`jsS`) and `λ = ‖θ‖²`. The general case `θ̂ ~ N(θ, V)` with weight `W = V⁻¹` is reduced to it by
whitening: for any `C` with `C'C = V⁻¹`, `x = Cθ̂ ~ N(Cθ, I)`, `(θ̃ − θ)'V⁻¹(θ̃ − θ) = ‖C(θ̃ − θ)‖²`
and `θ̂'V⁻¹θ̂ = ‖Cθ̂‖²`.

Proved:
* the law of `S(X)` is `χ²_K(λ)` (`js_map_S`, via F3 `gq_coord`, `nc_hasLaw`);
* `E[χ²_K(λ)⁻¹] ≤ E[χ²_K⁻¹] = 1/(K − 2)` for `K ≥ 3` (stochastic monotonicity F3 `nc_mono` and
  the layer-cake formula; `js_lintegral_inv_le`, `js_chisq_inv_mean`), so `1/S(X)` is integrable
  (`js_integrable_invS`) with `0 < E[1/S] ≤ 1/(K − 2)` (`js_invS_pos`, `js_invS_le`);
* Stein's identity for the James–Stein field `g(x) = x/S(x)`:
  `E[(X − θ)'X/S(X)] = (K − 2)E[1/S(X)]` (`js_stein`, from F3 `stein_div`);
* the risk `E‖(1 − c/S)X − θ‖² = K − (2c(K − 2) − c²)E[Q_K⁻¹]`, `Q_K ~ χ²_K(λ)`
  (`js_risk`);
* **Theorem 28.12** for `V = I` (`theorem_28_12_std`) and for general `V` via whitening
  (`theorem_28_12`), with an instance (`theorem_28_12_instance`);
* group James–Stein (§28.24): with a block-diagonal weight the WMSE is the sum of the block
  WMSEs, so the unadjusted group estimator dominates (`js_group`); Theorem 28.15 with the
  positive-part blocks is in `PositivePart`;
* **Exercise 28.8** (Theorem 28.14 for the unadjusted estimator, `V = I`, `r = 0`) is in
  `Restrictions`.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix NNReal Econometrics.SamplingDistributions Filter
open scoped ENNReal

/-- The law `N(θ, I_K)` as the product of the coordinate laws `N(θₖ, 1)`. -/
noncomputable def jsGauss {K : ℕ} (θ : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun k => gaussianReal (θ k) 1

/-- `S(x) = Σₖ xₖ² = x'x`. -/
def jsS {K : ℕ} (x : Fin K → ℝ) : ℝ := ∑ k, x k ^ 2

theorem js_isProb {K : ℕ} (θ : Fin K → ℝ) : IsProbabilityMeasure (jsGauss θ) := by
  unfold jsGauss; infer_instance

theorem js_measurable_S {K : ℕ} : Measurable (jsS (K := K)) := by
  unfold jsS; fun_prop

theorem js_S_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ jsS x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem js_sq_le_S {K : ℕ} (x : Fin K → ℝ) (i : Fin K) : x i ^ 2 ≤ jsS x :=
  Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `N(θ, I)` is the image of the standard Gaussian on `ℝ^K` under `z ↦ θ + z`. -/
theorem js_gauss_eq_map {K : ℕ} (θ : Fin K → ℝ) :
    jsGauss θ = (stdGaussian (EuclideanSpace ℝ (Fin K))).map
      (fun z => θ + WithLp.ofLp z) := by
  obtain ⟨h1, -, -⟩ := gq_coord (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin K))))
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) => WithLp.ofLp z :=
    WithLp.measurable_ofLp 2 _
  have e : (fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z) =
      (fun x : Fin K → ℝ => fun k => x k + θ k) ∘ fun z => WithLp.ofLp z := by
    funext z; ext k; simp [add_comm]
  rw [e, ← Measure.map_map (by fun_prop) hm]
  have h1' := h1.map_eq
  simp only [id_eq] at h1'
  rw [h1', Measure.pi_map_pi (fun k => (measurable_add_const (θ k)).aemeasurable)]
  unfold jsGauss
  congr 1; funext k
  rw [gaussianReal_map_add_const, zero_add]

/-- Hansen, Theorem 28.12, p. 896: the law of `S(X) = X'X` for `X ~ N(θ, I_K)` is the
noncentral `χ²_K(λ)`, `λ = θ'θ` (F3 `nc_hasLaw`). -/
theorem js_map_S {K : ℕ} (θ : Fin K → ℝ) :
    (jsGauss θ).map jsS = ncChiSq K (jsS θ) := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  rw [js_gauss_eq_map, Measure.map_map js_measurable_S hm]
  have h := (nc_hasLaw (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin K))))
    (WithLp.toLp 2 θ)).map_eq
  simp only [Fintype.card_fin, id_eq] at h
  have e1 : jsS ∘ (fun z : EuclideanSpace ℝ (Fin K) => θ + WithLp.ofLp z) =
      fun z => ‖z + WithLp.toLp 2 θ‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, jsS, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      Pi.add_apply, add_comm]
  have e2 : ‖WithLp.toLp 2 θ‖ ^ 2 = jsS θ := by
    simp [EuclideanSpace.real_norm_sq_eq, jsS]
  rw [e1, h, e2]

/-- Under a product of nondegenerate Gaussians on `Fin m → ℝ`, `m ≥ 1`, the origin
`{y | Σⱼyⱼ² = 0}` is a null set. -/
theorem js_null_S_zero {m : ℕ} (μ : Fin (m + 1) → ℝ) :
    (Measure.pi fun j : Fin (m + 1) => gaussianReal (μ j) 1) {y | jsS y = 0} = 0 := by
  have hsub : {y : Fin (m + 1) → ℝ | jsS y = 0} ⊆ (fun y => y 0) ⁻¹' {0} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have := js_sq_le_S y 0
    rw [hy] at this
    exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  refine measure_mono_null hsub ?_
  have hmp := measurePreserving_eval (fun j : Fin (m + 1) => gaussianReal (μ j) 1) 0
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), hmp.map_eq]
  have := nullSingletonClass_gaussianReal (μ := μ 0) (v := 1) one_ne_zero
  exact measure_singleton 0

/-- `E[χ²_K⁻¹] = 1/(K − 2)` for `K ≥ 3` (F3 `chisq_gamma_rpow_exp` with `p = −1`). -/
theorem js_chisq_inv_mean {K : ℕ} (hK : 2 < K) :
    Integrable (fun x : ℝ => x⁻¹) (chiSq K) ∧ ∫ x, x⁻¹ ∂(chiSq K) = 1 / ((K : ℝ) - 2) := by
  have hK' : (2 : ℝ) < K := by exact_mod_cast hK
  have ha : (0 : ℝ) < (K : ℝ) / 2 := by positivity
  obtain ⟨hi, hv⟩ := chisq_gamma_rpow_exp (a := (K : ℝ) / 2) (r := 1 / 2) (p := -1) (t := 0) ha
    (by norm_num) (by linarith) (by norm_num)
  have hae : (fun x : ℝ => x ^ (-1 : ℝ) * Real.exp (0 * x)) =ᵐ[chiSq K] fun x => x⁻¹ := by
    filter_upwards [chisq_ae_pos K] with x hx
    simp [Real.rpow_neg_one]
  refine ⟨(hi.congr hae), ?_⟩
  rw [← integral_congr_ae hae, show chiSq K = gammaMeasure ((K : ℝ) / 2) (1 / 2) from rfl, hv]
  have hg : Real.Gamma ((K : ℝ) / 2) = ((K : ℝ) / 2 + -1) * Real.Gamma ((K : ℝ) / 2 + -1) := by
    rw [← Real.Gamma_add_one (by linarith)]; ring_nf
  rw [hg]
  have hG : 0 < Real.Gamma ((K : ℝ) / 2 + -1) := Real.Gamma_pos_of_pos (by linarith)
  generalize Real.Gamma ((K : ℝ) / 2 + -1) = G at hG ⊢
  have h2 : (1 / (1 / 2 - 0) : ℝ) = 2 := by norm_num
  rw [h2, Real.rpow_add (by norm_num), Real.rpow_neg_one, Real.div_rpow (by norm_num)
    (by norm_num), Real.one_rpow]
  have hp : (0 : ℝ) < 2 ^ ((K : ℝ) / 2) := by positivity
  generalize (2 : ℝ) ^ ((K : ℝ) / 2) = t at hp ⊢
  have hK2 : (K : ℝ) / 2 + -1 ≠ 0 := by linarith
  have hK3 : (K : ℝ) - 2 ≠ 0 := by linarith
  have hK4 : -2 + (K : ℝ) ≠ 0 := by linarith
  field_simp
  ring_nf
  field_simp
  ring

/-- The noncentral `χ²_K(λ)` law is carried by `[0, ∞)`. -/
theorem js_nc_ae_nonneg (K : ℕ) (lam : ℝ) : ∀ᵐ x ∂(ncChiSq K lam), 0 ≤ x := by
  rw [ncChiSq, ae_map_iff (by fun_prop) measurableSet_Ici]
  exact ae_of_all _ fun z => by positivity

/-- The layer-cake comparison behind `E[χ²_K(λ)⁻¹] ≤ E[χ²_K⁻¹]`: stochastic monotonicity
(F3 `nc_mono`) gives `∫⁻ (x⁻¹)⁺ dχ²_K(λ) ≤ ∫⁻ (x⁻¹)⁺ dχ²_K`. -/
theorem js_lintegral_inv_le {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(ncChiSq K lam) ≤ ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(chiSq K) := by
  have := nc_isProbabilityMeasure K lam
  have := chisq_isProbabilityMeasure hK
  set g : ℝ → ℝ := fun x => (max x 0)⁻¹ with hg
  have hgm : Measurable g := (measurable_id.max measurable_const).inv
  have hofr : ∀ x : ℝ, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (g x) := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [hg]; simp only [max_eq_right hx, _root_.inv_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.2 (inv_nonpos.2 hx)
    · rw [hg]; simp only [max_eq_left hx.le]
  have hg0 : ∀ x, 0 ≤ g x := fun x => inv_nonneg.2 (le_max_right _ _)
  simp_rw [hofr]
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hgm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg0) hgm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have hset : {x | t < g x} ⊆ Set.Iic t⁻¹ := by
    intro x hx
    simp only [Set.mem_ofPred_eq, hg] at hx
    simp only [Set.mem_Iic]
    rcases le_or_gt x 0 with h0 | h0
    · linarith [inv_pos.2 ht]
    · rw [max_eq_left h0.le] at hx
      exact (le_inv_comm₀ ht h0).1 hx.le
  have hcov : Set.Iic t⁻¹ ⊆ {x | t < g x} ∪ (Set.Iic 0 ∪ {t⁻¹}) := by
    intro x hx
    simp only [Set.mem_Iic] at hx
    rcases le_or_gt x 0 with h0 | h0
    · exact Or.inr (Or.inl h0)
    · rcases eq_or_lt_of_le hx with he | hlt
      · exact Or.inr (Or.inr he)
      · left
        simp only [Set.mem_ofPred_eq, hg, max_eq_left h0.le]
        rw [lt_inv_comm₀ ht h0]; exact hlt
  have hnull : chiSq K (Set.Iic 0 ∪ {t⁻¹}) = 0 := by
    refine measure_union_null ?_ (chisq_singleton K _)
    have h := chisq_ae_pos K
    rw [ae_iff] at h
    refine measure_mono_null (fun x hx => ?_) h
    simp only [Set.mem_Iic] at hx
    simp only [Set.mem_ofPred_eq, not_lt]; exact hx
  calc ncChiSq K lam {x | t < g x} ≤ ncChiSq K lam (Set.Iic t⁻¹) := measure_mono hset
    _ ≤ ncChiSq K 0 (Set.Iic t⁻¹) := nc_mono hK hl _
    _ = chiSq K (Set.Iic t⁻¹) := by rw [nc_zero hK]
    _ ≤ chiSq K ({x | t < g x} ∪ (Set.Iic 0 ∪ {t⁻¹})) := measure_mono hcov
    _ ≤ chiSq K {x | t < g x} + chiSq K (Set.Iic 0 ∪ {t⁻¹}) := measure_union_le _ _
    _ = chiSq K {x | t < g x} := by rw [hnull, add_zero]

/-- `E[χ²_K(λ)⁻¹]` is finite and at most `1/(K − 2)` for `K ≥ 3` (the James–Stein improvement is
largest at `λ = 0`, Hansen p. 897). -/
theorem js_nc_inv {K : ℕ} (hK : 2 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    Integrable (fun x : ℝ => x⁻¹) (ncChiSq K lam) ∧
      ∫ x, x⁻¹ ∂(ncChiSq K lam) ≤ 1 / ((K : ℝ) - 2) := by
  have hK0 : 0 < K := by omega
  have := nc_isProbabilityMeasure K lam
  have := chisq_isProbabilityMeasure hK0
  obtain ⟨hci, hcv⟩ := js_chisq_inv_mean hK
  have hnn : 0 ≤ᵐ[ncChiSq K lam] fun x : ℝ => x⁻¹ := by
    filter_upwards [js_nc_ae_nonneg K lam] with x hx using inv_nonneg.2 hx
  have hcnn : 0 ≤ᵐ[chiSq K] fun x : ℝ => x⁻¹ := by
    filter_upwards [chisq_ae_nonneg K] with x hx using inv_nonneg.2 hx
  have hle := js_lintegral_inv_le hK0 hl
  have hfin : ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(chiSq K) < ∞ :=
    (hasFiniteIntegral_iff_ofReal hcnn).1 hci.2
  have hint : Integrable (fun x : ℝ => x⁻¹) (ncChiSq K lam) :=
    ⟨measurable_inv.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hle hfin)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn measurable_inv.aestronglyMeasurable, ← hcv,
    integral_eq_lintegral_of_nonneg_ae hcnn measurable_inv.aestronglyMeasurable]
  exact ENNReal.toReal_mono hfin.ne hle

/-- Hansen, Theorem 28.12: for `X ~ N(θ, I_K)`, `K ≥ 3`, `1/S(X)` is integrable and
`E[1/S(X)] = E[Q_K⁻¹] ≤ 1/(K − 2)`, `Q_K ~ χ²_K(λ)`, `λ = θ'θ`. -/
theorem js_integrable_invS {K : ℕ} (hK : 2 < K) (θ : Fin K → ℝ) :
    Integrable (fun x => (jsS x)⁻¹) (jsGauss θ) ∧
      ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) = ∫ q, q⁻¹ ∂(ncChiSq K (jsS θ)) ∧
        ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) ≤ 1 / ((K : ℝ) - 2) := by
  obtain ⟨hi, hb⟩ := js_nc_inv hK (js_S_nonneg θ)
  rw [← js_map_S] at hi hb
  have hS := js_measurable_S (K := K)
  have he : ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) = ∫ q, q⁻¹ ∂((jsGauss θ).map jsS) :=
    (integral_map hS.aemeasurable measurable_inv.aestronglyMeasurable).symm
  refine ⟨(integrable_map_measure measurable_inv.aestronglyMeasurable hS.aemeasurable).1 hi,
    by rw [he, js_map_S], by rw [he]; exact hb⟩

/-- `S(X) > 0` almost surely under `N(θ, I_K)`, `K ≥ 1`. -/
theorem js_S_pos_ae {n : ℕ} (θ : Fin (n + 1) → ℝ) : ∀ᵐ x ∂(jsGauss θ), 0 < jsS x := by
  have h := js_null_S_zero θ
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  simp only [Set.mem_ofPred_eq, not_lt] at hx ⊢
  exact le_antisymm hx (js_S_nonneg x)

/-- `E[1/S(X)] > 0` (so the James–Stein improvement is strict). -/
theorem js_invS_pos {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    0 < ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have := js_isProb θ
  have hi := (js_integrable_invS (by omega) θ).1
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => inv_nonneg.2 (js_S_nonneg x))
    hi]
  have hsupp : {x : Fin (n + 1) → ℝ | 0 < jsS x} ⊆ Function.support fun x => (jsS x)⁻¹ := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Function.mem_support, ne_eq, inv_eq_zero]; exact hx.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  have h1 : jsGauss θ {x | 0 < jsS x} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_lt measurable_const js_measurable_S)]
    have := js_S_pos_ae θ
    rw [ae_iff] at this
    have e : {x : Fin (n + 1) → ℝ | 0 < jsS x}ᶜ = {a | ¬ 0 < jsS a} := rfl
    rw [e]; exact this
  rw [h1]; exact one_pos

/-- `S` after inserting a coordinate: `S(insertNth i s y) = s² + S(y)`. -/
theorem js_S_insertNth {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) :
    jsS (i.insertNth s y) = s ^ 2 + jsS y := by
  unfold jsS
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]

/-- `|xᵢ/S(x)| ≤ 1 + 1/S(x)`. -/
theorem js_abs_div_le {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    |x i / jsS x| ≤ 1 + (jsS x)⁻¹ := by
  have hS := js_S_nonneg x
  have hsq := js_sq_le_S x i
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; simp
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    rcases le_or_gt |x i| 1 with h1 | h1
    · linarith
    · have : |x i| ≤ x i ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x i)]
      linarith

/-- `|(S(x) − 2xᵢ²)/S(x)²| ≤ 1/S(x)`. -/
theorem js_abs_dg_le {K : ℕ} (x : Fin K → ℝ) (i : Fin K) :
    |(jsS x - 2 * x i ^ 2) / jsS x ^ 2| ≤ (jsS x)⁻¹ := by
  have hS := js_S_nonneg x
  have hsq := js_sq_le_S x i
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0]; simp
  · have hp2 : 0 < jsS x ^ 2 := by positivity
    rw [abs_div, abs_of_pos hp2, div_le_iff₀ hp2]
    have : (jsS x)⁻¹ * jsS x ^ 2 = jsS x := by field_simp
    rw [this, abs_le]
    constructor <;> nlinarith [sq_nonneg (x i)]

/-- The divergence of the James–Stein field: `Σᵢ ∂ᵢ(xᵢ/S) = Σᵢ(S − 2xᵢ²)/S² = (K − 2)/S`. -/
theorem js_div_field {K : ℕ} (x : Fin K → ℝ) :
    ∑ i, (jsS x - 2 * x i ^ 2) / jsS x ^ 2 = ((K : ℝ) - 2) * (jsS x)⁻¹ := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change ((K : ℝ) * jsS x - 2 * jsS x) / jsS x ^ 2 = _
  rcases eq_or_ne (jsS x) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

/-- `E[(Xᵢ − θᵢ)²] = 1` under `N(θ, I)`. -/
theorem js_coord_var {K : ℕ} (θ : Fin K → ℝ) (i : Fin K) :
    Integrable (fun x : Fin K → ℝ => (x i - θ i) ^ 2) (jsGauss θ) ∧
      ∫ x, (x i - θ i) ^ 2 ∂(jsGauss θ) = 1 := by
  have hmp := measurePreserving_eval (fun k : Fin K => gaussianReal (θ k) 1) i
  have hm2 : Integrable (fun y : ℝ => (y - θ i) ^ 2) (gaussianReal (θ i) 1) := by
    have h1 := (memLp_id_gaussianReal (μ := θ i) (v := 1) 2)
    exact (h1.sub (memLp_const (θ i))).integrable_sq
  refine ⟨hmp.integrable_comp_of_integrable hm2, ?_⟩
  unfold jsGauss
  have e := integral_map (μ := Measure.pi fun k : Fin K => gaussianReal (θ k) 1)
    (φ := Function.eval i) (f := fun y : ℝ => (y - θ i) ^ 2) (measurable_pi_apply i).aemeasurable
    (by fun_prop)
  rw [hmp.map_eq] at e
  change ∫ x, (Function.eval i x - θ i) ^ 2 ∂(Measure.pi fun k => gaussianReal (θ k) 1) = 1
  rw [← e]
  have hv := variance_fun_id_gaussianReal (μ := θ i) (v := 1)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at hv
  simpa using hv

/-- `xᵢ²/S(x)` is integrable (bounded by one). -/
theorem js_integrable_sq_div {K : ℕ} (θ : Fin K → ℝ) (i : Fin K) :
    Integrable (fun x : Fin K → ℝ => x i ^ 2 / jsS x) (jsGauss θ) := by
  have := js_isProb θ
  refine (integrable_const (1 : ℝ)).mono'
    (((measurable_pi_apply i).pow_const 2).div js_measurable_S).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (js_S_nonneg x))]
  exact div_le_one_of_le₀ (js_sq_le_S x i) (js_S_nonneg x)

/-- Stein's identity for the James–Stein field `g(x) = x/S(x)` (F3 `stein_div`): for
`X ~ N(θ, I_K)`, `K ≥ 3`, `E[(X − θ)'X/S(X)] = (K − 2)E[1/S(X)]`. -/
theorem js_stein {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    ∫ x, ∑ i, (x i - θ i) * (x i / jsS x) ∂(jsGauss θ) =
      ((n + 1 : ℕ) - 2 : ℝ) * ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have hK : 2 < n + 1 := by omega
  obtain ⟨hinv, -, -⟩ := js_integrable_invS hK θ
  have := js_isProb θ
  have hb : Integrable (fun x => 1 + (jsS x)⁻¹) (jsGauss θ) := (integrable_const 1).add hinv
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => x i / jsS x) (jsGauss θ) := fun i =>
    hb.mono' ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have h1 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := fun i => by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have h2 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => (jsS x - 2 * x i ^ 2) / jsS x ^ 2)
      (jsGauss θ) := fun i =>
    hinv.mono' ((js_measurable_S.sub (((measurable_pi_apply i).pow_const 2).const_mul 2)).div
      (js_measurable_S.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_dg_le x i)
  have hd : ∀ i : Fin (n + 1), ∀ᵐ y ∂(Measure.pi fun j : Fin n =>
      gaussianReal (θ (i.succAbove j)) 1), ∀ t, HasDerivAt
        (fun s => (i.insertNth s y : Fin (n + 1) → ℝ) i / jsS (i.insertNth s y))
        ((jsS (i.insertNth t y) - 2 * (i.insertNth t y : Fin (n + 1) → ℝ) i ^ 2) /
          jsS (i.insertNth t y) ^ 2) t := by
    intro i
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    have h0 := js_null_S_zero (fun j : Fin (m + 1) => θ (i.succAbove j))
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy t
    have ha : 0 < jsS y := lt_of_le_of_ne (js_S_nonneg y) (Ne.symm hy)
    simp only [Fin.insertNth_apply_same, js_S_insertNth]
    have hne : t ^ 2 + jsS y ≠ 0 := by positivity
    have hder : HasDerivAt (fun s => s / (s ^ 2 + jsS y))
        ((t ^ 2 + jsS y - 2 * t ^ 2) / (t ^ 2 + jsS y) ^ 2) t := by
      have h := (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).add_const (jsS y)) hne
      refine h.congr_deriv ?_
      push_cast; ring
    exact hder
  have hst := stein_div θ (v := 1) one_ne_zero hd h1 h2 h3
  unfold jsGauss at *
  rw [hst]
  simp_rw [js_div_field]
  rw [integral_const_mul]
  simp

/-- The James–Stein risk (Hansen, Theorem 28.12; *P&S* Theorem 15.3): for `X ~ N(θ, I_K)`,
`K ≥ 3`, and any `c`, `E‖(1 − c/S(X))X − θ‖² = K − (2c(K − 2) − c²)E[1/S(X)]`, and
`E‖X − θ‖² = K`. -/
theorem js_risk {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) (c : ℝ) :
    ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ) = (n + 1 : ℕ) ∧
    ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) =
      (n + 1 : ℕ) - (2 * c * ((n + 1 : ℕ) - 2) - c ^ 2) * ∫ x, (jsS x)⁻¹ ∂(jsGauss θ) := by
  have hK : 2 < n + 1 := by omega
  obtain ⟨hinv, -, -⟩ := js_integrable_invS hK θ
  have := js_isProb θ
  have hA : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) ^ 2) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ => (js_coord_var θ i).1
  have hAv : ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ) = (n + 1 : ℕ) := by
    rw [integral_finsetSum _ fun i _ => (js_coord_var θ i).1]
    simp [(js_coord_var θ _).2]
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ => x i / jsS x) (jsGauss θ) := fun i =>
    ((integrable_const 1).add hinv).mono'
      ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have hB : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := integrable_finsetSum _ fun i _ => by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hpt : ∀ x : Fin (n + 1) → ℝ, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 =
      ∑ i, (x i - θ i) ^ 2 - 2 * c * ∑ i, (x i - θ i) * (x i / jsS x) +
        c ^ 2 * (jsS x)⁻¹ := by
    intro x
    have hq : ∑ i, (x i / jsS x) ^ 2 = (jsS x)⁻¹ := by
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      change jsS x / jsS x ^ 2 = _
      rcases eq_or_ne (jsS x) 0 with h0 | h0
      · rw [h0]; simp
      · field_simp
    have e : ∀ i, ((1 - c / jsS x) * x i - θ i) ^ 2 =
        (x i - θ i) ^ 2 - 2 * c * ((x i - θ i) * (x i / jsS x)) + c ^ 2 * (x i / jsS x) ^ 2 :=
      fun i => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq]
  simp_rw [hpt]
  have i1 : Integrable (fun x : Fin (n + 1) → ℝ => ∑ i, (x i - θ i) ^ 2 -
      2 * c * ∑ i, (x i - θ i) * (x i / jsS x)) (jsGauss θ) := hA.sub (hB.const_mul _)
  refine ⟨hAv, ?_⟩
  rw [integral_add i1 (hinv.const_mul _), integral_sub hA (hB.const_mul _), integral_const_mul,
    integral_const_mul, hAv, js_stein hn θ]
  ring

/-- **Theorem 28.12** (Hansen, p. 896), standardised (`V = I`): for `X ~ N(θ, I_K)`, `K > 2`,
and the Stein rule `θ̃ = (1 − c/X'X)X`:
1. if `0 < c < 2(K − 2)` then `E‖θ̃ − θ‖² < E‖X − θ‖² = K`;
2. the risk is minimised at `c = K − 2`, where it equals `K − (K − 2)²E[Q_K⁻¹]`,
   `Q_K ~ χ²_K(λ)`, `λ = θ'θ`. -/
theorem theorem_28_12_std {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) :
    (∀ c : ℝ, 0 < c → c < 2 * ((n + 1 : ℕ) - 2) →
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) <
        ∫ x, ∑ i, (x i - θ i) ^ 2 ∂(jsGauss θ)) ∧
    (∀ c : ℝ, ∫ x, ∑ i, ((1 - ((n + 1 : ℕ) - 2) / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) ≤
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ)) ∧
    ∫ x, ∑ i, ((1 - ((n + 1 : ℕ) - 2) / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) =
      (n + 1 : ℕ) - (((n + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (n + 1) (jsS θ)) := by
  have hpos := js_invS_pos hn θ
  have hE := (js_integrable_invS (by omega) θ).2.1
  set E := ∫ x, (jsS x)⁻¹ ∂(jsGauss θ)
  refine ⟨fun c hc0 hc1 => ?_, fun c => ?_, ?_⟩
  · rw [(js_risk hn θ c).2, (js_risk hn θ c).1]
    have : 0 < (2 * c * (((n + 1 : ℕ) : ℝ) - 2) - c ^ 2) * E := by
      apply mul_pos _ hpos; nlinarith
    linarith
  · rw [(js_risk hn θ _).2, (js_risk hn θ c).2]
    nlinarith [sq_nonneg (c - (((n + 1 : ℕ) : ℝ) - 2)), hpos.le,
      mul_nonneg (sq_nonneg (c - (((n + 1 : ℕ) : ℝ) - 2))) hpos.le]
  · rw [(js_risk hn θ _).2, ← hE]; ring

/-- **Theorem 28.12** (Hansen, p. 896) for `θ̂ ~ N(θ, V)` with `W = V⁻¹`: let `C` be any matrix
with `C'C = V⁻¹` (e.g. `V^{−1/2}`) such that the whitened estimator `Cθ̂` has law `N(Cθ, I)`.
Then the Stein rule `θ̃ = (1 − c/θ̂'V⁻¹θ̂)θ̂` (`steinRule`, (28.25)) has
`wmse θ̃ = K − (2c(K − 2) − c²)E[Q_K⁻¹]`, `Q_K ~ χ²_K(λ)`, `λ = θ'V⁻¹θ`; hence (1)
`wmse θ̃ < K = wmse θ̂` for `0 < c < 2(K − 2)` and (2) the minimum is at `c = K − 2`. -/
theorem theorem_28_12 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {V C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : Cᵀ * C = V⁻¹)
    {θh : Ω → Fin (n + 1) → ℝ} (θ : Fin (n + 1) → ℝ)
    (hlaw : HasLaw (fun ω => C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) (c : ℝ) :
    wmse P (fun ω => steinRule c V (θh ω)) θ V⁻¹ =
      (n + 1 : ℕ) - (2 * c * ((n + 1 : ℕ) - 2) - c ^ 2) *
        ∫ q, q⁻¹ ∂(ncChiSq (n + 1) (wmseLam V θ)) ∧
    wmse P θh θ V⁻¹ = (n + 1 : ℕ) := by
  have hquad : ∀ v : Fin (n + 1) → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  have hlam : wmseLam V θ = jsS (C *ᵥ θ) := hquad θ
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, ((1 - c / jsS x) * x i - (C *ᵥ θ) i) ^ 2
  set F0 : (Fin (n + 1) → ℝ) → ℝ := fun x => ∑ i, (x i - (C *ᵥ θ) i) ^ 2
  have hF : (fun ω => (steinRule c V (θh ω) - θ) ⬝ᵥ (V⁻¹ *ᵥ (steinRule c V (θh ω) - θ))) =
      F ∘ fun ω => C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad]
    unfold steinRule steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hF0 : (fun ω => (θh ω - θ) ⬝ᵥ (V⁻¹ *ᵥ (θh ω - θ))) = F0 ∘ fun ω => C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F0]
    rw [hquad, mulVec_sub]
    simp only [jsS, Pi.sub_apply]
  have hFm : AEStronglyMeasurable F (jsGauss (C *ᵥ θ)) := by
    have : Measurable F := Finset.measurable_sum _ fun i _ =>
      (((measurable_const.sub (measurable_const.div js_measurable_S)).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  have hF0m : AEStronglyMeasurable F0 (jsGauss (C *ᵥ θ)) := by
    have : Measurable F0 := Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [wmse, hF, hlaw.integral_comp hFm, (js_risk hn (C *ᵥ θ) c).2,
      (js_integrable_invS (by omega) (C *ᵥ θ)).2.1, hlam]
  · rw [wmse, hF0, hlaw.integral_comp hF0m, (js_risk hn (C *ᵥ θ) c).1]

/-- Non-vacuity of `theorem_28_12`: `θ̂ = X ~ N(θ, I_K)` itself, `V = C = I`. -/
theorem theorem_28_12_instance {n : ℕ} (θ : Fin (n + 1) → ℝ) :
    HasLaw (fun x : Fin (n + 1) → ℝ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
      (jsGauss ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ θ)) (jsGauss θ) ∧
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * 1 =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹ := by
  simp only [one_mulVec, transpose_one, Matrix.one_mul, inv_one]
  exact ⟨HasLaw.id, trivial⟩

/-- Hansen, §28.24, p. 901 (the decomposition behind Theorem 28.15): with a block-diagonal weight
the WMSE is the sum of the blocks' WMSEs, and each block `X_g ~ N(θ_g, I_{K_g})`, `K_g ≥ 3`
(no independence across blocks is needed), so the blockwise Stein rule with
`0 < c_g < 2(K_g − 2)` dominates the unshrunk estimator. -/
theorem js_group {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Type*} [Fintype G]
    [Nonempty G] (nG : G → ℕ) (hnG : ∀ g, 2 ≤ nG g) (X : ∀ g, Ω → Fin (nG g + 1) → ℝ)
    (θ : ∀ g, Fin (nG g + 1) → ℝ) (hX : ∀ g, HasLaw (X g) (jsGauss (θ g)) P) (c : G → ℝ)
    (hc0 : ∀ g, 0 < c g) (hc1 : ∀ g, c g < 2 * ((nG g + 1 : ℕ) - 2)) :
    ∑ g, ∫ ω, ∑ i, ((1 - c g / jsS (X g ω)) * X g ω i - θ g i) ^ 2 ∂P <
      ∑ g, ∫ ω, ∑ i, (X g ω i - θ g i) ^ 2 ∂P := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => ?_
  have hm1 : Measurable fun x : Fin (nG g + 1) → ℝ =>
      ∑ i, ((1 - c g / jsS x) * x i - θ g i) ^ 2 := Finset.measurable_sum _ fun i _ =>
    (((measurable_const.sub (measurable_const.div js_measurable_S)).mul
      (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hm2 : Measurable fun x : Fin (nG g + 1) → ℝ => ∑ i, (x i - θ g i) ^ 2 :=
    Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).sub measurable_const).pow_const 2
  have e1 := (hX g).integral_comp hm1.aestronglyMeasurable
  have e2 := (hX g).integral_comp hm2.aestronglyMeasurable
  simp only [Function.comp_def] at e1 e2
  rw [e1, e2]
  exact (theorem_28_12_std (hnG g) (θ g)).1 (c g) (hc0 g) (hc1 g)

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Li's asymptotic optimality of Mallows selection (Hansen, Theorem 28.9)

Hansen, *Econometrics* (2022), §28.13, pp. 885–887 (Assumption 28.1, (28.17)–(28.18),
Theorem 28.9) and the proof on pp. 916–918, with Whittle's inequalities (B.48)–(B.49) from
Foundations F2 (`Econometrics.Inequalities.eq_B_48`, `eq_B_49`).

**Setting.** Along a sample-size index `N`, conditional on the regressors: `n_N` observations,
a regression vector `m_N`, independent errors `e_N` with mean zero, `E[eᵢeⱼ] = σ²δᵢⱼ` and
`E|eᵢ|^{4r} ≤ B` for some `r > 1` (Assumption 28.1.1–28.1.4), and a finite set `S_N` of
candidate models, model `K` being least squares on `K` regressors, i.e. a symmetric idempotent
`P_K` with `tr P_K = K` (any such family; nesting, Assumption 28.1.6, is not needed). The risk is
`Rₙ(K) = m'M_Km + σ²K` (`mallows_Rn`) and the adjusted criterion `C*ₙ(K) = ê_K'ê_K + 2σ²K − e'e`.

Proved:
* Markov's inequality in moment form (`li_markov`);
* `C*ₙ(K) − Rₙ(K) = 2m'M_Ke − (e'P_Ke − σ²K)` for any symmetric idempotent `P_K`
  (`li_Cstar_sub_R`), and `E[e'P_Ke] = σ²K` (`li_quad_mean`);
* the per-model bound from Whittle's inequalities,
  `P[|C*ₙ(K) − Rₙ(K)| > ηRₙ(K)] ≤ c(η)/Rₙ(K)^r` with `c(η)` free of `n` and `K`
  (`li_model_bound`; (B.48) for `m'M_Ke`, (B.49) for `e'P_Ke`);
* `Σ_K Rₙ(K)^{−r} → 0` when `Rₙ(K) ≥ σ²K` and `Rₙ^{opt} → ∞` (Assumption 28.1.5),
  using `Σ K^{−r} < ∞` (`li_sum_tendsto`);
* **(28.36)** by Boole's inequality (`eq_28_36`), and **Theorem 28.9**: `Rₙ(K̂ₙ)/Rₙ^{opt} →p 1`
  for the Mallows-selected `K̂ₙ` (`theorem_28_9`, with `mallows_ratio_bound` of `Mallows`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Filter Topology Econometrics.Inequalities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Markov's inequality: `P[|Y| > a] ≤ E|Y|^p/a^p` (`p, a > 0`). -/
theorem li_markov {Y : Ω → ℝ} {p a : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hY : Integrable (fun ω => |Y ω| ^ p) P) :
    P.real {ω | a < |Y ω|} ≤ (∫ ω, |Y ω| ^ p ∂P) / a ^ p := by
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => by positivity) hY (a ^ p)
  rw [le_div_iff₀ hap, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_) hap.le) h
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact Real.rpow_le_rpow ha.le hω.le hp.le

/-- `|x − c|^p ≤ 2^p(|x|^p + |c|^p)` (`p > 0`). -/
theorem li_rpow_sub_le {p : ℝ} (hp : 0 < p) (x c : ℝ) :
    |x - c| ^ p ≤ 2 ^ p * (|x| ^ p + |c| ^ p) := by
  have h1 : |x - c| ≤ 2 * max |x| |c| := by
    have := abs_sub x c
    linarith [le_max_left |x| |c|, le_max_right |x| |c|]
  calc |x - c| ^ p ≤ (2 * max |x| |c|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    _ = 2 ^ p * max |x| |c| ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ p * (|x| ^ p + |c| ^ p) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total |x| |c| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg c) p]

/-- `(ct)^{2r} = c^{2r}·tʳ·tʳ` for `c, t ≥ 0`. -/
theorem li_rpow_two {r c t : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    (c * t) ^ (2 * r) = c ^ (2 * r) * (t ^ r * t ^ r) := by
  rw [Real.mul_rpow hc ht, two_mul, Real.rpow_add' ht (by linarith)]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [MeasurableSpace Ω] in
/-- The adjusted Mallows criterion minus the risk, for a symmetric idempotent `P_K` with
`tr P_K = K`: `C*(K) − R(K) = 2m'M_Ke − (e'P_Ke − σ²K)`, `M_K = I − P_K`. -/
theorem li_Cstar_sub_R {PK : Matrix n n ℝ} (hs : PKᵀ = PK) (hi : PK * PK = PK) {k : ℝ}
    (htr : PK.trace = k) (m e : n → ℝ) (σ2 : ℝ) :
    mallowsCp PK σ2 (m + e) - e ⬝ᵥ e - (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) =
      2 * (m ⬝ᵥ ((1 - PK) *ᵥ e)) - (e ⬝ᵥ (PK *ᵥ e) - σ2 * k) := by
  set M := 1 - PK
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  have hM : ∀ v : n → ℝ, v - PK *ᵥ v = M *ᵥ v := fun v => by
    simp only [M, sub_mulVec, one_mulVec]
  have hq : ∀ v w : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ (M *ᵥ w) := by
    intro v w
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have hsym : e ⬝ᵥ (M *ᵥ m) = m ⬝ᵥ (M *ᵥ e) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  have hP : e ⬝ᵥ (M *ᵥ e) = e ⬝ᵥ e - e ⬝ᵥ (PK *ᵥ e) := by
    simp only [M, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [mallowsCp, hM, htr, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hq, hq, hq,
    hq, hsym, hP]
  ring

omit [DecidableEq n] in
/-- `e'Pe = Σᵢⱼ Pᵢⱼeᵢeⱼ`. -/
theorem li_quad_sum (A : Matrix n n ℝ) (e : n → ℝ) :
    e ⬝ᵥ (A *ᵥ e) = ∑ i, ∑ j, A i j * e i * e j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [IsProbabilityMeasure P] in
/-- `E[e'Ae] = σ² tr A` when `E[eᵢeⱼ] = σ²δᵢⱼ`. -/
theorem li_quad_mean {e : Ω → n → ℝ} {σ2 : ℝ}
    (hint : ∀ i j, Integrable (fun ω => e ω i * e ω j) P)
    (hcov : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0) (A : Matrix n n ℝ) :
    ∫ ω, e ω ⬝ᵥ (A *ᵥ e ω) ∂P = σ2 * A.trace := by
  have hpt : ∀ ω, e ω ⬝ᵥ (A *ᵥ e ω) = ∑ i, ∑ j, A i j * (e ω i * e ω j) := fun ω => by
    rw [li_quad_sum]; simp only [mul_assoc]
  simp only [hpt]
  have hI : ∀ i ∈ (Finset.univ : Finset n), Integrable
      (fun ω => ∑ j, A i j * (e ω i * e ω j)) P := fun i _ =>
    integrable_finsetSum _ fun j _ => (hint i j).const_mul (A i j)
  rw [integral_finsetSum Finset.univ hI]
  have hin : ∀ i, ∫ ω, ∑ j, A i j * (e ω i * e ω j) ∂P = A i i * σ2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul (A i j)]
    simp only [integral_const_mul, hcov, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp only [hin, trace, diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The per-model probability bound in the proof of Theorem 28.9 (Hansen, p. 917): with
independent mean-zero errors, `E[eᵢeⱼ] = σ²δᵢⱼ`, `E|eᵢ|^{4r} ≤ B` (`r > 1`), a symmetric idempotent
`P_K` with `tr P_K = k ≥ 0` and `R = m'M_Km + σ²k > 0`, Whittle's inequalities give
`P[|C*(K) − R| > ηR] ≤ c(η)/R^r` with `c(η) = μ(4/η)^{2r} + w(2/η)^{2r}/σ^{2r}`,
`μ = C_{1,2r}(1 + B)`, `w = C_{2,2r}(B)`. -/
theorem li_model_bound {e : Ω → n → ℝ} {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r)
    (hind : iIndepFun (fun i ω => e ω i) P) (hm : ∀ i, Measurable fun ω => e ω i)
    (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (hcov : ∀ i j, ∫ ω, e ω i * e ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ i, Integrable (fun ω => |e ω i| ^ (4 * r)) P)
    (hB : ∀ i, ∫ ω, |e ω i| ^ (4 * r) ∂P ≤ B) (hB0 : 0 ≤ B)
    {PK : Matrix n n ℝ} (hs : PKᵀ = PK) (hi : PK * PK = PK) {k : ℝ} (hk : 0 ≤ k)
    (htr : PK.trace = k) (m : n → ℝ) (hR : 0 < m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) {η : ℝ}
    (hη : 0 < η) :
    P.real {ω | η * (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) <
        |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k)|} ≤
      (mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) +
        whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r) /
        (m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k) ^ r := by
  set M := 1 - PK
  set R := m ⬝ᵥ (M *ᵥ m) + σ2 * k
  set X : n → Ω → ℝ := fun i ω => e ω i
  have hr0 : 0 < r := by linarith
  have hp : (2 : ℝ) ≤ 2 * r := by linarith
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  -- moments
  have hL2 : ∀ i, MemLp (X i) 2 P := fun i =>
    wq_memLp_two (hm i) (by linarith : (1 : ℝ) ≤ 2 * r)
      (by rw [show 2 * (2 * r) = 4 * r by ring]; exact h4 i)
  have h2r : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * r)) P := fun i =>
    ros_integrable_rpow hm hL2 h4 (by linarith) (by linarith) i
  have h2rB : ∀ i, ∫ ω, |X i ω| ^ (2 * r) ∂P ≤ 1 + B := by
    intro i
    have hpt : ∀ ω, |X i ω| ^ (2 * r) ≤ 1 + |X i ω| ^ (4 * r) := by
      intro ω
      have e4 : |X i ω| ^ (4 * r) = (|X i ω| ^ (2 * r)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; ring_nf
      rw [e4]; nlinarith [sq_nonneg (|X i ω| ^ (2 * r) - 1)]
    calc ∫ ω, |X i ω| ^ (2 * r) ∂P ≤ ∫ ω, (1 + |X i ω| ^ (4 * r)) ∂P :=
          integral_mono (h2r i) ((integrable_const 1).add (h4 i)) hpt
      _ ≤ 1 + B := by
          rw [integral_add (integrable_const 1) (h4 i), integral_const]; simp [hB i]
  have hprod : ∀ i j, Integrable (fun ω => e ω i * e ω j) P := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  -- the decomposition
  have hdec : ∀ ω, mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R =
      2 * (m ⬝ᵥ (M *ᵥ e ω)) - (e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k) :=
    fun ω => li_Cstar_sub_R hs hi htr m (e ω) σ2
  have hlin : ∀ ω, m ⬝ᵥ (M *ᵥ e ω) = ∑ i, (M *ᵥ m) i * X i ω := by
    intro ω
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs]
    simp only [dotProduct, X]
  have hqq : ∀ v : n → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have hmMm : 0 ≤ m ⬝ᵥ (M *ᵥ m) := by
    rw [← hqq]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsumsq : ∑ i, (M *ᵥ m) i ^ 2 = m ⬝ᵥ (M *ᵥ m) := by
    rw [← hqq]; simp [dotProduct, sq]
  have hRpos : 0 < R := hR
  have hmR : m ⬝ᵥ (M *ᵥ m) ≤ R := by have := mul_nonneg hσ.le hk; linarith
  have hkR : k ≤ R / σ2 := by rw [le_div_iff₀ hσ]; linarith
  -- events
  have hsub : {ω | η * R < |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R|} ⊆
      {ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ∪
        {ω | η * R / 2 < |e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hdec, hlin] at hω
    by_contra hc
    push Not at hc
    have := abs_sub (2 * ∑ i, (M *ᵥ m) i * X i ω) (e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k)
    rw [abs_mul, abs_two] at this
    linarith [hc.1, hc.2]
  -- linear term (B.48)
  have hlinInt : Integrable (fun ω => |∑ i, (M *ᵥ m) i * X i ω| ^ (2 * r)) P :=
    symm_integrable_sum_rpow hm (by linarith) h2r _
  have hlinW := eq_B_48 hind hm (fun i => (hL2 i).integrable one_le_two) h0 hp h2r h2rB (M *ᵥ m)
  have hb1 : P.real {ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ≤
      mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) / R ^ r := by
    refine (li_markov (by linarith) (by positivity) hlinInt).trans ?_
    rw [hsumsq, abs_of_nonneg hmMm, show 2 * r / 2 = r by ring] at hlinW
    have hmz := (mzConst_pos (2 * r)).le
    have hden : (η * R / 4) ^ (2 * r) = (η / 4) ^ (2 * r) * (R ^ r * R ^ r) := by
      rw [show η * R / 4 = (η / 4) * R by ring]; exact li_rpow_two hr0 (by positivity) hRpos.le
    have hRr : 0 < R ^ r := Real.rpow_pos_of_pos hRpos r
    have hmr : (m ⬝ᵥ (M *ᵥ m)) ^ r ≤ R ^ r := Real.rpow_le_rpow hmMm hmR hr0.le
    have hinv : (4 / η) ^ (2 * r) * (η / 4) ^ (2 * r) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 4 / η * (η / 4) = 1 by field_simp, Real.one_rpow]
    rw [hden, div_le_div_iff₀ (by positivity) hRr]
    calc (∫ ω, |∑ i, (M *ᵥ m) i * X i ω| ^ (2 * r) ∂P) * R ^ r
        ≤ mzConst (2 * r) * (1 + B) * (m ⬝ᵥ (M *ᵥ m)) ^ r * R ^ r :=
          mul_le_mul_of_nonneg_right hlinW hRr.le
      _ ≤ mzConst (2 * r) * (1 + B) * R ^ r * R ^ r := by gcongr
      _ = mzConst (2 * r) * (1 + B) * ((4 / η) ^ (2 * r) * (η / 4) ^ (2 * r)) *
            (R ^ r * R ^ r) := by rw [hinv]; ring
      _ = _ := by ring
  -- quadratic term (B.49)
  set q : Ω → ℝ := fun ω => e ω ⬝ᵥ (PK *ᵥ e ω)
  have hX4 : ∀ i, Integrable (fun ω => |X i ω| ^ (2 * (2 * r))) P := fun i => by
    rw [show 2 * (2 * r) = 4 * r by ring]; exact h4 i
  have hqm : Measurable q := by
    have : q = fun ω => ∑ i, ∑ j, PK i j * X i ω * X j ω := by
      funext ω; exact li_quad_sum PK (e ω)
    rw [this]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (hm i)).mul (hm j)
  have hqI : Integrable (fun ω => |q ω| ^ (2 * r)) P := by
    have h := wq_integrable_quad hm (by linarith : (1 : ℝ) ≤ 2 * r) hX4 (fun i j => PK i j)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [q]; rw [li_quad_sum]
  have hqcI : Integrable (fun ω => |q ω - σ2 * k| ^ (2 * r)) P := by
    refine Integrable.mono' ((hqI.add (integrable_const (|σ2 * k| ^ (2 * r)))).const_mul
      (2 ^ (2 * r))) ((continuous_abs.measurable.comp (hqm.sub measurable_const)).pow_const
        (2 * r)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact li_rpow_sub_le (by linarith) _ _
  have hqmean : ∫ ω, q ω ∂P = σ2 * k := by
    simp only [q]; rw [li_quad_mean hprod hcov, htr]
  have hqW := eq_B_49 hind hm h0 hp hX4
    (fun i => by rw [show 2 * (2 * r) = 4 * r by ring]; exact hB i) PK
  have htrPP : (PKᵀ * PK).trace = k := by rw [hs, hi, htr]
  rw [htrPP, show 2 * r / 2 = r by ring] at hqW
  have hqW' : ∫ ω, |q ω - σ2 * k| ^ (2 * r) ∂P ≤ whittleQuadConst (2 * r) B * k ^ r := by
    rw [← hqmean]; simpa [q] using hqW
  have hb2 : P.real {ω | η * R / 2 < |q ω - σ2 * k|} ≤
      whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r / R ^ r := by
    refine (li_markov (by linarith) (by positivity) hqcI).trans ?_
    have hden : (η * R / 2) ^ (2 * r) = (η / 2) ^ (2 * r) * (R ^ r * R ^ r) := by
      rw [show η * R / 2 = (η / 2) * R by ring]; exact li_rpow_two hr0 (by positivity) hRpos.le
    have hRr : 0 < R ^ r := Real.rpow_pos_of_pos hRpos r
    have hσr : 0 < σ2 ^ r := Real.rpow_pos_of_pos hσ r
    have hkr : k ^ r ≤ R ^ r / σ2 ^ r := by
      rw [← Real.div_rpow hRpos.le hσ.le]; exact Real.rpow_le_rpow hk hkR hr0.le
    have hW0 : 0 ≤ whittleQuadConst (2 * r) B := by
      have := mzConst_pos (2 * r); unfold whittleQuadConst; positivity
    have hinv : (2 / η) ^ (2 * r) * (η / 2) ^ (2 * r) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show 2 / η * (η / 2) = 1 by field_simp, Real.one_rpow]
    rw [hden, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∫ ω, |q ω - σ2 * k| ^ (2 * r) ∂P) * (σ2 ^ r * R ^ r)
        ≤ whittleQuadConst (2 * r) B * k ^ r * (σ2 ^ r * R ^ r) :=
          mul_le_mul_of_nonneg_right hqW' (by positivity)
      _ ≤ whittleQuadConst (2 * r) B * (R ^ r / σ2 ^ r) * (σ2 ^ r * R ^ r) := by gcongr
      _ = whittleQuadConst (2 * r) B * ((2 / η) ^ (2 * r) * (η / 2) ^ (2 * r)) *
            (R ^ r * R ^ r) := by rw [hinv]; field_simp
      _ = _ := by ring
  calc P.real {ω | η * R < |mallowsCp PK σ2 (m + e ω) - e ω ⬝ᵥ e ω - R|}
      ≤ P.real ({ω | η * R / 4 < |∑ i, (M *ᵥ m) i * X i ω|} ∪
          {ω | η * R / 2 < |e ω ⬝ᵥ (PK *ᵥ e ω) - σ2 * k|}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) / R ^ r +
          whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r / R ^ r := add_le_add hb1 hb2
    _ = _ := by ring

omit [DecidableEq n] in
/-- `σ²k ≤ m'(I − P)m + σ²k` for a symmetric idempotent `P`: `Rₙ(K) ≥ σ²K`. -/
theorem li_R_ge {PK : Matrix n n ℝ} [DecidableEq n] (hs : PKᵀ = PK) (hi : PK * PK = PK)
    (m : n → ℝ) (σ2 k : ℝ) : σ2 * k ≤ m ⬝ᵥ ((1 - PK) *ᵥ m) + σ2 * k := by
  set M := 1 - PK
  have hMs : Mᵀ = M := by simp only [M, transpose_sub, transpose_one, hs]
  have hMi : M * M = M := by
    simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hi]; abel
  have : (M *ᵥ m) ⬝ᵥ (M *ᵥ m) = m ⬝ᵥ (M *ᵥ m) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  have h0 : 0 ≤ m ⬝ᵥ (M *ᵥ m) := by
    rw [← this]; simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- The deterministic step of the proof of Theorem 28.9 (Hansen, p. 917): if every candidate
model has `R(K) ≥ σ²K` with `K ≥ 1`, and `R(K) ≥ Rₙ^{opt} → ∞` (Assumption 28.1.5), then
`Σ_K Rₙ(K)^{−r} → 0` for `r > 1` (using `Σ K^{−r} < ∞`). -/
theorem li_sum_tendsto {r σ2 : ℝ} (hr : 1 < r) (hσ : 0 < σ2) (S : ℕ → Finset ℕ)
    (R : ℕ → ℕ → ℝ) (Ropt : ℕ → ℝ) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K) (hopt : ∀ N, ∀ K ∈ S N, Ropt N ≤ R N K)
    (hRopt : Tendsto Ropt atTop atTop) :
    Tendsto (fun N => ∑ K ∈ S N, (R N K ^ r)⁻¹) atTop (𝓝 0) := by
  set g : ℕ → ℝ := fun K => ((K : ℝ) ^ r)⁻¹
  have hg : Summable g := Real.summable_nat_rpow_inv.2 hr
  have hr0 : 0 < r := by linarith
  have hσr : 0 < σ2 ^ r := Real.rpow_pos_of_pos hσ r
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((tendsto_sum_nat_add g).eventually (gt_mem_nhds (show 0 < σ2 ^ r * ε / 2 by positivity)))
  set M' := M + 1
  have hMt : ∑' k, g (k + M') < σ2 ^ r * ε / 2 := hM M' (by omega)
  have hinvR : Tendsto (fun N => (M' : ℝ) * (Ropt N ^ r)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hr0).comp hRopt)).const_mul
      (M' : ℝ))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((hinvR.eventually (gt_mem_nhds
    (show 0 < ε / 2 by positivity))).and (hRopt.eventually_gt_atTop 0))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, hpos⟩ := hN0 N hN
  have hterm0 : ∀ K ∈ S N, 0 < R N K := fun K hK => by
    have := hK1 N K hK
    have : (0 : ℝ) < σ2 * K := mul_pos hσ (by exact_mod_cast this)
    linarith [hRK N K hK]
  have hnn : 0 ≤ ∑ K ∈ S N, (R N K ^ r)⁻¹ := Finset.sum_nonneg fun K hK =>
    inv_nonneg.2 (Real.rpow_nonneg (hterm0 K hK).le r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn,
    ← Finset.sum_filter_add_sum_filter_not (S N) (fun K => K < M')]
  -- small models
  have hsmall : ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹ ≤
      (M' : ℝ) * (Ropt N ^ r)⁻¹ := by
    calc ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹
        ≤ ∑ K ∈ (S N).filter (fun K => K < M'), (Ropt N ^ r)⁻¹ := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hKS := (Finset.mem_filter.1 hK).1
          exact inv_anti₀ (Real.rpow_pos_of_pos hpos r)
            (Real.rpow_le_rpow hpos.le (hopt N K hKS) hr0.le)
      _ = ((S N).filter (fun K => K < M')).card * (Ropt N ^ r)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M' : ℝ) * (Ropt N ^ r)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (Real.rpow_nonneg hpos.le r))
          have : ((S N).filter (fun K => K < M')).card ≤ M' := by
            calc ((S N).filter (fun K => K < M')).card ≤ (Finset.range M').card :=
                  Finset.card_le_card fun K hK => Finset.mem_range.2 (Finset.mem_filter.1 hK).2
              _ = M' := Finset.card_range M'
          exact_mod_cast this
  -- large models
  set T := (S N).filter (fun K => ¬ K < M')
  have hlarge : ∑ K ∈ T, (R N K ^ r)⁻¹ ≤ (σ2 ^ r)⁻¹ * ∑' k, g (k + M') := by
    have hle : ∀ K ∈ T, (R N K ^ r)⁻¹ ≤ (σ2 ^ r)⁻¹ * g K := by
      intro K hK
      have hKS := (Finset.mem_filter.1 hK).1
      have hKpos : (0 : ℝ) < K := by have := hK1 N K hKS; exact_mod_cast this
      have hσK : 0 < σ2 * K := mul_pos hσ hKpos
      calc (R N K ^ r)⁻¹ ≤ ((σ2 * K) ^ r)⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hσK r) (Real.rpow_le_rpow hσK.le (hRK N K hKS) hr0.le)
        _ = (σ2 ^ r)⁻¹ * g K := by
            rw [Real.mul_rpow hσ.le hKpos.le, mul_inv]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hσr.le)
    have hinj : Set.InjOn (fun K => K - M') (T : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      simp only at hab; omega
    have e1 : ∑ K ∈ T, g K = ∑ j ∈ T.image (fun K => K - M'), g (j + M') := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun K hK => ?_
      have := (Finset.mem_filter.1 hK).2
      rw [Nat.sub_add_cancel (by omega)]
    rw [e1]
    exact ((summable_nat_add_iff M').2 hg).sum_le_tsum _
      (fun j _ => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg _) r))
  calc ∑ K ∈ (S N).filter (fun K => K < M'), (R N K ^ r)⁻¹ + ∑ K ∈ T, (R N K ^ r)⁻¹
      ≤ (M' : ℝ) * (Ropt N ^ r)⁻¹ + (σ2 ^ r)⁻¹ * ∑' k, g (k + M') := add_le_add hsmall hlarge
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add h1 ?_
        rw [inv_mul_lt_iff₀ hσr]; linarith
    _ = ε := by ring

/-- **(28.36)** (Hansen, proof of Theorem 28.9, pp. 917–918): under Assumption 28.1 (independent
mean-zero homoskedastic errors with `E|eᵢ|^{4r} ≤ B`, `r > 1`; `Rₙ^{opt} → ∞`), for every
`η > 0`, `P[∃K ∈ Sₙ, |C*ₙ(K) − Rₙ(K)| > ηRₙ(K)] → 0`, i.e.
`sup_K |C*ₙ(K) − Rₙ(K)|/Rₙ(K) →p 0`. -/
theorem eq_28_36 {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r) (hB0 : 0 ≤ B) (nN : ℕ → ℕ)
    (e : ∀ N, Ω → Fin (nN N) → ℝ) (hind : ∀ N, iIndepFun (fun i ω => e N ω i) P)
    (hm : ∀ N i, Measurable fun ω => e N ω i) (h0 : ∀ N i, ∫ ω, e N ω i ∂P = 0)
    (hcov : ∀ N i j, ∫ ω, e N ω i * e N ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ N i, Integrable (fun ω => |e N ω i| ^ (4 * r)) P)
    (hB : ∀ N i, ∫ ω, |e N ω i| ^ (4 * r) ∂P ≤ B)
    (m : ∀ N, Fin (nN N) → ℝ) (PK : ∀ N, ℕ → Matrix (Fin (nN N)) (Fin (nN N)) ℝ)
    (S : ℕ → Finset ℕ) (hs : ∀ N, ∀ K ∈ S N, (PK N K)ᵀ = PK N K)
    (hi : ∀ N, ∀ K ∈ S N, PK N K * PK N K = PK N K)
    (htr : ∀ N, ∀ K ∈ S N, (PK N K).trace = K) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (Ropt : ℕ → ℝ)
    (hopt : ∀ N, ∀ K ∈ S N, Ropt N ≤ m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)
    (hRopt : Tendsto Ropt atTop atTop) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N => P.real {ω | ∃ K ∈ S N, η * (m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K) <
      |mallowsCp (PK N K) σ2 (m N + e N ω) - e N ω ⬝ᵥ e N ω -
        (m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)|}) atTop (𝓝 0) := by
  set R : ℕ → ℕ → ℝ := fun N K => m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K
  set c : ℝ := mzConst (2 * r) * (1 + B) * (4 / η) ^ (2 * r) +
    whittleQuadConst (2 * r) B * (2 / η) ^ (2 * r) / σ2 ^ r
  have hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K := fun N K hK =>
    li_R_ge (hs N K hK) (hi N K hK) (m N) σ2 K
  have hRpos : ∀ N, ∀ K ∈ S N, 0 < R N K := fun N K hK => by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1 N K hK
    nlinarith [hRK N K hK]
  have hsum := (li_sum_tendsto hr hσ S R Ropt hK1 hRK hopt hRopt).const_mul c
  rw [mul_zero] at hsum
  refine squeeze_zero (fun N => measureReal_nonneg) (fun N => ?_) hsum
  have hset : {ω | ∃ K ∈ S N, η * R N K < |mallowsCp (PK N K) σ2 (m N + e N ω) -
      e N ω ⬝ᵥ e N ω - R N K|} = ⋃ K ∈ S N, {ω | η * R N K < |mallowsCp (PK N K) σ2
        (m N + e N ω) - e N ω ⬝ᵥ e N ω - R N K|} := by
    ext ω; simp
  change P.real {ω | ∃ K ∈ S N, η * R N K < |mallowsCp (PK N K) σ2 (m N + e N ω) -
      e N ω ⬝ᵥ e N ω - R N K|} ≤ _
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K hK => ?_
  have hb := li_model_bound hσ hr (hind N) (hm N) (h0 N) (hcov N) (h4 N) (hB N) hB0 (hs N K hK)
    (hi N K hK) (Nat.cast_nonneg K) (htr N K hK) (m N) (hRpos N K hK) hη
  exact hb.trans (le_of_eq (by rw [div_eq_mul_inv]))

/-- **Theorem 28.9** (Hansen, p. 887; Li 1987): under Assumption 28.1, Mallows selection is
asymptotically optimal: for any Mallows-selected `K̂ₙ ∈ Sₙ` (minimising `C*ₙ`) and
`Kₙ^{opt} ∈ Sₙ` (minimising `Rₙ`), `Rₙ(K̂ₙ)/Rₙ(Kₙ^{opt}) →p 1` ((28.18)). -/
theorem theorem_28_9 {σ2 r B : ℝ} (hσ : 0 < σ2) (hr : 1 < r) (hB0 : 0 ≤ B) (nN : ℕ → ℕ)
    (e : ∀ N, Ω → Fin (nN N) → ℝ) (hind : ∀ N, iIndepFun (fun i ω => e N ω i) P)
    (hm : ∀ N i, Measurable fun ω => e N ω i) (h0 : ∀ N i, ∫ ω, e N ω i ∂P = 0)
    (hcov : ∀ N i j, ∫ ω, e N ω i * e N ω j ∂P = if i = j then σ2 else 0)
    (h4 : ∀ N i, Integrable (fun ω => |e N ω i| ^ (4 * r)) P)
    (hB : ∀ N i, ∫ ω, |e N ω i| ^ (4 * r) ∂P ≤ B)
    (m : ∀ N, Fin (nN N) → ℝ) (PK : ∀ N, ℕ → Matrix (Fin (nN N)) (Fin (nN N)) ℝ)
    (S : ℕ → Finset ℕ) (hs : ∀ N, ∀ K ∈ S N, (PK N K)ᵀ = PK N K)
    (hi : ∀ N, ∀ K ∈ S N, PK N K * PK N K = PK N K)
    (htr : ∀ N, ∀ K ∈ S N, (PK N K).trace = K) (hK1 : ∀ N, ∀ K ∈ S N, 1 ≤ K)
    (Kh : ℕ → Ω → ℕ) (Ko : ℕ → ℕ) (hKhS : ∀ N ω, Kh N ω ∈ S N) (hKoS : ∀ N, Ko N ∈ S N)
    (hKh : ∀ N ω, ∀ K ∈ S N,
      mallowsCp (PK N (Kh N ω)) σ2 (m N + e N ω) ≤ mallowsCp (PK N K) σ2 (m N + e N ω))
    (hKo : ∀ N, ∀ K ∈ S N, m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N) ≤
      m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K)
    (hRopt : Tendsto (fun N => m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N)) atTop atTop) :
    TendstoInMeasure P (fun N ω =>
      (m N ⬝ᵥ ((1 - PK N (Kh N ω)) *ᵥ m N) + σ2 * (Kh N ω)) /
        (m N ⬝ᵥ ((1 - PK N (Ko N)) *ᵥ m N) + σ2 * (Ko N))) atTop fun _ => 1 := by
  set R : ℕ → ℕ → ℝ := fun N K => m N ⬝ᵥ ((1 - PK N K) *ᵥ m N) + σ2 * K
  set C : ℕ → Ω → ℕ → ℝ := fun N ω K => mallowsCp (PK N K) σ2 (m N + e N ω) - e N ω ⬝ᵥ e N ω
  have hRK : ∀ N, ∀ K ∈ S N, σ2 * K ≤ R N K := fun N K hK =>
    li_R_ge (hs N K hK) (hi N K hK) (m N) σ2 K
  have hRpos : ∀ N, ∀ K ∈ S N, 0 < R N K := fun N K hK => by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1 N K hK
    nlinarith [hRK N K hK]
  rw [tendstoInMeasure_iff_dist]
  intro δ hδ
  set η : ℝ := min (1 / 2) (δ / 8) with hηdef
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have h36 := eq_28_36 hσ hr hB0 nN e hind hm h0 hcov h4 hB m PK S hs hi htr hK1
    (fun N => R N (Ko N)) (fun N K hK => hKo N K hK) hRopt hη0
  have hsub : ∀ N, {ω | δ ≤ dist (R N (Kh N ω) / R N (Ko N)) 1} ⊆
      {ω | ∃ K ∈ S N, η * R N K < |C N ω K - R N K|} := by
    intro N ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    set ι := {K // K ∈ S N}
    have hb := mallows_ratio_bound (ι := ι) (fun i => C N ω i.1) (fun i => R N i.1)
      (fun i => hRpos N i.1 i.2) (ε := η) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      (fun i => hc i.1 i.2) (Kh := ⟨Kh N ω, hKhS N ω⟩) (Ko := ⟨Ko N, hKoS N⟩)
      (fun i => by simp only [C]; linarith [hKh N ω i.1 i.2]) (fun i => hKo N i.1 i.2)
    obtain ⟨b1, b2⟩ := hb
    simp only at b1 b2
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hω
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    have hη8 : η ≤ δ / 8 := min_le_right _ _
    have hg : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hlim : Tendsto (fun N => ENNReal.ofReal (P.real
      {ω | ∃ K ∈ S N, η * R N K < |C N ω K - R N K|})) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h36
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => zero_le) (fun N => ?_)
  rw [ofReal_measureReal]
  exact measure_mono (hsub N)

/-- Non-vacuity of Theorem 28.9: two independent `N(0, 1)` errors (so `σ² = 1`, `r = 2`,
`B = E|Z|⁸`), the single candidate model `P = diag(1, 0)` (`K = 1`) and `mₙ = (0, n)`, so
`Rₙ^{opt} = n² + 1 → ∞`; every hypothesis of `theorem_28_9` holds. -/
theorem theorem_28_9_instance :
    TendstoInMeasure (jsGauss (fun _ : Fin 2 => (0 : ℝ))) (fun (N : ℕ) (_ : Fin 2 → ℝ) =>
      ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) +
        1 * ((1 : ℕ) : ℝ)) /
      ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) +
        1 * ((1 : ℕ) : ℝ))) atTop fun _ => 1 := by
  set γ := jsGauss (fun _ : Fin 2 => (0 : ℝ))
  have := js_isProb (fun _ : Fin 2 => (0 : ℝ))
  set B : ℝ := ∫ x, |x| ^ (4 * (2 : ℝ)) ∂(gaussianReal 0 1)
  have hmp : ∀ i : Fin 2, MeasurePreserving (Function.eval i) γ (gaussianReal 0 1) := fun i =>
    measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i
  have hg8 : Integrable (fun x : ℝ => |x| ^ (4 * (2 : ℝ))) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).integrable_norm_rpow (by norm_num)
      (by norm_num)
    norm_num at h ⊢; simpa using h
  have hint4 : ∀ i : Fin 2, Integrable (fun ω : Fin 2 → ℝ => |ω i| ^ (4 * (2 : ℝ))) γ :=
    fun i => (hmp i).integrable_comp_of_integrable hg8
  have hval4 : ∀ i : Fin 2, ∫ ω, |ω i| ^ (4 * (2 : ℝ)) ∂γ = B := fun i => by
    have e := integral_map (μ := γ) (φ := Function.eval i)
      (f := fun x : ℝ => |x| ^ (4 * (2 : ℝ))) (measurable_pi_apply i).aemeasurable
      (continuous_abs.measurable.pow_const _).aestronglyMeasurable
    rw [(hmp i).map_eq] at e
    exact e.symm
  have hind : iIndepFun (fun (i : Fin 2) (ω : Fin 2 → ℝ) => ω i) γ :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hmean : ∀ i : Fin 2, ∫ ω, ω i ∂γ = 0 := fun i => by
    have e := integral_map (μ := γ) (φ := Function.eval i) (f := fun x : ℝ => x)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [(hmp i).map_eq, integral_id_gaussianReal] at e
    exact e.symm
  have hcov : ∀ i j : Fin 2, ∫ ω, ω i * ω j ∂γ = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have := (js_coord_var (fun _ : Fin 2 => (0 : ℝ)) i).2
      simp only [sub_zero] at this
      simpa [sq] using this
    · simp only [h, ↓reduceIte]
      have hij := hind.indepFun h
      have := hij.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this, hmean i, zero_mul]
  have hB0 : 0 ≤ B := integral_nonneg fun x => by positivity
  have hRopt : Tendsto (fun N : ℕ => ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ
      ((1 - Matrix.diagonal ![1, 0]) *ᵥ ![0, (N : ℝ)]) + 1 * ((fun _ : ℕ => 1) N : ℕ)))
      atTop atTop := by
    have e : ∀ N : ℕ, ((![0, (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ ((1 - Matrix.diagonal ![1, 0]) *ᵥ
        ![0, (N : ℝ)]) + 1 * ((fun _ : ℕ => 1) N : ℕ)) = (N : ℝ) ^ 2 + 1 := by
      intro N
      simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal]
      ring
    simp_rw [e]
    exact tendsto_atTop_add_const_right _ 1
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  exact theorem_28_9 (P := γ) (σ2 := 1) (r := 2) (B := B) one_pos (by norm_num) hB0
    (fun _ => 2) (fun _ ω => ω) (fun _ => hind) (fun _ i => measurable_pi_apply i)
    (fun _ => hmean) (fun _ => hcov) (fun _ => hint4) (fun _ i => (hval4 i).le)
    (fun N => ![0, (N : ℝ)]) (fun _ _ => Matrix.diagonal ![1, 0]) (fun _ => {1})
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.diagonal_mul_diagonal])
    (fun _ K hK => by
      rw [Finset.mem_singleton] at hK; subst hK; simp [Matrix.trace, Fin.sum_univ_two])
    (fun _ K hK => by rw [Finset.mem_singleton] at hK; omega)
    (fun _ _ => 1) (fun _ => 1) (fun _ _ => Finset.mem_singleton_self 1)
    (fun _ => Finset.mem_singleton_self 1)
    (fun _ _ _ _ => le_rfl)
    (fun _ K hK => by rw [Finset.mem_singleton] at hK; subst hK; exact le_rfl) hRopt

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The noncentral chi-square density series (Hansen, §28.32, Theorems 28.16–28.17)

Hansen, *Econometrics* (2022), pp. 918–919: the Poisson-mixture formula (28.37) for the
noncentral chi-square density, Theorem 28.16, and the series used in the proof of Theorem 28.17
(Bock's identities).

Proved:
* the `χ²_r` density formula `f_r(x) = x^{r/2−1}e^{−x/2}/(2^{r/2}Γ(r/2))` (`chiDens`; Hansen
  calls it "the `χ²_K` density", read `χ²_r`), the step `f_{r+2}(x) = (x/r)f_r(x)`
  (`nc_chiDens_succ`) and the bound `f_{K+2i}(x) ≤ f_K(x)xⁱ/i!` (`nc_chiDens_le`);
* (28.37) as a convergent series (`ncDens`, `nc_summable`);
* **Theorem 28.16**: `f_K(x, λ) = (K/x)f_{K+2}(x, λ) + (λ/x)f_{K+4}(x, λ)` (`theorem_28_16`);
* the series in the proof of Theorem 28.17, corrected:
  `eˣ − e⁻ˣ = √π x Σᵢ (x²/4)ⁱ/(i!Γ(i + 3/2))` (`theorem_28_17_series`, via Legendre's
  duplication formula `i!Γ(i + 3/2) = √π(2i + 1)!/2^{2i+1}`, `nc_legendre`); the printed
  `(x²/2)ⁱ` series is `√2 sinh(√2 x) ≠ eˣ − e⁻ˣ` for `x > 0`, e.g. at `x = 1.3`
  (`theorem_28_17_series_printed_false`).

That (28.37) is the density of the noncentral law `χ²_K(λ)` of F3 (`ncChiSq`), Bock's identities
(28.38)–(28.40) and Theorem 28.10 built on them are in `Bock`.
-/

namespace Hansen.ModelSelection

open Real Nat

/-- Hansen, p. 918: the `χ²_r` density `f_r(x) = x^{r/2−1}e^{−x/2}/(2^{r/2}Γ(r/2))` (`x > 0`). -/
noncomputable def chiDens (r : ℕ) (x : ℝ) : ℝ :=
  x ^ ((r : ℝ) / 2 - 1) * Real.exp (-x / 2) / (2 ^ ((r : ℝ) / 2) * Real.Gamma ((r : ℝ) / 2))

/-- The Poisson weights `e^{−λ/2}(λ/2)ⁱ/i!`. -/
noncomputable def poisW (lam : ℝ) (i : ℕ) : ℝ := Real.exp (-lam / 2) * (lam / 2) ^ i / i !

/-- Hansen, (28.37), p. 918: the noncentral chi-square density
`f_K(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{K+2i}(x)`. -/
noncomputable def ncDens (K : ℕ) (lam x : ℝ) : ℝ := ∑' i, poisW lam i * chiDens (K + 2 * i) x

theorem nc_chiDens_pos {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) : 0 < chiDens r x := by
  unfold chiDens
  have : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have := Real.Gamma_pos_of_pos this
  positivity

/-- `f_{r+2}(x) = (x/r)f_r(x)` for `r ≥ 1`, `x > 0`. -/
theorem nc_chiDens_succ {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    chiDens (r + 2) x = x / r * chiDens r x := by
  unfold chiDens
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : ((r + 2 : ℕ) : ℝ) / 2 - 1 = ((r : ℝ) / 2 - 1) + 1 := by push_cast; ring
  have e2 : ((r + 2 : ℕ) : ℝ) / 2 = (r : ℝ) / 2 + 1 := by push_cast; ring
  rw [e1, e2, Real.rpow_add hx, Real.rpow_one, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.Gamma_add_one (by positivity)]
  have hG : 0 < Real.Gamma ((r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : (0 : ℝ) < 2 ^ ((r : ℝ) / 2) := by positivity
  field_simp

/-- `f_{K+2i}(x) ≤ f_K(x)xⁱ/i!` (`K ≥ 1`, `x > 0`): the terms of (28.37) are dominated by an
exponential series. -/
theorem nc_chiDens_le {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    chiDens (K + 2 * i) x ≤ chiDens K x * x ^ i / i ! := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hpos : 0 < K + 2 * i := by omega
    rw [show K + 2 * (i + 1) = (K + 2 * i) + 2 by ring, nc_chiDens_succ hpos hx]
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKi : ((i : ℝ) + 1) ≤ ((K + 2 * i : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : x / ((K + 2 * i : ℕ) : ℝ) ≤ x / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hKi
    have h0 : 0 ≤ chiDens (K + 2 * i) x := (nc_chiDens_pos hpos hx).le
    calc x / ((K + 2 * i : ℕ) : ℝ) * chiDens (K + 2 * i) x
        ≤ x / ((i : ℝ) + 1) * (chiDens K x * x ^ i / i !) :=
          mul_le_mul hdiv ih h0 (by positivity)
      _ = chiDens K x * x ^ (i + 1) / (i + 1)! := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- The series (28.37) converges (`K ≥ 1`, `x > 0`, `λ ≥ 0`). -/
theorem nc_summable {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    Summable fun i => poisW lam i * chiDens (K + 2 * i) x := by
  have hexp : Summable fun i : ℕ => chiDens K x * x ^ i / i ! := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial x).mul_left (chiDens K x)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hexp
  · exact mul_nonneg (by unfold poisW; positivity) (nc_chiDens_pos (by omega) hx).le
  · have hp : poisW lam i ≤ 1 := by
      unfold poisW
      have h1 : (lam / 2) ^ i / i ! ≤ Real.exp (lam / 2) := by
        have := Real.pow_div_factorial_le_exp (x := lam / 2) (by positivity) i
        exact this
      rw [mul_div_assoc]
      calc Real.exp (-lam / 2) * ((lam / 2) ^ i / i !) ≤ Real.exp (-lam / 2) * Real.exp (lam / 2) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc poisW lam i * chiDens (K + 2 * i) x ≤ 1 * chiDens (K + 2 * i) x :=
          mul_le_mul_of_nonneg_right hp (nc_chiDens_pos (by omega) hx).le
      _ ≤ chiDens K x * x ^ i / i ! := by rw [one_mul]; exact nc_chiDens_le hK hx i

/-- **Theorem 28.16** (Hansen, p. 918): the noncentral chi-square density (28.37) obeys
`f_K(x, λ) = (K/x)f_{K+2}(x, λ) + (λ/x)f_{K+4}(x, λ)` (`K ≥ 1`, `x > 0`, `λ ≥ 0`). -/
theorem theorem_28_16 {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    ncDens K lam x = K / x * ncDens (K + 2) lam x + lam / x * ncDens (K + 4) lam x := by
  have s2 := nc_summable (K := K + 2) (by omega) hl hx
  have s4 := nc_summable (K := K + 4) (by omega) hl hx
  -- termwise: p_i f_{K+2i} = (K/x) p_i f_{K+2+2i} + (1/x)(2i p_i) f_{K+2+2i}
  have hterm : ∀ i, poisW lam i * chiDens (K + 2 * i) x =
      K / x * (poisW lam i * chiDens (K + 2 + 2 * i) x) +
        1 / x * ((2 * i) * poisW lam i * chiDens (K + 2 + 2 * i) x) := by
    intro i
    have hpos : 0 < K + 2 * i := by omega
    rw [show K + 2 + 2 * i = (K + 2 * i) + 2 by ring, nc_chiDens_succ hpos hx]
    push_cast
    field_simp
  -- the shifted Poisson identity: 2i pᵢ = λ p_{i−1}
  have hshift : ∀ i, (2 * ((i + 1 : ℕ) : ℝ)) * poisW lam (i + 1) * chiDens (K + 2 + 2 * (i + 1)) x
      = lam * (poisW lam i * chiDens (K + 4 + 2 * i) x) := by
    intro i
    rw [show K + 2 + 2 * (i + 1) = K + 4 + 2 * i by ring]
    unfold poisW
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have sB : Summable fun i : ℕ => (2 * (i : ℝ)) * poisW lam i * chiDens (K + 2 + 2 * i) x := by
    rw [← summable_nat_add_iff 1]
    refine (s4.mul_left lam).congr fun i => ?_
    rw [hshift i]
  have hB : ∑' i : ℕ, (2 * (i : ℝ)) * poisW lam i * chiDens (K + 2 + 2 * i) x =
      lam * ncDens (K + 4) lam x := by
    rw [sB.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [ncDens, ← tsum_mul_left]
    exact tsum_congr fun i => hshift i
  unfold ncDens
  simp_rw [hterm]
  rw [(s2.mul_left _).tsum_add (sB.mul_left _), tsum_mul_left, tsum_mul_left]
  simp only [ncDens] at hB
  rw [hB]
  ring

/-- Legendre's duplication formula in the form used on p. 919:
`i!Γ(i + 3/2) = √π(2i + 1)!/2^{2i+1}`. -/
theorem nc_legendre (i : ℕ) :
    (i ! : ℝ) * Real.Gamma (i + 3 / 2) = √Real.pi * (2 * i + 1)! / 2 ^ (2 * i + 1) := by
  have h := Real.Gamma_mul_Gamma_add_half ((i : ℝ) + 1)
  rw [show ((i : ℝ) + 1) + 1 / 2 = i + 3 / 2 by ring, Real.Gamma_nat_eq_factorial] at h
  rw [show (2 : ℝ) * ((i : ℝ) + 1) = ((2 * i + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  rw [h]
  have e : (2 : ℝ) ^ (1 - (((2 * i + 1 : ℕ) : ℝ) + 1)) = (2 ^ (2 * i + 1))⁻¹ := by
    rw [show (1 : ℝ) - (((2 * i + 1 : ℕ) : ℝ) + 1) = -((2 * i + 1 : ℕ) : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [e]
  ring

/-- The `i`-th term of the corrected series: `√π x (x²/4)ⁱ/(i!Γ(i + 3/2)) = 2x^{2i+1}/(2i + 1)!`. -/
theorem nc_series_term (x : ℝ) (i : ℕ) :
    √Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) =
      2 * (x ^ (2 * i + 1) / (2 * i + 1)!) := by
  rw [nc_legendre]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hf : (0 : ℝ) < (2 * i + 1)! := by exact_mod_cast Nat.factorial_pos _
  rw [div_pow, show (4 : ℝ) ^ i = 2 ^ (2 * i) by rw [pow_mul]; norm_num]
  field_simp
  ring

/-- Hansen, proof of Theorem 28.17, p. 919 (corrected): `eˣ − e⁻ˣ = √π x Σᵢ (x²/4)ⁱ/(i!Γ(i + 3/2))`
for every real `x`. -/
theorem theorem_28_17_series (x : ℝ) :
    HasSum (fun i : ℕ => √Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))))
      (Real.exp x - Real.exp (-x)) := by
  simp_rw [nc_series_term]
  have h := (Real.hasSum_sinh x).mul_left 2
  rw [Real.sinh_eq] at h
  convert h using 1
  ring

/-- Hansen, p. 919: the printed series `√π x Σᵢ (x²/2)ⁱ/(i!Γ(i + 3/2))` is `√2 sinh(√2 x)`, which
differs from `eˣ − e⁻ˣ = 2 sinh x` for `x > 0` (the printed series is strictly larger); at
`x = 1.3` the values are `4.3331` and `3.3968`. -/
theorem theorem_28_17_series_printed_false {x : ℝ} (hx : 0 < x) :
    Real.exp x - Real.exp (-x) <
      ∑' i : ℕ, √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) := by
  have hc := (theorem_28_17_series x)
  have hterm : ∀ i : ℕ, √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) =
      2 ^ i * (√Real.pi * x * ((x ^ 2 / 4) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2)))) := by
    intro i
    rw [div_pow, div_pow, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
    have hG : 0 < Real.Gamma (i + 3 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hf : (0 : ℝ) < i ! := by exact_mod_cast Nat.factorial_pos _
    field_simp
  -- summability of the printed series: it is `√2 sinh(√2 x)`'s series
  have hs : Summable fun i : ℕ =>
      √Real.pi * x * ((x ^ 2 / 2) ^ i / ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) := by
    have h2 := (Real.hasSum_sinh (√2 * x)).summable.mul_left √2
    refine h2.congr fun i => ?_
    rw [hterm, nc_series_term]
    have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hss : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [mul_pow, pow_succ, pow_mul, hs2]
    linear_combination (2 ^ i * (x ^ (2 * i + 1) / (2 * i + 1)!)) * hss
  rw [← hc.tsum_eq]
  refine Summable.tsum_lt_tsum (i := 1) (fun i => ?_) ?_ hc.summable hs
  · rw [hterm, nc_series_term]
    have : 0 ≤ 2 * (x ^ (2 * i + 1) / (2 * i + 1)!) := by positivity
    exact le_mul_of_one_le_left this (one_le_pow₀ (by norm_num))
  · rw [hterm, nc_series_term]
    have : 0 < 2 * (x ^ (2 * 1 + 1) / (2 * 1 + 1)!) := by positivity
    simp only [pow_one]
    linarith

/-- Hansen, p. 919, the numerical check at `x = 1.3`: the printed series exceeds
`e^{1.3} − e^{−1.3}`. -/
theorem theorem_28_17_series_printed_false_at :
    Real.exp 1.3 - Real.exp (-1.3) <
      ∑' i : ℕ, √Real.pi * 1.3 * (((1.3 : ℝ) ^ 2 / 2) ^ i /
        ((i ! : ℝ) * Real.Gamma (i + 3 / 2))) :=
  theorem_28_17_series_printed_false (by norm_num)

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Model averaging (Hansen, §§28.26–28.30)

Hansen, *Econometrics* (2022), §28.26, pp. 904–906 (Definition 28.4, (28.29)), §28.27,
pp. 906–908 (smoothed BIC and AIC weights), §28.28, pp. 909–911 (Mallows model averaging,
(28.30)), §28.29, pp. 911–912 (jackknife model averaging, (28.31)) and §28.30, p. 912
(Granger–Ramanathan).

Proved:
* **Definition 28.4** (corrected: `wᵢ ≥ 0`): the probability simplex `probSimplex M`, compact
  and containing the vertices (`avg_simplex_compact`, `avg_vertex_mem`); the printed set
  (`wᵢ ≥ 1`) is empty for `M ≥ 2` (`avg_printed_simplex_empty`);
* (28.29): the averaging estimator, equal to the `m`-th estimator at the `m`-th vertex
  (selection) (`avgEst`, `avg_vertex`), and equal weights (`avg_equal_weights_mem`);
* §28.27: the BIC/AIC weights are the logit (softmax) of `−IC/2` (Hansen Ch 26 `logitProb`):
  positive and on the simplex (`avg_icWeight_mem`), unchanged when computed from the
  differences `ΔIC = IC − IC*` (`avg_icWeight_shift`), ordered as the criteria
  (`avg_icWeight_anti`), and `ΔIC_m ≥ 10 ⇒ w_m ≤ e⁻⁵ < 0.01` (`avg_icWeight_small`);
* §28.28: the residual of the averaged fit is the average of the residuals, and the Mallows
  averaging criterion is the quadratic `C(w) = w'Ê'Êw + 2σ̃²K'w` (`avg_resid`, `avg_mma_quad`);
  a minimiser exists on the simplex (`avg_mma_exists`); for two nested models
  `ê₁'ê₂ = ê₂'ê₂` (`avg_nested_cross`), `C(w) = w²(ê₁'ê₁ − ê₂'ê₂) + ê₂'ê₂ − 2σ̃²(K₂ − K₁)w +
  2σ̃²K₂` (`avg_mma_two`, printed constant `2σ̃²` refuted: `avg_mma_two_printed_false`) and
  its minimiser on `[0, 1]` is the Stein-type weight `(σ̃²(K₂ − K₁)/(ê₁'ê₁ − ê₂'ê₂))₁`
  (`avg_mma_two_min`);
* §28.29 / Exercise 28.11: the leave-one-out errors of the averaged fit average, and
  `CV(w) = w'Ẽ'Ẽw = Σᵢ(Yᵢ − Σₘ wₘỸₘᵢ)²` (`avg_jma`);
* §28.30: Granger–Ramanathan weights (least squares on the simplex) exist (`avg_gr_exists`).
-/

namespace Hansen.ModelSelection

open Matrix Hansen.MultipleChoice

/-- **Definition 28.4** (Hansen, p. 905, corrected): the probability simplex in `ℝ^M`,
`{w : Σₘ wₘ = 1, wₘ ≥ 0}`. -/
def probSimplex (M : ℕ) : Set (Fin M → ℝ) := {w | (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1}

/-- Hansen, p. 905: Definition 28.4 as printed (`wᵢ ≥ 1`) defines the empty set for `M ≥ 2`
(the weights would sum to at least `M > 1`). -/
theorem avg_printed_simplex_empty {M : ℕ} (hM : 2 ≤ M) :
    {w : Fin M → ℝ | ∑ m, w m = 1 ∧ ∀ i, 1 ≤ w i} = ∅ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall,
    not_le]
  intro hs
  by_contra hc
  push Not at hc
  have : (M : ℝ) ≤ ∑ m, w m := by
    calc (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
      _ ≤ ∑ m, w m := Finset.sum_le_sum fun m _ => hc m
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- Hansen, p. 905: the vertices (model selection) lie in the simplex. -/
theorem avg_vertex_mem {M : ℕ} (m : Fin M) : (Pi.single m 1 : Fin M → ℝ) ∈ probSimplex M := by
  refine ⟨fun j => ?_, by simp⟩
  by_cases h : j = m
  · subst h; simp
  · simp [h]

/-- Hansen, p. 906: equal weights `1/M` lie in the simplex. -/
theorem avg_equal_weights_mem {M : ℕ} (hM : 0 < M) :
    (fun _ => (1 / M : ℝ)) ∈ probSimplex M := by
  refine ⟨fun _ => by positivity, ?_⟩
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp [Finset.sum_const, Finset.card_univ]; field_simp

/-- The simplex is compact (so criterion minimisers exist). -/
theorem avg_simplex_compact (M : ℕ) : IsCompact (probSimplex M) := by
  have hsub : probSimplex M ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    intro w hw m _
    refine ⟨hw.1 m, ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ m)
  have hclosed : IsClosed (probSimplex M) := by
    have : probSimplex M = (⋂ m, {w : Fin M → ℝ | 0 ≤ w m}) ∩ {w | ∑ m, w m = 1} := by
      ext w; simp [probSimplex]
    rw [this]
    exact (isClosed_iInter fun m => isClosed_le continuous_const (continuous_apply m)).inter
      (isClosed_eq (continuous_finsetSum _ fun m _ => continuous_apply m) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Hansen, (28.29), p. 905: the averaging estimator `θ̂(w) = Σₘ wₘθ̂ₘ`. -/
def avgEst {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (w : Fin M → ℝ)
    (θh : Fin M → E) : E := ∑ m, w m • θh m

/-- Hansen, p. 905: selection estimators are the vertices: `θ̂(eₘ) = θ̂ₘ`. -/
theorem avg_vertex {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (θh : Fin M → E)
    (m : Fin M) : avgEst (Pi.single m 1) θh = θh m := by
  classical
  unfold avgEst
  rw [Finset.sum_eq_single m (fun j _ hj => by simp [hj])
    (fun h => absurd (Finset.mem_univ m) h)]
  simp

/-- Hansen, §28.27, pp. 907–908: the smoothed BIC (or AIC) weights
`wₘ = exp(−ICₘ/2)/Σⱼ exp(−ICⱼ/2)`: the logit probabilities of `−IC/2` (Hansen Ch 26). -/
noncomputable def icWeight {M : ℕ} (IC : Fin M → ℝ) (m : Fin M) : ℝ :=
  logitProb (fun j => -(IC j / 2)) m

/-- Hansen, p. 907: the BIC/AIC weights are positive and lie in the simplex. -/
theorem avg_icWeight_mem {M : ℕ} [NeZero M] (IC : Fin M → ℝ) :
    (∀ m, 0 < icWeight IC m) ∧ icWeight IC ∈ probSimplex M :=
  ⟨fun m => logit_pos _ m, fun m => (logit_pos _ m).le, logit_sum _⟩

/-- Hansen, p. 907: the weights are "algebraically identical whether computed on `BICₘ` or
`ΔBICₘ = BICₘ − BIC*`": any common shift leaves them unchanged. -/
theorem avg_icWeight_shift {M : ℕ} (IC : Fin M → ℝ) (c : ℝ) (m : Fin M) :
    icWeight (fun j => IC j - c) m = icWeight IC m := by
  unfold icWeight logitProb
  have e : ∀ j, Real.exp (-((IC j - c) / 2)) = Real.exp (c / 2) * Real.exp (-(IC j / 2)) := by
    intro j; rw [← Real.exp_add]; ring_nf
  simp_rw [e, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Hansen, p. 907: "the model which is selected by BIC receives the greatest weight": the
weights are ordered inversely to the criteria. -/
theorem avg_icWeight_anti {M : ℕ} (IC : Fin M → ℝ) {m j : Fin M} (h : IC m ≤ IC j) :
    icWeight IC j ≤ icWeight IC m := by
  unfold icWeight logitProb
  have hd : 0 < ∑ ℓ, Real.exp (-(IC ℓ / 2)) :=
    Finset.sum_pos (fun ℓ _ => Real.exp_pos _) ⟨m, Finset.mem_univ m⟩
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hd.le

/-- `e⁵ > 100`. -/
theorem avg_exp_five_gt : (100 : ℝ) < Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h27 : (2.7 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have : (100 : ℝ) < 2.7 ^ 5 := by norm_num
  linarith

/-- Hansen, p. 907: "if `ΔBICₘ ≥ 10` then `wₘ ≤ 0.01`": with `IC* = IC_{m*}` (the minimum, or
indeed any model's criterion), `IC_m − IC* ≥ 10` gives `wₘ ≤ e⁻⁵ < 0.01` (the same for the AIC
weights, p. 908). -/
theorem avg_icWeight_small {M : ℕ} (IC : Fin M → ℝ) {m mstar : Fin M}
    (h10 : 10 ≤ IC m - IC mstar) :
    icWeight IC m ≤ Real.exp (-5) ∧ Real.exp (-5) < 0.01 := by
  constructor
  · rw [← avg_icWeight_shift IC (IC mstar)]
    unfold icWeight logitProb
    have hden : 1 ≤ ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2)) := by
      calc (1 : ℝ) = Real.exp (-((IC mstar - IC mstar) / 2)) := by simp
        _ ≤ ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2)) :=
          Finset.single_le_sum (f := fun ℓ => Real.exp (-((IC ℓ - IC mstar) / 2)))
            (fun ℓ _ => (Real.exp_pos _).le) (Finset.mem_univ mstar)
    calc Real.exp (-((IC m - IC mstar) / 2)) / ∑ ℓ, Real.exp (-((IC ℓ - IC mstar) / 2))
        ≤ Real.exp (-((IC m - IC mstar) / 2)) := div_le_self (Real.exp_pos _).le hden
      _ ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
  · rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
    have := avg_exp_five_gt
    norm_num; linarith

variable {n : Type*} [Fintype n]

omit [Fintype n] in
/-- Hansen, p. 909: with `Σwₘ = 1` the residual of the averaged fit is the average of the
residuals, `Y − Σwₘm̂ₘ = Σwₘ(Y − m̂ₘ)`. -/
theorem avg_resid {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1) (Y : n → ℝ)
    (fit : Fin M → n → ℝ) : Y - ∑ m, w m • fit m = ∑ m, w m • (Y - fit m) := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]

/-- Hansen, p. 909: `‖Σₘwₘêₘ‖² = w'Ê'Êw` (`Ê'Ê` the Gram matrix of the residual vectors). -/
theorem avg_gram {M : ℕ} (w : Fin M → ℝ) (e : Fin M → n → ℝ) :
    (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) =
      w ⬝ᵥ (Matrix.of (fun j k => e j ⬝ᵥ e k) *ᵥ w) := by
  set E : Matrix n (Fin M) ℝ := Matrix.of fun i m => e m i
  have hE : (∑ m, w m • e m) = E *ᵥ w := by
    ext i; simp [E, mulVec, dotProduct, mul_comm, Finset.sum_apply]
  have hG : Eᵀ * E = Matrix.of (fun j k => e j ⬝ᵥ e k) := by
    ext j k; simp [E, Matrix.mul_apply, dotProduct]
  rw [hE, ← hG, ← mulVec_mulVec, dotProduct_mulVec w Eᵀ, vecMul_transpose]

/-- Hansen, p. 909: the Mallows averaging criterion is the quadratic
`C(w) = ê(w)'ê(w) + 2σ̃²Σwₘkₘ = w'Ê'Êw + 2σ̃²K'w`. -/
theorem avg_mma_quad {M : ℕ} (w : Fin M → ℝ) (e : Fin M → n → ℝ) (s2 : ℝ) (Kv : Fin M → ℝ) :
    (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m =
      w ⬝ᵥ (Matrix.of (fun j k => e j ⬝ᵥ e k) *ᵥ w) + 2 * s2 * (Kv ⬝ᵥ w) := by
  rw [avg_gram]; congr 2; simp [dotProduct, mul_comm]

/-- Hansen, (28.30), p. 909: a Mallows-selected weight vector exists (a continuous criterion on
the compact simplex). -/
theorem avg_mma_exists {M : ℕ} [NeZero M] (e : Fin M → n → ℝ) (s2 : ℝ) (Kv : Fin M → ℝ) :
    ∃ w ∈ probSimplex M, ∀ v ∈ probSimplex M,
      (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m ≤
        (∑ m, v m • e m) ⬝ᵥ (∑ m, v m • e m) + 2 * s2 * ∑ m, v m * Kv m := by
  have hne : (probSimplex M).Nonempty := ⟨_, avg_vertex_mem 0⟩
  have hcont : Continuous fun w : Fin M → ℝ =>
      (∑ m, w m • e m) ⬝ᵥ (∑ m, w m • e m) + 2 * s2 * ∑ m, w m * Kv m := by
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (avg_simplex_compact M).exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw, fun v hv => hmin hv⟩

/-- Hansen, p. 910: for nested least-squares models with symmetric idempotent annihilators
`M₁`, `M₂` and `M₂M₁ = M₂` (the column space of the small model inside that of the large one),
`ê₁'ê₂ = ê₂'ê₂`. -/
theorem avg_nested_cross {M₁ M₂ : Matrix n n ℝ} (h2s : M₂ᵀ = M₂) (h2i : M₂ * M₂ = M₂)
    (h21 : M₂ * M₁ = M₂) (Y : n → ℝ) :
    (M₁ *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) = (M₂ *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) := by
  have h1 : M₁ᵀ * M₂ = M₂ := by
    have := congrArg transpose h21
    rwa [transpose_mul, h2s] at this
  have key : ∀ A : Matrix n n ℝ, (A *ᵥ Y) ⬝ᵥ (M₂ *ᵥ Y) = Y ⬝ᵥ ((Aᵀ * M₂) *ᵥ Y) := by
    intro A; rw [← mulVec_mulVec, dotProduct_mulVec Y Aᵀ, vecMul_transpose]
  rw [key, key, h1, h2s, h2i]

/-- Hansen, p. 910 (corrected): for two nested models (`a₁ = ê₁'ê₁`, `a₂ = ê₂'ê₂ = ê₁'ê₂`) the
Mallows criterion of `(w, 1 − w)` is
`w²(a₁ − a₂) + a₂ − 2σ̃²(K₂ − K₁)w + 2σ̃²K₂`. -/
theorem avg_mma_two (a₁ a₂ s2 K₁ K₂ w : ℝ) :
    w ^ 2 * a₁ + 2 * w * (1 - w) * a₂ + (1 - w) ^ 2 * a₂ + 2 * s2 * (w * K₁ + (1 - w) * K₂) =
      w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 * K₂ := by ring

/-- Hansen, p. 910: the printed final expression ends in `+ 2σ̃²` instead of `+ 2σ̃²K₂`; it is
false, e.g. at `w = 0` with `a₂ = 0`, `σ̃² = 1`, `K₂ = 2`: the criterion is `4`, the printed
value `2`. -/
theorem avg_mma_two_printed_false :
    ¬ ∀ a₁ a₂ s2 K₁ K₂ w : ℝ,
      w ^ 2 * a₁ + 2 * w * (1 - w) * a₂ + (1 - w) ^ 2 * a₂ + 2 * s2 * (w * K₁ + (1 - w) * K₂) =
        w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 := by
  intro h
  have := h 0 0 1 1 2 0
  norm_num at this

/-- Hansen, p. 911: with `a₁ > a₂` the minimiser of the two-model Mallows criterion over
`w ∈ [0, 1]` is `ŵ = min(σ̃²(K₂ − K₁)/(a₁ − a₂), 1)` — the Stein-rule weight with shrinkage
constant `K₂ − K₁` (`(q − 2)` in (28.27)); for `K₁ ≤ K₂`, `σ̃² ≥ 0`. -/
theorem avg_mma_two_min {a₁ a₂ s2 K₁ K₂ : ℝ} (ha : a₂ < a₁) (hs : 0 ≤ s2) (hK : K₁ ≤ K₂)
    {w : ℝ} (hw1 : w ≤ 1) :
    let wh := min (s2 * (K₂ - K₁) / (a₁ - a₂)) 1
    0 ≤ wh ∧ wh ≤ 1 ∧
    wh ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * wh + 2 * s2 * K₂ ≤
      w ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * w + 2 * s2 * K₂ := by
  intro wh
  have hA : 0 < a₁ - a₂ := by linarith
  set r := s2 * (K₂ - K₁) / (a₁ - a₂) with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hs (by linarith)) hA.le
  have hrA : r * (a₁ - a₂) = s2 * (K₂ - K₁) := by rw [hr]; field_simp
  refine ⟨le_min hr0 zero_le_one, min_le_right _ _, ?_⟩
  -- C(w) = A(w − r)² + const
  have key : ∀ x, x ^ 2 * (a₁ - a₂) + a₂ - 2 * s2 * (K₂ - K₁) * x + 2 * s2 * K₂ =
      (a₁ - a₂) * (x - r) ^ 2 + (a₂ + 2 * s2 * K₂ - (a₁ - a₂) * r ^ 2) := by
    intro x; linear_combination 2 * x * hrA
  rw [key, key]
  rcases le_total r 1 with h | h
  · have : wh = r := min_eq_left h
    rw [this, sub_self]; nlinarith [sq_nonneg (w - r)]
  · have : wh = 1 := min_eq_right h
    rw [this]
    have : (1 - r) ^ 2 ≤ (w - r) ^ 2 := by nlinarith
    nlinarith

/-- Hansen, §28.29, p. 911, and **Exercise 28.11** (p. 921): with `Σwₘ = 1`, the leave-one-out
errors of the averaged fit are `ẽ(w) = Σwₘẽₘ = Ẽw`, and the JMA criterion is
`CV(w) = w'Ẽ'Ẽw = Σᵢ(Yᵢ − Σₘ wₘỸₘᵢ)²`. -/
theorem avg_jma {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1) (Y : n → ℝ)
    (Yt : Fin M → n → ℝ) :
    Y - ∑ m, w m • Yt m = ∑ m, w m • (Y - Yt m) ∧
      (Y - ∑ m, w m • Yt m) ⬝ᵥ (Y - ∑ m, w m • Yt m) =
        w ⬝ᵥ (Matrix.of (fun j k => (Y - Yt j) ⬝ᵥ (Y - Yt k)) *ᵥ w) ∧
      (Y - ∑ m, w m • Yt m) ⬝ᵥ (Y - ∑ m, w m • Yt m) = ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
  have h1 := avg_resid w hw Y Yt
  refine ⟨h1, by rw [h1, avg_gram], ?_⟩
  simp [dotProduct, sq, Finset.sum_apply]

/-- Hansen, §28.30, p. 912: Granger–Ramanathan weights — least squares of `Yᵢ` on the fitted
values `Ỹₘᵢ` (evaluation sample) constrained to the simplex — exist. -/
theorem avg_gr_exists {M : ℕ} [NeZero M] (Y : n → ℝ) (Yt : Fin M → n → ℝ) :
    ∃ w ∈ probSimplex M, ∀ v ∈ probSimplex M,
      ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 ≤ ∑ i, (Y i - ∑ m, v m * Yt m i) ^ 2 := by
  have hne : (probSimplex M).Nonempty := ⟨_, avg_vertex_mem 0⟩
  have hcont : Continuous fun w : Fin M → ℝ => ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (avg_simplex_compact M).exists_isMinOn hne hcont.continuousOn
  exact ⟨w, hw, fun v hv => hmin hv⟩

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen, §28.33, pp. 920–921)

Proved:
* **Exercise 28.1**: (28.1)–(28.2) (`exercise_28_1`);
* **Exercise 28.2**: Mallows for weighted least squares, `A = X(X'ΩX)⁻¹X'Ω`, `tr A = k`, and
  `E[C*ₚ] = R` (`exercise_28_2`);
* **Exercise 28.3**: in backward stepwise AIC regression, dropping regressor `j` changes the
  regression AIC by `n log(1 + t_j²/(n − k)) − 2`, increasing in `t_j²`, so the smallest change
  is the smallest `|t_j|` (`exercise_28_3`; Hayashi's `F = t²` and `F` in `SSR` form);
* **Exercise 28.4** (corrected): adding `x` to an active set with annihilator `M` lowers the SSE
  by `(x'ê)²/(x'Mx)` (`exercise_28_4`); the printed rule "largest absolute correlation of `x`
  with `ê`" is false in general (`exercise_28_4_printed_false`): it is right for the residualised
  regressor `Mx` (`exercise_28_4_cos`), and for the raw regressor when `x'Mx = x'x` (e.g. at the
  first step, `M = I`);
* **Exercises 28.6, 28.7**: `theorem_28_11` and (28.21)–(28.23), `wmse_lamHat_mean`
  (`exercise_28_6`, `exercise_28_7`);
* **Exercise 28.9**: for uncorrelated unbiased estimators the trace MSE of `Σwₘθ̂ₘ` is
  `Σwₘ²tr Vₘ` (`exercise_28_9_mse`), minimised on `Σwₘ = 1` by `wₘ ∝ 1/tr Vₘ`
  (`exercise_28_9`), and for two estimators the weights of (a) (`exercise_28_9_a`);
* **Exercise 28.10**: (a) the Mallows averaging criterion in fitted-value form
  (`exercise_28_10_a`); (b) without the penalty and with nested models the largest model gets
  weight one (`exercise_28_10_b`);
* **Exercise 28.11**: the JMA criterion (`exercise_28_11`).

Exercise 28.5 is interpretive (the conditional law of reported estimates after selection; no
analytic claim), Exercise 28.12 empirical; Exercise 28.8 is `exercise_28_8` in `Restrictions`.
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Hayashi.FiniteSampleOLS Econometrics.MatrixAlgebra
  Hansen.LeastSquaresAlgebra

/-- **Exercise 28.1** (Hansen, p. 920): (28.1) `wmse θ̂ = K` and (28.2) `wmse 0 = λ`. -/
theorem exercise_28_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    wmse P (fun ω => θ + u ω) θ V⁻¹ = Fintype.card k ∧
      wmse P (fun _ => (0 : k → ℝ)) θ V⁻¹ = wmseLam V θ :=
  ⟨eq_28_1 hu θ, eq_28_2 θ V⟩

/-- **Exercise 28.2** (Hansen, p. 920): weighted least squares `m̂ = AY`,
`A = X(X'ΩX)⁻¹X'Ω`, is a linear estimator with `tr A = k`, so its Mallows criterion is
`ê'ê + 2σ̃²k` and `E[C*ₚ] = R` (Theorem 28.5) under conditional homoskedasticity. -/
theorem exercise_28_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k] (X : Matrix n k ℝ)
    (Ωw : Matrix n n ℝ) (hXΩ : (Xᵀ * Ωw * X).det ≠ 0) {e : Ω → n → ℝ} {σ2 : ℝ}
    (he : ErrorMoments n P e σ2 1) (m : n → ℝ) {s2t : Ω → ℝ} (hs : Integrable s2t P)
    (hs2 : ∫ ω, s2t ω ∂P = σ2) :
    (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw).trace = Fintype.card k ∧
      ∫ ω, (mallowsCp (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw) (s2t ω) (m + e ω) - e ω ⬝ᵥ e ω) ∂P =
        mallowsR P (X * (Xᵀ * Ωw * X)⁻¹ * Xᵀ * Ωw) m e := by
  refine ⟨?_, theorem_28_5 he _ m hs hs2⟩
  rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hXΩ), trace_one]

/-- The restriction `βⱼ = 0` (dropping regressor `j`). -/
def exRow {k : Type*} [DecidableEq k] (j : k) : Matrix (Fin 1) k ℝ :=
  Matrix.of fun _ l => if l = j then (1 : ℝ) else 0

/-- **Exercise 28.3** (Hansen, p. 920; §28.15, p. 890): backward stepwise AIC. Dropping
regressor `j` (least squares under `βⱼ = 0`, Hayashi's `rlsCoef`) gives
`SSE₋ⱼ/SSE = 1 + tⱼ²/(n − k)` (Hayashi `eq_1_4_9_eq_1_4_11`, `rls_F_eq_t_sq`), so the regression
AIC (28.4) changes by `n log(1 + tⱼ²/(n − k)) − 2`; this is increasing in `tⱼ²`, so the regressor
whose omission changes AIC least is the one with the smallest `|tⱼ|`. -/
theorem exercise_28_3 {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (X : Matrix n k ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : n → ℝ) (hnk : (Fintype.card k : ℝ) < Fintype.card n)
    (hssr : 0 < ssr X y (olsCoef X y)) :
    (∀ j, ssr X y (rlsCoef X y (exRow j) ![0]) / ssr X y (olsCoef X y) =
      1 + tRatio X y j 0 ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k)) ∧
    (∀ j j', Fintype.card n * Real.log (1 + tRatio X y j 0 ^ 2 /
        ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ≤
      Fintype.card n * Real.log (1 + tRatio X y j' 0 ^ 2 /
        ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ↔ |tRatio X y j 0| ≤ |tRatio X y j' 0|) := by
  have hd : (0 : ℝ) < (Fintype.card n : ℝ) - Fintype.card k := by linarith
  have hn : (0 : ℝ) < Fintype.card n := by
    have : (0 : ℝ) ≤ Fintype.card k := Nat.cast_nonneg _
    linarith
  have hratio : ∀ j, ssr X y (rlsCoef X y (exRow j) ![0]) / ssr X y (olsCoef X y) =
      1 + tRatio X y j 0 ^ 2 / ((Fintype.card n : ℝ) - Fintype.card k) := by
    intro j
    have hR : ∀ z : Fin 1 → ℝ, z ᵥ* exRow j = 0 → z = 0 := by
      intro z hz
      have h := congrFun hz j
      simp [exRow, vecMul, dotProduct] at h
      ext a; fin_cases a; simpa using h
    have hW := rls_W_det_ne_zero X hX (exRow j) hR
    have h1 := eq_1_4_9_eq_1_4_11 X hX (exRow j) hW y ![0] hnk hssr.ne'
    have h2 := rls_F_eq_t_sq X hX y j 0 hnk.le
    have h3 : fWald X y (exRow j) ![0] = tRatio X y j 0 ^ 2 := h2
    rw [h1, fSSR] at h3
    simp only [Fintype.card_fin, Nat.cast_one, div_one] at h3
    rw [div_div_eq_mul_div, div_eq_iff (by positivity)] at h3
    field_simp
    linarith
  refine ⟨hratio, fun j j' => ?_⟩
  have hmono : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (Fintype.card n * Real.log (1 + a / ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ≤
        Fintype.card n * Real.log (1 + b / ((Fintype.card n : ℝ) - Fintype.card k)) - 2 ↔
        a ≤ b) := by
    intro a b ha hb
    have hpa : 0 < 1 + a / ((Fintype.card n : ℝ) - Fintype.card k) := by positivity
    have hpb : 0 < 1 + b / ((Fintype.card n : ℝ) - Fintype.card k) := by positivity
    rw [sub_le_sub_iff_right, mul_le_mul_iff_of_pos_left hn, Real.log_le_log_iff hpa hpb,
      add_le_add_iff_left, div_le_div_iff_of_pos_right hd]
  rw [hmono _ _ (sq_nonneg _) (sq_nonneg _), sq_le_sq]

/-- **Exercise 28.4** (Hansen, p. 920; §28.15, p. 890), corrected. Adding a regressor `x` to an
active set `X₂` (annihilator `M = M₂`, residual `ê = MY`) gives
`SSE = ê'ê − (x'ê)²/(x'Mx)`: the step lowers the SSE by `(x'ê)²/(x'Mx)` (`x'ê = x'MY`). -/
theorem exercise_28_4 {n k₂ : Type*} [Fintype n] [Fintype k₂] [DecidableEq n] [DecidableEq k₂]
    (x : n → ℝ) (X₂ : Matrix n k₂ ℝ)
    (hX : ((fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂)ᵀ *
      fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂).det ≠ 0)
    (y : n → ℝ) (hxMx : 0 < x ⬝ᵥ (annMat X₂ *ᵥ x)) :
    ssr (fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂) y
        (olsCoef (fromCols (Matrix.of fun i (_ : Fin 1) => x i) X₂) y) =
      y ⬝ᵥ (annMat X₂ *ᵥ y) - (x ⬝ᵥ (annMat X₂ *ᵥ y)) ^ 2 / (x ⬝ᵥ (annMat X₂ *ᵥ x)) := by
  set X₁ : Matrix n (Fin 1) ℝ := Matrix.of fun i (_ : Fin 1) => x i
  set Z := fromCols X₁ X₂
  set M := annMat X₂
  obtain ⟨hconc, hinner, hbest⟩ := eq_3_34 X₁ X₂ hX y
  have hMs : Mᵀ = M := idem_annMat_transpose X₂
  have hX₁ : ∀ g : Fin 1 → ℝ, X₁ *ᵥ g = g 0 • x := by
    intro g; ext i; simp [X₁, mulVec, dotProduct]; ring
  -- the concentrated criterion as a scalar quadratic
  have hq : ∀ g : Fin 1 → ℝ, (y - X₁ *ᵥ g) ⬝ᵥ (M *ᵥ (y - X₁ *ᵥ g)) =
      y ⬝ᵥ (M *ᵥ y) - 2 * g 0 * (x ⬝ᵥ (M *ᵥ y)) + g 0 ^ 2 * (x ⬝ᵥ (M *ᵥ x)) := by
    intro g
    have hs : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
    rw [hX₁, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, hs]
    simp only [smul_eq_mul, dotProduct_smul]; ring
  set a := y ⬝ᵥ (M *ᵥ y)
  set b := x ⬝ᵥ (M *ᵥ y)
  set c := x ⬝ᵥ (M *ᵥ x)
  set bh : Fin 1 → ℝ := fun j => olsCoef Z y (Sum.inl j)
  -- the full SSE equals the concentrated criterion at β̂₁
  have hfull : ssr Z y (olsCoef Z y) = (y - X₁ *ᵥ bh) ⬝ᵥ (M *ᵥ (y - X₁ *ᵥ bh)) := by
    apply le_antisymm
    · rw [← hinner bh]; exact (eq_1_2_1 Z hX y _).2
    · have hsplit : olsCoef Z y = Sum.elim bh (fun j => olsCoef Z y (Sum.inr j)) := by
        ext j; cases j <;> rfl
      have := hconc bh (fun j => olsCoef Z y (Sum.inr j))
      rw [← hsplit] at this; exact this
  rw [hfull, hq]
  apply le_antisymm
  · -- the value at β̂₁ is at most the value at the scalar minimiser
    have h := hbest (fun _ => b / c)
    rw [hq, hq] at h
    have : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    linarith
  · -- and at least the scalar minimum
    have : a - b ^ 2 / c ≤ a - 2 * bh 0 * b + bh 0 ^ 2 * c := by
      have hsq : 0 ≤ c * (bh 0 - b / c) ^ 2 := mul_nonneg hxMx.le (sq_nonneg _)
      have e : c * (bh 0 - b / c) ^ 2 = a - 2 * bh 0 * b + bh 0 ^ 2 * c - (a - b ^ 2 / c) := by
        field_simp; ring
      linarith
    exact this

/-- Hansen, Exercise 28.4, corrected selection rule: the SSE reduction
`(x'ê)²/(x'Mx) = ‖ê‖²·cos²(Mx, ê)` is the squared correlation (cosine) of the residual with the
residualised regressor `Mx` (`ê = MY`, `M` symmetric idempotent). -/
theorem exercise_28_4_cos {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hMs : Mᵀ = M)
    (hMi : M * M = M) (x y : n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ (M *ᵥ y) ∧ x ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  have key : ∀ v : n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ v) = x ⬝ᵥ (M *ᵥ v) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hMs, mulVec_mulVec, hMi,
      dotProduct_comm]
  exact ⟨(key y).symm, (key x).symm⟩

/-- Hansen, Exercise 28.4 as printed is false: the regressor with the largest absolute
(uncentred) correlation with the current residual need not lower the SSE most. With `n = 3`,
active set `X₁ = e₁` (so `M = diag(0, 1, 1)`, `ê = (0, 1, 1)` for `Y = (0, 1, 1)`),
`x_a = (0, 1, 0)` has correlation `1/√2` and lowers the SSE by `1`, while `x_b = (2, 1, 1)` has
correlation `2/√12 < 1/√2` but lowers the SSE by `2` (formula of `exercise_28_4`). -/
theorem exercise_28_4_printed_false :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, 1]
    let e : Fin 3 → ℝ := ![0, 1, 1]
    let xa : Fin 3 → ℝ := ![0, 1, 0]
    let xb : Fin 3 → ℝ := ![2, 1, 1]
    |xb ⬝ᵥ e| / (√(xb ⬝ᵥ xb) * √(e ⬝ᵥ e)) < |xa ⬝ᵥ e| / (√(xa ⬝ᵥ xa) * √(e ⬝ᵥ e)) ∧
      (xa ⬝ᵥ e) ^ 2 / (xa ⬝ᵥ (M *ᵥ xa)) < (xb ⬝ᵥ e) ^ 2 / (xb ⬝ᵥ (M *ᵥ xb)) := by
  intro M e xa xb
  have h1 : xb ⬝ᵥ e = 2 := by norm_num [xb, e, dotProduct, Fin.sum_univ_three]
  have h2 : xa ⬝ᵥ e = 1 := by simp [xa, e, dotProduct, Fin.sum_univ_three]
  have h3 : xb ⬝ᵥ xb = 6 := by norm_num [xb, dotProduct, Fin.sum_univ_three]
  have h4 : xa ⬝ᵥ xa = 1 := by simp [xa, dotProduct, Fin.sum_univ_three]
  have h5 : xa ⬝ᵥ (M *ᵥ xa) = 1 := by
    simp [M, xa, dotProduct, mulVec, Matrix.diagonal, Fin.sum_univ_three]
  have h6 : xb ⬝ᵥ (M *ᵥ xb) = 2 := by
    norm_num [M, xb, dotProduct, mulVec, Matrix.diagonal, Fin.sum_univ_three]
  rw [h1, h2, h3, h4, h5, h6]
  have he : 0 < √(e ⬝ᵥ e) := Real.sqrt_pos.2 (by simp [e, dotProduct, Fin.sum_univ_three])
  have h6' : (2 : ℝ) < √6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  · rw [Real.sqrt_one, one_mul, abs_two, abs_one, div_lt_div_iff₀ (by positivity) he]
    nlinarith
  · norm_num

/-- **Exercise 28.6** (Hansen, p. 920): Theorem 28.11 with (28.21)–(28.23). -/
theorem exercise_28_6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) (w : ℝ) :
    meanVec P (fun ω => (1 - w) • (θ + u ω)) - θ = -(w • θ) ∧
      varMat P (fun ω => (1 - w) • (θ + u ω)) = (1 - w) ^ 2 • V ∧
      wmse P (fun ω => (1 - w) • (θ + u ω)) θ V⁻¹ =
        Fintype.card k * (1 - w) ^ 2 + w ^ 2 * wmseLam V θ :=
  ⟨eq_28_21 hu θ w, (eq_28_22 hu θ w).2, eq_28_23 hu θ w⟩

/-- **Exercise 28.7** (Hansen, p. 920): `λ̂ = θ̂'V⁻¹θ̂ − K` is unbiased for `λ = θ'V⁻¹θ`. -/
theorem exercise_28_7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Type*} [Fintype k] [DecidableEq k] {u : Ω → k → ℝ} {V : Matrix k k ℝ}
    (hu : ErrorMoments k P u 1 V) (θ : k → ℝ) :
    ∫ ω, ((θ + u ω) ⬝ᵥ (V⁻¹ *ᵥ (θ + u ω)) - Fintype.card k) ∂P = wmseLam V θ :=
  (wmse_lamHat_mean hu θ).2

/-- **Exercise 28.9** (Hansen, p. 920), the moment step: for unbiased `θ̂ₘ = θ + uₘ` with
mean-zero, pairwise uncorrelated errors (`E[uₘ'uⱼ] = 0`, `m ≠ j`) and `E‖uₘ‖² = tr Vₘ`, the
weighted average with `Σwₘ = 1` has `E‖Σwₘθ̂ₘ − θ‖² = Σwₘ² tr Vₘ`. -/
theorem exercise_28_9_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
    {M : ℕ} (u : Fin M → Ω → k → ℝ) (θ : k → ℝ) (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (tr : Fin M → ℝ) (hint : ∀ m j, Integrable (fun ω => u m ω ⬝ᵥ u j ω) P)
    (hcross : ∀ m j, m ≠ j → ∫ ω, u m ω ⬝ᵥ u j ω ∂P = 0)
    (hvar : ∀ m, ∫ ω, u m ω ⬝ᵥ u m ω ∂P = tr m) :
    ∫ ω, (∑ m, w m • (θ + u m ω) - θ) ⬝ᵥ (∑ m, w m • (θ + u m ω) - θ) ∂P =
      ∑ m, w m ^ 2 * tr m := by
  classical
  have e1 : ∀ ω, ∑ m, w m • (θ + u m ω) - θ = ∑ m, w m • u m ω := by
    intro ω
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul,
      add_sub_cancel_left]
  have e2 : ∀ ω, (∑ m, w m • u m ω) ⬝ᵥ (∑ m, w m • u m ω) =
      ∑ m, ∑ j, w m * w j * (u m ω ⬝ᵥ u j ω) := by
    intro ω
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_comm]; ring
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun j _ =>
    (hint m j).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint m j).const_mul _]
  rw [Finset.sum_eq_single m (fun j _ hj => by rw [integral_const_mul, hcross m j (Ne.symm hj),
    mul_zero]) (fun h => absurd (Finset.mem_univ m) h)]
  rw [integral_const_mul, hvar m]; ring

/-- **Exercise 28.9** (b) (Hansen, p. 920): with `tr Vₘ > 0`, on `Σwₘ = 1` the trace MSE
`Σwₘ² tr Vₘ` is minimised by `wₘ = (1/tr Vₘ)/Σⱼ(1/tr Vⱼ)`, with minimum `1/Σⱼ(1/tr Vⱼ)`. -/
theorem exercise_28_9 {M : ℕ} (tr : Fin M → ℝ) (htr : ∀ m, 0 < tr m) [NeZero M]
    (w : Fin M → ℝ) (hw : ∑ m, w m = 1) :
    (∑ m, ((tr m)⁻¹ / ∑ j, (tr j)⁻¹) ^ 2 * tr m = (∑ j, (tr j)⁻¹)⁻¹) ∧
      (∑ j, (tr j)⁻¹)⁻¹ ≤ ∑ m, w m ^ 2 * tr m := by
  have hS : 0 < ∑ j, (tr j)⁻¹ :=
    Finset.sum_pos (fun j _ => inv_pos.2 (htr j)) ⟨0, Finset.mem_univ _⟩
  set S := ∑ j, (tr j)⁻¹
  constructor
  · have e : ∀ m, ((tr m)⁻¹ / S) ^ 2 * tr m = (tr m)⁻¹ / S ^ 2 := by
      intro m; have := (htr m).ne'; field_simp
    simp_rw [e, ← Finset.sum_div]
    field_simp
    simp [S, one_div]
  · -- Cauchy–Schwarz: 1 = (Σ wₘ)² ≤ (Σ wₘ² trₘ)(Σ 1/trₘ)
    have hcs : (∑ m, w m) ^ 2 ≤ (∑ m, w m ^ 2 * tr m) * S := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => w m * √(tr m))
        (fun m => (√(tr m))⁻¹)
      have e1 : ∀ m, w m * √(tr m) * (√(tr m))⁻¹ = w m := by
        intro m; have := Real.sqrt_pos.2 (htr m); field_simp
      have e2 : ∀ m, (w m * √(tr m)) ^ 2 = w m ^ 2 * tr m := by
        intro m; rw [mul_pow, Real.sq_sqrt (htr m).le]
      have e3 : ∀ m, ((√(tr m))⁻¹) ^ 2 = (tr m)⁻¹ := by
        intro m; rw [inv_pow, Real.sq_sqrt (htr m).le]
      simp only [e1, e2, e3] at this
      exact this
    rw [hw, one_pow] at hcs
    rw [inv_le_iff_one_le_mul₀ hS]
    linarith [mul_comm S (∑ m, w m ^ 2 * tr m)]

/-- **Exercise 28.9** (a) (Hansen, p. 920): for two estimators the optimal weighted average is
`((1/tr V₁)θ̂₁ + (1/tr V₂)θ̂₂)/(1/tr V₁ + 1/tr V₂)`: the weight on `θ̂₁` is
`(1/tr V₁)/(1/tr V₁ + 1/tr V₂)` and it minimises `w² tr V₁ + (1 − w)² tr V₂`. -/
theorem exercise_28_9_a {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂) (w : ℝ) :
    (v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₁ + (1 - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₂ ≤
      w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ := by
  have hs : 0 < v₁⁻¹ + v₂⁻¹ := by positivity
  have e : 1 - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹) = v₂⁻¹ / (v₁⁻¹ + v₂⁻¹) := by field_simp; ring
  rw [e]
  have key : w ^ 2 * v₁ + (1 - w) ^ 2 * v₂ -
      ((v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₁ + (v₂⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 * v₂) =
      (v₁ + v₂) * (w - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹)) ^ 2 := by
    field_simp; ring
  nlinarith [sq_nonneg (w - v₁⁻¹ / (v₁⁻¹ + v₂⁻¹))]

/-- **Exercise 28.10** (a) (Hansen, p. 921): with `êₘ = Y − Ŷₘ` and `Σwₘ = 1`, the Mallows
averaging criterion equals `Σᵢ(Yᵢ − w₁Ŷ₁ᵢ − ⋯ − w_MŶ_Mᵢ)² + 2σ²Σwₘkₘ`. -/
theorem exercise_28_10_a {n : Type*} [Fintype n] {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (Y : n → ℝ) (Yh : Fin M → n → ℝ) (s2 : ℝ) (km : Fin M → ℝ) :
    (∑ m, w m • (Y - Yh m)) ⬝ᵥ (∑ m, w m • (Y - Yh m)) + 2 * s2 * ∑ m, w m * km m =
      ∑ i, (Y i - ∑ m, w m * Yh m i) ^ 2 + 2 * s2 * ∑ m, w m * km m := by
  rw [← (avg_jma w hw Y Yh).1, (avg_jma w hw Y Yh).2.2]

/-- **Exercise 28.10** (b) (Hansen, p. 921): without the penalty, for nested models (symmetric
idempotent annihilators `Mₘ` with `M_L Mₘ = M_L`, `L` the largest model) the residual sum of
squares of any simplex average is at least that of the largest model, so the minimising weight
vector puts weight one on the largest model. -/
theorem exercise_28_10_b {n : Type*} [Fintype n] {M : ℕ} (Mm : Fin M → Matrix n n ℝ) (L : Fin M)
    (hLs : (Mm L)ᵀ = Mm L) (hnest : ∀ m, Mm L * Mm m = Mm L)
    (Y : n → ℝ) (w : Fin M → ℝ) (hw : ∑ m, w m = 1) :
    (Mm L *ᵥ Y) ⬝ᵥ (Mm L *ᵥ Y) ≤ (∑ m, w m • (Mm m *ᵥ Y)) ⬝ᵥ (∑ m, w m • (Mm m *ᵥ Y)) := by
  set eL := Mm L *ᵥ Y
  set d := ∑ m, w m • (Mm m *ᵥ Y) - eL
  have hd : Mm L *ᵥ d = 0 := by
    simp only [d, mulVec_sub, mulVec_sum, mulVec_smul, mulVec_mulVec, hnest, eL]
    rw [← Finset.sum_smul, hw, one_smul, sub_self]
  have horth : eL ⬝ᵥ d = 0 := by
    simp only [eL]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hLs, hd, zero_dotProduct]
  have hsplit : ∑ m, w m • (Mm m *ᵥ Y) = eL + d := by simp only [d]; abel
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm d eL, horth]
  have : 0 ≤ d ⬝ᵥ d := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- **Exercise 28.11** (Hansen, p. 921): the JMA criterion is
`Σᵢ(Yᵢ − w₁Ỹ₁ᵢ − ⋯ − w_MỸ_Mᵢ)²` (for `Σwₘ = 1`). -/
theorem exercise_28_11 {n : Type*} [Fintype n] {M : ℕ} (w : Fin M → ℝ) (hw : ∑ m, w m = 1)
    (Y : n → ℝ) (Yt : Fin M → n → ℝ) :
    (∑ m, w m • (Y - Yt m)) ⬝ᵥ (∑ m, w m • (Y - Yt m)) = ∑ i, (Y i - ∑ m, w m * Yt m i) ^ 2 := by
  rw [← (avg_jma w hw Y Yt).1, (avg_jma w hw Y Yt).2.2]

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Bock's identities and the MSE of post-model-selection estimators

Hansen, *Econometrics* (2022), §28.16, p. 891 (Theorem 28.10) and §28.32, pp. 918–919 ((28.37),
Theorem 28.17 = Bock (1975), (28.38)–(28.40)).

**Method.** For `X ~ N(θ, I_K)` and a coordinate `j`, the measures `B ↦ E[Xⱼ⁺1{X'X ∈ B}]` and
`B ↦ E[Xⱼ⁻1{X'X ∈ B}]` (`bockMeas`) are compared through moment generating functions: by the
exponential tilt of F3 (`ncm_pi_coord`), `E[Xⱼe^{tX'X}] = θⱼ E e^{tQ_{K+2}}`, so
`B ↦ E[Xⱼ1{X'X ∈ B}]` is `θⱼ` times the law of `Q_{K+2} ~ χ²_{K+2}(λ)` (`bock_measure`). This
replaces Hansen's route through the series (28.41) and the decomposition `X'X = Xⱼ² + J`.

Proved:
* **(28.37)**: `X'X` has the density `f_K(x, λ)` of `NoncentralDensity` (`eq_28_37`, via F3
  `ncm_density`; `chiDens` is the gamma density, `bock_chiDens_eq`);
* **(28.38)**: `E[Xⱼh(X'X)] = θⱼE[h(Q_{K+2})]` for bounded measurable `h` (`eq_28_38`), and the
  sign form `θⱼE[Xⱼψ(X'X)] ≥ 0` for every measurable `ψ ≥ 0` with `Xⱼψ(X'X)` integrable
  (`bock_sign`);
* **(28.39)**: `E[X'X h(X'X)] = K E[h(Q_{K+2})] + λE[h(Q_{K+4})]` (`eq_28_39`, from
  Theorem 28.16 at the level of laws, F3 `ncm_withDensity_id`);
* **(28.40)**: `E[Z g(Z²)] = μE[g(Q₃)]` for `Z ~ N(μ, 1)` (`eq_28_40`);
* **Theorem 28.10**: the MSE of `θ̂_pms = θ̂1{θ̂'θ̂ > c}` is
  `K + (2λ − K)F_{K+2}(c, λ) − λF_{K+4}(c, λ)` (`pmsEst`, `bock_pms_mse`, `theorem_28_10`).

Hansen's "for any function `h`" is read as bounded measurable `h` (corrections 16).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Econometrics.SamplingDistributions
open scoped ENNReal

/-- The noncentral moment generating function steps by `(1 − 2t)⁻¹` with two more degrees of
freedom. -/
theorem bock_mgf_succ (K : ℕ) (lam : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    ncmMgf (K + 2) lam t = (1 - 2 * t)⁻¹ * ncmMgf K lam t := by
  have hs : 0 < 1 - 2 * t := by linarith
  rw [ncmMgf, ncmMgf, ncm_rpow_half _ ht, ncm_rpow_half _ ht, pow_add, inv_pow (√(1 - 2 * t)) 2,
    Real.sq_sqrt hs.le]
  ring

/-- The law of `X'X` weighted by `f(X)⁺`: the image under `S` of `N(θ, I)` with density `f⁺`. -/
noncomputable def bockMeas {K : ℕ} (θ : Fin K → ℝ) (f : (Fin K → ℝ) → ℝ) : Measure ℝ :=
  ((jsGauss θ).withDensity fun x ↦ ENNReal.ofReal (f x)).map jsS

/-- Integrals against `bockMeas`: `∫ g d(bockMeas θ f) = E[f(X)⁺ g(X'X)]`. -/
theorem bock_integral {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(bockMeas θ f) = ∫ x, max (f x) 0 * g (jsS x) ∂(jsGauss θ) := by
  rw [bockMeas, integral_map js_measurable_S.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- Integrability against `bockMeas`. -/
theorem bock_integrable_iff {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable g (bockMeas θ f) ↔
      Integrable (fun x ↦ max (f x) 0 * g (jsS x)) (jsGauss θ) := by
  rw [bockMeas, integrable_map_measure hg.aestronglyMeasurable js_measurable_S.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, Function.comp_def]

/-- Lower integrals against `bockMeas`. -/
theorem bock_lintegral {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(bockMeas θ f) = ∫⁻ x, ENNReal.ofReal (f x) * g (jsS x) ∂(jsGauss θ) := by
  rw [bockMeas, lintegral_map hg js_measurable_S]
  exact lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (hg.comp js_measurable_S)

/-- `bockMeas θ f` is a finite measure when `f` is integrable. -/
theorem bock_isFinite {K : ℕ} (θ : Fin K → ℝ) {f : (Fin K → ℝ) → ℝ}
    (hf : Integrable f (jsGauss θ)) : IsFiniteMeasure (bockMeas θ f) := by
  have := isFiniteMeasure_withDensity_ofReal hf.2
  rw [bockMeas]
  infer_instance

/-- Coordinates of `N(θ, I)` are integrable. -/
theorem bock_integrable_coord {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) :
    Integrable (fun x : Fin K → ℝ ↦ x j) (jsGauss θ) := by
  have := (ncm_pi_coord θ (t := 0) (by norm_num) j).1
  simp only [zero_mul, Real.exp_zero, mul_one] at this
  exact this

/-- The tilted coordinate moments in the notation of the James–Stein module: for `t < 1/2`,
`|Xⱼ|e^{tX'X}` is integrable and `E[Xⱼe^{tX'X}] = θⱼ·E e^{tQ_{K+2}}`, `Q_{K+2} ~ χ²_{K+2}(λ)`. -/
theorem bock_coord_exp {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ |x j| * Real.exp (t * jsS x)) (jsGauss θ) ∧
    ∫ x, x j * Real.exp (t * jsS x) ∂(jsGauss θ) = θ j * ncmMgf (K + 2) (jsS θ) t := by
  obtain ⟨-, h2, h3⟩ := ncm_pi_coord θ ht j
  simp only [Fintype.card_fin] at h3
  refine ⟨h2, ?_⟩
  change ∫ x, x j * Real.exp (t * ∑ i, x i ^ 2) ∂(jsGauss θ) = _
  rw [jsGauss, h3, bock_mgf_succ _ _ ht]
  change θ j / (1 - 2 * t) * ncmMgf K (jsS θ) t = _
  ring

/-- The moment generating function of `bockMeas θ f` for `|f(x)| ≤ |xⱼ|`, `t < 1/2`. -/
theorem bock_exp {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {f : (Fin K → ℝ) → ℝ} (hf : Measurable f)
    (hfb : ∀ x, |f x| ≤ |x j|) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun y ↦ Real.exp (t * y)) (bockMeas θ f) ∧
    ∫ y, Real.exp (t * y) ∂(bockMeas θ f) =
      ∫ x, max (f x) 0 * Real.exp (t * jsS x) ∂(jsGauss θ) := by
  have hg : Measurable fun y : ℝ ↦ Real.exp (t * y) := by fun_prop
  refine ⟨(bock_integrable_iff θ hf hg).2 ?_, bock_integral θ hf hg⟩
  refine (bock_coord_exp θ j ht).1.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((hf.max measurable_const).mul (hg.comp js_measurable_S)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hfb x)) (abs_nonneg _)

/-- **Bock's identity (28.38)** at the level of laws (Hansen, Theorem 28.17, p. 918): for
`X ~ N(θ, I_K)` and each coordinate `j`, with `Q_{K+2} ~ χ²_{K+2}(λ)`, `λ = θ'θ`,
`E[Xⱼ⁺1{X'X ∈ ·}] + θⱼ⁻P(Q_{K+2} ∈ ·) = E[Xⱼ⁻1{X'X ∈ ·}] + θⱼ⁺P(Q_{K+2} ∈ ·)`; that is, the
signed measure `B ↦ E[Xⱼ1{X'X ∈ B}]` is `θⱼ` times the law of `Q_{K+2}`. (Proof: both sides
have the moment generating function computed from `ncm_pi_coord`.) -/
theorem bock_measure {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) :
    bockMeas θ (fun x ↦ x j) + ENNReal.ofReal (-θ j) • ncChiSq (K + 2) (jsS θ) =
      bockMeas θ (fun x ↦ -x j) + ENNReal.ofReal (θ j) • ncChiSq (K + 2) (jsS θ) := by
  have hQ := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have hi := bock_integrable_coord θ j
  have h1 := bock_isFinite θ hi
  have hin : Integrable (fun x : Fin K → ℝ ↦ -x j) (jsGauss θ) := hi.neg
  have h2 := bock_isFinite θ hin
  have hfin : ∀ (A : Measure ℝ) [IsFiniteMeasure A] (c : ℝ),
      IsFiniteMeasure (A + ENNReal.ofReal c • ncChiSq (K + 2) (jsS θ)) := fun A _ c ↦
    ⟨by
      rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩⟩
  have := hfin (bockMeas θ fun x ↦ x j) (-θ j)
  have := hfin (bockMeas θ fun x ↦ -x j) (θ j)
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hp : ∀ t : ℝ, t < 1 / 2 → ∀ (σ : ℝ) (f : (Fin K → ℝ) → ℝ), Measurable f →
      (∀ x, |f x| ≤ |x j|) →
      Integrable (fun y ↦ Real.exp (t * y))
        (bockMeas θ f + ENNReal.ofReal σ • ncChiSq (K + 2) (jsS θ)) ∧
      mgf id (bockMeas θ f + ENNReal.ofReal σ • ncChiSq (K + 2) (jsS θ)) t =
        (∫ x, max (f x) 0 * Real.exp (t * jsS x) ∂(jsGauss θ)) +
          max σ 0 * ncmMgf (K + 2) (jsS θ) t := by
    intro t ht σ f hf hfb
    obtain ⟨hA, hAv⟩ := bock_exp θ j hf hfb ht
    obtain ⟨hQi, hQv⟩ := ncm_mgf (k := K + 2) (by omega) (js_S_nonneg θ) ht
    have hQs := hQi.smul_measure (c := ENNReal.ofReal σ) ENNReal.ofReal_ne_top
    refine ⟨hA.add_measure hQs, ?_⟩
    rw [mgf]
    simp only [id_eq]
    rw [integral_add_measure hA hQs, integral_smul_measure, hAv, ENNReal.toReal_ofReal',
      smul_eq_mul]
    rw [mgf] at hQv
    simp only [id_eq] at hQv
    rw [hQv]
  refine chisq_ext_of_mgf (δ := 1 / 2) (by norm_num)
    (fun t ht ↦ (hp t ht.2 _ _ hmj fun x ↦ le_rfl).1)
    (fun t ht ↦ (hp t ht.2 _ _ hmn fun x ↦ by rw [abs_neg]).1) (fun t ht ↦ ?_)
  rw [(hp t ht.2 _ _ hmj fun x ↦ le_rfl).2, (hp t ht.2 _ _ hmn fun x ↦ by rw [abs_neg]).2]
  obtain ⟨hb, hv⟩ := bock_coord_exp θ j ht.2
  have hm : Measurable fun x : Fin K → ℝ ↦ Real.exp (t * jsS x) := by
    have := js_measurable_S (K := K); fun_prop
  have hi1 : Integrable (fun x : Fin K → ℝ ↦ max (x j) 0 * Real.exp (t * jsS x)) (jsGauss θ) :=
    hb.mono' ((hmj.max measurable_const).mul hm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _))
        (Real.exp_pos _).le)
  have hi2 : Integrable (fun x : Fin K → ℝ ↦ max (-x j) 0 * Real.exp (t * jsS x)) (jsGauss θ) :=
    hb.mono' ((hmn.max measurable_const).mul hm).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _))
        (Real.exp_pos _).le)
  have hdiff : (∫ x, max (x j) 0 * Real.exp (t * jsS x) ∂(jsGauss θ)) -
      ∫ x, max (-x j) 0 * Real.exp (t * jsS x) ∂(jsGauss θ) = θ j * ncmMgf (K + 2) (jsS θ) t := by
    rw [← integral_sub hi1 hi2, ← hv]
    congr 1; funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hθ : θ j + max (-θ j) 0 = max (θ j) 0 := by
    rcases le_total 0 (θ j) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have : max (θ j) 0 * ncmMgf (K + 2) (jsS θ) t =
      θ j * ncmMgf (K + 2) (jsS θ) t + max (-θ j) 0 * ncmMgf (K + 2) (jsS θ) t := by
    rw [← hθ]; ring
  linarith

/-- A bounded measurable function is integrable against `bockMeas θ (±xⱼ)` and `χ²_r(λ)`. -/
theorem bock_integrable_bdd {μ : Measure ℝ} [IsFiniteMeasure μ] {h : ℝ → ℝ} (hh : Measurable h)
    {C : ℝ} (hC : ∀ y, |h y| ≤ C) : Integrable h μ :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact hC y)

/-- **Bock's identity (28.38)** (Hansen, Theorem 28.17, p. 918), row `j`: for `X ~ N(θ, I_K)`
and any bounded measurable `h`, `E[Xⱼh(X'X)] = θⱼE[h(Q_{K+2})]` with `Q_{K+2} ~ χ²_{K+2}(λ)`,
`λ = θ'θ`. (Hansen's "any function `h`" needs the expectations to exist; corrections 16.) -/
theorem eq_28_38 {K : ℕ} (θ : Fin K → ℝ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) (j : Fin K) :
    ∫ x, x j * h (jsS x) ∂(jsGauss θ) = θ j * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) := by
  have hQ := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have := js_isProb θ
  have hi := bock_integrable_coord θ j
  have hin : Integrable (fun x : Fin K → ℝ ↦ -x j) (jsGauss θ) := hi.neg
  have h1 := bock_isFinite θ hi
  have h2 := bock_isFinite θ hin
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hQi : Integrable h (ncChiSq (K + 2) (jsS θ)) := bock_integrable_bdd hh hC
  have e := congrArg (fun μ ↦ ∫ y, h y ∂μ) (bock_measure θ j)
  rw [integral_add_measure (bock_integrable_bdd hh hC) (hQi.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (bock_integrable_bdd hh hC) (hQi.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, bock_integral θ hmj hh,
    bock_integral θ hmn hh, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', smul_eq_mul,
    smul_eq_mul] at e
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hS := js_measurable_S (K := K)
  have hb : Integrable (fun x : Fin K → ℝ ↦ C * |x j|) (jsGauss θ) := hi.abs.const_mul C
  have hi1 : Integrable (fun x : Fin K → ℝ ↦ max (x j) 0 * h (jsS x)) (jsGauss θ) :=
    hb.mono' ((hmj.max measurable_const).mul (hh.comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
        exact mul_le_mul (hC _) (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) hC0)
  have hi2 : Integrable (fun x : Fin K → ℝ ↦ max (-x j) 0 * h (jsS x)) (jsGauss θ) :=
    hb.mono' ((hmn.max measurable_const).mul (hh.comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), mul_comm]
        exact mul_le_mul (hC _) (max_le (neg_le_abs _) (abs_nonneg _)) (le_max_right _ _) hC0)
  have hdiff : ∫ x, x j * h (jsS x) ∂(jsGauss θ) =
      (∫ x, max (x j) 0 * h (jsS x) ∂(jsGauss θ)) -
        ∫ x, max (-x j) 0 * h (jsS x) ∂(jsGauss θ) := by
    rw [← integral_sub hi1 hi2]
    congr 1; funext x
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hθ : θ j + max (-θ j) 0 = max (θ j) 0 := by
    rcases le_total 0 (θ j) with h | h
    · rw [max_eq_right (by linarith), max_eq_left h]; ring
    · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have : max (θ j) 0 * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) =
      θ j * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) +
        max (-θ j) 0 * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) := by
    rw [← hθ]; ring
  linarith

/-- The sign argument behind Theorems 28.13–28.15: for `X ~ N(θ, I_K)` and any measurable
`ψ ≥ 0` with `Xⱼψ(X'X)` integrable, `θⱼE[Xⱼψ(X'X)] ≥ 0` (from Bock's identity (28.38) in the
form `bock_measure`; no monotonicity of `ψ` is needed). -/
theorem bock_sign {K : ℕ} (θ : Fin K → ℝ) (j : Fin K) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hψ0 : ∀ y, 0 ≤ ψ y) (hint : Integrable (fun x ↦ x j * ψ (jsS x)) (jsGauss θ)) :
    0 ≤ θ j * ∫ x, x j * ψ (jsS x) ∂(jsGauss θ) := by
  have hmj : Measurable fun x : Fin K → ℝ ↦ x j := measurable_pi_apply j
  have hmn : Measurable fun x : Fin K → ℝ ↦ -x j := hmj.neg
  have hg : Measurable fun y ↦ ENNReal.ofReal (ψ y) := hψ.ennreal_ofReal
  have e := congrArg (fun μ ↦ ∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) (bock_measure θ j)
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, bock_lintegral θ hmj hg, bock_lintegral θ hmn hg] at e
  simp only [smul_eq_mul, ← ENNReal.ofReal_mul' (hψ0 _), neg_mul] at e
  set A := ∫⁻ x, ENNReal.ofReal (x j * ψ (jsS x)) ∂(jsGauss θ)
  set B := ∫⁻ x, ENNReal.ofReal (-(x j * ψ (jsS x))) ∂(jsGauss θ)
  set L := ∫⁻ y, ENNReal.ofReal (ψ y) ∂(ncChiSq (K + 2) (jsS θ))
  have hfin : ∀ f : (Fin K → ℝ) → ℝ, Integrable f (jsGauss θ) →
      ∫⁻ x, ENNReal.ofReal (f x) ∂(jsGauss θ) ≠ ⊤ := fun f hf ↦ by
    refine ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x ↦ ?_)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hA : A ≠ ⊤ := hfin _ hint
  have hB : B ≠ ⊤ := hfin _ hint.neg
  have hval : ∫ x, x j * ψ (jsS x) ∂(jsGauss θ) = A.toReal - B.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [hval]
  rcases le_total 0 (θ j) with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul, add_zero] at e
    have hBA : B ≤ A := by rw [e]; exact le_self_add
    have := ENNReal.toReal_mono hA hBA
    exact mul_nonneg h (by linarith)
  · rw [ENNReal.ofReal_of_nonpos h, zero_mul, add_zero] at e
    have hAB : A ≤ B := by rw [← e]; exact le_self_add
    have := ENNReal.toReal_mono hB hAB
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

/-- **Bock's identity (28.39)** (Hansen, Theorem 28.17, p. 918): for `X ~ N(θ, I_K)`, `K ≥ 1`,
and any bounded measurable `h`, `E[X'X h(X'X)] = K E[h(Q_{K+2})] + λE[h(Q_{K+4})]`,
`Q_r ~ χ²_r(λ)`, `λ = θ'θ` (via Theorem 28.16 at the level of laws, F3 `ncm_withDensity_id`). -/
theorem eq_28_39 {K : ℕ} (hK : 0 < K) (θ : Fin K → ℝ) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ y, |h y| ≤ C) :
    ∫ x, jsS x * h (jsS x) ∂(jsGauss θ) =
      K * ∫ y, h y ∂(ncChiSq (K + 2) (jsS θ)) + jsS θ * ∫ y, h y ∂(ncChiSq (K + 4) (jsS θ)) := by
  have h2 := nc_isProbabilityMeasure (K + 2) (jsS θ)
  have h4 := nc_isProbabilityMeasure (K + 4) (jsS θ)
  have hS := js_measurable_S (K := K)
  have e1 : ∫ x, jsS x * h (jsS x) ∂(jsGauss θ) = ∫ y, y * h y ∂(ncChiSq K (jsS θ)) := by
    have hm : Measurable fun y : ℝ ↦ y * h y := measurable_id.mul hh
    rw [← js_map_S, integral_map hS.aemeasurable hm.aestronglyMeasurable]
  have e2 : ∫ y, y * h y ∂(ncChiSq K (jsS θ)) =
      ∫ y, h y ∂((ncChiSq K (jsS θ)).withDensity fun y ↦ ENNReal.ofReal y) := by
    rw [integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [js_nc_ae_nonneg K (jsS θ)] with y hy
    rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
  rw [e1, e2, ncm_withDensity_id hK (js_S_nonneg θ),
    integral_add_measure ((bock_integrable_bdd hh hC).smul_measure ENNReal.ofReal_ne_top)
      ((bock_integrable_bdd hh hC).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (Nat.cast_nonneg K),
    ENNReal.toReal_ofReal (js_S_nonneg θ), smul_eq_mul, smul_eq_mul]

/-- **Hansen, (28.40)**, p. 918: for `Z ~ N(μ, 1)` and any bounded measurable `g`,
`E[Z g(Z²)] = μ E[g(Q₃)]` with `Q₃ ~ χ²₃(μ²)` (the case `K = 1` of (28.38)). -/
theorem eq_28_40 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ} {Z : Ω → ℝ}
    (hZ : HasLaw Z (gaussianReal μ 1) P) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) :
    ∫ ω, Z ω * g (Z ω ^ 2) ∂P = μ * ∫ y, g y ∂(ncChiSq 3 (μ ^ 2)) := by
  have hF : Measurable fun z : ℝ ↦ z * g (z ^ 2) := measurable_id.mul (hg.comp (by fun_prop))
  have e1 := hZ.integral_comp hF.aestronglyMeasurable
  simp only [Function.comp_def] at e1
  rw [e1]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal μ 1) 0
  rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable hF.aestronglyMeasurable]
  have h := eq_28_38 (fun _ : Fin 1 ↦ μ) hg hC 0
  have hS : ∀ x : Fin 1 → ℝ, jsS x = x 0 ^ 2 := fun x ↦ by simp [jsS]
  simp only [hS] at h
  exact h

/-- Hansen's `χ²_r` density formula `chiDens` (p. 918) is Mathlib's gamma density with shape
`r/2` and rate `1/2` on `x > 0`. -/
theorem bock_chiDens_eq {r : ℕ} {x : ℝ} (hx : 0 < x) :
    chiDens r x = gammaPDFReal ((r : ℝ) / 2) (1 / 2) x := by
  simp only [gammaPDFReal, hx.le, ↓reduceIte]
  rw [chiDens, Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow, show -(1 / 2 * x) = -x / 2 by ring]
  have h2 : (0 : ℝ) < 2 ^ ((r : ℝ) / 2) := by positivity
  field_simp

/-- **Hansen, (28.37)**, p. 918: `X'X ~ χ²_K(λ)` has the density
`f_K(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{K+2i}(x)` on `(0, ∞)` (`ncDens`, the series of
`NoncentralDensity`), i.e. F3's `ncChiSq K λ` is `f_K(·, λ)` times Lebesgue measure on `(0, ∞)`
(from F3 `ncm_density`). -/
theorem eq_28_37 {K : ℕ} (hK : 0 < K) {lam : ℝ} (hl : 0 ≤ lam) :
    ncChiSq K lam =
      (volume.restrict (Set.Ioi 0)).withDensity fun x ↦ ENNReal.ofReal (ncDens K lam x) := by
  have hpt : ∀ x : ℝ, 0 < x → ncDens K lam x = ncmDens K lam x := fun x hx ↦ by
    rw [ncDens, ncmDens]
    refine tsum_congr fun i ↦ ?_
    rw [bock_chiDens_eq hx]
    rfl
  rw [← restrict_withDensity measurableSet_Ioi]
  have hFG : (volume.withDensity fun x ↦ ENNReal.ofReal (ncDens K lam x)).restrict (Set.Ioi 0) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (ncmDens K lam x)).restrict (Set.Ioi 0) := by
    rw [restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hpt x hx]
  rw [hFG, ← ncm_density hK hl]
  refine (Measure.restrict_eq_self_of_ae_mem ?_).symm
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hac : ncChiSq K lam ≪ volume := by
    rw [ncm_density hK hl]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le hne, js_nc_ae_nonneg K lam] with x h1 h2
  exact lt_of_le_of_ne h2 (Ne.symm h1)

/-- The post-model-selection estimator `θ̂_pms = θ̂1{θ̂'θ̂ > c}` (Hansen, p. 891). -/
noncomputable def pmsEst {K : ℕ} (c : ℝ) (x : Fin K → ℝ) : Fin K → ℝ :=
  if c < jsS x then x else 0

/-- The MSE of the post-model-selection estimator under `N(θ, I_K)` (Hansen, Theorem 28.10,
standardised form). -/
theorem bock_pms_mse {K : ℕ} (hK : 0 < K) (θ : Fin K → ℝ) (c : ℝ) :
    ∫ x, ∑ i, (pmsEst c x i - θ i) ^ 2 ∂(jsGauss θ) =
      K + (2 * jsS θ - K) * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) -
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
  have := js_isProb θ
  have h2 := nc_isProbabilityMeasure (K + 2) (jsS θ)
  set ind : ℝ → ℝ := (Set.Iic c).indicator 1
  have hind : Measurable ind := measurable_one.indicator measurableSet_Iic
  have hind1 : ∀ y, |ind y| ≤ 1 := fun y ↦ by
    simp only [ind, Set.indicator_apply]; split_ifs <;> simp
  have hindQ : ∀ μ : Measure ℝ, ∫ y, ind y ∂μ = μ.real (Set.Iic c) := fun μ ↦
    integral_indicator_one measurableSet_Iic
  have hS := js_measurable_S (K := K)
  have hpt : ∀ x : Fin K → ℝ, ∑ i, (pmsEst c x i - θ i) ^ 2 = ∑ i, ((x i - θ i) ^ 2 -
      ind (jsS x) * x i ^ 2 + 2 * θ i * (x i * ind (jsS x))) := by
    intro x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : c < jsS x
    · have : ind (jsS x) = 0 := by
        simp only [ind, Set.indicator_apply, Set.mem_Iic, not_le.2 h, ↓reduceIte]
      simp [pmsEst, h, this]
    · have : ind (jsS x) = 1 := by
        simp only [ind, Set.indicator_apply, Set.mem_Iic, not_lt.1 h, ↓reduceIte, Pi.one_apply]
      simp only [pmsEst, h, ↓reduceIte, this, Pi.zero_apply]
      ring
  have hb : ∀ i, Integrable (fun x : Fin K → ℝ ↦ ind (jsS x) * x i ^ 2) (jsGauss θ) := fun i ↦ by
    refine Integrable.of_bound ((hind.comp hS).mul
      ((measurable_pi_apply i).pow_const 2)).aestronglyMeasurable |c| (ae_of_all _ fun x ↦ ?_)
    by_cases h : c < jsS x
    · simp [ind, not_le.2 h]
    · simp only [ind, Set.indicator_apply, Set.mem_Iic, not_lt.1 h, ↓reduceIte, Pi.one_apply,
        one_mul, Real.norm_eq_abs, abs_pow, sq_abs]
      exact ((js_sq_le_S x i).trans (not_lt.1 h)).trans (le_abs_self c)
  have hc : ∀ i, Integrable (fun x : Fin K → ℝ ↦ x i * ind (jsS x)) (jsGauss θ) := fun i ↦ by
    refine (bock_integrable_coord θ i).abs.mono' ((measurable_pi_apply i).mul
      (hind.comp hS)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hind1 _)
  have hf : ∀ i, Integrable (fun x : Fin K → ℝ ↦ (x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2 +
      2 * θ i * (x i * ind (jsS x))) (jsGauss θ) := fun i ↦
    ((js_coord_var θ i).1.sub (hb i)).add ((hc i).const_mul _)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ hf i]
  have hterm : ∀ i, ∫ x, ((x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2 +
      2 * θ i * (x i * ind (jsS x))) ∂(jsGauss θ) =
      1 - ∫ x, ind (jsS x) * x i ^ 2 ∂(jsGauss θ) +
        2 * θ i * (θ i * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c)) := fun i ↦ by
    have i1 : Integrable (fun x : Fin K → ℝ ↦ (x i - θ i) ^ 2 - ind (jsS x) * x i ^ 2)
        (jsGauss θ) := (js_coord_var θ i).1.sub (hb i)
    have i2 : Integrable (fun x : Fin K → ℝ ↦ 2 * θ i * (x i * ind (jsS x))) (jsGauss θ) :=
      (hc i).const_mul _
    rw [integral_add i1 i2, integral_sub (js_coord_var θ i).1 (hb i), integral_const_mul,
      (js_coord_var θ i).2, eq_28_38 θ hind hind1 i, hindQ]
  simp_rw [hterm]
  have hsum : ∑ i, ∫ x, ind (jsS x) * x i ^ 2 ∂(jsGauss θ) =
      K * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) +
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
    rw [← integral_finsetSum _ fun i _ ↦ hb i, ← hindQ, ← hindQ, ← eq_28_39 hK θ hind hind1]
    congr 1; funext x
    rw [← Finset.mul_sum, mul_comm]
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hl : ∑ i, 2 * θ i * (θ i * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c)) =
      2 * jsS θ * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) := by
    rw [jsS, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hl]
  ring

/-- **Theorem 28.10** (Hansen, p. 891): if `θ̂ ~ N(θ, I_K)` then the post-model-selection
estimator `θ̂_pms = θ̂1{θ̂'θ̂ > c}` has
`mse[θ̂_pms] = K + (2λ − K)F_{K+2}(c, λ) − λF_{K+4}(c, λ)`, `λ = θ'θ`, where `F_r(x, λ)` is the
`χ²_r(λ)` distribution function. -/
theorem theorem_28_10 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ} (hK : 0 < K)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ) (hθ : HasLaw θh (jsGauss θ) P) (c : ℝ) :
    ∫ ω, ∑ i, (pmsEst c (θh ω) i - θ i) ^ 2 ∂P =
      K + (2 * jsS θ - K) * (ncChiSq (K + 2) (jsS θ)).real (Set.Iic c) -
        jsS θ * (ncChiSq (K + 4) (jsS θ)).real (Set.Iic c) := by
  have hm : Measurable fun x : Fin K → ℝ ↦ ∑ i, (pmsEst c x i - θ i) ^ 2 := by
    have hS := js_measurable_S (K := K)
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    unfold pmsEst
    refine ((Measurable.ite (measurableSet_lt measurable_const hS) measurable_id
      measurable_const).eval.sub measurable_const).pow_const 2
  have e := hθ.integral_comp hm.aestronglyMeasurable
  simp only [Function.comp_def] at e
  rw [e, bock_pms_mse hK θ c]

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The positive-part James–Stein estimator (Hansen, §§28.22, 28.24)

Hansen, *Econometrics* (2022), §28.22, p. 898 (Theorem 28.13; proof deferred to *Probability and
Statistics for Economists*, Theorem 15.6) and §28.24, p. 901 (Theorem 28.15).

For `X ~ N(θ, I_K)`, `S = X'X`, the risk difference between the positive-part rule
`(1 − c/S)₊X` and the Stein rule `(1 − c/S)X` is `−g(S) − 2ψ(S)θ'X` with
`g(u) = (1 − c/u)²u·1{0 < u < c}` and `ψ(u) = (c/u − 1)1{0 < u < c} ≥ 0` (`ppGain`, `ppPsi`,
`pp_pointwise`). Bock's identity gives `θⱼE[Xⱼψ(S)] ≥ 0` (`bock_sign`; this is the Gaussian sign
argument `E[ψ(X'X)X'θ] ≥ 0` for `ψ ≥ 0`), and `E[g(S)] > 0` because `χ²_K(λ)` charges `(0, c)`.

Proved:
* integrability of the risks (`pp_integrable_risk`);
* **Theorem 28.13**: positive part strictly beats the Stein rule for every `c > 0`, standardised
  (`pp_std`) and for `θ̂ ~ N(θ, V)` by whitening (`steinRulePlus`, `theorem_28_13`);
* **Theorem 28.15**, positive-part form: the group positive-part estimator dominates the unshrunk
  estimator (`theorem_28_15`).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Econometrics.SamplingDistributions
open scoped ENNReal

/-- The positive-part correction weight `ψ(u) = (c/u − 1)1{0 < u < c} ≥ 0`. -/
noncomputable def ppPsi (c u : ℝ) : ℝ := if 0 < u ∧ u < c then c / u - 1 else 0

/-- The positive-part variance gain `g(u) = (1 − c/u)²u·1{0 < u < c} ≥ 0`. -/
noncomputable def ppGain (c u : ℝ) : ℝ := if 0 < u ∧ u < c then (1 - c / u) ^ 2 * u else 0

theorem pp_psi_nonneg (c u : ℝ) : 0 ≤ ppPsi c u := by
  unfold ppPsi
  split_ifs with h
  · rw [sub_nonneg, le_div_iff₀ h.1, one_mul]; exact h.2.le
  · exact le_rfl

theorem pp_gain_nonneg (c u : ℝ) : 0 ≤ ppGain c u := by
  unfold ppGain
  split_ifs with h
  · exact mul_nonneg (sq_nonneg _) h.1.le
  · exact le_rfl

theorem pp_measurable_psi (c : ℝ) : Measurable (ppPsi c) := by
  unfold ppPsi
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ measurable_const
  exact (measurable_const.div measurable_id).sub measurable_const

theorem pp_measurable_gain (c : ℝ) : Measurable (ppGain c) := by
  unfold ppGain
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ?_ measurable_const
  exact ((measurable_const.sub (measurable_const.div measurable_id)).pow_const 2).mul
    measurable_id

/-- The pointwise risk difference of the positive-part and the plain Stein rule:
`‖(1 − c/S)₊x − θ‖² − ‖(1 − c/S)x − θ‖² = −g(S) − 2ψ(S)θ'x`, `S = x'x`. -/
theorem pp_pointwise {K : ℕ} (c : ℝ) (θ x : Fin K → ℝ) :
    ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2 =
      ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 - ppGain c (jsS x) -
        2 * ∑ i, θ i * (x i * ppPsi c (jsS x)) := by
  by_cases h : 0 < jsS x ∧ jsS x < c
  · have hφ : max (1 - c / jsS x) 0 = 0 := by
      refine max_eq_right ?_
      rw [sub_nonpos, le_div_iff₀ h.1, one_mul]; exact h.2.le
    simp only [hφ, zero_mul, zero_sub, ppGain, ppPsi, h, and_self, ↓reduceIte]
    have hS : (1 - c / jsS x) ^ 2 * jsS x = ∑ i, (1 - c / jsS x) ^ 2 * x i ^ 2 := by
      rw [← Finset.mul_sum]; rfl
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · have hgain : ppGain c (jsS x) = 0 := by simp [ppGain, h]
    have hpsi : ppPsi c (jsS x) = 0 := by simp [ppPsi, h]
    rw [hgain, hpsi]
    simp only [mul_zero, Finset.sum_const_zero, sub_zero]
    rcases eq_or_lt_of_le (js_S_nonneg x) with h0 | hpos
    · have hx : ∀ i, x i = 0 := fun i ↦ by
        have := js_sq_le_S x i; rw [← h0] at this
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      simp [hx]
    · have hcS : c ≤ jsS x := not_lt.1 fun h' ↦ h ⟨hpos, h'⟩
      rw [max_eq_left]
      rw [sub_nonneg, div_le_one hpos]; exact hcS

/-- The Stein-rule risk integrand is integrable: `‖(1 − c/S)X − θ‖²` under `N(θ, I_K)`, `K ≥ 3`. -/
theorem pp_integrable_risk {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) (c : ℝ) :
    Integrable (fun x ↦ ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2) (jsGauss θ) := by
  have := js_isProb θ
  obtain ⟨hinv, -, -⟩ := js_integrable_invS (show 2 < n + 1 by omega) θ
  have hA : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, (x i - θ i) ^ 2) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ ↦ (js_coord_var θ i).1
  have h3 : ∀ i, Integrable (fun x : Fin (n + 1) → ℝ ↦ x i / jsS x) (jsGauss θ) := fun i ↦
    ((integrable_const 1).add hinv).mono'
      ((measurable_pi_apply i).div js_measurable_S).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact js_abs_div_le x i)
  have hB : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, (x i - θ i) * (x i / jsS x))
      (jsGauss θ) := integrable_finsetSum _ fun i _ ↦ by
    refine ((js_integrable_sq_div θ i).sub ((h3 i).const_mul (θ i))).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  refine ((hA.sub (hB.const_mul (2 * c))).add (hinv.const_mul (c ^ 2))).congr
    (ae_of_all _ fun x ↦ ?_)
  have hq : ∑ i, (x i / jsS x) ^ 2 = (jsS x)⁻¹ := by
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    change jsS x / jsS x ^ 2 = _
    rcases eq_or_ne (jsS x) 0 with h0 | h0
    · rw [h0]; simp
    · field_simp
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Theorem 28.13** (Hansen, p. 898), standardised (`V = I`): for `X ~ N(θ, I_K)`, `K ≥ 3`,
and any `c > 0`, the positive-part Stein rule `θ̃⁺ = (1 − c/X'X)₊X` has strictly smaller risk than
the Stein rule `θ̃ = (1 − c/X'X)X` (Hansen's `c = K − 2`). The proof: the risk difference is
`−E[g(X'X)] − 2Σⱼθⱼ E[Xⱼψ(X'X)]` (`pp_pointwise`), the second sum is `≥ 0` by Bock's identity
(`bock_sign`) and `E[g(X'X)] > 0` because `χ²_K(λ)` charges `(0, c)` (F3 `ncm_Ioo_pos`). -/
theorem pp_std {n : ℕ} (hn : 2 ≤ n) (θ : Fin (n + 1) → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2 ∂(jsGauss θ) <
      ∫ x, ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 ∂(jsGauss θ) := by
  have := js_isProb θ
  obtain ⟨hinv, -, -⟩ := js_integrable_invS (show 2 < n + 1 by omega) θ
  have hS := js_measurable_S (K := n + 1)
  have hF := pp_integrable_risk hn θ c
  have hg : Integrable (fun x ↦ ppGain c (jsS x)) (jsGauss θ) := by
    refine (hinv.const_mul (c ^ 2)).mono' ((pp_measurable_gain c).comp hS).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pp_gain_nonneg _ _)]
    unfold ppGain
    split_ifs with h
    · have h0 := h.1
      rw [show (1 - c / jsS x) ^ 2 * jsS x = (jsS x - c) ^ 2 / jsS x by field_simp, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 h0.le)
      nlinarith [h.2]
    · exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (js_S_nonneg x))
  have hpsi : ∀ j, Integrable (fun x : Fin (n + 1) → ℝ ↦ x j * ppPsi c (jsS x)) (jsGauss θ) := by
    intro j
    refine (((integrable_const 1).add hinv).const_mul c).mono'
      ((measurable_pi_apply j).mul ((pp_measurable_psi c).comp hS)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pp_psi_nonneg _ _)]
    unfold ppPsi
    split_ifs with h
    · have h0 := h.1
      have hb := js_abs_div_le x j
      rw [abs_div, abs_of_pos h0] at hb
      calc |x j| * (c / jsS x - 1) ≤ |x j| * (c / jsS x) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = c * (|x j| / jsS x) := by ring
        _ ≤ c * (1 + (jsS x)⁻¹) := mul_le_mul_of_nonneg_left hb hc.le
    · simp only [mul_zero]
      exact mul_nonneg hc.le (add_nonneg zero_le_one (inv_nonneg.2 (js_S_nonneg x)))
  have hsumpsi : Integrable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, θ i * (x i * ppPsi c (jsS x)))
      (jsGauss θ) := integrable_finsetSum _ fun i _ ↦ (hpsi i).const_mul _
  simp_rw [pp_pointwise c θ]
  have hFg : Integrable (fun x ↦ ∑ i, ((1 - c / jsS x) * x i - θ i) ^ 2 - ppGain c (jsS x))
      (jsGauss θ) := hF.sub hg
  rw [integral_sub hFg (hsumpsi.const_mul 2), integral_sub hF hg, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (hpsi i).const_mul _]
  have hsign : 0 ≤ ∑ i, ∫ x, θ i * (x i * ppPsi c (jsS x)) ∂(jsGauss θ) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [integral_const_mul]
    exact bock_sign θ i (pp_measurable_psi c) (pp_psi_nonneg c) (hpsi i)
  have hgpos : 0 < ∫ x, ppGain c (jsS x) ∂(jsGauss θ) := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ pp_gain_nonneg _ _) hg]
    have hsub : (jsS (K := n + 1)) ⁻¹' Set.Ioo 0 c ⊆
        Function.support fun x : Fin (n + 1) → ℝ ↦ ppGain c (jsS x) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioo] at hx
      simp only [Function.mem_support, ppGain, hx, and_self, ↓reduceIte, ne_eq]
      have h1 : 1 - c / jsS x ≠ 0 := by
        rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hx.1.ne']
        exact hx.2.ne'
      exact mul_ne_zero (pow_ne_zero 2 h1) hx.1.ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [← Measure.map_apply hS measurableSet_Ioo, js_map_S]
    exact ncm_Ioo_pos (by omega) (js_S_nonneg θ) hc
  linarith

/-- Hansen, §28.22, p. 898: the positive-part Stein rule `θ̃⁺ = (1 − c/(θ̂'V⁻¹θ̂))₊θ̂`
(`(a)₊ = max(a, 0)`; Hansen's `c = K − 2`). -/
noncomputable def steinRulePlus {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ)
    (V : Matrix k k ℝ) (θh : k → ℝ) : k → ℝ :=
  max (1 - steinWeight c V θh) 0 • θh

/-- **Theorem 28.13** (Hansen, p. 898): under the assumptions of Theorem 28.12 (`θ̂ ~ N(θ, V)`,
whitened by any `C` with `C'C = V⁻¹` and `Cθ̂ ~ N(Cθ, I)`, `K ≥ 3`), the positive-part Stein rule
has strictly smaller WMSE than the Stein rule, `wmse θ̃⁺ < wmse θ̃`, for every `c > 0` (in
particular Hansen's `c = K − 2`). Instance of the hypotheses: `theorem_28_12_instance`. -/
theorem theorem_28_13 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n)
    {V C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hC : Cᵀ * C = V⁻¹)
    {θh : Ω → Fin (n + 1) → ℝ} (θ : Fin (n + 1) → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) {c : ℝ} (hc : 0 < c) :
    wmse P (fun ω ↦ steinRulePlus c V (θh ω)) θ V⁻¹ <
      wmse P (fun ω ↦ steinRule c V (θh ω)) θ V⁻¹ := by
  have hquad : ∀ v : Fin (n + 1) → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x ↦ ∑ i, ((1 - c / jsS x) * x i - (C *ᵥ θ) i) ^ 2
  set Fp : (Fin (n + 1) → ℝ) → ℝ :=
    fun x ↦ ∑ i, (max (1 - c / jsS x) 0 * x i - (C *ᵥ θ) i) ^ 2
  have hF : (fun ω ↦ (steinRule c V (θh ω) - θ) ⬝ᵥ (V⁻¹ *ᵥ (steinRule c V (θh ω) - θ))) =
      F ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad]
    unfold steinRule steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hFp : (fun ω ↦ (steinRulePlus c V (θh ω) - θ) ⬝ᵥ
      (V⁻¹ *ᵥ (steinRulePlus c V (θh ω) - θ))) = Fp ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, Fp]
    rw [hquad]
    unfold steinRulePlus steinWeight
    rw [hquad (θh ω), mulVec_sub, mulVec_smul]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hS := js_measurable_S (K := n + 1)
  have hFm : AEStronglyMeasurable F (jsGauss (C *ᵥ θ)) := by
    have : Measurable F := Finset.measurable_sum _ fun i _ ↦
      (((measurable_const.sub (measurable_const.div hS)).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  have hFpm : AEStronglyMeasurable Fp (jsGauss (C *ᵥ θ)) := by
    have : Measurable Fp := Finset.measurable_sum _ fun i _ ↦
      ((((measurable_const.sub (measurable_const.div hS)).max measurable_const).mul
        (measurable_pi_apply i)).sub measurable_const).pow_const 2
    exact this.aestronglyMeasurable
  rw [wmse, wmse, hF, hFp, hlaw.integral_comp hFm, hlaw.integral_comp hFpm]
  exact pp_std hn (C *ᵥ θ) hc

/-- **Theorem 28.15** (Hansen, p. 901), positive-part form: with a block-diagonal weight the
WMSE is the sum of the blocks' WMSEs (`js_group`); if each block `X_g ~ N(θ_g, I_{K_g})` has
`K_g ≥ 3` and `0 < c_g < 2(K_g − 2)` (Hansen's `c_g = K_g − 2`), the group positive-part
James–Stein estimator `θ̃_g = (1 − c_g/X_g'X_g)₊X_g` dominates the unshrunk estimator. No
independence across blocks is needed. -/
theorem theorem_28_15 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G : Type*} [Fintype G]
    [Nonempty G] (nG : G → ℕ) (hnG : ∀ g, 2 ≤ nG g) (X : ∀ g, Ω → Fin (nG g + 1) → ℝ)
    (θ : ∀ g, Fin (nG g + 1) → ℝ) (hX : ∀ g, HasLaw (X g) (jsGauss (θ g)) P) (c : G → ℝ)
    (hc0 : ∀ g, 0 < c g) (hc1 : ∀ g, c g < 2 * ((nG g + 1 : ℕ) - 2)) :
    ∑ g, ∫ ω, ∑ i, (max (1 - c g / jsS (X g ω)) 0 * X g ω i - θ g i) ^ 2 ∂P <
      ∑ g, ∫ ω, ∑ i, (X g ω i - θ g i) ^ 2 ∂P := by
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ ?_
  have hS := js_measurable_S (K := nG g + 1)
  have hm0 : Measurable fun x : Fin (nG g + 1) → ℝ ↦
      ∑ i, (max (1 - c g / jsS x) 0 * x i - θ g i) ^ 2 := Finset.measurable_sum _ fun i _ ↦
    ((((measurable_const.sub (measurable_const.div hS)).max measurable_const).mul
      (measurable_pi_apply i)).sub measurable_const).pow_const 2
  have hm2 : Measurable fun x : Fin (nG g + 1) → ℝ ↦ ∑ i, (x i - θ g i) ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).sub measurable_const).pow_const 2
  have e0 := (hX g).integral_comp hm0.aestronglyMeasurable
  have e2 := (hX g).integral_comp hm2.aestronglyMeasurable
  simp only [Function.comp_def] at e0 e2
  rw [e0, e2]
  exact (pp_std (hnG g) (θ g) (hc0 g)).trans
    ((theorem_28_12_std (hnG g) (θ g)).1 (c g) (hc0 g) (hc1 g))

end Hansen.ModelSelection

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Shrinkage towards restrictions (Hansen, §28.23, Theorem 28.14, Exercise 28.8)

Hansen, *Econometrics* (2022), §28.23, pp. 898–900, and Exercise 28.8, p. 920.

**The law of the projected subvector.** For `y ~ N(μ, I_K)` and a symmetric idempotent `P` of
rank `q`, rotate by the eigenvector matrix `H` of `P` (`sr_map_orth`: `H'y ~ N(H'μ, I)`); `P`
becomes the diagonal projection on the unit eigenvalues, whose coordinates form
`u ~ N(ν, I_q)` with `ν'ν = μ'Pμ` (`sr_marginal`, `sr_marginal_fin`). Hence for every weight `w`
the risk of `y − w(y'Py)Py` is `(K − q)` plus the `q`-dimensional risk of `(1 − w(u'u))u`
(`sr_core`), and the James–Stein results of `JamesStein` and `PositivePart` apply in dimension
`q`.

Proved:
* **Exercise 28.8** with the extra challenge: for `V = I`, `r = 0`, the unadjusted rule has
  `wmse θ̃ = K − (q − 2)²E[Q_q⁻¹] < K`, `Q_q ~ χ²_q(λ_R)`, `λ_R = θ'R(R'R)⁻¹R'θ`
  (`exercise_28_8`);
* **Theorem 28.14**: the minimum distance estimator `θ̂_R` (`mdRestricted`), the unadjusted and
  positive-part rules towards `R'θ = r` (`jsRestrict`, `jsRestrictPlus`), whitening
  (`sr_whiten`: `C(θ̂ − θ̂_R) = P_B(x − x₀)`, `B = CVR`), and
  `wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` for `q > 2` (`theorem_28_14`; standardised form
  `sr_theorem_28_14_std`).

Departure: the printed `wmse θ̃⁺ < wmse θ̃` uses a `θ̃` not defined in §28.23; both comparisons
(with the unadjusted rule and with `θ̂`) are proved (corrections 17).
-/

namespace Hansen.ModelSelection

open MeasureTheory ProbabilityTheory Matrix Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra
open scoped ENNReal

/-- Rotation invariance of `N(μ, I)`: for orthogonal `O` (`O'O = I`), `Oy ~ N(Oμ, I)`. -/
theorem sr_map_orth {K : ℕ} (μ : Fin K → ℝ) {O : Matrix (Fin K) (Fin K) ℝ} (hO : Oᵀ * O = 1) :
    (jsGauss μ).map (fun y ↦ O *ᵥ y) = jsGauss (O *ᵥ μ) := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ μ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin K) ↦ O *ᵥ μ + WithLp.ofLp z :=
    measurable_const.add (WithLp.measurable_ofLp 2 _)
  have hO' : Measurable fun y : Fin K → ℝ ↦ O *ᵥ y := (Continuous.matrix_mulVec
    continuous_const continuous_id).measurable
  rw [js_gauss_eq_map μ, js_gauss_eq_map (O *ᵥ μ), Measure.map_map hO' hm]
  conv_rhs => rw [← gq_orthogonal_invariance O hO, Measure.map_map hm2 (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, Matrix.ofLp_toEuclideanCLM, mulVec_add]

/-- Marginals of product laws: the coordinates in `{i // p i}` of `Measure.pi μ` have law
`Measure.pi (μ ↾ p)`. -/
theorem sr_marginal {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι → Prop) [DecidablePred p] :
    (Measure.pi μ).map (fun z (i : Subtype p) ↦ z i) = Measure.pi fun i : Subtype p ↦ μ i := by
  have h := (measurePreserving_piEquivPiSubtypeProd μ p).map_eq
  have e : (fun z (i : Subtype p) ↦ z i) =
      Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p) := rfl
  rw [e, ← Measure.map_map measurable_fst (MeasurableEquiv.measurable _), h,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Reindexed marginals: for an injection `j ↦ e j` of `Fin q` onto `{i // p i}`, the coordinates
`(z_{e j})ⱼ` of `N(ν, I)` have law `N((ν_{e j})ⱼ, I_q)`. -/
theorem sr_marginal_fin {K q : ℕ} (ν : Fin K → ℝ) (p : Fin K → Prop)
    (e : Fin q ≃ Subtype p) :
    (jsGauss ν).map (fun z j ↦ z (e j)) = jsGauss fun j ↦ ν (e j) := by
  classical
  have h1 := sr_marginal (fun i ↦ gaussianReal (ν i) 1) p
  have h2 := (measurePreserving_piCongrLeft (fun i : Subtype p ↦ gaussianReal (ν i) 1) e).symm
  have e2 : (fun z : Fin K → ℝ ↦ fun j ↦ z (e j)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Subtype p ↦ ℝ) e).symm ∘
        (fun z (i : Subtype p) ↦ z i) := by
    funext z j
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  rw [jsGauss, e2, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1,
    h2.map_eq]
  rfl

/-- **The law of the projected subvector** (the reduction behind Theorem 28.14 and
Exercise 28.8): let `y ~ N(μ, I_K)` and `P` symmetric idempotent of rank `q = m + 1`. For any
measurable weight `w`, the risk of `y − w(y'Py)Py` equals `(K − q)` plus the risk of the
`q`-dimensional rule `u ↦ (1 − w(u'u))u` under `u ~ N(ν, I_q)` with `ν'ν = μ'Pμ` (rotate by the
eigenvectors of `P`; `u` is the subvector of `H'y` on the unit eigenvalues). -/
theorem sr_core {K m : ℕ} (μ : Fin K → ℝ) {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.IsHermitian)
    (hPP : P * P = P) (hr : P.rank = m + 1) :
    ∃ ν : Fin (m + 1) → ℝ, jsS ν = μ ⬝ᵥ (P *ᵥ μ) ∧ ∀ w : ℝ → ℝ, Measurable w →
      Integrable (fun u ↦ ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2) (jsGauss ν) →
      ∫ y, ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) =
        ((K : ℝ) - (m + 1 : ℕ)) + ∫ u, ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 ∂(jsGauss ν) := by
  classical
  set H := eigenH hP
  obtain ⟨hHtH, hHHt⟩ := eigen_H_orthonormal hP
  set d := hP.eigenvalues
  set p : Fin K → Prop := fun i ↦ d i = 1
  have hcard : Fintype.card (Subtype p) = m + 1 := by
    rw [← hr, (idem_rank_eq_trace hP hPP).2]
  set e : Fin (m + 1) ≃ Subtype p := (Fintype.equivFinOfCardEq hcard).symm
  set ν' : Fin K → ℝ := Hᵀ *ᵥ μ
  set ν : Fin (m + 1) → ℝ := fun j ↦ ν' (e j)
  have hd : ∀ i, ¬ p i → d i = 0 := fun i hi ↦
    (idem_eigenvalues hP hPP i).resolve_right hi
  have hsplit : ∀ f : Fin K → ℝ, ∑ i, d i * f i = ∑ j, f (e j) := by
    intro f
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ d i * f i)]
    have h1 : ∑ i : Subtype p, d i * f i = ∑ i : Subtype p, f i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show d i = 1 from i.2, one_mul]
    have h2 : ∑ i : {i // ¬ p i}, d i * f i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hd i i.2, zero_mul]
    rw [h1, h2, add_zero]
    exact (Equiv.sum_comp e (fun i : Subtype p ↦ f i)).symm
  have hHtP : Hᵀ * P = diagonal d * Hᵀ := by
    have h := eigen_HtAH hP
    calc Hᵀ * P = Hᵀ * P * (H * Hᵀ) := by rw [hHHt, Matrix.mul_one]
      _ = (Hᵀ * P * H) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = diagonal d * Hᵀ := by rw [h]
  refine ⟨ν, ?_, fun w hw hG ↦ ?_⟩
  · change ∑ j, ν' (e j) ^ 2 = _
    rw [eigen_quadForm hP μ, hsplit]
  -- the integrand as a function of `z = H'y`
  set Φ : (Fin K → ℝ) → ℝ := fun z ↦
    (∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2) +
      ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2
  have hpt : ∀ y : Fin K → ℝ, ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 =
      Φ (Hᵀ *ᵥ y) := by
    intro y
    set z := Hᵀ *ᵥ y
    have hJ : y ⬝ᵥ (P *ᵥ y) = jsS fun j ↦ z (e j) := by
      rw [eigen_quadForm hP y, hsplit]; rfl
    set v := y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y) - μ
    have h1 : ∑ i, ((y - w (y ⬝ᵥ (P *ᵥ y)) • (P *ᵥ y)) i - μ i) ^ 2 = ∑ i, (Hᵀ *ᵥ v) i ^ 2 := by
      rw [← eigen_dotProduct_self hP v]
      simp [v, dotProduct, sq]
    have h2 : ∀ i, (Hᵀ *ᵥ v) i = z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i := by
      intro i
      have hPy : Hᵀ *ᵥ (P *ᵥ y) = diagonal d *ᵥ z := by
        rw [mulVec_mulVec, hHtP, ← mulVec_mulVec]
      simp only [v, mulVec_sub, mulVec_smul, hPy, mulVec_diagonal, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rfl
    rw [h1]
    simp_rw [h2]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have h3 : ∑ i : Subtype p, (z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i) ^ 2 =
        ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show d (e j) = 1 from (e j).2, hJ]
      ring
    have h4 : ∑ i : {i // ¬ p i}, (z i - w (y ⬝ᵥ (P *ᵥ y)) * (d i * z i) - ν' i) ^ 2 =
        ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hd i i.2]; ring
    rw [h3, h4]
  -- laws
  have hO : (Hᵀ)ᵀ * Hᵀ = 1 := by rw [transpose_transpose]; exact hHHt
  have hrot := sr_map_orth μ hO
  have hmarg := sr_marginal_fin ν' p e
  have hHm : Measurable fun y : Fin K → ℝ ↦ Hᵀ *ᵥ y :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hrm : Measurable fun z : Fin K → ℝ ↦ fun j ↦ z (e j) := by fun_prop
  have hS := js_measurable_S (K := m + 1)
  have hGm : Measurable fun u : Fin (m + 1) → ℝ ↦ ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 :=
    Finset.measurable_sum _ fun j _ ↦
      (((measurable_const.sub (hw.comp hS)).mul (measurable_pi_apply j)).sub
        measurable_const).pow_const 2
  have hΦm : Measurable Φ := (hGm.comp hrm).add (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply _).sub measurable_const).pow_const 2)
  simp_rw [hpt]
  rw [← integral_map hHm.aemeasurable hΦm.aestronglyMeasurable, hrot]
  have hGi : Integrable (fun z : Fin K → ℝ ↦
      ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2) (jsGauss ν') := by
    have := hG
    rw [← hmarg] at this
    exact (integrable_map_measure hGm.aestronglyMeasurable hrm.aemeasurable).1 this
  have hHi : Integrable (fun z : Fin K → ℝ ↦ ∑ i : {i // ¬ p i}, (z i - ν' i) ^ 2)
      (jsGauss ν') := integrable_finsetSum _ fun i _ ↦ (js_coord_var ν' i).1
  rw [integral_add hGi hHi, integral_finsetSum (s := Finset.univ)
    (f := fun (i : {i // ¬ p i}) (z : Fin K → ℝ) ↦ (z i - ν' i) ^ 2)
    fun i _ ↦ (js_coord_var ν' i).1]
  simp only [(js_coord_var ν' _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hGv : ∫ z, ∑ j, ((1 - w (jsS fun j ↦ z (e j))) * z (e j) - ν j) ^ 2 ∂(jsGauss ν') =
      ∫ u, ∑ j, ((1 - w (jsS u)) * u j - ν j) ^ 2 ∂(jsGauss ν) := by
    rw [← hmarg, integral_map hrm.aemeasurable hGm.aestronglyMeasurable]
  rw [hGv, Fintype.card_subtype_compl, hcard, Fintype.card_fin,
    Nat.cast_sub (by
      have := Fintype.card_subtype_le p
      rw [hcard, Fintype.card_fin] at this
      exact this)]
  ring

/-- The positive-part risk integrand is integrable: `‖(1 − c/S)₊X − θ‖² ≤ 2S + 2θ'θ`. -/
theorem sr_integrable_plus {K : ℕ} (θ : Fin K → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x ↦ ∑ i, (max (1 - c / jsS x) 0 * x i - θ i) ^ 2) (jsGauss θ) := by
  have := js_isProb θ
  have hS := js_measurable_S (K := K)
  have hsq : ∀ i, Integrable (fun x : Fin K → ℝ ↦ x i ^ 2) (jsGauss θ) := fun i ↦ by
    refine (((js_coord_var θ i).1.add ((bock_integrable_coord θ i).const_mul (2 * θ i))).sub
      (integrable_const (θ i ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hb : Integrable (fun x : Fin K → ℝ ↦ ∑ i, (2 * x i ^ 2 + 2 * θ i ^ 2)) (jsGauss θ) :=
    integrable_finsetSum _ fun i _ ↦ ((hsq i).const_mul 2).add (integrable_const _)
  refine hb.mono' (Finset.measurable_sum _ fun i _ ↦ ((((measurable_const.sub
    (measurable_const.div hS)).max measurable_const).mul (measurable_pi_apply i)).sub
      measurable_const).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ha0 : 0 ≤ max (1 - c / jsS x) 0 := le_max_right _ _
  have ha1 : max (1 - c / jsS x) 0 ≤ 1 :=
    max_le (by linarith [div_nonneg hc (js_S_nonneg x)]) zero_le_one
  have h1 : (max (1 - c / jsS x) 0 * x i) ^ 2 ≤ x i ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha0 ha1)
  nlinarith [sq_nonneg (max (1 - c / jsS x) 0 * x i + θ i)]

/-- `1 − min(a, 1) = max(1 − a, 0)`: Hansen's `(·)₁` form of the positive-part weight. -/
theorem sr_one_sub_min (a : ℝ) : 1 - min a 1 = max (1 - a) 0 := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- **Exercise 28.8** (Hansen, p. 920), with the "extra challenge": for `θ̂ ~ N(θ, I_K)`
(`V = I`), `q = m + 1 > 2` restrictions `R'θ = 0` (`r = 0`, `R'R` nonsingular), the unadjusted
Stein estimator `θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)` with `θ̂ − θ̂_R = P_Rθ̂`, `P_R = R(R'R)⁻¹R'`
(`projMat R`), `J = θ̂'P_Rθ̂`, has `wmse θ̃ = K − (q − 2)²E[Q_q⁻¹] < K = wmse θ̂`,
`Q_q ~ χ²_q(λ_R)`, `λ_R = θ'R(R'R)⁻¹R'θ` (Hansen's undefined `J_q(λ_R)` read as `E[Q_q⁻¹]`). -/
theorem exercise_28_8 {K m : ℕ} (hm : 2 ≤ m) (θ : Fin K → ℝ) (R : Matrix (Fin K) (Fin (m + 1)) ℝ)
    (hR : (Rᵀ * R).det ≠ 0) :
    ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - θ i) ^ 2 ∂(jsGauss θ) =
      K - (((m + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (m + 1) (θ ⬝ᵥ (projMat R *ᵥ θ))) ∧
    K - (((m + 1 : ℕ) : ℝ) - 2) ^ 2 * ∫ q, q⁻¹ ∂(ncChiSq (m + 1) (θ ⬝ᵥ (projMat R *ᵥ θ))) <
      K := by
  have hr : (projMat R).rank = m + 1 := by rw [idem_rank_projMat R hR, Fintype.card_fin]
  obtain ⟨ν, hν, hcore⟩ := sr_core θ (idem_projMat_isHermitian R) (idem_projMat_idempotent R hR)
    hr
  have hrisk := hcore (fun J ↦ (((m + 1 : ℕ) : ℝ) - 2) / J) (measurable_const.div measurable_id)
    (pp_integrable_risk hm ν _)
  have h3 := (theorem_28_12_std hm ν).2.2
  have hpos := js_invS_pos hm ν
  have hE := (js_integrable_invS (by omega) ν).2.1
  rw [← hν]
  refine ⟨by rw [hrisk, h3]; ring, ?_⟩
  rw [← hE]
  have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 2 := by
    push_cast; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := mul_pos (pow_pos hq 2) hpos
  linarith

/-- **Theorem 28.14** (Hansen, p. 900), standardised (`V = I`, `r = 0`; the general case is
`theorem_28_14`): for `y ~ N(μ, I_K)` and `q = m + 1 > 2` restrictions with `R'R` nonsingular,
the positive-part estimator `y − ((q − 2)/J)₁P_Ry`, `(a)₁ = min(a, 1)`, `J = y'P_Ry`, has smaller
risk than the unadjusted Stein estimator `y − ((q − 2)/J)P_Ry`, which has risk below `K`, the
risk of `y` (both readings of the printed `wmse θ̃⁺ < wmse θ̃`). -/
theorem sr_theorem_28_14_std {K m : ℕ} (hm : 2 ≤ m) (μ : Fin K → ℝ)
    (R : Matrix (Fin K) (Fin (m + 1)) ℝ) (hR : (Rᵀ * R).det ≠ 0) :
    ∫ y, ∑ i, ((y - min ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) 1 •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) <
      ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) ∧
    ∫ y, ∑ i, ((y - ((((m + 1 : ℕ) : ℝ) - 2) / (y ⬝ᵥ (projMat R *ᵥ y))) •
        (projMat R *ᵥ y)) i - μ i) ^ 2 ∂(jsGauss μ) < K := by
  have hr : (projMat R).rank = m + 1 := by rw [idem_rank_projMat R hR, Fintype.card_fin]
  have hq : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) - 2 := by
    push_cast; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set c : ℝ := ((m + 1 : ℕ) : ℝ) - 2
  obtain ⟨ν, -, hcore⟩ := sr_core μ (idem_projMat_isHermitian R) (idem_projMat_idempotent R hR)
    hr
  have hfun : ∀ u : Fin (m + 1) → ℝ, ∑ j, ((1 - min (c / jsS u) 1) * u j - ν j) ^ 2 =
      ∑ j, (max (1 - c / jsS u) 0 * u j - ν j) ^ 2 := fun u ↦ by
    simp only [sr_one_sub_min]
  have hplus := hcore (fun J ↦ min (c / J) 1)
    ((measurable_const.div measurable_id).min measurable_const)
    (by simp_rw [hfun]; exact sr_integrable_plus ν hq.le)
  have hplain := hcore (fun J ↦ c / J) (measurable_const.div measurable_id)
    (pp_integrable_risk hm ν c)
  rw [hplus, hplain]
  simp_rw [hfun]
  have h1 := pp_std hm ν hq
  have h2 := (theorem_28_12_std hm ν).1 c hq (by linarith)
  rw [(js_risk hm ν c).1] at h2
  constructor
  · linarith
  · have : ((K : ℝ) - ((m + 1 : ℕ) : ℝ)) + ((m + 1 : ℕ) : ℝ) = K := by ring
    linarith

/-- Hansen, p. 899: the minimum distance estimator under `R'θ = r`,
`θ̂_R = θ̂ − VR(R'VR)⁻¹(R'θ̂ − r)`. -/
noncomputable def mdRestricted {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - (V * R * (Rᵀ * V * R)⁻¹) *ᵥ (Rᵀ *ᵥ θh - r)

/-- Hansen, p. 899: the positive-part James–Stein estimator shrinking towards `R'θ = r`,
`θ̃⁺ = θ̂ − ((q − 2)/J)₁(θ̂ − θ̂_R)` with `J = (θ̂ − θ̂_R)'V⁻¹(θ̂ − θ̂_R)` and
`(a)₁ = min(a, 1)`. -/
noncomputable def jsRestrictPlus {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - min (((q : ℝ) - 2) / ((θh - mdRestricted V R r θh) ⬝ᵥ
    (V⁻¹ *ᵥ (θh - mdRestricted V R r θh)))) 1 • (θh - mdRestricted V R r θh)

/-- Shifting `N(μ, I)`: `y − a ~ N(μ − a, I)`. -/
theorem sr_map_sub {K : ℕ} (μ a : Fin K → ℝ) :
    (jsGauss μ).map (fun x ↦ x - a) = jsGauss (μ - a) := by
  have e : (fun x : Fin K → ℝ ↦ x - a) = fun x i ↦ (fun i (t : ℝ) ↦ t - a i) i (x i) := by
    funext x i; rfl
  rw [jsGauss, e, Measure.pi_map_pi (fun i ↦ (measurable_sub_const (a i)).aemeasurable)]
  congr 1; funext i
  rw [gaussianReal_map_sub_const]
  rfl

/-- Hansen, p. 899: the unadjusted James–Stein estimator shrinking towards `R'θ = r`,
`θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)`. -/
noncomputable def jsRestrict {K q : ℕ} (V : Matrix (Fin K) (Fin K) ℝ)
    (R : Matrix (Fin K) (Fin q) ℝ) (r : Fin q → ℝ) (θh : Fin K → ℝ) : Fin K → ℝ :=
  θh - (((q : ℝ) - 2) / ((θh - mdRestricted V R r θh) ⬝ᵥ
    (V⁻¹ *ᵥ (θh - mdRestricted V R r θh)))) • (θh - mdRestricted V R r θh)

/-- Whitening the shrinkage towards `R'θ = r`: with `x = Cθ̂ ~ N(Cθ, I)`, `B = CVR` and
`x₀ = B(B'B)⁻¹r`, `C(θ̂ − θ̂_R) = P_B(x − x₀)` and `J = (x − x₀)'P_B(x − x₀)`, so for any
measurable weight `w` the WMSE of `θ̂ − w(J)(θ̂ − θ̂_R)` is the risk of
`y − w(y'P_By)P_By` under `y ~ N(Cθ − x₀, I)`. -/
theorem sr_whiten {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K q : ℕ}
    {V C : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (hC : Cᵀ * C = V⁻¹)
    (R : Matrix (Fin K) (Fin q) ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (r : Fin q → ℝ)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) :
    ∃ (B : Matrix (Fin K) (Fin q) ℝ) (μ' : Fin K → ℝ), (Bᵀ * B).det ≠ 0 ∧
      ∀ w : ℝ → ℝ, Measurable w →
      wmse P (fun ω ↦ θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω)))
          θ V⁻¹ =
        ∫ y, ∑ i, ((y - w (y ⬝ᵥ (projMat B *ᵥ y)) • (projMat B *ᵥ y)) i - μ' i) ^ 2
          ∂(jsGauss μ') := by
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.2 hV.det_pos.ne'
  have hVt : Vᵀ = V := hV.isHermitian.eq
  have hquad : ∀ v : Fin K → ℝ, v ⬝ᵥ (V⁻¹ *ᵥ v) = jsS (C *ᵥ v) := by
    intro v
    rw [← hC, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp [jsS, dotProduct, sq]
  set B : Matrix (Fin K) (Fin q) ℝ := C * V * R
  have hBB : Bᵀ * B = Rᵀ * V * R := by
    simp only [B, transpose_mul, hVt]
    calc Rᵀ * (V * Cᵀ) * (C * V * R) = Rᵀ * V * (Cᵀ * C) * V * R := by
          simp only [Matrix.mul_assoc]
      _ = Rᵀ * V * R := by rw [hC, Matrix.mul_assoc Rᵀ V V⁻¹, mul_nonsing_inv _ hdet,
          Matrix.mul_one]
  have hBx : ∀ v : Fin K → ℝ, Bᵀ *ᵥ (C *ᵥ v) = Rᵀ *ᵥ v := by
    intro v
    simp only [B, transpose_mul, hVt, mulVec_mulVec]
    congr 1
    calc Rᵀ * (V * Cᵀ) * C = Rᵀ * (V * (Cᵀ * C)) := by simp only [Matrix.mul_assoc]
      _ = Rᵀ := by rw [hC, mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hB : (Bᵀ * B).det ≠ 0 := by rw [hBB]; exact hR
  set PB := projMat B
  set x0 : Fin K → ℝ := (B * (Bᵀ * B)⁻¹) *ᵥ r
  have hPx0 : PB *ᵥ x0 = x0 := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, idem_projMat_mul_self B hB]
  have hD : ∀ v : Fin K → ℝ, C *ᵥ (v - mdRestricted V R r v) = PB *ᵥ (C *ᵥ v - x0) := by
    intro v
    have hCM : C * (V * R * (Rᵀ * V * R)⁻¹) = B * (Bᵀ * B)⁻¹ := by
      rw [hBB]; simp only [B, Matrix.mul_assoc]
    calc C *ᵥ (v - mdRestricted V R r v)
        = (C * (V * R * (Rᵀ * V * R)⁻¹)) *ᵥ (Rᵀ *ᵥ v - r) := by
          rw [mdRestricted, sub_sub_cancel, mulVec_mulVec]
      _ = (B * (Bᵀ * B)⁻¹) *ᵥ (Bᵀ *ᵥ (C *ᵥ v)) - x0 := by rw [hCM, hBx v, mulVec_sub]
      _ = PB *ᵥ (C *ᵥ v) - x0 := by rw [mulVec_mulVec]; rfl
      _ = PB *ᵥ (C *ᵥ v - x0) := by rw [mulVec_sub, hPx0]
  have hPt : PBᵀ = PB := idem_projMat_transpose B
  have hPP : PB * PB = PB := idem_projMat_idempotent B hB
  have hJ : ∀ y : Fin K → ℝ, jsS (PB *ᵥ y) = y ⬝ᵥ (PB *ᵥ y) := by
    intro y
    have h1 : jsS (PB *ᵥ y) = (PB *ᵥ y) ⬝ᵥ (PB *ᵥ y) := by simp [jsS, dotProduct, sq]
    rw [h1, dotProduct_mulVec, ← hPt, vecMul_transpose, hPt, mulVec_mulVec, hPP,
      dotProduct_comm]
  set μ' := C *ᵥ θ - x0
  refine ⟨B, μ', hB, fun w hw ↦ ?_⟩
  set F : (Fin K → ℝ) → ℝ := fun y ↦ ∑ i, ((y - w (y ⬝ᵥ (PB *ᵥ y)) • (PB *ᵥ y)) i - μ' i) ^ 2
  have hpt : (fun ω ↦ (θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω)) - θ)
        ⬝ᵥ (V⁻¹ *ᵥ (θh ω - w ((θh ω - mdRestricted V R r (θh ω)) ⬝ᵥ
          (V⁻¹ *ᵥ (θh ω - mdRestricted V R r (θh ω)))) • (θh ω - mdRestricted V R r (θh ω))
            - θ))) = F ∘ (fun x ↦ x - x0) ∘ fun ω ↦ C *ᵥ θh ω := by
    funext ω
    simp only [Function.comp_apply, F]
    rw [hquad, hquad, hD, hJ]
    rw [mulVec_sub, mulVec_sub, mulVec_smul, hD]
    simp only [jsS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, μ']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hFm : Measurable F := by
    have hP : Measurable fun y : Fin K → ℝ ↦ PB *ᵥ y :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    have hJm : Measurable fun y : Fin K → ℝ ↦ y ⬝ᵥ (PB *ᵥ y) :=
      (Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const
        continuous_id)).measurable
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine (((measurable_pi_apply i).sub ?_).sub measurable_const).pow_const 2
    exact ((hw.comp hJm).mul ((measurable_pi_apply i).comp hP))
  have hsub : Measurable fun x : Fin K → ℝ ↦ x - x0 := measurable_id.sub measurable_const
  rw [wmse, hpt, ← Function.comp_assoc,
    hlaw.integral_comp (hFm.comp hsub).aestronglyMeasurable]
  change ∫ x, F (x - x0) ∂(jsGauss (C *ᵥ θ)) = _
  rw [← integral_map hsub.aemeasurable hFm.aestronglyMeasurable, sr_map_sub]

/-- **Theorem 28.14** (Hansen, p. 900): under the assumptions of Theorem 28.12 (`θ̂ ~ N(θ, V)`,
`V > 0`, whitened by any `C` with `C'C = V⁻¹` and `Cθ̂ ~ N(Cθ, I_K)`), for `q = m + 1 > 2`
restrictions `R'θ = r` with `R'VR` nonsingular, the positive-part shrinkage estimator
`θ̃⁺ = θ̂ − ((q − 2)/J)₁(θ̂ − θ̂_R)` (`jsRestrictPlus`) satisfies
`wmse θ̃⁺ < wmse θ̃ < K = wmse θ̂` (`W = V⁻¹`), where `θ̃ = θ̂ − ((q − 2)/J)(θ̂ − θ̂_R)` is the
unadjusted rule (`jsRestrict`). The printed display `wmse θ̃⁺ < wmse θ̃` compares with an
estimator not defined in §28.23; both comparisons hold (corrections 17). Instance of the
hypotheses: `theorem_28_12_instance`. -/
theorem theorem_28_14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K m : ℕ} (hm : 2 ≤ m)
    {V C : Matrix (Fin K) (Fin K) ℝ} (hV : V.PosDef) (hC : Cᵀ * C = V⁻¹)
    (R : Matrix (Fin K) (Fin (m + 1)) ℝ) (hR : (Rᵀ * V * R).det ≠ 0) (r : Fin (m + 1) → ℝ)
    {θh : Ω → Fin K → ℝ} (θ : Fin K → ℝ)
    (hlaw : HasLaw (fun ω ↦ C *ᵥ θh ω) (jsGauss (C *ᵥ θ)) P) :
    wmse P (fun ω ↦ jsRestrictPlus V R r (θh ω)) θ V⁻¹ <
      wmse P (fun ω ↦ jsRestrict V R r (θh ω)) θ V⁻¹ ∧
    wmse P (fun ω ↦ jsRestrict V R r (θh ω)) θ V⁻¹ < K ∧ wmse P θh θ V⁻¹ = K := by
  obtain ⟨B, μ', hB, hw⟩ := sr_whiten hV hC R hR r θ hlaw
  have hplus := hw (fun J ↦ min ((((m + 1 : ℕ) : ℝ) - 2) / J) 1)
    ((measurable_const.div measurable_id).min measurable_const)
  have hplain := hw (fun J ↦ (((m + 1 : ℕ) : ℝ) - 2) / J) (measurable_const.div measurable_id)
  have hid := hw (fun _ ↦ 0) measurable_const
  simp only [zero_smul, sub_zero] at hid
  have hstd := sr_theorem_28_14_std hm μ' B hB
  refine ⟨?_, ?_, ?_⟩
  · unfold jsRestrictPlus jsRestrict
    rw [hplus, hplain]
    exact hstd.1
  · unfold jsRestrict
    rw [hplain]
    exact hstd.2
  · rw [hid, integral_finsetSum _ fun i _ ↦ (js_coord_var μ' i).1]
    simp [(js_coord_var _ _).2]

end Hansen.ModelSelection

set_option linter.style.longLine false
#print axioms Hansen.ModelSelection.bicReg
#print axioms Hansen.ModelSelection.aicReg
#print axioms Hansen.ModelSelection.bicLik
#print axioms Hansen.ModelSelection.aicLik
#print axioms Hansen.ModelSelection.crit_bic_normal
#print axioms Hansen.ModelSelection.crit_aic_normal
#print axioms Hansen.ModelSelection.crit_bayes_post_sum
#print axioms Hansen.ModelSelection.crit_bayes_select
#print axioms Hansen.ModelSelection.crit_exp_two_bounds
#print axioms Hansen.ModelSelection.crit_two_lt_log_iff
#print axioms Hansen.ModelSelection.crit_bic_penalty_gt
#print axioms Hansen.ModelSelection.crit_aic_lr
#print axioms Hansen.ModelSelection.crit_aic_F
#print axioms Hansen.ModelSelection.crit_aic_t
#print axioms Hansen.ModelSelection.crit_sqrt_two_bounds
#print axioms Hansen.ModelSelection.crit_bic_lr
#print axioms Hansen.ModelSelection.crit_pdf_sqrt_two
#print axioms Hansen.ModelSelection.crit_aic_pvalue_bounds
#print axioms Hansen.ModelSelection.crit_aic_pvalue_ne_printed
#print axioms Hansen.ModelSelection.crit_card_subsets
#print axioms Hansen.ModelSelection.crit_subset_counts
#print axioms Hansen.ModelSelection.crit_shibata_fpe_gcv
#print axioms Hansen.ModelSelection.crit_gcv_sub_shibata
#print axioms Hansen.ModelSelection.crit_log_shibata
#print axioms Hansen.ModelSelection.schwarz_gauss_integral
#print axioms Hansen.ModelSelection.schwarzLik
#print axioms Hansen.ModelSelection.theorem_28_1_normal
#print axioms Hansen.ModelSelection.theorem_28_1_normal_bounded
#print axioms Hansen.ModelSelection.wmse
#print axioms Hansen.ModelSelection.wmseLam
#print axioms Hansen.ModelSelection.wmse_lam_nonneg
#print axioms Hansen.ModelSelection.wmse_lin_mean
#print axioms Hansen.ModelSelection.wmse_integrable_quad
#print axioms Hansen.ModelSelection.wmse_integrable_lin
#print axioms Hansen.ModelSelection.wmse_affine_mean
#print axioms Hansen.ModelSelection.wmse_affine_integrable
#print axioms Hansen.ModelSelection.wmse_unbiased
#print axioms Hansen.ModelSelection.eq_28_1
#print axioms Hansen.ModelSelection.eq_28_2
#print axioms Hansen.ModelSelection.wmse_lamHat_mean
#print axioms Hansen.ModelSelection.wmse_rule
#print axioms Hansen.ModelSelection.eq_28_21
#print axioms Hansen.ModelSelection.eq_28_22
#print axioms Hansen.ModelSelection.eq_28_23
#print axioms Hansen.ModelSelection.wmse_shrink_lt_iff
#print axioms Hansen.ModelSelection.wmse_shrink_min
#print axioms Hansen.ModelSelection.theorem_28_11
#print axioms Hansen.ModelSelection.wmse_shrink_lam_eq_K
#print axioms Hansen.ModelSelection.steinWeight
#print axioms Hansen.ModelSelection.steinRule
#print axioms Hansen.ModelSelection.klic_nonneg
#print axioms Hansen.ModelSelection.klic_self
#print axioms Hansen.ModelSelection.normLogLik
#print axioms Hansen.ModelSelection.klicT
#print axioms Hansen.ModelSelection.klic_inner
#print axioms Hansen.ModelSelection.klic_T0
#print axioms Hansen.ModelSelection.klic_fit_sq
#print axioms Hansen.ModelSelection.eq_28_12
#print axioms Hansen.ModelSelection.eq_28_13
#print axioms Hansen.ModelSelection.theorem_28_3
#print axioms Hansen.ModelSelection.klic_cross_term
#print axioms Hansen.ModelSelection.klic_cross_term_printed_false
#print axioms Hansen.ModelSelection.theorem_28_4
#print axioms Hansen.ModelSelection.theorem_28_4_printed_rate_uninformative
#print axioms Hansen.ModelSelection.mallows_affine_mean
#print axioms Hansen.ModelSelection.mallowsR
#print axioms Hansen.ModelSelection.mallows_R
#print axioms Hansen.ModelSelection.mallows_msfe
#print axioms Hansen.ModelSelection.mallowsCp
#print axioms Hansen.ModelSelection.theorem_28_5
#print axioms Hansen.ModelSelection.eq_28_15
#print axioms Hansen.ModelSelection.mallows_Rn
#print axioms Hansen.ModelSelection.mallows_Cstar_sub_R
#print axioms Hansen.ModelSelection.mallows_Rn_correct
#print axioms Hansen.ModelSelection.mallows_Rn_printed_false
#print axioms Hansen.ModelSelection.mallows_ratio_bound
#print axioms Hansen.ModelSelection.theorem_28_9_of_unif
#print axioms Hansen.ModelSelection.cv_holdout_unbiased
#print axioms Hansen.ModelSelection.cv_flip_unbiased
#print axioms Hansen.ModelSelection.cv_closed_form
#print axioms Hansen.ModelSelection.cv_unbiased
#print axioms Hansen.ModelSelection.kfoldCV
#print axioms Hansen.ModelSelection.kfoldSE
#print axioms Hansen.ModelSelection.cv_kfold_singletons
#print axioms Hansen.ModelSelection.cv_inv_sq_ge
#print axioms Hansen.ModelSelection.cv_ge_shibata
#print axioms Hansen.ModelSelection.cv_leverage_trace
#print axioms Hansen.ModelSelection.SelectionConsistent
#print axioms Hansen.ModelSelection.OverSelects
#print axioms Hansen.ModelSelection.ParsimoniousConsistent
#print axioms Hansen.ModelSelection.ic_select_union
#print axioms Hansen.ModelSelection.ic_beaten_false
#print axioms Hansen.ModelSelection.theorem_28_6
#print axioms Hansen.ModelSelection.theorem_28_6_proof_step_false
#print axioms Hansen.ModelSelection.theorem_28_7
#print axioms Hansen.ModelSelection.theorem_28_7_proof_printed_false
#print axioms Hansen.ModelSelection.ic_beaten_overfit
#print axioms Hansen.ModelSelection.theorem_28_8
#print axioms Hansen.ModelSelection.ic_bic_conditions
#print axioms Hansen.ModelSelection.theorem_28_6_instance
#print axioms Hansen.ModelSelection.theorem_28_7_instance
#print axioms Hansen.ModelSelection.theorem_28_8_instance
#print axioms Hansen.ModelSelection.fic
#print axioms Hansen.ModelSelection.ficVarR
#print axioms Hansen.ModelSelection.fic_var_diff
#print axioms Hansen.ModelSelection.fic_var_diff_nonneg
#print axioms Hansen.ModelSelection.fic_ls
#print axioms Hansen.ModelSelection.fic_adjusted_focus
#print axioms Hansen.ModelSelection.eq_28_19_28_20
#print axioms Hansen.ModelSelection.fic_two_model_rule
#print axioms Hansen.ModelSelection.fic_printed_rule_impossible
#print axioms Hansen.ModelSelection.fic_printed_ratio_false
#print axioms Hansen.ModelSelection.fic_bias_plugin
#print axioms Hansen.ModelSelection.jsGauss
#print axioms Hansen.ModelSelection.jsS
#print axioms Hansen.ModelSelection.js_isProb
#print axioms Hansen.ModelSelection.js_measurable_S
#print axioms Hansen.ModelSelection.js_S_nonneg
#print axioms Hansen.ModelSelection.js_sq_le_S
#print axioms Hansen.ModelSelection.js_gauss_eq_map
#print axioms Hansen.ModelSelection.js_map_S
#print axioms Hansen.ModelSelection.js_null_S_zero
#print axioms Hansen.ModelSelection.js_chisq_inv_mean
#print axioms Hansen.ModelSelection.js_nc_ae_nonneg
#print axioms Hansen.ModelSelection.js_lintegral_inv_le
#print axioms Hansen.ModelSelection.js_nc_inv
#print axioms Hansen.ModelSelection.js_integrable_invS
#print axioms Hansen.ModelSelection.js_S_pos_ae
#print axioms Hansen.ModelSelection.js_invS_pos
#print axioms Hansen.ModelSelection.js_S_insertNth
#print axioms Hansen.ModelSelection.js_abs_div_le
#print axioms Hansen.ModelSelection.js_abs_dg_le
#print axioms Hansen.ModelSelection.js_div_field
#print axioms Hansen.ModelSelection.js_coord_var
#print axioms Hansen.ModelSelection.js_integrable_sq_div
#print axioms Hansen.ModelSelection.js_stein
#print axioms Hansen.ModelSelection.js_risk
#print axioms Hansen.ModelSelection.theorem_28_12_std
#print axioms Hansen.ModelSelection.theorem_28_12
#print axioms Hansen.ModelSelection.theorem_28_12_instance
#print axioms Hansen.ModelSelection.js_group
#print axioms Hansen.ModelSelection.li_markov
#print axioms Hansen.ModelSelection.li_rpow_sub_le
#print axioms Hansen.ModelSelection.li_rpow_two
#print axioms Hansen.ModelSelection.li_Cstar_sub_R
#print axioms Hansen.ModelSelection.li_quad_sum
#print axioms Hansen.ModelSelection.li_quad_mean
#print axioms Hansen.ModelSelection.li_model_bound
#print axioms Hansen.ModelSelection.li_R_ge
#print axioms Hansen.ModelSelection.li_sum_tendsto
#print axioms Hansen.ModelSelection.eq_28_36
#print axioms Hansen.ModelSelection.theorem_28_9
#print axioms Hansen.ModelSelection.theorem_28_9_instance
#print axioms Hansen.ModelSelection.chiDens
#print axioms Hansen.ModelSelection.poisW
#print axioms Hansen.ModelSelection.ncDens
#print axioms Hansen.ModelSelection.nc_chiDens_pos
#print axioms Hansen.ModelSelection.nc_chiDens_succ
#print axioms Hansen.ModelSelection.nc_chiDens_le
#print axioms Hansen.ModelSelection.nc_summable
#print axioms Hansen.ModelSelection.theorem_28_16
#print axioms Hansen.ModelSelection.nc_legendre
#print axioms Hansen.ModelSelection.nc_series_term
#print axioms Hansen.ModelSelection.theorem_28_17_series
#print axioms Hansen.ModelSelection.theorem_28_17_series_printed_false
#print axioms Hansen.ModelSelection.theorem_28_17_series_printed_false_at
#print axioms Hansen.ModelSelection.probSimplex
#print axioms Hansen.ModelSelection.avg_printed_simplex_empty
#print axioms Hansen.ModelSelection.avg_vertex_mem
#print axioms Hansen.ModelSelection.avg_equal_weights_mem
#print axioms Hansen.ModelSelection.avg_simplex_compact
#print axioms Hansen.ModelSelection.avgEst
#print axioms Hansen.ModelSelection.avg_vertex
#print axioms Hansen.ModelSelection.icWeight
#print axioms Hansen.ModelSelection.avg_icWeight_mem
#print axioms Hansen.ModelSelection.avg_icWeight_shift
#print axioms Hansen.ModelSelection.avg_icWeight_anti
#print axioms Hansen.ModelSelection.avg_exp_five_gt
#print axioms Hansen.ModelSelection.avg_icWeight_small
#print axioms Hansen.ModelSelection.avg_resid
#print axioms Hansen.ModelSelection.avg_gram
#print axioms Hansen.ModelSelection.avg_mma_quad
#print axioms Hansen.ModelSelection.avg_mma_exists
#print axioms Hansen.ModelSelection.avg_nested_cross
#print axioms Hansen.ModelSelection.avg_mma_two
#print axioms Hansen.ModelSelection.avg_mma_two_printed_false
#print axioms Hansen.ModelSelection.avg_mma_two_min
#print axioms Hansen.ModelSelection.avg_jma
#print axioms Hansen.ModelSelection.avg_gr_exists
#print axioms Hansen.ModelSelection.exercise_28_1
#print axioms Hansen.ModelSelection.exercise_28_2
#print axioms Hansen.ModelSelection.exRow
#print axioms Hansen.ModelSelection.exercise_28_3
#print axioms Hansen.ModelSelection.exercise_28_4
#print axioms Hansen.ModelSelection.exercise_28_4_cos
#print axioms Hansen.ModelSelection.exercise_28_4_printed_false
#print axioms Hansen.ModelSelection.exercise_28_6
#print axioms Hansen.ModelSelection.exercise_28_7
#print axioms Hansen.ModelSelection.exercise_28_9_mse
#print axioms Hansen.ModelSelection.exercise_28_9
#print axioms Hansen.ModelSelection.exercise_28_9_a
#print axioms Hansen.ModelSelection.exercise_28_10_a
#print axioms Hansen.ModelSelection.exercise_28_10_b
#print axioms Hansen.ModelSelection.exercise_28_11
#print axioms Hansen.ModelSelection.bock_mgf_succ
#print axioms Hansen.ModelSelection.bockMeas
#print axioms Hansen.ModelSelection.bock_integral
#print axioms Hansen.ModelSelection.bock_integrable_iff
#print axioms Hansen.ModelSelection.bock_lintegral
#print axioms Hansen.ModelSelection.bock_isFinite
#print axioms Hansen.ModelSelection.bock_integrable_coord
#print axioms Hansen.ModelSelection.bock_coord_exp
#print axioms Hansen.ModelSelection.bock_exp
#print axioms Hansen.ModelSelection.bock_measure
#print axioms Hansen.ModelSelection.bock_integrable_bdd
#print axioms Hansen.ModelSelection.eq_28_38
#print axioms Hansen.ModelSelection.bock_sign
#print axioms Hansen.ModelSelection.eq_28_39
#print axioms Hansen.ModelSelection.eq_28_40
#print axioms Hansen.ModelSelection.bock_chiDens_eq
#print axioms Hansen.ModelSelection.eq_28_37
#print axioms Hansen.ModelSelection.pmsEst
#print axioms Hansen.ModelSelection.bock_pms_mse
#print axioms Hansen.ModelSelection.theorem_28_10
#print axioms Hansen.ModelSelection.ppPsi
#print axioms Hansen.ModelSelection.ppGain
#print axioms Hansen.ModelSelection.pp_psi_nonneg
#print axioms Hansen.ModelSelection.pp_gain_nonneg
#print axioms Hansen.ModelSelection.pp_measurable_psi
#print axioms Hansen.ModelSelection.pp_measurable_gain
#print axioms Hansen.ModelSelection.pp_pointwise
#print axioms Hansen.ModelSelection.pp_integrable_risk
#print axioms Hansen.ModelSelection.pp_std
#print axioms Hansen.ModelSelection.steinRulePlus
#print axioms Hansen.ModelSelection.theorem_28_13
#print axioms Hansen.ModelSelection.theorem_28_15
#print axioms Hansen.ModelSelection.sr_map_orth
#print axioms Hansen.ModelSelection.sr_marginal
#print axioms Hansen.ModelSelection.sr_marginal_fin
#print axioms Hansen.ModelSelection.sr_core
#print axioms Hansen.ModelSelection.sr_integrable_plus
#print axioms Hansen.ModelSelection.sr_one_sub_min
#print axioms Hansen.ModelSelection.exercise_28_8
#print axioms Hansen.ModelSelection.sr_theorem_28_14_std
#print axioms Hansen.ModelSelection.mdRestricted
#print axioms Hansen.ModelSelection.jsRestrictPlus
#print axioms Hansen.ModelSelection.sr_map_sub
#print axioms Hansen.ModelSelection.jsRestrict
#print axioms Hansen.ModelSelection.sr_whiten
#print axioms Hansen.ModelSelection.theorem_28_14
