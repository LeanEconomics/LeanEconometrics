/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.MillsRatio
import EMFSamplingDistributions.TruncatedNormal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Powerset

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
