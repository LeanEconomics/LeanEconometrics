/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYMaximumLikelihoodExamples.LIML
import HAYExtremumEstimators.NormalRegression
import EMFExtremumEstimators.AsymptoticNormality
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# ML with serially correlated observations (Hayashi, §8.7, pp. 543–551)

* `eq_8_7_3`: the quasi-ML sandwich `[(1/n)ΣH]⁻¹Σ̂[(1/n)ΣH]⁻¹` is consistent for
  `E[H]⁻¹ΣE[H]⁻¹` ((8.7.2)), a corollary of F6's `eq_7_3_11` (Proposition 7.8).
* `eq_8_7_7`, `eq_8_7_8`: the prediction-error decomposition of a joint density
  `f(y₀, …, yₙ) = Π f(y_t | y_{t−1}, …, y₀)·f(y₀)` and of its logarithm.
* `eq_8_7_10`: `N(c/(1 − φ), σ²/(1 − φ²))` is the stationary law of the Gaussian AR(1)
  `y_t = c + φy_{t−1} + ε_t`; `eq_8_7_13`: the exact log likelihood (8.7.12)–(8.7.13).
* `eq_8_7_14`, `eq_8_7_17`: the `y₀`-conditional log likelihood is the normal-regression one with
  `x_t = (1, y_{t−1})'` and the conditional ML estimator is OLS with `σ̂² = SSR/n`
  (Ch 7's Example 7.2); `ar_p_condML` for AR(p).
* `varY`, `varX`, `eq_8_7_23`, `eq_8_7_24`: the VAR(p) conditional objective (8.7.22) is the
  multivariate-regression objective with `x_t = (1, y_{t−1}', …, y_{t−p}')'`, so conditional ML
  is equation-by-equation OLS (§8.4's `mvr_ml_eq_ols`).

Not formalised: the asymptotic equivalence of exact and conditional ML (cited to Fuller 1996).
The score of the conditional AR(1) likelihood and its martingale-difference property (Review
Question 8.7.1) are in `ReviewQuestions`.
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.ExtremumEstimators Hayashi.ExtremumEstimators Hayashi.FiniteSampleOLS
open Miao.StructuralEstimation Econometrics.Asymptotics
open scoped NNReal

/-- **Hayashi, (8.7.2)–(8.7.3)**, p. 544: for the quasi-ML estimator of ergodic stationary data,
`Avar(θ̂)^ = [(1/n)ΣH(w_t; θ̂)]⁻¹ Σ̂ [(1/n)ΣH(w_t; θ̂)]⁻¹` is consistent for
`E[H]⁻¹ΣE[H]⁻¹` whenever `Σ̂` is consistent for the long-run variance `Σ` of the score (F6's
`eq_7_3_11`, the conclusion of Proposition 7.8). -/
theorem eq_8_7_3 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E} {p : ℕ}
    {θh : ℕ → Ω → (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => θ₀)) {r : ℝ} (hr : 0 < r)
    {D2 : E → (Fin p → ℝ) → Fin p → (Fin p → ℝ) →L[ℝ] ℝ}
    {Ψ : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hu : ∀ i j, UnifTendstoInProb P (fun n ω θ => gm_sampleJac X D2 n ω θ i j)
      (fun θ => Ψ θ i j) (Metric.ball θ₀ r))
    (hΨc : ∀ i j, ContinuousAt (fun θ => Ψ θ i j) θ₀) (hΨ : (Ψ θ₀).det ≠ 0)
    {Sh : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hSh : PlimMat P Sh S) :
    PlimMat P (fun n ω => (gm_sampleJac X D2 n ω (θh n ω))⁻¹ * Sh n ω *
      (gm_sampleJac X D2 n ω (θh n ω))⁻¹) ((Ψ θ₀)⁻¹ * S * (Ψ θ₀)⁻¹) :=
  eq_7_3_11 hcons hr hu hΨc hΨ hSh

/-! ### The prediction-error decomposition -/

/-- **Hayashi, (8.7.4)–(8.7.7)**, p. 545: if `fₜ(y₀, …, yₜ) > 0` are the joint densities of the
first `t + 1` observations and `f(yₜ | yₜ₋₁, …, y₀) = fₜ/fₜ₋₁` the conditional densities, then
`fₙ(y₀, …, yₙ) = Πₜ₌₁ⁿ f(yₜ | yₜ₋₁, …, y₀) · f₀(y₀)`. -/
theorem eq_8_7_7 (f : ℕ → ℝ) (hf : ∀ t, f t ≠ 0) (n : ℕ) :
    f n = (∏ t ∈ Finset.range n, f (t + 1) / f t) * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm (∏ t ∈ Finset.range n, f (t + 1) / f t), mul_assoc,
      ← ih, div_mul_cancel₀ _ (hf n)]

/-- **Hayashi, (8.7.8)**, p. 545:
`(1/n) log fₙ = (1/n)Σₜ log f(yₜ | yₜ₋₁, …, y₀) + (1/n) log f₀`. -/
theorem eq_8_7_8 (f : ℕ → ℝ) (hf : ∀ t, 0 < f t) (n : ℕ) :
    (n : ℝ)⁻¹ * Real.log (f n) = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Real.log (f (t + 1) / f t) +
      (n : ℝ)⁻¹ * Real.log (f 0) := by
  rw [← mul_add, eq_8_7_7 f (fun t => (hf t).ne') n, Real.log_mul
    (Finset.prod_ne_zero_iff.2 fun t _ => (div_pos (hf _) (hf _)).ne') (hf 0).ne',
    Real.log_prod fun t _ => (div_pos (hf _) (hf _)).ne']

/-! ### The Gaussian AR(1) -/

/-- **Hayashi, (8.7.10)**, p. 546: for `|φ| < 1`, `N(c/(1 − φ), σ²/(1 − φ²))` is the stationary
law of the Gaussian AR(1) `y_t = c + φy_{t−1} + ε_t`, `ε_t ~ N(0, σ²)` independent of `y_{t−1}`:
the law of `c + φy₀`, convolved with `N(0, σ²)`, is again `N(c/(1 − φ), σ²/(1 − φ²))`. -/
theorem eq_8_7_10 (c : ℝ) {φ : ℝ} (hφ : |φ| < 1) (σ2 : ℝ≥0) :
    ((gaussianReal (c / (1 - φ)) (Real.toNNReal (σ2 / (1 - φ ^ 2)))).map
      (fun y => c + φ * y)) ∗ gaussianReal 0 σ2 =
      gaussianReal (c / (1 - φ)) (Real.toNNReal (σ2 / (1 - φ ^ 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  have hφ1 : 1 - φ ≠ 0 := by linarith
  have hφ2' : 0 < 1 - φ ^ 2 := by nlinarith
  have hφ2 : 1 - φ ^ 2 ≠ 0 := hφ2'.ne'
  have hv0 : (0 : ℝ) ≤ σ2 / (1 - φ ^ 2) := div_nonneg σ2.2 hφ2'.le
  have hm : (fun y => c + φ * y) = (fun y => c + y) ∘ (fun y => φ * y) := rfl
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, gaussianReal_conv_gaussianReal]
  congr 1
  · field_simp
    ring
  · ext
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv0]
    field_simp
    ring

/-- The log of the normal density: `log φ(y; μ, v) = −½log(2π) − ½log v − (y − μ)²/(2v)`. -/
theorem ar_log_pdf (μ y : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    Real.log (gaussianPDFReal μ v y) =
      -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log v - (y - μ) ^ 2 / (2 * v) := by
  rw [gaussianPDFReal, Real.log_mul (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hv.ne']
  ring

/-- **Hayashi, (8.7.12)–(8.7.13)**, p. 546: the exact Gaussian AR(1) log likelihood divided by
`n`: the logarithm of `Πₜ φ(yₜ; c + φyₜ₋₁, σ²) · φ(y₀; c/(1 − φ), σ²/(1 − φ²))` is (8.7.13). -/
theorem eq_8_7_13 (y : ℕ → ℝ) (n : ℕ) (c : ℝ) {φ : ℝ} (hφ : |φ| < 1) {σ2 : ℝ≥0}
    (hσ : 0 < (σ2 : ℝ)) :
    (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, Real.log (gaussianPDFReal (c + φ * y t) σ2 (y (t + 1))) +
      Real.log (gaussianPDFReal (c / (1 - φ)) (Real.toNNReal (σ2 / (1 - φ ^ 2))) (y 0))) =
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (-(1 / 2) * Real.log (2 * Real.pi) -
        (1 / 2) * Real.log σ2 - (y (t + 1) - c - φ * y t) ^ 2 / (2 * σ2)) +
      (n : ℝ)⁻¹ * (-(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log (σ2 / (1 - φ ^ 2)) -
        (y 0 - c / (1 - φ)) ^ 2 / (2 * (σ2 / (1 - φ ^ 2)))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hφ
  have hv : (0 : ℝ) < σ2 / (1 - φ ^ 2) := div_pos hσ (by nlinarith)
  have hv' : (0 : ℝ) < (Real.toNNReal (σ2 / (1 - φ ^ 2)) : ℝ) := by
    rw [Real.coe_toNNReal _ hv.le]; exact hv
  rw [mul_add, ar_log_pdf _ _ hv', Real.coe_toNNReal _ hv.le]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [ar_log_pdf _ _ hσ]
  ring

/-! ### Conditional ML of AR and VAR processes -/

/-- The AR(1) data as a regression: observation `t` is `(y_{t+1}, x_t)`, `x_t = (1, y_t)'`. -/
def ar1W (y : ℕ → ℝ) (t : ℕ) (_ : Unit) : ℝ × (Fin 2 → ℝ) := (y (t + 1), ![1, y t])

/-- **Hayashi, (8.7.14)–(8.7.16)**, p. 547: the `y₀`-conditional log likelihood of the Gaussian
AR(1) (divided by `n`) is the normal-regression objective (8.7.16) with `x_t = (1, y_{t−1})'`,
`β = (c, φ)'`. -/
theorem eq_8_7_14 (y : ℕ → ℝ) (n : ℕ) (c φ s2 : ℝ) :
    mObjective nrLogF (ar1W y) n () (![c, φ], s2) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (-(1 / 2) * Real.log (2 * Real.pi) -
        (1 / 2) * Real.log s2 - (y (t + 1) - c - φ * y t) ^ 2 / (2 * s2)) := by
  simp only [mObjective, nrLogF, ar1W, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Hayashi, (8.7.17)** and p. 547–548: the `y₀`-conditional ML estimator of `(c, φ, σ²)` is the
OLS estimator from the regression of `y_t` on `(1, y_{t−1})` together with `σ̂² = SSR/n`, the
unique maximiser of (8.7.14) (Ch 7's Example 7.2). -/
theorem eq_8_7_17 (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hX : ((nrX (ar1W y) n ())ᵀ * nrX (ar1W y) n ()).det ≠ 0)
    (hS : 0 < olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) ⬝ᵥ
      olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ())) :
    IsMaxOn (mObjective nrLogF (ar1W y) n ()) {θ | 0 < θ.2}
        (olsCoef (nrX (ar1W y) n ()) (nrY (ar1W y) n ()),
          olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) ⬝ᵥ
            olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) / n) ∧
      ∀ θ : (Fin 2 → ℝ) × ℝ, 0 < θ.2 →
        mObjective nrLogF (ar1W y) n () θ = mObjective nrLogF (ar1W y) n ()
          (olsCoef (nrX (ar1W y) n ()) (nrY (ar1W y) n ()),
            olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) ⬝ᵥ
              olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) / n) →
        θ = (olsCoef (nrX (ar1W y) n ()) (nrY (ar1W y) n ()),
          olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) ⬝ᵥ
            olsResid (nrX (ar1W y) n ()) (nrY (ar1W y) n ()) / n) :=
  example_7_2 (ar1W y) hn () hX hS

/-- The AR(p) data as a regression: observation `t` is `(y_{t+p}, x_t)`,
`x_t = (1, y_{t+p−1}, …, y_t)'`. -/
def arpW (p : ℕ) (y : ℕ → ℝ) (t : ℕ) (_ : Unit) : ℝ × (Fin (p + 1) → ℝ) :=
  (y (t + p), Fin.cons 1 fun j : Fin p => y (t + (p - 1 - j)))

/-- **Hayashi, (8.7.20)**, p. 549: the conditional ML estimator of a Gaussian AR(p) (conditional
on the first `p` observations) is OLS of `y_t` on a constant and `p` lags with `σ̂² = SSR/n`
(Ch 7's Example 7.2 with `x_t = (1, y_{t−1}, …, y_{t−p})'`). -/
theorem ar_p_condML (p : ℕ) (y : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hX : ((nrX (arpW p y) n ())ᵀ * nrX (arpW p y) n ()).det ≠ 0)
    (hS : 0 < olsResid (nrX (arpW p y) n ()) (nrY (arpW p y) n ()) ⬝ᵥ
      olsResid (nrX (arpW p y) n ()) (nrY (arpW p y) n ())) :
    IsMaxOn (mObjective nrLogF (arpW p y) n ()) {θ | 0 < θ.2}
      (olsCoef (nrX (arpW p y) n ()) (nrY (arpW p y) n ()),
        olsResid (nrX (arpW p y) n ()) (nrY (arpW p y) n ()) ⬝ᵥ
          olsResid (nrX (arpW p y) n ()) (nrY (arpW p y) n ()) / n) :=
  (example_7_2 (arpW p y) hn () hX hS).1

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Hayashi, (8.7.21), p. 550: the VAR(p) left-hand variables `y_{t+p}` as an `n × M` matrix. -/
def varY (p : ℕ) (y : ℕ → M → ℝ) (n : ℕ) : Matrix (Fin n) M ℝ := Matrix.of fun t m => y (t + p) m

/-- Hayashi, (8.7.23), p. 550: the VAR(p) regressors `x_t = (1, y_{t+p−1}', …, y_t')'` as an
`n × (1 + Mp)` matrix (columns `none` for the constant and `(j, m)` for lag `j + 1` of `y_m`). -/
def varX (p : ℕ) (y : ℕ → M → ℝ) (n : ℕ) : Matrix (Fin n) (Option (Fin p × M)) ℝ :=
  Matrix.of fun t a => Option.elim a 1 fun jm => y (t + (p - 1 - jm.1)) jm.2

omit [DecidableEq M] in
/-- **Hayashi, (8.7.22)–(8.7.23)**, p. 550: with `Π' = [c Φ₁ ⋯ Φₚ]`, the residual of the VAR(p)
objective (8.7.22) is `y_t − c − Σⱼ Φⱼ y_{t−j} = y_t − Π'x_t`, so (8.7.22) is the
multivariate-regression objective (8.4.8). -/
theorem eq_8_7_23 (p : ℕ) (y : ℕ → M → ℝ) (n : ℕ) (Pm : Matrix (Option (Fin p × M)) M ℝ)
    (t : Fin n) (m : M) :
    (Pmᵀ *ᵥ varX p y n t) m =
      Pm none m + ∑ j : Fin p, ∑ h : M, Pm (some (j, h)) m * y (t + (p - 1 - j)) h := by
  simp only [mulVec, dotProduct, transpose_apply, varX, of_apply, Fintype.sum_option,
    Option.elim, mul_one, Fintype.sum_prod_type]

/-- **Hayashi, (8.7.24)** and p. 550: the conditional ML estimator of `(c, Φ₁, …, Φₚ, Ω₀)` of a
Gaussian VAR(p) is equation-by-equation OLS with `Ω̂ = (1/n)Σv̂_tv̂_t'`, the unique maximiser
(§8.4's `mvr_ml_eq_ols`). -/
theorem eq_8_7_24 (p : ℕ) (y : ℕ → M → ℝ) {n : ℕ} (hn : 0 < n)
    (hX : ((varX p y n)ᵀ * varX p y n).det ≠ 0)
    (hpd : (mvrOmegaHat (varY p y n) (varX p y n) (mvrPiHat (varY p y n) (varX p y n))).PosDef) :
    ∀ (Pm : Matrix (Option (Fin p × M)) M ℝ) (Om : Matrix M M ℝ), Om.PosDef →
      mvrQ (varY p y n) (varX p y n) Pm Om ≤ mvrQ (varY p y n) (varX p y n)
        (mvrPiHat (varY p y n) (varX p y n))
        (mvrOmegaHat (varY p y n) (varX p y n) (mvrPiHat (varY p y n) (varX p y n))) :=
  (mvr_ml_eq_ols hn _ _ hX hpd).1

end Hayashi.MaximumLikelihoodExamples
