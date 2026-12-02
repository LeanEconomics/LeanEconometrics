import HAYExtremumEstimators.ProbitNormality
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import EMFExtremumEstimators.ConditionalML
import EMFExtremumEstimators.AsymptoticNormality
import HAYExtremumEstimators.NormalRegression
import EMFSamplingDistributions.TruncatedNormal
import EMFSamplingDistributions.MillsRatio
import EMFMatrixAlgebra.Calculus
import EMFMatrixAlgebra.Loewner
import EMFMatrixAlgebra.Eigen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import EMFMatrixAlgebra.Idempotent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.Distributions.Gaussian.Real
import EMFAsymptotics.LLN
import HAYExtremumEstimators.Basic
import HAYExtremumEstimators.RegressionNormality
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Group.LIntegral
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The logit model (Hayashi, §8.1, pp. 507–511)

The logit conditional likelihood, its score and Hessian, and the consistency and asymptotic
normality of logit ML, assembled from F6's Propositions 7.6 and 7.9.

* `logitDensity`, `eq_8_1_1`–`eq_8_1_5`: `f(y = 1 | x; θ) = Λ(x'θ)`, `Λ(v) = eᵛ/(1 + eᵛ)`
  (Mathlib's `Real.sigmoid`), `f = Λ^y(1 − Λ)^(1−y)`, the log likelihood and `Qₙ`.
* `eq_8_1_6`: `Λ' = Λ(1 − Λ)`, `Λ'' = (1 − 2Λ)Λ(1 − Λ)`.
* `eq_8_1_7`, `eq_8_1_8`: the score `s = [y − Λ(x'θ)]x` and the Hessian
  `H = −Λ(x'θ)[1 − Λ(x'θ)]xx'` as Fréchet derivatives (the form F6's Proposition 7.9 uses);
  `logit_hessian_nsd` and `logit_concave`: `H` is negative semidefinite and `Qₙ` concave.
* `eq_8_1_9`, `eq_8_1_10`: nonsingular `E(xx')` gives conditional density identification;
  `eq_8_1_11`: `|log Λ(v)| ≤ |log Λ(0)| + |v|`; `logit_integrable`: `E|log f| < ∞`;
  `logit_consistent`: logit ML is consistent for ergodic stationary data (F6 `prop_7_6`).
* `mle_integral_bool`: for a binary `y` with conditional probabilities `f(y | x)` in F6's
  `IsCondDensity` sense, `E F(y, x) = E[f(1 | x)F(1, x) + f(0 | x)F(0, x)]`.
* `eq_8_1_12`: the conditional information matrix equality, pointwise in `x` and (by the law of
  total expectations) unconditionally; `logit_hess_le`: `‖H‖ ≤ ‖xx'‖`; `footnote_2`:
  `E[Λ(1 − Λ)xx']` is positive definite when `E(xx')` is.
* `logit_normal`: with i.i.d. data, `E(xx')` nonsingular and an extremum estimator over a convex
  `Θ` with `θ₀` interior, `θ̂ →p θ₀` and `√n(θ̂ − θ₀) →d N(0, E[Λ(1 − Λ)xx']⁻¹)`
  (F6 `prop_7_6`, `prop_7_9`); `eq_8_1_13`: `−[(1/n)ΣH(w_t; θ̂)]⁻¹ →p E[Λ(1 − Λ)xx']⁻¹`
  (F6 `eq_7_3_14`, `an_hessian_unif`).
* Non-vacuity: `logit_consistent_instance`, `logit_normal_instance` (fair coin tosses with an
  intercept, `θ₀ = 0`, `Θ = [−1, 1]`).

Departures: `y ∈ {0, 1}` is a `Bool`; Hayashi's condition (1) of Proposition 7.9 takes
`Θ = ℝᵖ`, where an ML estimator need not exist in every sample (perfect prediction); the
normality theorem therefore takes any convex `Θ` with `θ₀` interior on which the estimator is an
extremum estimator (for instance a compact ball, where F6's Lemma 7.1 gives a measurable one).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary Hayashi.ExtremumEstimators Miao.StructuralEstimation
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### The model -/

/-- Hayashi, (8.1.1), p. 508: the logit conditional probabilities of `y ∈ {0, 1}` given `x`,
`f(y = 1 | x; θ) = Λ(x'θ)`, `f(y = 0 | x; θ) = 1 − Λ(x'θ)`, with `Λ = Real.sigmoid`. -/
noncomputable def logitDensity {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) : ℝ :=
  if w.1 then Real.sigmoid (w.2 ⬝ᵥ θ) else 1 - Real.sigmoid (w.2 ⬝ᵥ θ)

/-- The logit `m` function `m(w; θ) = log f(y | x; θ)`. -/
noncomputable def logitM {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) : ℝ :=
  Real.log (logitDensity w θ)

/-- The softplus `v ↦ log(1 + eᵛ)`, so that `log f(y | x; θ) = y·x'θ − log(1 + e^{x'θ})`. -/
noncomputable def logitSp (v : ℝ) : ℝ := Real.log (1 + Real.exp v)

/-- **Hayashi, (8.1.1)**, p. 508: the two logit probabilities. -/
theorem eq_8_1_1 {p : ℕ} (x θ : Fin p → ℝ) :
    logitDensity (true, x) θ = Real.sigmoid (x ⬝ᵥ θ) ∧
      logitDensity (false, x) θ = 1 - Real.sigmoid (x ⬝ᵥ θ) := ⟨rfl, rfl⟩

/-- **Hayashi, (8.1.2)**, p. 508: the logistic c.d.f. `Λ(v) = eᵛ/(1 + eᵛ)`. -/
theorem eq_8_1_2 (v : ℝ) : Real.sigmoid v = Real.exp v / (1 + Real.exp v) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have h := Real.exp_pos v
  field_simp
  ring

/-- **Hayashi, (8.1.3)**, p. 508: `f(y | x; θ) = Λ(x'θ)^y [1 − Λ(x'θ)]^(1−y)`. -/
theorem eq_8_1_3 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    logitDensity (y, x) θ =
      Real.sigmoid (x ⬝ᵥ θ) ^ y.toNat * (1 - Real.sigmoid (x ⬝ᵥ θ)) ^ (1 - y.toNat) := by
  cases y <;> simp [logitDensity]

/-- **Hayashi, (8.1.4)**, p. 508: `log f(y | x; θ) = y log Λ(x'θ) + (1 − y) log[1 − Λ(x'θ)]`. -/
theorem eq_8_1_4 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    logitM (y, x) θ = (y.toNat : ℝ) * Real.log (Real.sigmoid (x ⬝ᵥ θ)) +
      (1 - (y.toNat : ℝ)) * Real.log (1 - Real.sigmoid (x ⬝ᵥ θ)) := by
  cases y <;> simp [logitM, logitDensity]

omit mΩ in
/-- **Hayashi, (8.1.5)**, p. 508: the logit objective `Qₙ(θ)` is the sample average of (8.1.4). -/
theorem eq_8_1_5 {p : ℕ} (W : ℕ → Ω → Bool × (Fin p → ℝ)) (n : ℕ) (ω : Ω) (θ : Fin p → ℝ) :
    mObjective logitM W n ω θ = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      (((W t ω).1.toNat : ℝ) * Real.log (Real.sigmoid ((W t ω).2 ⬝ᵥ θ)) +
        (1 - ((W t ω).1.toNat : ℝ)) * Real.log (1 - Real.sigmoid ((W t ω).2 ⬝ᵥ θ))) := by
  simp only [mObjective]
  congr 1
  exact Finset.sum_congr rfl fun t _ => eq_8_1_4 _ _ θ

/-! ### Scalar facts about `Λ` -/

/-- `1 − Λ(v) = 1/(1 + eᵛ)`. -/
theorem logit_one_sub (v : ℝ) : 1 - Real.sigmoid v = (1 + Real.exp v)⁻¹ := by
  rw [eq_8_1_2]
  have h := Real.exp_pos v
  field_simp
  ring

/-- `log Λ(v) = v − log(1 + eᵛ)`. -/
theorem logit_log_sigmoid (v : ℝ) : Real.log (Real.sigmoid v) = v - logitSp v := by
  have h := Real.exp_pos v
  rw [eq_8_1_2, Real.log_div h.ne' (by positivity), Real.log_exp, logitSp]

/-- `log[1 − Λ(v)] = −log(1 + eᵛ)`. -/
theorem logit_log_one_sub (v : ℝ) : Real.log (1 - Real.sigmoid v) = -logitSp v := by
  rw [logit_one_sub, Real.log_inv, logitSp]

/-- The logit log likelihood in index form, `log f(y | x; θ) = y·v − log(1 + eᵛ)`, `v = x'θ`. -/
theorem logit_m_eq {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    logitM (y, x) θ = (y.toNat : ℝ) * (x ⬝ᵥ θ) - logitSp (x ⬝ᵥ θ) := by
  cases y
  · simp [logitM, logitDensity, logit_log_one_sub]
  · simp [logitM, logitDensity, logit_log_sigmoid]

/-- The softplus has derivative `Λ`. -/
theorem logit_hasDerivAt_sp (v : ℝ) : HasDerivAt logitSp (Real.sigmoid v) v := by
  have h := Real.exp_pos v
  have := ((Real.hasDerivAt_exp v).const_add 1).log (by positivity)
  rw [eq_8_1_2]
  exact this

/-- **Hayashi, (8.1.6)**, p. 508: `Λ'(v) = Λ(v)(1 − Λ(v))` and
`Λ''(v) = [1 − 2Λ(v)]Λ(v)[1 − Λ(v)]`. -/
theorem eq_8_1_6 (v : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid v * (1 - Real.sigmoid v)) v ∧
      HasDerivAt (fun u => Real.sigmoid u * (1 - Real.sigmoid u))
        ((1 - 2 * Real.sigmoid v) * Real.sigmoid v * (1 - Real.sigmoid v)) v := by
  have h := Real.hasDerivAt_sigmoid v
  refine ⟨h, ?_⟩
  convert h.mul (h.const_sub 1) using 1
  ring

/-- `0 < Λ(1 − Λ) ≤ 1/4 < 1`. -/
theorem logit_var_bounds (v : ℝ) :
    0 < Real.sigmoid v * (1 - Real.sigmoid v) ∧ Real.sigmoid v * (1 - Real.sigmoid v) < 1 := by
  have h0 := Real.sigmoid_pos v
  have h1 := Real.sigmoid_lt_one v
  constructor <;> nlinarith

/-- The softplus is convex (its derivative `Λ` is increasing). -/
theorem logit_sp_convexOn : ConvexOn ℝ Set.univ logitSp := by
  have hd : deriv logitSp = Real.sigmoid := funext fun v => (logit_hasDerivAt_sp v).deriv
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (fun v _ => (logit_hasDerivAt_sp v).continuousAt.continuousWithinAt)
    (fun v _ => (logit_hasDerivAt_sp v).differentiableAt.differentiableWithinAt) ?_
  rw [hd]
  exact Real.sigmoid_monotone.monotoneOn _

/-! ### Concavity, identification and consistency -/

/-- Hayashi, p. 509 ("`Qₙ(θ)` is concave"): `θ ↦ log f(y | x; θ)` is concave for every `w`
(a linear function minus the convex softplus of a linear function). -/
theorem logit_concave {p : ℕ} (w : Bool × (Fin p → ℝ)) :
    ConcaveOn ℝ Set.univ (logitM w) := by
  obtain ⟨y, x⟩ := w
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have hc := logit_sp_convexOn.2 (Set.mem_univ (x ⬝ᵥ a)) (Set.mem_univ (x ⬝ᵥ b)) hs ht hst
  simp only [smul_eq_mul] at hc ⊢
  rw [logit_m_eq, logit_m_eq, logit_m_eq, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  have : s * ((y.toNat : ℝ) * (x ⬝ᵥ a)) + t * ((y.toNat : ℝ) * (x ⬝ᵥ b)) =
      (y.toNat : ℝ) * (s * (x ⬝ᵥ a) + t * (x ⬝ᵥ b)) := by ring
  nlinarith [this]

/-- The logit probabilities are positive. -/
theorem logit_pos {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) : 0 < logitDensity w θ := by
  unfold logitDensity
  split_ifs
  · exact Real.sigmoid_pos _
  · linarith [Real.sigmoid_lt_one (w.2 ⬝ᵥ θ)]

/-- The logit `f(· | x; θ)` is a conditional density with respect to counting measure. -/
theorem logit_density {p : ℕ} (θ : Fin p → ℝ) (x : Fin p → ℝ) :
    ∫⁻ y, ENNReal.ofReal (logitDensity (y, x) θ) ∂Measure.count = 1 := by
  rw [lintegral_fintype]
  simp only [logitDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_add (Real.sigmoid_pos _).le
    (by linarith [Real.sigmoid_lt_one (x ⬝ᵥ θ)])]
  simp

/-- The logit density is measurable in the data. -/
theorem logit_measurable {p : ℕ} (θ : Fin p → ℝ) :
    Measurable fun w : Bool × (Fin p → ℝ) => logitDensity w θ := by
  have hc : Continuous fun x : Fin p → ℝ => Real.sigmoid (x ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  have hs : MeasurableSet {w : Bool × (Fin p → ℝ) | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  exact Measurable.ite hs (hc.measurable.comp measurable_snd)
    ((measurable_const.sub hc.measurable).comp measurable_snd)

/-- **Hayashi, (8.1.9)**, p. 509: `log f(y_t | x_t; θ) ≠ log f(y_t | x_t; θ₀)` exactly when
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` (the logarithm is strictly monotone on positive reals). -/
theorem eq_8_1_9 {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ θ₀ : Fin p → ℝ) :
    logitM w θ ≠ logitM w θ₀ ↔ logitDensity w θ ≠ logitDensity w θ₀ := by
  refine not_congr ⟨fun h => ?_, fun h => by rw [logitM, logitM, h]⟩
  exact Real.log_injOn_pos (logit_pos w θ) (logit_pos w θ₀) h

/-- **Hayashi, (8.1.10)**, p. 509, and the identification step: if `E(x_t x_t')` is nonsingular
and `θ ≠ θ₀`, then `x_t'θ ≠ x_t'θ₀` with positive probability (Hayashi Ch 7's Example 7.8,
`ebas_measure_ne`), hence (`Λ` strictly monotone) `f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with
positive probability: conditional density identification. -/
theorem eq_8_1_10 {p : ℕ} {P : Measure Ω} {y : Ω → Bool} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {θ θ₀ : Fin p → ℝ} (hne : θ ≠ θ₀) :
    P {ω | x ω ⬝ᵥ θ ≠ x ω ⬝ᵥ θ₀} ≠ 0 ∧
      P {ω | logitDensity (y ω, x ω) θ ≠ logitDensity (y ω, x ω) θ₀} ≠ 0 := by
  have h := ebas_measure_ne hx hdet (sub_ne_zero.2 hne)
  have h1 : P {ω | x ω ⬝ᵥ θ ≠ x ω ⬝ᵥ θ₀} ≠ 0 := by
    refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
    simp only [Set.mem_ofPred_eq, dotProduct_sub, ne_eq, sub_eq_zero] at hω ⊢
    exact hω
  refine ⟨h1, fun H => h1 (measure_mono_null (fun ω hω => ?_) H)⟩
  simp only [Set.mem_ofPred_eq, ne_eq] at hω ⊢
  intro he
  apply hω
  have hΛ : Real.sigmoid (x ω ⬝ᵥ θ) = Real.sigmoid (x ω ⬝ᵥ θ₀) := by
    unfold logitDensity at he
    split_ifs at he
    · exact he
    · linarith
  exact Real.sigmoid_injective hΛ

/-- `log(1 + eᵛ) ≤ log 2 + max(v, 0)`. -/
theorem logit_sp_le (v : ℝ) : logitSp v ≤ Real.log 2 + max v 0 := by
  rw [logitSp, ← Real.log_exp (max v 0), ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
  refine Real.log_le_log (by positivity) ?_
  have h1 : Real.exp v ≤ Real.exp (max v 0) := Real.exp_le_exp.2 (le_max_left _ _)
  have h2 : 1 ≤ Real.exp (max v 0) := Real.one_le_exp (le_max_right _ _)
  linarith

/-- `v ≤ log(1 + eᵛ)`. -/
theorem logit_le_sp (v : ℝ) : v ≤ logitSp v := by
  rw [logitSp, ← Real.log_exp v]
  refine Real.log_le_log (Real.exp_pos _) ?_
  rw [Real.log_exp]
  linarith [Real.exp_pos v]

/-- **Hayashi, (8.1.11)**, p. 509: `|log Λ(v)| ≤ |log Λ(0)| + |v|`. -/
theorem eq_8_1_11 (v : ℝ) :
    |Real.log (Real.sigmoid v)| ≤ |Real.log (Real.sigmoid 0)| + |v| := by
  have h0 : logitSp 0 = Real.log 2 := by norm_num [logitSp]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [logit_log_sigmoid, logit_log_sigmoid, zero_sub, h0, abs_neg, abs_of_pos hl2,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (logit_le_sp v))]
  have := logit_sp_le v
  rcases le_total 0 v with hv | hv
  · rw [max_eq_left hv] at this
    linarith [abs_nonneg v]
  · rw [max_eq_right hv] at this
    linarith [abs_of_nonpos hv]

/-- The bound (8.1.11) for both branches: `|log f(y | x; θ)| ≤ log 2 + |x'θ|`. -/
theorem logit_abs_m_le {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) :
    |logitM w θ| ≤ Real.log 2 + |w.2 ⬝ᵥ θ| := by
  have h0 : |Real.log (Real.sigmoid 0)| = Real.log 2 := by
    rw [Real.sigmoid_zero, Real.log_inv, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  obtain ⟨y, x⟩ := w
  cases y
  · have h := eq_8_1_11 (-(x ⬝ᵥ θ))
    rw [Real.sigmoid_neg, abs_neg, h0] at h
    simpa [logitM, logitDensity] using h
  · have h := eq_8_1_11 (x ⬝ᵥ θ)
    rw [h0] at h
    simpa [logitM, logitDensity] using h

/-- Hayashi, p. 509 (condition (b) of Proposition 7.6): if the regressors have finite second
moments, `E|log f(y_t | x_t; θ)| < ∞` for every `θ` (by (8.1.11)). -/
theorem logit_integrable {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → Bool}
    (hy : Measurable y) {x : Ω → Fin p → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (θ : Fin p → ℝ) :
    Integrable (fun ω => logitM (y ω, x ω) θ) P := by
  have hd := ebas_memLp_dot hx θ
  have hdom : Integrable (fun ω => Real.log 2 + |x ω ⬝ᵥ θ|) P :=
    (integrable_const _).add (hd.integrable one_le_two).abs
  have hxm : AEMeasurable x P :=
    AEMeasurable.of_eval fun i => (hx i).aestronglyMeasurable.aemeasurable
  have hm : AEStronglyMeasurable (fun ω => logitM (y ω, x ω) θ) P :=
    ((logit_measurable θ).log.comp_aemeasurable (hy.aemeasurable.prodMk hxm)).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact logit_abs_m_le (y ω, x ω) θ

/-- **Hayashi, §8.1, "Consistency"** (p. 509): the logit ML estimator is consistent if
`{y_t, x_t}` is ergodic stationary, `x_t` has finite second moments and `E(x_t x_t')` is
nonsingular: with `Θ = ℝᵖ` a maximiser exists with probability approaching one, every estimator
that maximises when a maximiser exists is consistent, and a measurable such estimator exists
(F6's Proposition 7.6; concavity `logit_concave`, identification `eq_8_1_10`, dominance
`logit_integrable`). This also answers Review Question 8.1.3: no random sample is needed. -/
theorem logit_consistent {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin p → ℝ)} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ}
    (hcond : IsCondDensity P (W 0) μx Measure.count fun w => logitDensity w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ,
      IsMaxOn (mObjective logitM W n ω) Set.univ θ}) atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
        IsMaxOn (mObjective logitM W n ω) Set.univ θ) →
        θh n ω ∈ Set.univ ∧ IsMaxOn (mObjective logitM W n ω) Set.univ (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Set.univ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective logitM W n ω) Set.univ (θh n ω)})
        atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine prop_7_6 hW hst herg hcond (fun w θ _ => logit_pos w θ)
    (fun θ _ x => logit_density θ x) convex_univ (by simp) (fun w => logit_concave w)
    (fun θ _ => logit_measurable θ) (fun θ _ hne => ?_) (fun θ _ => ?_)
  · exact (eq_8_1_10 (y := fun ω => (W 0 ω).1) hx hdet hne).2
  · exact logit_integrable (y := fun ω => (W 0 ω).1) (measurable_fst.comp (hW 0)) hx θ

/-! ### Score and Hessian -/

/-- The continuous linear functional `θ ↦ x'θ`. -/
noncomputable def logitL {p : ℕ} (x : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (probLin x)

/-- `logitL x h = x'h`. -/
theorem logitL_apply {p : ℕ} (x h : Fin p → ℝ) : logitL x h = x ⬝ᵥ h := rfl

/-- `logitL x eᵢ = xᵢ`. -/
theorem logitL_single {p : ℕ} (x : Fin p → ℝ) (i : Fin p) : logitL x (Pi.single i 1) = x i := by
  rw [logitL_apply, dotProduct_single, mul_one]

/-- Hayashi, (8.1.7), p. 509: the logit score as a continuous linear functional,
`h ↦ [y − Λ(x'θ)]x'h`. -/
noncomputable def logitDm {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) :
    (Fin p → ℝ) →L[ℝ] ℝ :=
  ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ)) • logitL w.2

/-- Hayashi, (8.1.8), p. 509: row `i` of the logit Hessian as a continuous linear functional,
`h ↦ −Λ(x'θ)[1 − Λ(x'θ)]xᵢ x'h`. -/
noncomputable def logitD2 {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) (i : Fin p) :
    (Fin p → ℝ) →L[ℝ] ℝ :=
  (-(Real.sigmoid (w.2 ⬝ᵥ θ) * (1 - Real.sigmoid (w.2 ⬝ᵥ θ))) * w.2 i) • logitL w.2

/-- The `i`-th element of the logit score, `[y − Λ(x'θ)]xᵢ`. -/
theorem logit_score {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) (i : Fin p) :
    logitDm w θ (Pi.single i 1) = ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ)) * w.2 i := by
  rw [logitDm, _root_.smul_apply, logitL_single, smul_eq_mul]

/-- The `(i, j)` element of the logit Hessian, `−Λ(x'θ)[1 − Λ(x'θ)]xᵢxⱼ`. -/
theorem logit_jac {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) (i j : Fin p) :
    gm_jacobian (logitD2 w θ) i j =
      -(Real.sigmoid (w.2 ⬝ᵥ θ) * (1 - Real.sigmoid (w.2 ⬝ᵥ θ))) * (w.2 i * w.2 j) := by
  rw [gm_jacobian, of_apply, logitD2, _root_.smul_apply, logitL_single,
    smul_eq_mul]
  ring

/-- **Hayashi, (8.1.7)**, p. 509: the score. `θ ↦ log f(y | x; θ)` has Fréchet derivative
`h ↦ [y − Λ(x'θ)]x'h`, i.e. `s(w; θ) = [y − Λ(x'θ)]x`. -/
theorem eq_8_1_7 {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) :
    HasFDerivAt (logitM w) (logitDm w θ) θ := by
  have hg : HasDerivAt (fun v => (w.1.toNat : ℝ) * v - logitSp v)
      ((w.1.toNat : ℝ) * 1 - Real.sigmoid (logitL w.2 θ)) (logitL w.2 θ) :=
    ((hasDerivAt_id _).const_mul _).sub (logit_hasDerivAt_sp _)
  have h := hg.comp_hasFDerivAt θ (logitL w.2).hasFDerivAt
  rw [mul_one] at h
  convert h using 1
  · funext θ'
    obtain ⟨y, x⟩ := w
    simp only [Function.comp_apply, logitL_apply]
    exact logit_m_eq y x θ'
  · rfl

/-- **Hayashi, (8.1.8)**, p. 509: the Hessian. The `i`-th score element
`θ ↦ [y − Λ(x'θ)]xᵢ` has derivative `h ↦ −Λ(x'θ)[1 − Λ(x'θ)]xᵢ x'h`, i.e.
`H(w; θ) = −Λ(x'θ)[1 − Λ(x'θ)]xx'`. -/
theorem eq_8_1_8 {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) (i : Fin p) :
    HasFDerivAt (fun θ' => logitDm w θ' (Pi.single i 1)) (logitD2 w θ i) θ := by
  have hg : HasDerivAt (fun v => ((w.1.toNat : ℝ) - Real.sigmoid v) * w.2 i)
      (-(Real.sigmoid (logitL w.2 θ) * (1 - Real.sigmoid (logitL w.2 θ))) * w.2 i)
      (logitL w.2 θ) :=
    ((Real.hasDerivAt_sigmoid _).const_sub _).mul_const _
  have h := hg.comp_hasFDerivAt θ (logitL w.2).hasFDerivAt
  convert h using 1
  · funext θ'
    simp only [Function.comp_apply, logitL_apply, logit_score]
  · rfl

/-- Hayashi, p. 509: the Hessian is negative semidefinite,
`h'H(w; θ)h = −Λ(x'θ)[1 − Λ(x'θ)](x'h)² ≤ 0`. -/
theorem logit_hessian_nsd {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ h : Fin p → ℝ) :
    h ⬝ᵥ (gm_jacobian (logitD2 w θ) *ᵥ h) =
        -(Real.sigmoid (w.2 ⬝ᵥ θ) * (1 - Real.sigmoid (w.2 ⬝ᵥ θ))) * (w.2 ⬝ᵥ h) ^ 2 ∧
      h ⬝ᵥ (gm_jacobian (logitD2 w θ) *ᵥ h) ≤ 0 := by
  have hM : gm_jacobian (logitD2 w θ) =
      (-(Real.sigmoid (w.2 ⬝ᵥ θ) * (1 - Real.sigmoid (w.2 ⬝ᵥ θ)))) • vecMulVec w.2 w.2 := by
    ext i j
    rw [logit_jac, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have e : h ⬝ᵥ (gm_jacobian (logitD2 w θ) *ᵥ h) =
      -(Real.sigmoid (w.2 ⬝ᵥ θ) * (1 - Real.sigmoid (w.2 ⬝ᵥ θ))) * (w.2 ⬝ᵥ h) ^ 2 := by
    rw [hM, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul]
    simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    rw [dotProduct_comm h w.2]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have := (logit_var_bounds (w.2 ⬝ᵥ θ)).1
  nlinarith [sq_nonneg (w.2 ⬝ᵥ h)]

/-- Hayashi, p. 510: `|Λ(x'θ)[1 − Λ(x'θ)]| < 1`, so entry by entry `|Hᵢⱼ| ≤ |xᵢxⱼ|` and
`‖H(w; θ)‖ ≤ ‖xx'‖` for the Euclidean (Frobenius) norm. -/
theorem logit_hess_le {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) :
    (∀ i j, |gm_jacobian (logitD2 w θ) i j| ≤ |w.2 i * w.2 j|) ∧
      √(∑ i, ∑ j, (gm_jacobian (logitD2 w θ) i j) ^ 2) ≤ √(∑ i, ∑ j, (w.2 i * w.2 j) ^ 2) := by
  obtain ⟨h1, h2⟩ := logit_var_bounds (w.2 ⬝ᵥ θ)
  have hentry : ∀ i j, |gm_jacobian (logitD2 w θ) i j| ≤ |w.2 i * w.2 j| := fun i j => by
    rw [logit_jac, abs_mul, abs_neg, abs_of_pos h1]
    exact mul_le_of_le_one_left (abs_nonneg _) h2.le
  refine ⟨hentry, Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun j _ => ?_)⟩
  rw [← sq_abs, ← sq_abs (w.2 i * w.2 j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2

/-! ### Expectations under a binary conditional density -/

/-- Counting measure on `{0, 1}`: `∫⁻ f(y) g(y) dcount = f(1)g(1) + f(0)g(0)`. -/
theorem mle_lintegral_count (a : Bool → ℝ≥0∞) :
    ∫⁻ y, a y ∂Measure.count = a true + a false := by
  rw [lintegral_fintype]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Measure.count_singleton, mul_one]

/-- The law of total expectations for a binary `y` with conditional probabilities `f(y | x)`
(F6's `IsCondDensity`, counting measure): for nonnegative `g`,
`E g(y, x) = E[f(1 | x)g(1, x) + f(0 | x)g(0, x)]`. -/
theorem mle_lintegral_bool {X : Type*} [MeasurableSpace X] {P : Measure Ω}
    {W : Ω → Bool × X} {μx : Measure X} {f₀ : Bool × X → ℝ}
    (hcond : IsCondDensity P W μx Measure.count f₀)
    (hsum : ∀ x, f₀ (true, x) + f₀ (false, x) = 1) (hf₀ : ∀ w, 0 ≤ f₀ w) (hf₀m : Measurable f₀)
    {g : Bool × X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (W ω) ∂P = ∫⁻ ω, (ENNReal.ofReal (f₀ (true, (W ω).2)) * g (true, (W ω).2) +
      ENNReal.ofReal (f₀ (false, (W ω).2)) * g (false, (W ω).2)) ∂P := by
  set G : X → ℝ≥0∞ := fun x => ENNReal.ofReal (f₀ (true, x)) * g (true, x) +
    ENNReal.ofReal (f₀ (false, x)) * g (false, x)
  have hT : Measurable fun x : X => (true, x) := measurable_const.prodMk measurable_id
  have hF : Measurable fun x : X => (false, x) := measurable_const.prodMk measurable_id
  have hGm : Measurable G :=
    ((ENNReal.measurable_ofReal.comp (hf₀m.comp hT)).mul (hg.comp hT)).add
      ((ENNReal.measurable_ofReal.comp (hf₀m.comp hF)).mul (hg.comp hF))
  have h1 := hcond g hg
  have h2 := hcond (fun w => G w.2) (hGm.comp measurable_snd)
  simp only [mle_lintegral_count] at h1 h2
  have e : ∀ x, ENNReal.ofReal (f₀ (true, x)) * G x + ENNReal.ofReal (f₀ (false, x)) * G x =
      G x := fun x => by
    rw [← add_mul, ← ENNReal.ofReal_add (hf₀ _) (hf₀ _), hsum, ENNReal.ofReal_one, one_mul]
  simp only [e] at h2
  rw [h1, h2]

/-- The law of total expectations for a binary `y` (real-valued form): if `F(1, x)` and `F(0, x)`
are integrable, `E F(y, x) = E[f(1 | x)F(1, x) + f(0 | x)F(0, x)]`. -/
theorem mle_integral_bool {X : Type*} [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → Bool × X} (hW : Measurable W) {μx : Measure X} {f₀ : Bool × X → ℝ}
    (hcond : IsCondDensity P W μx Measure.count f₀)
    (hsum : ∀ x, f₀ (true, x) + f₀ (false, x) = 1) (hf₀ : ∀ w, 0 ≤ f₀ w) (hf₀m : Measurable f₀)
    {F : Bool × X → ℝ} (hFm : Measurable F)
    (hFi : ∀ b, Integrable (fun ω => F (b, (W ω).2)) P) :
    ∫ ω, F (W ω) ∂P = ∫ ω, (f₀ (true, (W ω).2) * F (true, (W ω).2) +
      f₀ (false, (W ω).2) * F (false, (W ω).2)) ∂P := by
  have hf1 : ∀ w, f₀ w ≤ 1 := fun w => by
    have := hsum w.2
    have := hf₀ (true, w.2)
    have := hf₀ (false, w.2)
    obtain ⟨b, x⟩ := w
    cases b <;> simp only at * <;> linarith
  have hx : Measurable fun ω => (W ω).2 := measurable_snd.comp hW
  -- the nonnegative case
  have key : ∀ H : Bool × X → ℝ, Measurable H → (∀ w, 0 ≤ H w) →
      (∀ b, Integrable (fun ω => H (b, (W ω).2)) P) →
      ∫ ω, H (W ω) ∂P = ∫ ω, (f₀ (true, (W ω).2) * H (true, (W ω).2) +
        f₀ (false, (W ω).2) * H (false, (W ω).2)) ∂P := by
    intro H hHm hH0 hHi
    have hl := mle_lintegral_bool hcond hsum hf₀ hf₀m (ENNReal.measurable_ofReal.comp hHm)
    have hTm : Measurable fun ω => H (true, (W ω).2) :=
      hHm.comp (measurable_const.prodMk hx)
    have hFm' : Measurable fun ω => H (false, (W ω).2) :=
      hHm.comp (measurable_const.prodMk hx)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => hH0 _)
        (hHm.comp hW).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω => add_nonneg (mul_nonneg (hf₀ _) (hH0 _))
          (mul_nonneg (hf₀ _) (hH0 _)))
        (((hf₀m.comp (measurable_const.prodMk hx)).mul hTm).add
          ((hf₀m.comp (measurable_const.prodMk hx)).mul hFm')).aestronglyMeasurable]
    congr 1
    simp only [Function.comp_apply] at hl
    rw [hl]
    congr 1
    funext ω
    rw [ENNReal.ofReal_add (mul_nonneg (hf₀ _) (hH0 _)) (mul_nonneg (hf₀ _) (hH0 _)),
      ENNReal.ofReal_mul (hf₀ _), ENNReal.ofReal_mul (hf₀ _)]
  have hint : ∀ H : Bool × X → ℝ, Measurable H →
      (∀ b, Integrable (fun ω => H (b, (W ω).2)) P) →
      Integrable (fun ω => H (W ω)) P ∧
        Integrable (fun ω => f₀ (true, (W ω).2) * H (true, (W ω).2) +
          f₀ (false, (W ω).2) * H (false, (W ω).2)) P := by
    intro H hHm hHi
    refine ⟨((hHi true).abs.add (hHi false).abs).mono' (hHm.comp hW).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_), ?_⟩
    · rw [Real.norm_eq_abs, Pi.add_apply]
      have e : H (W ω) = H ((W ω).1, (W ω).2) := rfl
      rw [e]
      cases (W ω).1
      · linarith [abs_nonneg (H (true, (W ω).2))]
      · linarith [abs_nonneg (H (false, (W ω).2))]
    · refine Integrable.add ?_ ?_
      · refine (hHi true).norm.mono' ((hf₀m.comp (measurable_const.prodMk hx)).mul
          (hHm.comp (measurable_const.prodMk hx))).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf1 _)
      · refine (hHi false).norm.mono' ((hf₀m.comp (measurable_const.prodMk hx)).mul
          (hHm.comp (measurable_const.prodMk hx))).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hf1 _)
  set Fp : Bool × X → ℝ := fun w => max (F w) 0
  set Fn : Bool × X → ℝ := fun w => max (-F w) 0
  have hFpm : Measurable Fp := hFm.max measurable_const
  have hFnm : Measurable Fn := hFm.neg.max measurable_const
  have hFpi : ∀ b, Integrable (fun ω => Fp (b, (W ω).2)) P := fun b => (hFi b).pos_part
  have hFni : ∀ b, Integrable (fun ω => Fn (b, (W ω).2)) P := fun b => (hFi b).neg_part
  have eF : ∀ w, F w = Fp w - Fn w := fun w => by
    simp only [Fp, Fn]
    rcases le_total 0 (F w) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  obtain ⟨ip1, ip2⟩ := hint Fp hFpm hFpi
  obtain ⟨in1, in2⟩ := hint Fn hFnm hFni
  have l1 : (fun ω => F (W ω)) = fun ω => Fp (W ω) - Fn (W ω) := funext fun ω => eF _
  have l2 : (fun ω => f₀ (true, (W ω).2) * F (true, (W ω).2) +
      f₀ (false, (W ω).2) * F (false, (W ω).2)) = fun ω =>
      (f₀ (true, (W ω).2) * Fp (true, (W ω).2) + f₀ (false, (W ω).2) * Fp (false, (W ω).2)) -
      (f₀ (true, (W ω).2) * Fn (true, (W ω).2) + f₀ (false, (W ω).2) * Fn (false, (W ω).2)) :=
    funext fun ω => by rw [eF (true, _), eF (false, _)]; ring
  rw [l1, l2, integral_sub ip1 in1, integral_sub ip2 in2,
    key Fp hFpm (fun w => le_max_right _ _) hFpi, key Fn hFnm (fun w => le_max_right _ _) hFni]

/-! ### Asymptotic normality -/

/-- The information matrix `E[Λ(x'θ₀)(1 − Λ(x'θ₀))xx']` of the logit model. -/
noncomputable def logitInfo {p : ℕ} (P : Measure Ω) (x : Ω → Fin p → ℝ) (θ₀ : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, Real.sigmoid (x ω ⬝ᵥ θ₀) * (1 - Real.sigmoid (x ω ⬝ᵥ θ₀)) *
    (x ω i * x ω j) ∂P

/-- `|y − Λ(v)| ≤ 1` for `y ∈ {0, 1}`. -/
theorem logit_abs_resid_le (b : Bool) (v : ℝ) : |(b.toNat : ℝ) - Real.sigmoid v| ≤ 1 := by
  have h0 := Real.sigmoid_pos v
  have h1 := Real.sigmoid_lt_one v
  rw [abs_le]
  cases b <;> simp <;> constructor <;> linarith

/-- **Hayashi, (8.1.12)**, p. 510, conditional on `x` (with `v = x'θ₀`): under the logit
probabilities, `E[s(w; θ₀) | x] = 0` and `E[s s' | x] = −E[H(w; θ₀) | x] = Λ(v)[1 − Λ(v)]xx'`,
entry by entry. -/
theorem eq_8_1_12 {p : ℕ} (x θ₀ : Fin p → ℝ) (i j : Fin p) :
    ∑ y : Bool, logitDensity (y, x) θ₀ * logitDm (y, x) θ₀ (Pi.single i 1) = 0 ∧
      ∑ y : Bool, logitDensity (y, x) θ₀ *
          (logitDm (y, x) θ₀ (Pi.single i 1) * logitDm (y, x) θ₀ (Pi.single j 1)) =
        -∑ y : Bool, logitDensity (y, x) θ₀ * gm_jacobian (logitD2 (y, x) θ₀) i j ∧
      -∑ y : Bool, logitDensity (y, x) θ₀ * gm_jacobian (logitD2 (y, x) θ₀) i j =
        Real.sigmoid (x ⬝ᵥ θ₀) * (1 - Real.sigmoid (x ⬝ᵥ θ₀)) * (x i * x j) := by
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, logitDensity, ↓reduceIte, Bool.false_eq_true,
    logit_score, logit_jac, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
  refine ⟨by ring, by ring, by ring⟩

/-- The logit density in the form `IsCondDensity` needs: `f(1 | x) + f(0 | x) = 1`. -/
theorem logit_sum {p : ℕ} (θ : Fin p → ℝ) (x : Fin p → ℝ) :
    logitDensity (true, x) θ + logitDensity (false, x) θ = 1 := by
  simp [logitDensity]

/-- **Hayashi, (8.1.12)** with the law of total expectations, p. 510: for i.i.d. or stationary
`(y_t, x_t)` whose conditional probabilities are the logit ones at `θ₀`, with square-integrable
`x_t`: `E[s(w; θ₀)] = 0` and `E[s s'] = −E[H(w; θ₀)] = E[Λ(1 − Λ)xx']` (condition (3) of
Proposition 7.9). -/
theorem logit_moments {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → Bool × (Fin p → ℝ)}
    (hW : Measurable W) {μx : Measure (Fin p → ℝ)} {θ₀ : Fin p → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => logitDensity w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) :
    (∀ i, ∫ ω, logitDm (W ω) θ₀ (Pi.single i 1) ∂P = 0) ∧
      (∀ i j, ∫ ω, logitDm (W ω) θ₀ (Pi.single i 1) * logitDm (W ω) θ₀ (Pi.single j 1) ∂P =
        logitInfo P (fun ω => (W ω).2) θ₀ i j) ∧
      ∀ i j, -∫ ω, gm_jacobian (logitD2 (W ω) θ₀) i j ∂P =
        logitInfo P (fun ω => (W ω).2) θ₀ i j := by
  have hsum : ∀ x, logitDensity (true, x) θ₀ + logitDensity (false, x) θ₀ = 1 :=
    logit_sum θ₀
  have hf₀ : ∀ w, 0 ≤ logitDensity w θ₀ := fun w => (logit_pos w θ₀).le
  have hf₀m := logit_measurable θ₀
  have hc : Continuous fun x : Fin p → ℝ => Real.sigmoid (x ⬝ᵥ θ₀) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  have hy : Measurable fun b : Bool => (b.toNat : ℝ) := measurable_of_countable _
  have hres : Measurable fun w : Bool × (Fin p → ℝ) =>
      (w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ₀) :=
    (hy.comp measurable_fst).sub (hc.measurable.comp measurable_snd)
  have hxi : ∀ i, Measurable fun w : Bool × (Fin p → ℝ) => w.2 i :=
    fun i => (measurable_pi_apply i).comp measurable_snd
  have hxx : ∀ i j, Integrable (fun ω => (W ω).2 i * (W ω).2 j) P :=
    ebas_integrable_mul (x := fun ω => (W ω).2) hx
  have hcw : ∀ ω, 0 < Real.sigmoid ((W ω).2 ⬝ᵥ θ₀) * (1 - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) ∧
      Real.sigmoid ((W ω).2 ⬝ᵥ θ₀) * (1 - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) < 1 :=
    fun ω => logit_var_bounds _
  refine ⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · have hFi : ∀ b : Bool, Integrable (fun ω => ((b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) *
        (W ω).2 i) P := fun b => by
      refine ((hx i).integrable one_le_two).norm.mono'
        (((hres.comp (measurable_const.prodMk (measurable_snd.comp hW))).mul
          ((hxi i).comp hW))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (logit_abs_resid_le b _)
    simp only [logit_score]
    rw [mle_integral_bool (F := fun w : Bool × (Fin p → ℝ) =>
      ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ₀)) * w.2 i) hW hcond hsum hf₀ hf₀m
      (hres.mul (hxi i)) hFi]
    have : ∀ ω, logitDensity (true, (W ω).2) θ₀ *
        (((true.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) * (W ω).2 i) +
        logitDensity (false, (W ω).2) θ₀ *
        (((false.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) * (W ω).2 i) = 0 := fun ω => by
      simp only [logitDensity, ↓reduceIte, Bool.false_eq_true, Bool.toNat_true,
        Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
      ring
    simp only [this, integral_zero]
  · have hFi : ∀ b : Bool, Integrable (fun ω => ((b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) *
        (W ω).2 i * (((b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)) * (W ω).2 j)) P :=
      fun b => by
      refine (hxx i j).norm.mono'
        (((hres.comp (measurable_const.prodMk (measurable_snd.comp hW))).mul
          ((hxi i).comp hW)).mul ((hres.comp (measurable_const.prodMk
            (measurable_snd.comp hW))).mul ((hxi j).comp hW))).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
      have h1 := logit_abs_resid_le b ((W ω).2 ⬝ᵥ θ₀)
      have h2 := abs_nonneg ((W ω).2 i)
      have h3 := abs_nonneg ((W ω).2 j)
      have h4 := abs_nonneg ((b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀))
      calc |(b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)| * |(W ω).2 i| *
            (|(b.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ θ₀)| * |(W ω).2 j|)
          ≤ 1 * |(W ω).2 i| * (1 * |(W ω).2 j|) := by gcongr
        _ = |(W ω).2 i| * |(W ω).2 j| := by ring
    simp only [logit_score]
    rw [mle_integral_bool (F := fun w : Bool × (Fin p → ℝ) =>
      ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ₀)) * w.2 i *
      (((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ₀)) * w.2 j))
      hW hcond hsum hf₀ hf₀m ((hres.mul (hxi i)).mul (hres.mul (hxi j))) hFi]
    simp only [logitInfo, of_apply]
    congr 1
    funext ω
    simp only [logitDensity, ↓reduceIte, Bool.false_eq_true, Bool.toNat_true,
      Bool.toNat_false, Nat.cast_one, Nat.cast_zero]
    ring
  · simp only [logit_jac, logitInfo, of_apply]
    rw [← integral_neg]
    congr 1
    funext ω
    ring

/-- Hayashi, footnote 2, p. 510: if `E(xx')` is nonsingular (`x` square integrable), the
information matrix `E[Λ(x'θ₀)(1 − Λ(x'θ₀))xx']` is positive definite (not just positive
semidefinite), hence nonsingular (condition (5) of Proposition 7.9). Hayashi argues through a
lower bound on `Λ(1 − Λ)` over a compact set; here the weight is positive everywhere and
`x'h ≠ 0` with positive probability for `h ≠ 0`. -/
theorem footnote_2 {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) (θ₀ : Fin p → ℝ) :
    (logitInfo P x θ₀).PosDef ∧ (logitInfo P x θ₀).det ≠ 0 := by
  have hxm : ∀ i, AEStronglyMeasurable (fun ω => x ω i) P :=
    fun i => (hx i).aestronglyMeasurable
  have hcm : AEStronglyMeasurable
      (fun ω => Real.sigmoid (x ω ⬝ᵥ θ₀) * (1 - Real.sigmoid (x ω ⬝ᵥ θ₀))) P := by
    have hxv : AEMeasurable x P := AEMeasurable.of_eval fun i => (hxm i).aemeasurable
    have hc : Continuous fun z : Fin p → ℝ =>
        Real.sigmoid (z ⬝ᵥ θ₀) * (1 - Real.sigmoid (z ⬝ᵥ θ₀)) :=
      (continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)).mul
        (continuous_const.sub (continuous_sigmoid.comp (continuous_id.dotProduct
          continuous_const)))
    exact (hc.measurable.comp_aemeasurable hxv).aestronglyMeasurable
  have hci : ∀ i j, Integrable (fun ω => Real.sigmoid (x ω ⬝ᵥ θ₀) *
      (1 - Real.sigmoid (x ω ⬝ᵥ θ₀)) * (x ω i * x ω j)) P := fun i j => by
    refine (ebas_integrable_mul hx i j).norm.mono' (hcm.mul ((hxm i).mul (hxm j)))
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h1, h2⟩ := logit_var_bounds (x ω ⬝ᵥ θ₀)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos h1]
    exact mul_le_of_le_one_left (abs_nonneg _) h2.le
  have hdet' := ebas_weighted_det hx hdet (fun ω => (logit_var_bounds (x ω ⬝ᵥ θ₀)).1) hci
  refine ⟨Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun h hh => ?_⟩, hdet'⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [logitInfo, of_apply, star_trivial]
    congr 1
    funext ω
    ring
  · rw [star_trivial]
    have hq := ebas_weighted_quad hci h
    simp only [logitInfo] at hq ⊢
    rw [hq]
    have hne := ebas_measure_ne hx hdet hh
    have hint : Integrable (fun ω => Real.sigmoid (x ω ⬝ᵥ θ₀) *
        (1 - Real.sigmoid (x ω ⬝ᵥ θ₀)) * (x ω ⬝ᵥ h) ^ 2) P := by
      have hd := (ebas_memLp_dot hx h).integrable_sq
      refine hd.norm.mono' (hcm.mul hd.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      obtain ⟨h1, h2⟩ := logit_var_bounds (x ω ⬝ᵥ θ₀)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos h1]
      exact mul_le_of_le_one_left (abs_nonneg _) h2.le
    refine (integral_pos_iff_support_of_nonneg (fun ω => ?_) hint).2 ?_
    · exact mul_nonneg (logit_var_bounds _).1.le (sq_nonneg _)
    · refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun ω hω => ?_)
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or]
      have h0 := Real.sigmoid_pos (x ω ⬝ᵥ θ₀)
      have h1 := Real.sigmoid_lt_one (x ω ⬝ᵥ θ₀)
      exact ⟨⟨h0.ne', by linarith⟩, pow_ne_zero 2 hω⟩

/-- The dominating function `d(w) = Σᵢⱼ |xᵢxⱼ|` for the logit Hessian (condition (4) of
Proposition 7.9). -/
noncomputable def logitDom {p : ℕ} (w : Bool × (Fin p → ℝ)) : ℝ := ∑ i, ∑ j, |w.2 i * w.2 j|

/-- Hayashi, p. 510 (local dominance): `|Hᵢⱼ(w; θ)| ≤ Σᵢⱼ |xᵢxⱼ|` for all `θ`. -/
theorem logit_dom {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) (i j : Fin p) :
    |gm_jacobian (logitD2 w θ) i j| ≤ logitDom w := by
  refine ((logit_hess_le w θ).1 i j).trans ?_
  refine (Finset.single_le_sum (f := fun j => |w.2 i * w.2 j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |w.2 i * w.2 j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- The Hessian entries are continuous in `θ`. -/
theorem logit_jac_continuous {p : ℕ} (w : Bool × (Fin p → ℝ)) (i j : Fin p) :
    Continuous fun θ => gm_jacobian (logitD2 w θ) i j := by
  simp only [logit_jac]
  have hc : Continuous fun θ : Fin p → ℝ => Real.sigmoid (w.2 ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_const.dotProduct continuous_id)
  exact ((hc.mul (continuous_const.sub hc)).neg).mul continuous_const

/-- The Hessian entries are measurable in the data. -/
theorem logit_jac_measurable {p : ℕ} (θ : Fin p → ℝ) (i j : Fin p) :
    Measurable fun w : Bool × (Fin p → ℝ) => gm_jacobian (logitD2 w θ) i j := by
  simp only [logit_jac]
  have hc : Continuous fun x : Fin p → ℝ => Real.sigmoid (x ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  have h : Continuous fun x : Fin p → ℝ =>
      -(Real.sigmoid (x ⬝ᵥ θ) * (1 - Real.sigmoid (x ⬝ᵥ θ))) * (x i * x j) :=
    ((hc.mul (continuous_const.sub hc)).neg).mul
      ((continuous_apply i).mul (continuous_apply j))
  exact h.measurable.comp measurable_snd

/-- The score is measurable in the data. -/
theorem logit_score_measurable {p : ℕ} (θ : Fin p → ℝ) :
    Measurable fun w : Bool × (Fin p → ℝ) => fun i => logitDm w θ (Pi.single i 1) := by
  refine Measurable.of_eval fun i => ?_
  simp only [logit_score]
  have hc : Continuous fun x : Fin p → ℝ => Real.sigmoid (x ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  exact (((measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp measurable_fst).sub
    (hc.measurable.comp measurable_snd)).mul ((measurable_pi_apply i).comp measurable_snd)

/-- `E[H(w; θ₀)] = −E[Λ(1 − Λ)xx']`. -/
theorem logit_popJac {p : ℕ} (P : Measure Ω) (W : ℕ → Ω → Bool × (Fin p → ℝ))
    (θ₀ : Fin p → ℝ) :
    gm_popJac P W logitD2 θ₀ = -logitInfo P (fun ω => (W 0 ω).2) θ₀ := by
  ext i j
  simp only [gm_popJac, of_apply, logit_jac, logitInfo, Matrix.neg_apply]
  rw [← integral_neg]
  congr 1
  funext ω
  ring

/-- **Hayashi, §8.1, "Asymptotic Normality"** (pp. 510): if `{y_t, x_t}` is i.i.d. with the logit
conditional probabilities at `θ₀`, `x_t` square integrable and `E(x_t x_t')` nonsingular, then
the logit ML estimator over a convex `Θ` with `θ₀` interior is consistent and
`√n(θ̂ − θ₀) →d N(0, E[Λ(1 − Λ)xx']⁻¹)`, the asymptotic variance being
`−E[H]⁻¹ = E[ss']⁻¹` (F6's Propositions 7.6 and 7.9; conditions (2)–(5) are `eq_8_1_7`,
`eq_8_1_8`, `logit_moments`, `logit_dom`, `footnote_2`). -/
theorem logit_normal {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin p → ℝ)} (hW : RandomSample P W) {μx : Measure (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ}
    (hcond : IsCondDensity P (W 0) μx Measure.count fun w => logitDensity w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0)
    {Θ : Set (Fin p → ℝ)} (hΘc : Convex ℝ Θ) (hθ₀ : θ₀ ∈ interior Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInMeasure P θh atTop (fun _ => θ₀) ∧
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - θ₀))) atTop
      id (fun _ => P) (multivariateGaussian 0 (logitInfo P (fun ω => (W 0 ω).2) θ₀)⁻¹) ∧
    (logitInfo P (fun ω => (W 0 ω).2) θ₀)⁻¹ =
      (gm_covMat P W fun w i => logitDm w θ₀ (Pi.single i 1))⁻¹ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcons : TendstoInMeasure P θh atTop (fun _ => θ₀) :=
    (prop_7_6 hW.measurable hst herg hcond (fun w θ _ => logit_pos w θ)
      (fun θ _ x => logit_density θ x) hΘc hθ₀
      (fun w => (logit_concave w).subset (Set.subset_univ _) hΘc)
      (fun θ _ => logit_measurable θ)
      (fun θ _ hne => (eq_8_1_10 (y := fun ω => (W 0 ω).1) hx hdet hne).2)
      (fun θ _ => logit_integrable (y := fun ω => (W 0 ω).1)
        (measurable_fst.comp (hW.measurable 0)) hx θ)).2.1 θh (fun n ω _ => hθh n ω)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior θ₀ hθ₀
  have hmom := logit_moments (hW.measurable 0) hcond hx
  have hInfo := footnote_2 hx hdet θ₀
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hx i j).abs
  have hΨ : (gm_popJac P W logitD2 θ₀).det ≠ 0 := by
    rw [logit_popJac, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hInfo.2
  have hL2 : ∀ i, MemLp (fun ω => logitDm (W 0 ω) θ₀ (Pi.single i 1)) 2 P := fun i => by
    refine (hx i).of_le (((measurable_pi_apply i).comp
      ((logit_score_measurable θ₀).comp (hW.measurable 0))).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [logit_score, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (logit_abs_resid_le _ _)
  have hime : -gm_popJac P W logitD2 θ₀ =
      gm_covMat P W fun w i => logitDm w θ₀ (Pi.single i 1) := by
    ext i j
    rw [logit_popJac, neg_neg]
    simp only [gm_covMat, of_apply]
    exact (hmom.2.1 i j).symm
  obtain ⟨h1, h2⟩ := prop_7_9 hW hθh hθm hcons (hball.trans interior_subset)
    (Dm := logitDm) (D2 := logitD2) (fun x θ _ => eq_8_1_7 x θ)
    (fun x θ _ i => eq_8_1_8 x θ i) (ρ := r / 2) (by linarith) (by linarith)
    (fun x i j => (logit_jac_continuous x i j).continuousOn)
    (fun θ _ i j => logit_jac_measurable θ i j) (logit_score_measurable θ₀) hL2 hmom.1 hime
    hdi (fun x θ _ i j => logit_dom x θ i j) hΨ
  have e : -(gm_popJac P W logitD2 θ₀)⁻¹ = (logitInfo P (fun ω => (W 0 ω).2) θ₀)⁻¹ := by
    rw [logit_popJac, cml_inv_neg hInfo.2, neg_neg]
  rw [e] at h1 h2
  exact ⟨hcons, h1, h2⟩

/-- **Hayashi, (8.1.13)**, p. 510: under the conditions of `logit_normal`,
`Avar(θ̂)^ = −[(1/n) Σ H(w_t; θ̂)]⁻¹` is consistent for `E[Λ(1 − Λ)xx']⁻¹` (F6's (7.3.14), with
the uniform convergence of the sample Hessian from F6's `an_hessian_unif`). -/
theorem eq_8_1_13 {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin p → ℝ)} (hW : RandomSample P W) {μx : Measure (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ}
    (hcond : IsCondDensity P (W 0) μx Measure.count fun w => logitDensity w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0)
    {Θ : Set (Fin p → ℝ)} (hΘc : Convex ℝ Θ) (hθ₀ : θ₀ ∈ interior Θ)
    {θh : ℕ → Ω → (Fin p → ℝ)} (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    PlimMat P (fun n ω => -(gm_sampleJac W logitD2 n ω (θh n ω))⁻¹)
      (logitInfo P (fun ω => (W 0 ω).2) θ₀)⁻¹ := by
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  have hcons := (logit_normal hW hcond hx hdet hΘc hθ₀ hθh hθm).1
  have hInfo := footnote_2 hx hdet θ₀
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hx i j).abs
  have hΨ : (gm_popJac P W logitD2 θ₀).det ≠ 0 := by
    rw [logit_popJac, det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hInfo.2
  have hu := fun i j => an_hessian_unif hW.measurable hst herg (θ₀ := θ₀) one_pos
    (fun x i j => (logit_jac_continuous x i j).continuousOn)
    (fun θ _ i j => logit_jac_measurable θ i j) hdi (fun x θ _ i j => logit_dom x θ i j) i j
  have h := eq_7_3_14 hcons one_pos (Ψ := gm_popJac P W logitD2) (fun i j => (hu i j).1)
    (fun i j => (hu i j).2) hΨ
  rwa [logit_popJac, cml_inv_neg hInfo.2, neg_neg] at h

/-! ### Non-vacuity -/

/-- The fair coin with an intercept follows the logit model at `θ₀ = 0` (`Λ(0) = 1/2`). -/
theorem logit_coin_cond :
    IsCondDensity (Measure.infinitePi fun _ : ℕ => probCoin)
      (fun ω : ℕ → Bool => (ω 0, (fun _ => 1 : Fin 1 → ℝ))) (Measure.dirac fun _ => 1)
      Measure.count (fun w => logitDensity w 0) := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨-, hsf⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  intro g hgm
  have h1 : ENNReal.ofReal (2⁻¹ : ℝ) = 1 / 2 := by
    rw [← one_div, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 2⁻¹ : ℝ) = 1 / 2 := by
    rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, h1]
  have hmap : (Measure.infinitePi fun _ : ℕ => probCoin).map (fun ω : ℕ → Bool => ω 0) =
      probCoin := (hsf 0).map_eq
  have hc : Measurable fun b : Bool => g (b, fun _ => 1) := hgm.comp hg
  rw [show (∫⁻ ω, g (ω 0, fun _ => 1) ∂(Measure.infinitePi fun _ : ℕ => probCoin)) =
      ∫⁻ b, g (b, fun _ => 1) ∂((Measure.infinitePi fun _ : ℕ => probCoin).map fun ω => ω 0)
      from (lintegral_map hc (measurable_pi_apply 0)).symm, hmap, lintegral_dirac,
    probCoin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_fintype]
  simp only [logitDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one, smul_eq_mul, dotProduct_zero, Real.sigmoid_zero, h1, h2]

/-- Non-vacuity of `logit_consistent`: i.i.d. fair coin tosses `y_t` with the intercept `x_t = 1`
follow the logit model with `θ₀ = 0`, `E(x_t x_t') = 1` is nonsingular, and the logit ML
estimator is consistent. -/
theorem logit_consistent_instance :
    ∃ (P : Measure (ℕ → Bool)) (W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      IsCondDensity P (W 0) (Measure.dirac fun _ => 1) Measure.count
        (fun w => logitDensity w 0) ∧
      (∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) ∧ (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 ∧
      ∀ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
          IsMaxOn (mObjective logitM W n ω) Set.univ θ) →
          θh n ω ∈ Set.univ ∧ IsMaxOn (mObjective logitM W n ω) Set.univ (θh n ω)) →
        TendstoInMeasure P θh atTop (fun _ => 0) := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨hrs, -⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  set P := Measure.infinitePi fun _ : ℕ => probCoin
  set W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)
  have hW : RandomSample P W := hrs.comp hg
  have hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i => memLp_const 1
  have hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp [ebasMxx, W]
  refine ⟨P, W, inferInstance, hW, logit_coin_cond, hx, hdet, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (logit_consistent hW.measurable hst herg logit_coin_cond hx hdet).2.1 θh hθh

/-- Non-vacuity of `logit_normal` and `eq_8_1_13`: for i.i.d. fair coin tosses with an intercept
and `Θ = [−1, 1]`, a measurable logit ML estimator exists (F6's Lemma 7.1), it is consistent
for `θ₀ = 0`, `√n θ̂ →d N(0, 4)` (`E[Λ(0)(1 − Λ(0))] = 1/4`), and (8.1.13) is consistent. -/
theorem logit_normal_instance :
    ∃ (P : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure P)
      (W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ)) (θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ)),
      RandomSample P W ∧
      IsExtremumEstimator (mObjective logitM W) (closedBall 0 1) θh ∧
      (∀ n, Measurable (θh n)) ∧
      logitInfo P (fun ω => (W 0 ω).2) 0 = Matrix.of (fun _ _ => 1 / 4) ∧
      TendstoInMeasure P θh atTop (fun _ => 0) ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - 0)))
        atTop id (fun _ => P) (multivariateGaussian 0 (logitInfo P (fun ω => (W 0 ω).2) 0)⁻¹) ∧
      PlimMat P (fun n ω => -(gm_sampleJac W logitD2 n ω (θh n ω))⁻¹)
        (logitInfo P (fun ω => (W 0 ω).2) 0)⁻¹ := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨hrs, -⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  set P := Measure.infinitePi fun _ : ℕ => probCoin
  set W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)
  have hW : RandomSample P W := hrs.comp hg
  have hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i => memLp_const 1
  have hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp [ebasMxx, W]
  have hmc : ∀ w : Bool × (Fin 1 → ℝ), Continuous (logitM w) := fun w => by
    have e : logitM w = fun θ => (w.1.toNat : ℝ) * (w.2 ⬝ᵥ θ) - logitSp (w.2 ⬝ᵥ θ) :=
      funext fun θ => logit_m_eq w.1 w.2 θ
    rw [e]
    have hd : Continuous fun θ : Fin 1 → ℝ => w.2 ⬝ᵥ θ :=
      continuous_const.dotProduct continuous_id
    exact (continuous_const.mul hd).sub
      ((continuous_const.add (Real.continuous_exp.comp hd)).log fun θ =>
        (add_pos one_pos (Real.exp_pos _)).ne')
  have hex : ∀ n, ∃ θh : (ℕ → Bool) → (Fin 1 → ℝ), Measurable θh ∧
      ∀ ω, θh ω ∈ closedBall (0 : Fin 1 → ℝ) 1 ∧
        IsMaxOn (mObjective logitM W n ω) (closedBall 0 1) (θh ω) := fun n =>
    lemma_7_1 (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩
      (fun ω => (continuous_const.mul (continuous_finsetSum _ fun t _ =>
        hmc (W t ω))).continuousOn)
      (fun θ _ => measurable_const.mul (Finset.measurable_sum _ fun t _ =>
        (logit_measurable θ).log.comp (hW.measurable t)))
  choose θh hθm hθh using hex
  have hθ₀ : (0 : Fin 1 → ℝ) ∈ interior (closedBall 0 1) := by
    rw [interior_closedBall 0 one_ne_zero]
    exact mem_ball_self one_pos
  have hθh' : IsExtremumEstimator (mObjective logitM W) (closedBall 0 1) θh := hθh
  obtain ⟨h1, h2, -⟩ := logit_normal hW logit_coin_cond hx hdet (convex_closedBall 0 1) hθ₀
    hθh' hθm
  refine ⟨P, inferInstance, W, θh, hW, hθh', hθm, ?_, h1, h2,
    eq_8_1_13 hW logit_coin_cond hx hdet (convex_closedBall 0 1) hθ₀ hθh' hθm⟩
  ext i j
  simp [logitInfo, W, Real.sigmoid_zero]
  norm_num

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Truncated regression (Hayashi, §8.2, pp. 511–518)

The model `y_t = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)`, observed only when `y_t > c`.

* `eq_8_2_2`–`eq_8_2_4`: the truncated density and the mean and variance of the truncated
  normal (corollaries of F3's `tn_cond_eq_withDensity`, `tn_hayashi_8_2_3`); `eq_8_2_5`:
  `λ' = λ(λ − v)`, `0 < λ' < 1`, `λ` convex with asymptotes `v` and `0` (F3's Mills-ratio
  results for `λ = φ/(1 − Φ)`).
* `eq_8_2_6_7`: the conditional moments given `x` in the sample; `eq_8_2_8`: selection on the
  regressors creates no bias (`E[ε | x, x ∈ A] = 0`).
* `eq_8_2_9`–`eq_8_2_12`: the normal density in standard units, the selection probability
  `1 − Φ((c − x'β₀)/σ₀)`, the post-truncation density and its logarithm.
* `eq_8_2_14`: the reparameterised log likelihood (`δ = β/σ`, `γ = 1/σ`, (8.2.13)).
* `eq_8_2_15`, `eq_8_2_16`: the score and the Hessian as Fréchet derivatives, in the vector
  form `s = −(u'λ)u + γ⁻¹e − λ(v)k`, `H = −uu' − γ⁻²ee' + λ(v)[λ(v) − v]kk'` with
  `u = (x', −y)'`, `e = (0', 1)'`, `k = (x', −c)'`, and the four blocks of the printed display
  (`trunc_hess_blocks`); `trunc_hess_not_nsd`: the Hessian is not negative semidefinite
  everywhere (p. 515).
* `trunc_ident_pointwise`, `trunc_ident`: identification of `(δ, γ)` from the conditional
  densities when `E(xx')` is nonsingular (p. 516).
* `trunc_score_mean`: `E[s(w; δ₀, γ₀) | x, in sample] = 0` (p. 516).
* `eq_8_2_18`: the Jacobian `J` of `(δ, γ) ↦ (δ/γ, 1/γ²)`.

Not formalised: Orme's result in footnote 3 (deferred, proposal decision 6; the footnote's
"more than two local maxima" should read "more than one", see corrections); the conditional
information matrix equality `E[ss' | x] = −E[H | x]` (needs the third and fourth moments of the
truncated normal, not in F3); the asymptotic normality of truncated ML and (8.2.17), whose
conditions (4)–(5) Hayashi leaves open (footnote 5); the consistency conditions of footnote 4.
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory Metric NNReal
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### Truncated distributions -/

/-- **Hayashi, (8.2.2)**, p. 512, for the normal: the law of `y ~ N(μ₀, σ₀²)` after truncation
`y > c` has density `f(y)/Prob(y > c)` on `(c, ∞)` (F3 `tn_cond_eq_withDensity`). -/
theorem eq_8_2_2 (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal μ v)[|Set.Ioi c] = volume.withDensity
      ((Set.Ioi c).indicator fun y => (gaussianReal μ v (Set.Ioi c))⁻¹ * gaussianPDF μ v y) :=
  tn_cond_eq_withDensity μ hv c

/-- **Hayashi, (8.2.3)–(8.2.4)**, p. 512: if `y ~ N(μ₀, σ₀²)` then
`E(y | y > c) = μ₀ + σ₀λ(v)` and `Var(y | y > c) = σ₀²{1 − λ(v)[λ(v) − v]}`,
`v = (c − μ₀)/σ₀`, `λ = φ/(1 − Φ)` (F3 `tn_hayashi_8_2_3`). -/
theorem eq_8_2_3_4 {P : Measure Ω} {Y : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hY : HasLaw Y (gaussianReal μ v) P) (hYm : Measurable Y) (c : ℝ) :
    ∫ ω, Y ω ∂(P[|Y ⁻¹' Set.Ioi c]) = μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ)) ∧
      Var[Y; P[|Y ⁻¹' Set.Ioi c]] = (v : ℝ) * (1 - millsUpper ((c - μ) / √(v : ℝ)) *
        (millsUpper ((c - μ) / √(v : ℝ)) - (c - μ) / √(v : ℝ))) :=
  tn_hayashi_8_2_3 hv hY hYm c

/-- **Hayashi, (8.2.5)** and p. 513: the inverse Mills ratio `λ = φ/(1 − Φ)` satisfies
`λ'(v) = λ(v)(λ(v) − v)` with `0 < λ'(v) < 1`; `λ` is convex, `λ(v) − v → 0` as `v → ∞` and
`λ(v) → 0` as `v → −∞` (F3 `mills_hasDerivAt_upper`, `mills_upper_deriv_bounds`,
`mills_upper_convexOn`, `mills_upper_sub_tendsto`, `mills_upper_tendsto_atBot`). -/
theorem eq_8_2_5 :
    (∀ v, HasDerivAt millsUpper (millsUpper v * (millsUpper v - v)) v) ∧
      (∀ v, 0 < millsUpper v * (millsUpper v - v) ∧ millsUpper v * (millsUpper v - v) < 1) ∧
      ConvexOn ℝ Set.univ millsUpper ∧
      Tendsto (fun v => millsUpper v - v) atTop (𝓝 0) ∧ Tendsto millsUpper atBot (𝓝 0) :=
  ⟨mills_hasDerivAt_upper, mills_upper_deriv_bounds, mills_upper_convexOn,
    mills_upper_sub_tendsto, mills_upper_tendsto_atBot⟩

/-- **Hayashi, (8.2.6)–(8.2.7)**, p. 513: with `y_t | x_t ~ N(x_t'β₀, σ₀²)` before truncation,
`E(y_t | x_t, t in the sample) = x_t'β₀ + σ₀λ((c − x_t'β₀)/σ₀)` and
`Var(y_t | x_t, t in the sample) = σ₀²{1 − λ(v)[λ(v) − v]}`, `v = (c − x_t'β₀)/σ₀`
(F3 `tn_mean_Ioi`, `tn_var_Ioi` with `μ₀ = x_t'β₀`). -/
theorem eq_8_2_6_7 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ y, y ∂((gaussianReal (x ⬝ᵥ β) v)[|Set.Ioi c]) =
        x ⬝ᵥ β + √(v : ℝ) * millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) ∧
      Var[id; (gaussianReal (x ⬝ᵥ β) v)[|Set.Ioi c]] = (v : ℝ) *
        (1 - millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) *
          (millsUpper ((c - x ⬝ᵥ β) / √(v : ℝ)) - (c - x ⬝ᵥ β) / √(v : ℝ))) :=
  ⟨tn_mean_Ioi _ hv c, tn_var_Ioi _ hv c⟩

/-- **Hayashi, (8.2.8)**, p. 513 (selection on the regressors): if `E(ε | x) = 0` and observations
are kept when `x ∈ A` (e.g. `φ(x) ≥ 0`), then in the selected sample, i.e. under `P[· | x ∈ A]`,
still `E(ε | x) = 0`; hence, with `y = h(x) + ε`, `E(y | x, in the sample) = h(x)` (with
`h(x) = x'β₀`, no selection bias). -/
theorem eq_8_2_8 {X : Type*} [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → X} (hx : Measurable x) {ε : Ω → ℝ} (hε : Integrable ε P)
    (hce : P[ε | MeasurableSpace.comap x inferInstance] =ᵐ[P] 0) {A : Set X}
    (hA : MeasurableSet A) (hPA : P (x ⁻¹' A) ≠ 0) {h : X → ℝ} (hh : Measurable h)
    (hhi : Integrable (fun ω => h (x ω)) P) :
    (P[|x ⁻¹' A])[ε | MeasurableSpace.comap x inferInstance] =ᵐ[P[|x ⁻¹' A]] 0 ∧
      (P[|x ⁻¹' A])[fun ω => h (x ω) + ε ω | MeasurableSpace.comap x inferInstance]
        =ᵐ[P[|x ⁻¹' A]] fun ω => h (x ω) := by
  set m := MeasurableSpace.comap x inferInstance
  have hm : m ≤ mΩ := hx.comap_le
  have := cond_isProbabilityMeasure hPA
  have hint : ∀ {f : Ω → ℝ}, Integrable f P → Integrable f (P[|x ⁻¹' A]) := fun hf => by
    rw [ProbabilityTheory.cond]
    exact (hf.restrict (s := x ⁻¹' A)).smul_measure (ENNReal.inv_ne_top.2 hPA)
  have h0 : (0 : Ω → ℝ) =ᵐ[P[|x ⁻¹' A]] (P[|x ⁻¹' A])[ε | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hint hε)
      (fun s _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_const
    obtain ⟨B, hB, rfl⟩ := hs
    have hBA : MeasurableSet[m] (x ⁻¹' (B ∩ A)) := ⟨B ∩ A, hB.inter hA, rfl⟩
    have hz : ∫ ω in x ⁻¹' (B ∩ A), ε ω ∂P = 0 := by
      rw [← setIntegral_condExp hm hε hBA,
        setIntegral_congr_ae (hm _ hBA) (hce.mono fun ω hω _ => hω)]
      simp
    rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      integral_smul_measure, Measure.restrict_restrict (hx hB), ← Set.preimage_inter, hz]
    simp
  refine ⟨h0.symm, ?_⟩
  have hhm : StronglyMeasurable[m] fun ω => h (x ω) :=
    (hh.comp (comap_measurable x)).stronglyMeasurable
  refine (condExp_add (hint hhi) (hint hε) m).trans ?_
  rw [condExp_of_stronglyMeasurable hm hhm (hint hhi)]
  filter_upwards [h0] with ω hω
  rw [Pi.add_apply, ← hω, Pi.zero_apply, add_zero]

/-! ### The likelihood function -/

/-- **Hayashi, (8.2.9)**, p. 514: the `N(μ, σ²)` density in standard units,
`(2πσ²)^{−1/2} exp[−½((y − μ)/σ)²] = σ⁻¹φ((y − μ)/σ)`, and it is Mathlib's `gaussianPDFReal`. -/
theorem eq_8_2_9 (μ y : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / 2) * ((y - μ) / σ) ^ 2) =
        σ⁻¹ * normPDF ((y - μ) / σ) ∧
      gaussianPDFReal μ (σ ^ 2).toNNReal y = σ⁻¹ * normPDF ((y - μ) / σ) := by
  have hs : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have e1 : (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(1 / 2) * ((y - μ) / σ) ^ 2) =
      σ⁻¹ * normPDF ((y - μ) / σ) := by
    rw [normPDF, gaussianPDFReal, hs, mul_inv]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -((y - μ) / σ) ^ 2 / 2 = -(1 / 2) * ((y - μ) / σ) ^ 2 by ring]
    ring
  refine ⟨e1, ?_⟩
  rw [← e1, gaussianPDFReal, Real.coe_toNNReal _ (by positivity)]
  congr 2
  field_simp

/-- **Hayashi, (8.2.10)**, p. 514: `Prob(y_t > c | x_t) = 1 − Φ((c − x_t'β₀)/σ₀)` when
`y_t | x_t ~ N(x_t'β₀, σ₀²)` (F3 `tn_prob_Ioi`). -/
theorem eq_8_2_10 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal (x ⬝ᵥ β) v).real (Set.Ioi c) = 1 - normCDF ((c - x ⬝ᵥ β) / √(v : ℝ)) :=
  tn_prob_Ioi _ hv c

/-- Hayashi, (8.2.11), p. 514: the post-truncation density
`f(y | x, in the sample; β, σ²) = σ⁻¹φ((y − x'β)/σ)/[1 − Φ((c − x'β)/σ)]` on `(c, ∞)`,
`θ = (β, σ²)`. -/
noncomputable def truncDens {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  (√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) /
    (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.2.11)**, p. 514: on `(c, ∞)`, `truncDens` is the density (8.2.2) of the law of
`y_t` given `x_t` and `y_t > c`, `y_t | x_t ~ N(x_t'β, σ²)`. -/
theorem eq_8_2_11 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) (θ : (Fin K → ℝ) × ℝ) (hσ : 0 < θ.2)
    (y : ℝ) :
    (gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal (Set.Ioi c))⁻¹ *
        gaussianPDF (x ⬝ᵥ θ.1) θ.2.toNNReal y = ENNReal.ofReal (truncDens c (y, x) θ) := by
  have hv : θ.2.toNNReal ≠ 0 := by simpa using hσ
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hsq : √(θ.2.toNNReal : ℝ) = √θ.2 := by rw [Real.coe_toNNReal _ hσ.le]
  have hP : gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal (Set.Ioi c) =
      ENNReal.ofReal (1 - normCDF ((c - x ⬝ᵥ θ.1) / √θ.2)) := by
    rw [← ofReal_measureReal, tn_prob_Ioi _ hv c, hsq]
  have hQ : 0 < 1 - normCDF ((c - x ⬝ᵥ θ.1) / √θ.2) := by
    linarith [ncdf_lt_one ((c - x ⬝ᵥ θ.1) / √θ.2)]
  have hpdf : gaussianPDFReal (x ⬝ᵥ θ.1) θ.2.toNNReal y =
      (√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2) := by
    have := (eq_8_2_9 (x ⬝ᵥ θ.1) y hs).2
    rwa [Real.sq_sqrt hσ.le] at this
  rw [hP, gaussianPDF, hpdf, truncDens, ← ENNReal.ofReal_inv_of_pos hQ,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hQ.le)]
  congr 1
  simp only
  ring

/-- Hayashi, (8.2.12), p. 514: the log conditional likelihood of the truncated regression,
`{−½log(2π) − ½log(σ²) − ½((y − x'β)/σ)²} − log[1 − Φ((c − x'β)/σ)]`, written with Ch 7's
normal-regression `nrLogF` for the braces. -/
noncomputable def truncLogF {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  nrLogF w θ - Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.2.12)**, p. 514: `log f(y | x; β, σ²)` of the post-truncation density (8.2.11)
is `truncLogF`. -/
theorem eq_8_2_12 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) (hσ : 0 < θ.2) :
    Real.log (truncDens c w θ) = truncLogF c w θ ∧
      truncLogF c w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
        (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 -
        Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)) := by
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hQ : 0 < 1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2) := by
    linarith [ncdf_lt_one ((c - w.2 ⬝ᵥ θ.1) / √θ.2)]
  have hsq : √θ.2 ^ 2 = θ.2 := Real.sq_sqrt hσ.le
  have e2 : truncLogF c w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 -
      Real.log (1 - normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)) := by
    rw [truncLogF, nrLogF, div_pow, hsq]
    ring
  refine ⟨?_, e2⟩
  have hφ := ncdf_pdf_pos ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)
  have h2π : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [e2, truncDens, Real.log_div (mul_pos (inv_pos.2 hs) hφ).ne' hQ.ne',
    Real.log_mul (inv_pos.2 hs).ne' hφ.ne', Real.log_inv, ncdf_pdf_eq,
    Real.log_mul (inv_pos.2 h2π).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.log_sqrt hσ.le]
  ring

/-! ### Reparameterisation, score and Hessian -/

/-- A vector `(a', b)'` of `ℝ^(K+1)` against `λ = (δ', γ)'`: `(a', b)λ = a'δ + bγ`. -/
theorem trunc_snoc_dot {K : ℕ} (a : Fin K → ℝ) (b : ℝ) (l : Fin (K + 1) → ℝ) :
    (Fin.snoc a b : Fin (K + 1) → ℝ) ⬝ᵥ l = a ⬝ᵥ Fin.init l + b * l (Fin.last K) := by
  simp [dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- `u = (x', −y)'`, so that `γy − x'δ = −u'λ`. -/
noncomputable def truncU {K : ℕ} (w : ℝ × (Fin K → ℝ)) : Fin (K + 1) → ℝ := Fin.snoc w.2 (-w.1)

/-- `e = (0', 1)'`, so that `γ = e'λ`. -/
noncomputable def truncE (K : ℕ) : Fin (K + 1) → ℝ := Fin.snoc 0 1

/-- `k = (x', −c)'`, so that `v = γc − x'δ = −k'λ`. -/
noncomputable def truncK {K : ℕ} (c : ℝ) (x : Fin K → ℝ) : Fin (K + 1) → ℝ := Fin.snoc x (-c)

/-- `γy − x'δ = −u'λ`. -/
theorem trunc_u_dot {K : ℕ} (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l = -(truncU w ⬝ᵥ l) := by
  rw [truncU, trunc_snoc_dot]
  ring

/-- `γ = e'λ`. -/
theorem trunc_e_dot {K : ℕ} (l : Fin (K + 1) → ℝ) : truncE K ⬝ᵥ l = l (Fin.last K) := by
  rw [truncE, trunc_snoc_dot, zero_dotProduct, one_mul, zero_add]

/-- `γc − x'δ = −k'λ`. -/
theorem trunc_k_dot {K : ℕ} (c : ℝ) (x : Fin K → ℝ) (l : Fin (K + 1) → ℝ) :
    l (Fin.last K) * c - x ⬝ᵥ Fin.init l = -(truncK c x ⬝ᵥ l) := by
  rw [truncK, trunc_snoc_dot]
  ring

/-- Hayashi, (8.2.14), p. 515: the reparameterised log likelihood
`[−½log(2π) + log(γ) − ½(γy − x'δ)²] − log[1 − Φ(γc − x'δ)]`, `λ = (δ', γ)'` (the braces are
Ch 7's `nrLogFt`, (7.2.7)). -/
noncomputable def truncLogFt {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  nrLogFt w l - Real.log (1 - normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l))

/-- **Hayashi, (8.2.13)–(8.2.14)**, pp. 514–515: with `δ = β/σ`, `γ = 1/σ` (inverse
`β = δ/γ`, `σ² = 1/γ²`, Ch 7's `nrTauInv`), the log likelihood (8.2.12) at `(β, σ²)` is (8.2.14)
at `(δ, γ)`, for `γ > 0`. -/
theorem eq_8_2_14 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    truncLogF c w (nrTauInv l) = truncLogFt c w l ∧
      truncLogFt c w l = (-(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last K)) -
        (1 / 2) * (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2) -
        Real.log (1 - normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) := by
  refine ⟨?_, rfl⟩
  rw [truncLogF, truncLogFt, eq_7_2_7 w hl]
  congr 3
  have hs : √(nrTauInv l).2 = 1 / l (Fin.last K) := by
    simp only [nrTauInv]
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl.le, one_div]
  have e : w.2 ⬝ᵥ (nrTauInv l).1 = (w.2 ⬝ᵥ Fin.init l) / l (Fin.last K) := by
    simp only [nrTauInv, dotProduct, Fin.init]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs, e]
  field_simp

/-- The log likelihood (8.2.14) in vector form,
`−½log(2π) + log(e'λ) − ½(u'λ)² − log[1 − Φ(−k'λ)]`. -/
theorem trunc_logFt_vec {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    truncLogFt c w l = -(1 / 2) * Real.log (2 * Real.pi) + Real.log (truncE K ⬝ᵥ l) -
      (1 / 2) * (truncU w ⬝ᵥ l) ^ 2 - Real.log (1 - normCDF (-(truncK c w.2 ⬝ᵥ l))) := by
  rw [truncLogFt, nrLogFt, trunc_e_dot, trunc_u_dot, trunc_k_dot, neg_sq]

/-- Hayashi, (8.2.15), p. 515: the score of (8.2.14),
`s = −(u'λ)u + γ⁻¹e − λ(v)k` with `v = γc − x'δ = −k'λ`; its blocks are those of the display
(`eq_8_2_15`). -/
noncomputable def truncS {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  (-(truncU w ⬝ᵥ l)) • truncU w + (l (Fin.last K))⁻¹ • truncE K -
    millsUpper (-(truncK c w.2 ⬝ᵥ l)) • truncK c w.2

/-- `d/dt [−log(1 − Φ(−t))] = −λ(−t)`. -/
theorem trunc_hasDerivAt_tail (t : ℝ) :
    HasDerivAt (fun s => -Real.log (1 - normCDF (-s))) (-millsUpper (-t)) t := by
  have h1 := ((ncdf_hasDerivAt (-t)).comp t (hasDerivAt_neg t)).const_sub 1
  have hQ : 1 - normCDF (-t) ≠ 0 := by linarith [ncdf_lt_one (-t)]
  have h2 := (h1.log hQ).neg
  convert h2 using 1
  · funext s
    simp only [Pi.neg_apply, Function.comp_apply]
  · unfold millsUpper
    simp only [Function.comp_apply]
    ring

/-- **Hayashi, (8.2.15)**, p. 515: for `γ > 0`, `λ ↦ log f̃(y | x; λ)` has Fréchet derivative
`h ↦ s(w; λ)'h`, and the blocks of `s` are `(γy − x'δ)x − λ(v)x` and
`1/γ − (γy − x'δ)y + λ(v)c`, `v = γc − x'δ`. -/
theorem eq_8_2_15 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    HasFDerivAt (truncLogFt c w) (logitL (truncS c w l)) l ∧
      (∀ i, truncS c w l (Fin.castSucc i) =
        (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) * w.2 i -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * w.2 i) ∧
      truncS c w l (Fin.last K) = 1 / l (Fin.last K) -
        (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) * w.1 +
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * c := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hlog : HasFDerivAt (fun l => Real.log (truncE K ⬝ᵥ l))
        ((truncE K ⬝ᵥ l)⁻¹ • logitL (truncE K)) l :=
      (Real.hasDerivAt_log (by rw [trunc_e_dot]; exact hl.ne')).comp_hasFDerivAt l
        (logitL (truncE K)).hasFDerivAt
    have hq : HasFDerivAt (fun l => -(1 / 2) * (truncU w ⬝ᵥ l) ^ 2)
        ((-(truncU w ⬝ᵥ l)) • logitL (truncU w)) l := by
      have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2) (-(truncU w ⬝ᵥ l))
          (logitL (truncU w) l) := by
        convert ((hasDerivAt_pow 2 (logitL (truncU w) l)).const_mul (-(1 / 2))) using 1
        rw [logitL_apply]
        ring
      exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
    have ht : HasFDerivAt (fun l => -Real.log (1 - normCDF (-(truncK c w.2 ⬝ᵥ l))))
        ((-millsUpper (-(truncK c w.2 ⬝ᵥ l))) • logitL (truncK c w.2)) l :=
      (trunc_hasDerivAt_tail (logitL (truncK c w.2) l)).comp_hasFDerivAt l
        (logitL (truncK c w.2)).hasFDerivAt
    have h := ((hlog.const_add (-(1 / 2) * Real.log (2 * Real.pi))).add hq).add ht
    convert h using 1
    · funext l'
      simp only [Pi.add_apply]
      rw [trunc_logFt_vec]
      ring
    · ext h'
      simp only [truncS, logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        sub_dotProduct, add_dotProduct, smul_dotProduct, trunc_e_dot]
      ring
  · simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncU, truncE,
      truncK, Fin.snoc_castSucc, Pi.zero_apply, mul_zero, add_zero]
    rw [← truncU, ← truncK, ← trunc_u_dot, ← trunc_k_dot]
  · simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncU, truncE,
      truncK, Fin.snoc_last]
    rw [← truncU, ← truncK, ← trunc_u_dot, ← trunc_k_dot]
    ring

/-- Hayashi, (8.2.16), p. 515: the Hessian of (8.2.14),
`H = −uu' − γ⁻²ee' + λ(v)[λ(v) − v]kk'`, `v = −k'λ`. -/
noncomputable def truncH {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  -vecMulVec (truncU w) (truncU w) - ((l (Fin.last K))⁻¹ ^ 2) • vecMulVec (truncE K) (truncE K) +
    (millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
      (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l))) •
      vecMulVec (truncK c w.2) (truncK c w.2)

/-- **Hayashi, (8.2.16)**, p. 515: for `γ > 0`, each score element `λ ↦ s(w; λ)ᵢ` has Fréchet
derivative `h ↦ (row i of H)'h`. -/
theorem eq_8_2_16 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (i : Fin (K + 1)) :
    HasFDerivAt (fun l => truncS c w l i) (logitL (truncH c w l i)) l := by
  have hq : HasFDerivAt (fun l => -(truncU w ⬝ᵥ l) * truncU w i)
      ((-(truncU w i)) • logitL (truncU w)) l := by
    have hd : HasDerivAt (fun t : ℝ => -t * truncU w i) (-(truncU w i))
        (logitL (truncU w) l) := by
      simpa using ((hasDerivAt_id (logitL (truncU w) l)).neg.mul_const (truncU w i))
    exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
  have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹ * truncE K i)
      ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • logitL (truncE K)) l :=
    ((hasDerivAt_inv (by rw [trunc_e_dot]; exact hl.ne')).mul_const
      (truncE K i)).comp_hasFDerivAt l
      (logitL (truncE K)).hasFDerivAt
  have hm : HasFDerivAt (fun l => -(millsUpper (-(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i))
      ((millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i) •
        logitL (truncK c w.2)) l := by
    have hd : HasDerivAt (fun t : ℝ => -(millsUpper (-t) * truncK c w.2 i))
        (millsUpper (-(logitL (truncK c w.2) l)) *
          (millsUpper (-(logitL (truncK c w.2) l)) - -(logitL (truncK c w.2) l)) *
            truncK c w.2 i) (logitL (truncK c w.2) l) := by
      have h := (((mills_hasDerivAt_upper (-(logitL (truncK c w.2) l))).comp _
        (hasDerivAt_neg _)).mul_const (truncK c w.2 i)).neg
      convert h using 1
      · funext t
        simp only [Pi.neg_apply, Function.comp_apply]
      · ring
    exact hd.comp_hasFDerivAt l (logitL (truncK c w.2)).hasFDerivAt
  have hrow : truncH c w l i = (-(truncU w i)) • truncU w +
      (-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • truncE K +
      (millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * truncK c w.2 i) •
        truncK c w.2 := by
    ext j
    simp only [truncH, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      trunc_e_dot]
    ring
  have h := (hq.add hinv).add hm
  convert h using 1
  · funext l'
    simp only [truncS, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
    ring
  · rw [hrow]
    ext h'
    simp only [logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_dotProduct,
      smul_dotProduct]

/-- **Hayashi, (8.2.16)**, p. 515, the printed blocks: with `v = γc − x'δ`,
`H = −[xx', −yx; −yx', 1/γ² + y²] + λ(v)[λ(v) − v][xx', −cx; −cx', c²]`. -/
theorem trunc_hess_blocks {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ)
    (i j : Fin K) :
    truncH c w l (Fin.castSucc i) (Fin.castSucc j) = -(w.2 i * w.2 j) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * (w.2 i * w.2 j) ∧
      truncH c w l (Fin.castSucc i) (Fin.last K) = -(-w.1 * w.2 i) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * (-c * w.2 i) ∧
      truncH c w l (Fin.last K) (Fin.last K) = -(1 / l (Fin.last K) ^ 2 + w.1 ^ 2) +
        millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
          (millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) -
            (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) * c ^ 2 := by
  have hv : -(truncK c w.2 ⬝ᵥ l) = l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l :=
    (trunc_k_dot c w.2 l).symm
  simp only [truncH, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  rw [hv]
  simp only [truncU, truncE, truncK, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
  refine ⟨by ring, by ring, by ring⟩

/-- The quadratic form of the truncated-regression Hessian:
`h'Hh = −(u'h)² − γ⁻²(e'h)² + λ(v)[λ(v) − v](k'h)²`. -/
theorem trunc_quad {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (truncH c w l *ᵥ h) = -(truncU w ⬝ᵥ h) ^ 2 -
      (l (Fin.last K))⁻¹ ^ 2 * (truncE K ⬝ᵥ h) ^ 2 +
      millsUpper (-(truncK c w.2 ⬝ᵥ l)) *
        (millsUpper (-(truncK c w.2 ⬝ᵥ l)) - -(truncK c w.2 ⬝ᵥ l)) * (truncK c w.2 ⬝ᵥ h) ^ 2 := by
  simp only [truncH, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, vecMulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  rw [dotProduct_comm h (truncU w), dotProduct_comm h (truncE K), dotProduct_comm h (truncK c w.2)]
  ring

/-- **Hayashi, p. 515**: "The Hessian is *not* everywhere negative semidefinite even after the
reparameterisation." With one regressor `x = 1`, `c = 0`, `δ = 0`, `γ = 1` and an observation
`y > c` large enough, `h'Hh > 0` for `h = (y, 1)'`. -/
theorem trunc_hess_not_nsd :
    ∃ (w : ℝ × (Fin 1 → ℝ)) (l h : Fin 2 → ℝ), 0 < w.1 ∧ 0 < l (Fin.last 1) ∧
      0 < h ⬝ᵥ (truncH 0 w l *ᵥ h) := by
  set a := millsUpper 0 * (millsUpper 0 - 0) with ha
  have hpos : 0 < a := (mills_upper_deriv_bounds 0).1
  set y : ℝ := 1 + 1 / a
  have hy1 : 1 ≤ y := by have := one_div_pos.2 hpos; simp only [y]; linarith
  have hyy : 1 < a * y ^ 2 := by
    have h1 : a * y ≤ a * y ^ 2 := by
      nlinarith [mul_nonneg hpos.le (mul_nonneg (by linarith : (0 : ℝ) ≤ y)
        (by linarith : (0 : ℝ) ≤ y - 1))]
    have h2 : a * y = a + 1 := by simp only [y]; field_simp
    linarith
  refine ⟨(y, fun _ => 1), Fin.snoc 0 1, Fin.snoc (fun _ => y) 1, by linarith, ?_, ?_⟩
  · show (0 : ℝ) < (Fin.snoc (0 : Fin 1 → ℝ) (1 : ℝ) : Fin 2 → ℝ) (Fin.last 1)
    rw [Fin.snoc_last]
    exact one_pos
  rw [trunc_quad]
  simp only [truncU, truncE, truncK, trunc_snoc_dot, Fin.init_snoc, Fin.snoc_last,
    zero_dotProduct, dotProduct_zero, neg_zero, mul_one, add_zero, inv_one, one_pow]
  have e1 : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => y) = y := by simp [dotProduct]
  rw [e1, ← ha]
  nlinarith

/-- Hayashi, p. 516 (identification, pointwise): for fixed `x` and `γ, γ₀ > 0`, if the
reparameterised conditional densities agree at every `y > c` then `γ = γ₀` and `x'δ = x'δ₀`
(the log-density difference is a quadratic in `y` with leading coefficient `−(γ² − γ₀²)/2`). -/
theorem trunc_ident_pointwise {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l l₀ : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (hl₀ : 0 < l₀ (Fin.last K))
    (h : ∀ y, c < y → truncLogFt c (y, x) l = truncLogFt c (y, x) l₀) :
    l (Fin.last K) = l₀ (Fin.last K) ∧ x ⬝ᵥ Fin.init l = x ⬝ᵥ Fin.init l₀ := by
  set g := l (Fin.last K)
  set g₀ := l₀ (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set a₀ := x ⬝ᵥ Fin.init l₀
  have hE : ∀ y, truncLogFt c (y, x) l - truncLogFt c (y, x) l₀ =
      (Real.log g - Real.log g₀ - Real.log (1 - normCDF (g * c - a)) +
        Real.log (1 - normCDF (g₀ * c - a₀)) - (1 / 2) * (a ^ 2 - a₀ ^ 2)) +
      (g * a - g₀ * a₀) * y - (1 / 2) * (g ^ 2 - g₀ ^ 2) * y ^ 2 := fun y => by
    simp only [truncLogFt, nrLogFt, g, g₀, a, a₀]
    ring
  have h1 := h (c + 1) (by linarith)
  have h2 := h (c + 2) (by linarith)
  have h3 := h (c + 3) (by linarith)
  rw [← sub_eq_zero, hE] at h1 h2 h3
  have hq : g ^ 2 - g₀ ^ 2 = 0 := by linear_combination (-1 : ℝ) * h1 + 2 * h2 - h3
  have hg : g = g₀ := by
    have : g ^ 2 = g₀ ^ 2 := by linarith
    exact (sq_eq_sq₀ hl.le hl₀.le).1 this
  refine ⟨hg, ?_⟩
  have hb : g * a - g₀ * a₀ = 0 := by linear_combination h2 - h1 + (3 / 2 + c) * hq
  rw [hg] at hb
  have : g₀ * (a - a₀) = 0 := by linear_combination hb
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hl₀.ne'
  · linarith

/-- **Hayashi, p. 516** (identification): if `E(x_t x_t')` is nonsingular and
`(δ, γ) ≠ (δ₀, γ₀)` with `γ, γ₀ > 0`, then with positive probability the conditional densities
`f̃(· | x_t; δ, γ)` and `f̃(· | x_t; δ₀, γ₀)` differ on `(c, ∞)` (by `trunc_ident_pointwise` and
(8.1.10)). -/
theorem trunc_ident {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ)
    {x : Ω → Fin K → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {l l₀ : Fin (K + 1) → ℝ} (hl : 0 < l (Fin.last K)) (hl₀ : 0 < l₀ (Fin.last K))
    (hne : l ≠ l₀) :
    P {ω | ¬ ∀ y, c < y → truncLogFt c (y, x ω) l = truncLogFt c (y, x ω) l₀} ≠ 0 := by
  by_cases hδ : Fin.init l = Fin.init l₀
  · have hγ : l (Fin.last K) ≠ l₀ (Fin.last K) := fun hγ => hne (by
      rw [← Fin.snoc_init_self l, ← Fin.snoc_init_self l₀, hδ, hγ])
    have : {ω | ¬ ∀ y, c < y → truncLogFt c (y, x ω) l = truncLogFt c (y, x ω) l₀} =
        Set.univ := Set.eq_univ_of_forall fun ω h =>
      hγ (trunc_ident_pointwise c (x ω) hl hl₀ h).1
    rw [this, measure_univ]
    exact one_ne_zero
  · have h := (eq_8_1_10 (y := fun _ => true) hx hdet hδ).1
    refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
    exact fun hall => hω (trunc_ident_pointwise c (x ω) hl hl₀ hall).2

/-! ### The score has conditional mean zero; the GMM moments of Review Question 8.2.2 -/

/-- Hayashi, (8.2.19), p. 517: the first `K` orthogonality conditions
`g₁(w; δ, γ) = (y − x'δ/γ − λ(v)/γ)x`, `v = γc − x'δ`. -/
noncomputable def truncG1 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin K → ℝ :=
  (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
    millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) • w.2

/-- Hayashi, (8.2.20), p. 517: the `(K + 1)`-th orthogonality condition
`g₂(w; δ, γ) = y² − γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]`. -/
noncomputable def truncG2 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  w.1 ^ 2 - (l (Fin.last K))⁻¹ ^ 2 *
    (1 + millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) * l (Fin.last K) * c +
      (w.2 ⬝ᵥ Fin.init l) ^ 2 + millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) *
        (w.2 ⬝ᵥ Fin.init l))

/-- Hayashi, Review Question 8.2.2(b) hint, pp. 517–518: the score is a linear transformation of
`g = (g₁', g₂)'`: `s₁ = γg₁` and `s₂ + γg₂ = (x'δ)(y − x'δ/γ − λ(v)/γ) = δ'g₁`. -/
theorem trunc_score_eq_g {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    (∀ i, truncS c w l (Fin.castSucc i) = l (Fin.last K) * truncG1 c w l i) ∧
      truncS c w l (Fin.last K) + l (Fin.last K) * truncG2 c w l =
        (w.2 ⬝ᵥ Fin.init l) * (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) ∧
      (w.2 ⬝ᵥ Fin.init l) * (w.1 - w.2 ⬝ᵥ Fin.init l / l (Fin.last K) -
          millsUpper (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l) / l (Fin.last K)) =
        Fin.init l ⬝ᵥ truncG1 c w l := by
  obtain ⟨-, h1, h2⟩ := eq_8_2_15 c w hl
  have hg := hl.ne'
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [h1, truncG1, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [h2, truncG2]
    field_simp
    ring
  · rw [truncG1, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring

/-- **Hayashi, Review Question 8.2.2(a)** and p. 516: if, before truncation,
`y | x ~ N(x'β₀, σ₀²)` with `δ₀ = β₀/σ₀`, `γ₀ = 1/σ₀`, then under the truncated distribution
(given `x` and `y > c`) `E[g₁(w; δ₀, γ₀)] = 0` and `E[g₂(w; δ₀, γ₀)] = 0`; hence also
`E[s(w; δ₀, γ₀) | x, in sample] = 0` (`trunc_score_eq_g`). -/
theorem trunc_score_mean {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    (∀ i, ∫ y, truncG1 c (y, x) l i ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
      ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0) ∧
      ∫ y, truncG2 c (y, x) l ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
        ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0 ∧
      ∀ i, ∫ y, truncS c (y, x) l i ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
        ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) = 0 := by
  set g := l (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set v : ℝ≥0 := ((g ^ 2)⁻¹).toNNReal
  set ν := (gaussianReal (a / g) v)[|Set.Ioi c]
  have hv : v ≠ 0 := by simp only [v]; positivity
  have hvv : (v : ℝ) = (g ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hsv : √(v : ℝ) = g⁻¹ := by rw [hvv, Real.sqrt_inv, Real.sqrt_sq hl.le]
  have harg : (c - a / g) / √(v : ℝ) = g * c - a := by rw [hsv]; field_simp
  have := cond_isProbabilityMeasure (μ := gaussianReal (a / g) v) (tn_measure_Ioi_ne_zero _ hv c)
  have hm := tn_mean_Ioi (a / g) hv c
  have hs := tn_second_moment_Ioi (a / g) hv c
  rw [harg, hsv] at hm hs
  have hL2 := tn_memLp_cond (a / g) v (tn_measure_Ioi_ne_zero _ hv c)
  have hi1 : Integrable (fun y : ℝ => y) ν := hL2.integrable one_le_two
  have hi2 : Integrable (fun y : ℝ => y ^ 2) ν := hL2.integrable_sq
  have e1 : ∀ i, (fun y => truncG1 c (y, x) l i) =
      fun y => (y - (a / g + millsUpper (g * c - a) / g)) * x i := fun i => by
    funext y
    simp only [truncG1, Pi.smul_apply, smul_eq_mul, g, a]
    ring
  have e2 : (fun y => truncG2 c (y, x) l) = fun y => y ^ 2 -
      g⁻¹ ^ 2 * (1 + millsUpper (g * c - a) * g * c + a ^ 2 + millsUpper (g * c - a) * a) := by
    funext y
    simp only [truncG2, g, a]
  have hint1 : Integrable (fun y => truncG2 c (y, x) l) ν := by
    rw [e2]
    exact hi2.sub (integrable_const _)
  have hint2 : ∀ j, Integrable (fun y => truncG1 c (y, x) l j) ν := fun j => by
    rw [e1]
    exact (hi1.sub (integrable_const _)).mul_const _
  have hG1 : ∀ i, ∫ y, truncG1 c (y, x) l i ∂ν = 0 := fun i => by
    rw [e1, integral_mul_const, integral_sub hi1 (integrable_const _), hm]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [show a / g + g⁻¹ * millsUpper (g * c - a) - (a / g + millsUpper (g * c - a) / g) = 0 by
      ring, zero_mul]
  have hG2 : ∫ y, truncG2 c (y, x) l ∂ν = 0 := by
    rw [e2, integral_sub hi2 (integrable_const _), hs]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hvv]
    have hg := hl.ne'
    field_simp
    ring
  refine ⟨hG1, hG2, fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    have e : ∀ y, truncS c (y, x) l (Fin.last K) = -(g * truncG2 c (y, x) l) +
        Fin.init l ⬝ᵥ truncG1 c (y, x) l := fun y => by
      obtain ⟨-, f2, f3⟩ := trunc_score_eq_g (w := (y, x)) c hl
      rw [← f3]
      linarith
    simp only [e]
    have i3 : Integrable (fun y => -(g * truncG2 c (y, x) l)) ν := (hint1.const_mul g).neg
    have i4 : Integrable (fun y => Fin.init l ⬝ᵥ truncG1 c (y, x) l) ν := by
      simp only [dotProduct]
      exact integrable_finsetSum _ fun j _ => (hint2 j).const_mul _
    rw [integral_add i3 i4, integral_neg, integral_const_mul, hG2]
    simp only [dotProduct]
    rw [integral_finsetSum _ fun j _ => (hint2 j).const_mul _]
    simp [integral_const_mul, hG1]
  | cast j =>
    have e : ∀ y, truncS c (y, x) l (Fin.castSucc j) = g * truncG1 c (y, x) l j := fun y =>
      (trunc_score_eq_g (w := (y, x)) c hl).1 j
    simp only [e, integral_const_mul, hG1, mul_zero]

/-! ### Recovering the original parameters -/

/-- The inverse reparameterisation `(δ', γ)' ↦ (β', σ²)' = (δ'/γ, 1/γ²)'`, stacked in
`ℝ^(K+1)` (Ch 7's `nrTauInv` flattened). -/
noncomputable def truncTauFlat {K : ℕ} (l : Fin (K + 1) → ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc (fun i => l (Fin.castSucc i) / l (Fin.last K)) (1 / l (Fin.last K) ^ 2)

/-- Hayashi, (8.2.18), p. 517: the Jacobian `J = [γ⁻¹I, −δ/γ²; 0', −2/γ³]` of the inverse
mapping, row by row. -/
noncomputable def truncJ {K : ℕ} (l : Fin (K + 1) → ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Fin.snoc (α := fun _ => Fin (K + 1) → ℝ)
    (fun i => (Fin.snoc ((l (Fin.last K))⁻¹ • Pi.single i 1)
      (-(l (Fin.castSucc i)) / l (Fin.last K) ^ 2) : Fin (K + 1) → ℝ))
    (Fin.snoc 0 (-2 / l (Fin.last K) ^ 3))

/-- **Hayashi, (8.2.18)**, p. 517: for `γ ≠ 0`, the inverse mapping `(δ, γ) ↦ (δ/γ, 1/γ²)` has
Jacobian `J` (each component `r` has Fréchet derivative `h ↦ (row r of J)'h`); the delta method
then gives `Avar(β̂, σ̂²) = J Avar(δ̂, γ̂) J'`. -/
theorem eq_8_2_18 {K : ℕ} {l : Fin (K + 1) → ℝ} (hl : l (Fin.last K) ≠ 0) (r : Fin (K + 1)) :
    HasFDerivAt (fun l => truncTauFlat l r) (logitL (truncJ l r)) l := by
  have he : truncE K ⬝ᵥ l ≠ 0 := by rw [trunc_e_dot]; exact hl
  induction r using Fin.lastCases with
  | last =>
    have hd : HasDerivAt (fun t : ℝ => 1 / t ^ 2) (-2 / (truncE K ⬝ᵥ l) ^ 3)
        (logitL (truncE K) l) := by
      have h := ((hasDerivAt_pow 2 (logitL (truncE K) l)).inv (pow_ne_zero 2 he))
      convert h using 1
      · funext t
        simp only [Pi.inv_apply, one_div]
      · rw [logitL_apply]
        field_simp
        ring
    have h := hd.comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    convert h using 1
    · funext l'
      simp only [truncTauFlat, Fin.snoc_last, Function.comp_apply, logitL_apply, trunc_e_dot]
    · ext h'
      simp only [truncJ, Fin.snoc_last, logitL_apply, trunc_snoc_dot,
        zero_dotProduct, zero_add, _root_.smul_apply, smul_eq_mul, trunc_e_dot]
  | cast i =>
    have hi : HasFDerivAt (fun l : Fin (K + 1) → ℝ => Pi.single (Fin.castSucc i) 1 ⬝ᵥ l)
        (logitL (Pi.single (Fin.castSucc i) 1)) l := (logitL _).hasFDerivAt
    have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹)
        ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹) • logitL (truncE K)) l :=
      (hasDerivAt_inv he).comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    have h := hi.mul hinv
    convert h using 1
    · funext l'
      simp only [truncTauFlat, Fin.snoc_castSucc, single_dotProduct, one_mul, trunc_e_dot,
        div_eq_mul_inv, Pi.mul_apply]
    · ext h'
      simp only [truncJ, Fin.snoc_castSucc, logitL_apply, trunc_snoc_dot,
        smul_dotProduct, single_dotProduct, one_mul, _root_.add_apply, _root_.smul_apply,
        smul_eq_mul, trunc_e_dot, Fin.init]
      field_simp
      ring

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Tobit model (Hayashi, §8.3, pp. 518–521)

The censored regression `y_t* = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)`, `y_t = max{y_t*, c}`.

* `eq_8_3_3`: (8.3.2) is `y = max{y*, c}`; `eq_8_3_5`: `Prob(y* ≤ c | x) = Φ((c − x'β₀)/σ₀)`.
* `tobitDens`, `eq_8_3_6`: the density of `y` is `σ⁻¹φ((y − x'β)/σ)` on `(c, ∞)` and a mass
  `Φ((c − x'β)/σ)` at `c`, i.e. `tobitDens` is the density of the law of `max{y*, c}` with respect
  to Lebesgue measure on `(c, ∞)` plus a unit atom at `c`; `eq_8_3_7`: `D = 1` iff `y = c`.
* `eq_8_3_8`, `eq_8_3_9`: the log likelihood and the split of `Qₙ` into nonlimit and limit
  observations; `eq_8_3_10`: the reparameterisation `δ = β/σ`, `γ = 1/σ`.
* `tobit_concave` (p. 520, Olsen 1978): the reparameterised log likelihood is concave in `(δ, γ)`
  on `γ > 0` (Ch 7's `nr_logFt_concave` and F3's `mills_logCdf_strictConcaveOn`).
* `eq_8_3_11`, `eq_8_3_12`: the score and Hessian as Fréchet derivatives;
  `tobit_quad` gives the quadratic form of the Hessian.

Not formalised: the consistency and asymptotic normality of Tobit ML, which Hayashi does not
verify (p. 520, citing Amemiya 1973 for fixed bounded regressors).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory Metric NNReal
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators
open scoped ENNReal

/-- **Hayashi, (8.3.2)–(8.3.3)**, p. 518: `y = y*` if `y* > c` and `y = c` if `y* ≤ c`, i.e.
`y = max{y*, c}`. -/
theorem eq_8_3_3 (ys c : ℝ) : (if c < ys then ys else c) = max ys c := by
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

/-- **Hayashi, (8.3.5)**, p. 519: `Prob(y* ≤ c | x) = Φ((c − x'β₀)/σ₀)` for
`y* | x ~ N(x'β₀, σ₀²)` (F3 `tn_prob_Iic`). -/
theorem eq_8_3_5 {K : ℕ} (x β : Fin K → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    (gaussianReal (x ⬝ᵥ β) v).real (Set.Iic c) = normCDF ((c - x ⬝ᵥ β) / √(v : ℝ)) :=
  tn_prob_Iic _ hv c

/-- Hayashi, (8.3.6), p. 519: the Tobit density `[σ⁻¹φ((y − x'β)/σ)]^(1−D)[Φ((c − x'β)/σ)]^D`,
`D = 1` exactly when `y = c` (for `y ≥ c`), `θ = (β, σ²)`. -/
noncomputable def tobitDens {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  if c < w.1 then (√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)
  else normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2)

/-- **Hayashi, (8.3.7)**, p. 519: for `y = max{y*, c}`, the dummy `D = 1` iff `y = c` iff
`y* ≤ c`, and `D = 0` iff `y > c` iff `y* > c`. -/
theorem eq_8_3_7 (ys c : ℝ) : (¬ c < max ys c ↔ max ys c = c) ∧ (max ys c = c ↔ ys ≤ c) := by
  constructor
  · constructor
    · intro h
      exact le_antisymm (not_lt.1 h) (le_max_right _ _)
    · intro h
      rw [h]
      exact lt_irrefl c
  · exact max_eq_right_iff

/-- **Hayashi, (8.3.4)–(8.3.6)**, pp. 518–519: if `y* | x ~ N(x'β, σ²)`, then the law of
`y = max{y*, c}` has density `tobitDens` with respect to Lebesgue measure on `(c, ∞)` plus a unit
atom at `c`: for every nonnegative measurable `g`,
`E g(max{y*, c}) = ∫_{(c,∞)} σ⁻¹φ((y − x'β)/σ)g(y) dy + Φ((c − x'β)/σ)g(c)`. -/
theorem eq_8_3_6 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (max t c) ∂(gaussianReal (x ⬝ᵥ θ.1) θ.2.toNNReal) =
      ∫⁻ y, ENNReal.ofReal (tobitDens c (y, x) θ) * g y
        ∂(volume.restrict (Set.Ioi c) + Measure.dirac c) := by
  have hv : θ.2.toNNReal ≠ 0 := by simpa using hσ
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have hsq : √(θ.2.toNNReal : ℝ) = √θ.2 := by rw [Real.coe_toNNReal _ hσ.le]
  have hpdf : ∀ y, gaussianPDF (x ⬝ᵥ θ.1) θ.2.toNNReal y =
      ENNReal.ofReal ((√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2)) := fun y => by
    rw [gaussianPDF]
    congr 1
    have := (eq_8_2_9 (x ⬝ᵥ θ.1) y hs).2
    rwa [Real.sq_sqrt hσ.le] at this
  have hgm : Measurable fun t => g (max t c) := hg.comp (measurable_id.max measurable_const)
  rw [lintegral_add_measure, lintegral_dirac]
  simp only [tobitDens, lt_irrefl, ↓reduceIte]
  rw [← lintegral_add_compl (fun t => g (max t c)) (measurableSet_Iic (a := c)),
    Set.compl_Iic, add_comm]
  congr 1
  · rw [gaussianReal_of_var_ne_zero _ hv, restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hgm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : c < y := hy
    simp only [Pi.mul_apply, hpdf, max_eq_left hy'.le, hy', ↓reduceIte]
  · rw [setLIntegral_congr_fun measurableSet_Iic (fun t ht => by
      rw [max_eq_right (Set.mem_Iic.1 ht)]), setLIntegral_const, mul_comm]
    congr 1
    rw [← ofReal_measureReal, tn_prob_Iic _ hv c, hsq]

/-- The log of the normal part of the Tobit density is Ch 7's `nrLogF`:
`log[σ⁻¹φ((y − x'β)/σ)] = −½log(2π) − ½log σ² − (y − x'β)²/(2σ²)`. -/
theorem tobit_log_pdf {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log ((√θ.2)⁻¹ * normPDF ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2)) = nrLogF w θ := by
  have hs : 0 < √θ.2 := Real.sqrt_pos.2 hσ
  have h2π : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hsq : √θ.2 ^ 2 = θ.2 := Real.sq_sqrt hσ.le
  rw [Real.log_mul (inv_pos.2 hs).ne' (ncdf_pdf_pos _).ne', Real.log_inv, ncdf_pdf_eq,
    Real.log_mul (inv_pos.2 h2π).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.log_sqrt hσ.le, nrLogF, div_pow,
    hsq]
  ring

/-- Hayashi, (8.3.8), p. 519: the Tobit log likelihood
`(1 − D) log[σ⁻¹φ((y − x'β)/σ)] + D log Φ((c − x'β)/σ)`, the nonlimit part being Ch 7's
`nrLogF`. -/
noncomputable def tobitLogF {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  if c < w.1 then nrLogF w θ else Real.log (normCDF ((c - w.2 ⬝ᵥ θ.1) / √θ.2))

/-- **Hayashi, (8.3.8)**, p. 519: `log f(y | x; β, σ²)` of (8.3.6) is `tobitLogF`. -/
theorem eq_8_3_8 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log (tobitDens c w θ) = tobitLogF c w θ := by
  unfold tobitDens tobitLogF
  split_ifs
  · exact tobit_log_pdf w hσ
  · rfl

/-- **Hayashi, (8.3.9)**, p. 519: the Tobit average log likelihood splits into the nonlimit
observations (`y_t > c`) and the limit observations (`y_t = c`). -/
theorem eq_8_3_9 {K : ℕ} (c : ℝ) (y : ℕ → ℝ) (x : ℕ → Fin K → ℝ) (n : ℕ)
    (θ : (Fin K → ℝ) × ℝ) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, tobitLogF c (y t, x t) θ =
      (n : ℝ)⁻¹ * ∑ t ∈ (Finset.range n).filter (fun t => c < y t), nrLogF (y t, x t) θ +
        (n : ℝ)⁻¹ * ∑ t ∈ (Finset.range n).filter (fun t => ¬ c < y t),
          Real.log (normCDF ((c - x t ⬝ᵥ θ.1) / √θ.2)) := by
  rw [← mul_add]
  congr 1
  simp only [tobitLogF]
  exact Finset.sum_ite _ _

/-- Hayashi, (8.3.10), p. 519: the reparameterised Tobit log likelihood
`(1 − D){−½log(2π) + log γ − ½(γy − x'δ)²} + D log Φ(γc − x'δ)`. -/
noncomputable def tobitLogFt {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  if c < w.1 then nrLogFt w l else Real.log (normCDF (l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l))

/-- **Hayashi, (8.3.10)**, p. 519: with `β = δ/γ`, `σ² = 1/γ²`, the log likelihood (8.3.8) at
`(β, σ²)` is (8.3.10) at `(δ, γ)` for `γ > 0`. -/
theorem eq_8_3_10 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) : tobitLogF c w (nrTauInv l) = tobitLogFt c w l := by
  unfold tobitLogF tobitLogFt
  split_ifs
  · exact eq_7_2_7 w hl
  · have hs : √(nrTauInv l).2 = 1 / l (Fin.last K) := by
      simp only [nrTauInv]
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl.le, one_div]
    have e : w.2 ⬝ᵥ (nrTauInv l).1 = (w.2 ⬝ᵥ Fin.init l) / l (Fin.last K) := by
      simp only [nrTauInv, dotProduct, Fin.init]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, e]
    congr 2
    have := hl.ne'
    field_simp

/-- **Hayashi, p. 520 (Olsen 1978)**: the reparameterised Tobit log likelihood (8.3.10) is
concave in `(δ, γ)` on `γ > 0`: for `y > c` it is the concave normal-regression log likelihood
(Example 7.7, Ch 7's `nr_logFt_concave`); for `y = c` it is `log Φ` (concave, Example 7.6, F3's
`mills_logCdf_strictConcaveOn`) of the linear function `γc − x'δ`. -/
theorem tobit_concave {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) :
    ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} (tobitLogFt c w) := by
  have hΛ : Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear
  by_cases h : c < w.1
  · exact (nr_logFt_concave w).congr fun l _ => by simp only [tobitLogFt, h, ↓reduceIte]
  · refine ⟨hΛ, fun a _ b _ s t hs ht hst => ?_⟩
    have hc := mills_logCdf_strictConcaveOn.concaveOn.2 (Set.mem_univ
      (a (Fin.last K) * c - w.2 ⬝ᵥ Fin.init a)) (Set.mem_univ
      (b (Fin.last K) * c - w.2 ⬝ᵥ Fin.init b)) hs ht hst
    simp only [tobitLogFt, h, ↓reduceIte, smul_eq_mul] at hc ⊢
    have e : (s • a + t • b) (Fin.last K) * c - w.2 ⬝ᵥ Fin.init (s • a + t • b) =
        s * (a (Fin.last K) * c - w.2 ⬝ᵥ Fin.init a) +
          t * (b (Fin.last K) * c - w.2 ⬝ᵥ Fin.init b) := by
      rw [show Fin.init (s • a + t • b) = s • Fin.init a + t • Fin.init b from rfl,
        dotProduct_add, dotProduct_smul, dotProduct_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hc

/-! ### Score and Hessian -/

/-- `λ(t) = φ(−t)/Φ(−t)`: the derivative of `log Φ(−t)` is `−λ(t)`. -/
theorem tobit_hasDerivAt_logcdf (t : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF (-s))) (-millsUpper t) t := by
  have h := (mills_hasDerivAt_logCdf (-t)).comp t (hasDerivAt_neg t)
  convert h using 1
  · rfl
  · rw [ncdf_millsUpper_eq]
    ring

/-- Hayashi, (8.3.11), p. 520: the Tobit score, `s = (1 − D)[−(u'λ)u + γ⁻¹e] + D·λ(−v)(−x', c)'`
with `v = γc − x'δ = −k'λ`, `u = (x', −y)'`, `e = (0', 1)'`, `k = (x', −c)'`. -/
noncomputable def tobitS {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Fin (K + 1) → ℝ :=
  if c < w.1 then (-(truncU w ⬝ᵥ l)) • truncU w + (l (Fin.last K))⁻¹ • truncE K
  else (-millsUpper (truncK c w.2 ⬝ᵥ l)) • truncK c w.2

/-- **Hayashi, (8.3.11)**, p. 520: for `γ > 0`, `λ ↦ log f̃(y | x; λ)` has Fréchet derivative
`h ↦ s(w; λ)'h`; for a limit observation `s = λ(−v)(−x', c)'`, `λ(−v) = φ(v)/Φ(v)`. -/
theorem eq_8_3_11 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    HasFDerivAt (tobitLogFt c w) (logitL (tobitS c w l)) l ∧
      (¬ c < w.1 → tobitS c w l = millsUpper (-(l (Fin.last K) * c - w.2 ⬝ᵥ Fin.init l)) •
        (Fin.snoc (-w.2) c : Fin (K + 1) → ℝ)) := by
  refine ⟨?_, fun h => ?_⟩
  · by_cases h : c < w.1
    · have hlog : HasFDerivAt (fun l => Real.log (truncE K ⬝ᵥ l))
          ((truncE K ⬝ᵥ l)⁻¹ • logitL (truncE K)) l :=
        (Real.hasDerivAt_log (by rw [trunc_e_dot]; exact hl.ne')).comp_hasFDerivAt l
          (logitL (truncE K)).hasFDerivAt
      have hq : HasFDerivAt (fun l => -(1 / 2) * (truncU w ⬝ᵥ l) ^ 2)
          ((-(truncU w ⬝ᵥ l)) • logitL (truncU w)) l := by
        have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ 2) (-(truncU w ⬝ᵥ l))
            (logitL (truncU w) l) := by
          convert ((hasDerivAt_pow 2 (logitL (truncU w) l)).const_mul (-(1 / 2))) using 1
          rw [logitL_apply]
          ring
        exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
      have hh := (hlog.const_add (-(1 / 2) * Real.log (2 * Real.pi))).add hq
      convert hh using 1
      · funext l'
        simp only [tobitLogFt, h, ↓reduceIte, Pi.add_apply, nrLogFt, trunc_e_dot, trunc_u_dot,
          neg_sq]
        ring
      · ext h'
        simp only [tobitS, h, ↓reduceIte, logitL_apply, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, add_dotProduct, smul_dotProduct, trunc_e_dot]
        ring
    · have hd := (tobit_hasDerivAt_logcdf (logitL (truncK c w.2) l)).comp_hasFDerivAt l
        (logitL (truncK c w.2)).hasFDerivAt
      convert hd using 1
      · funext l'
        simp only [tobitLogFt, h, ↓reduceIte, Function.comp_apply, logitL_apply, trunc_k_dot]
      · ext h'
        simp only [tobitS, h, ↓reduceIte, logitL_apply, _root_.smul_apply, smul_eq_mul,
          smul_dotProduct]
  · simp only [tobitS, h, ↓reduceIte]
    rw [trunc_k_dot, neg_neg]
    ext i
    induction i using Fin.lastCases with
    | last => simp [truncK]
    | cast j => simp [truncK]

/-- Hayashi, (8.3.12), p. 520: the Tobit Hessian,
`H = −(1 − D)[uu' + γ⁻²ee'] − D·λ(−v)[λ(−v) + v]kk'`, `v = −k'λ`. -/
noncomputable def tobitH {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  if c < w.1 then
    -vecMulVec (truncU w) (truncU w) - ((l (Fin.last K))⁻¹ ^ 2) • vecMulVec (truncE K) (truncE K)
  else -(millsUpper (truncK c w.2 ⬝ᵥ l) * (millsUpper (truncK c w.2 ⬝ᵥ l) -
    truncK c w.2 ⬝ᵥ l)) • vecMulVec (truncK c w.2) (truncK c w.2)

/-- **Hayashi, (8.3.12)**, p. 520: for `γ > 0`, each score element has Fréchet derivative
`h ↦ (row i of H)'h`. -/
theorem eq_8_3_12 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) (i : Fin (K + 1)) :
    HasFDerivAt (fun l => tobitS c w l i) (logitL (tobitH c w l i)) l := by
  by_cases h : c < w.1
  · have hq : HasFDerivAt (fun l => -(truncU w ⬝ᵥ l) * truncU w i)
        ((-(truncU w i)) • logitL (truncU w)) l := by
      have hd : HasDerivAt (fun t : ℝ => -t * truncU w i) (-(truncU w i))
          (logitL (truncU w) l) := by
        simpa using ((hasDerivAt_id (logitL (truncU w) l)).neg.mul_const (truncU w i))
      exact hd.comp_hasFDerivAt l (logitL (truncU w)).hasFDerivAt
    have hinv : HasFDerivAt (fun l => (truncE K ⬝ᵥ l)⁻¹ * truncE K i)
        ((-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • logitL (truncE K)) l :=
      ((hasDerivAt_inv (by rw [trunc_e_dot]; exact hl.ne')).mul_const
        (truncE K i)).comp_hasFDerivAt l (logitL (truncE K)).hasFDerivAt
    have hrow : tobitH c w l i = (-(truncU w i)) • truncU w +
        (-((truncE K ⬝ᵥ l) ^ 2)⁻¹ * truncE K i) • truncE K := by
      ext j
      simp only [tobitH, h, ↓reduceIte, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
      ring
    have hh := hq.add hinv
    convert hh using 1
    · funext l'
      simp only [tobitS, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, trunc_e_dot]
    · rw [hrow]
      ext h'
      simp only [logitL_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, add_dotProduct,
        smul_dotProduct]
  · have hd : HasDerivAt (fun t : ℝ => -millsUpper t * truncK c w.2 i)
        (-(millsUpper (logitL (truncK c w.2) l) * (millsUpper (logitL (truncK c w.2) l) -
          logitL (truncK c w.2) l)) * truncK c w.2 i) (logitL (truncK c w.2) l) :=
      (mills_hasDerivAt_upper _).neg.mul_const _
    have hh := hd.comp_hasFDerivAt l (logitL (truncK c w.2)).hasFDerivAt
    convert hh using 1
    · funext l'
      simp only [tobitS, h, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        logitL_apply]
    · ext h'
      simp only [tobitH, h, ↓reduceIte, logitL_apply, _root_.smul_apply, smul_eq_mul,
        Matrix.smul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [neg_mul]
      ring

/-- The quadratic form of the Tobit Hessian: for a nonlimit observation
`h'Hh = −(u'h)² − γ⁻²(e'h)²`, for a limit observation `h'Hh = −λ(−v)[λ(−v) + v](k'h)²`. -/
theorem tobit_quad {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (tobitH c w l *ᵥ h) = if c < w.1 then
      -(truncU w ⬝ᵥ h) ^ 2 - (l (Fin.last K))⁻¹ ^ 2 * (truncE K ⬝ᵥ h) ^ 2
    else -(millsUpper (truncK c w.2 ⬝ᵥ l) * (millsUpper (truncK c w.2 ⬝ᵥ l) -
      truncK c w.2 ⬝ᵥ l)) * (truncK c w.2 ⬝ᵥ h) ^ 2 := by
  unfold tobitH
  split_ifs
  · simp only [sub_mulVec, neg_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub,
      dotProduct_neg, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    rw [dotProduct_comm h (truncU w), dotProduct_comm h (truncE K)]
    ring
  · simp only [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, smul_eq_mul]
    rw [dotProduct_comm h (truncK c w.2)]
    ring

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian multivariate regression (Hayashi, §8.4, pp. 521–526)

The model `y_t = Π₀'x_t + v_t` (`M` equations, `K` common regressors), `v_t | x_t ~ N(0, Ω₀)`,
in data-matrix form: `Y` (`n × M`, rows `y_t'`), `X` (`n × K`, rows `x_t'`), `Π` (`K × M`), so
that row `t` of `Y − XΠ` is `(y_t − Π'x_t)'`.

* `eq_8_4_5`: the GMM/OLS estimator `Π̂ = (Σx_tx_t')⁻¹Σx_ty_t'`, column by column OLS.
* `mvrLogF`, `eq_8_4_6_7`: the Gaussian log density; `eq_8_4_8`, `eq_8_4_9` (Review Question
  8.4.1), `eq_8_4_11`: the objective in trace form `Qₙ = −(M/2)log(2π) + ½log|Ω⁻¹| −
  ½tr[Ω⁻¹Ω̂(Π)]`, `Ω̂(Π) = (1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'` ((8.4.10)).
* `mvr_logdet_trace` (p. 524, "An Inequality Involving Trace and Determinant"): for `A, B > 0`,
  `log|A| − tr(AB)` is maximised **uniquely** by `A = B⁻¹` (the maximum value is F1's
  `calc_logdet_trace_max`; uniqueness is new here, via `mvr_eq_one_of_logdet_trace`).
* `mvr_det_add_strict`: `|A + B| ≥ |A|` for `A > 0`, `B ≥ 0` (F1 `loewner_det_mono`), with equality
  only if `B = 0`.
* `eq_8_4_12_step1`, `eq_8_4_13`: for fixed `Π`, `Qₙ(Π, ·)` is uniquely maximised at `Ω̂(Π)`;
  the concentrated log likelihood is `−(M/2)log(2π) − ½log|Ω̂(Π)| − M/2`.
* `mvr_omegaHat_decomp`, `eq_8_4_14`: `Ω̂(Π) = Ω̂(Π̂) + (Π̂ − Π)'(X'X/n)(Π̂ − Π)`, so `|Ω̂(Π)|` is
  minimised by `Π̂` (Analytical Exercise 1), uniquely when `X'X` is nonsingular.
* `mvr_ml_eq_ols` (pp. 524–525): ML = OLS, `(Π̂, Ω̂(Π̂))` is the unique maximiser of `Qₙ` over
  `{(Π, Ω) : Ω symmetric positive definite}`; `mvr_ml_eq_ols_instance`: non-vacuity.

The Gaussian density (8.4.6) is the formula as printed (Mathlib has the multivariate Gaussian law
but not its Lebesgue density); see corrections.
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-! ### The likelihood -/

omit [Fintype M] [DecidableEq M] in
/-- **Hayashi, (8.4.4)–(8.4.5)**, p. 522: the GMM (OLS) estimator
`Π̂ = ((1/n)Σx_tx_t')⁻¹((1/n)Σx_ty_t') = (X'X)⁻¹X'Y`; its column `m` is the OLS coefficient
`π̂_m = (X'X)⁻¹X'y_m` of equation `m`. -/
theorem eq_8_4_5 {n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) K ℝ) (Y : Matrix (Fin n) M ℝ)
    (hX : (Xᵀ * X).det ≠ 0) :
    ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹ * ((n : ℝ)⁻¹ • (Xᵀ * Y)) = (Xᵀ * X)⁻¹ * (Xᵀ * Y) ∧
      ∀ m, ((Xᵀ * X)⁻¹ * (Xᵀ * Y)).col m = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y.col m) := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  refine ⟨?_, fun m => ?_⟩
  · have h := Matrix.inv_smul' (Xᵀ * X) (Units.mk0 ((n : ℝ)⁻¹) hn') (isUnit_iff_ne_zero.2 hX)
    simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv] at h
    rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), one_smul]
  · ext k
    simp [col, mulVec, dotProduct, Matrix.mul_apply]

/-- Hayashi, (8.4.10), p. 523:
`Ω̂(Π) = (1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)' = (1/n)(Y − XΠ)'(Y − XΠ)`. -/
noncomputable def mvrOmegaHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) : Matrix M M ℝ :=
  (n : ℝ)⁻¹ • ((Y - X * Pm)ᵀ * (Y - X * Pm))

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- Row `t` of `Y − XΠ` is `y_t − Π'x_t`. -/
theorem mvr_resid_row {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (t : Fin n) : (Y - X * Pm) t = Y t - Pmᵀ *ᵥ X t := by
  ext m
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.4.10)**, p. 523: entry by entry,
`Ω̂(Π)ᵢⱼ = (1/n)Σ_t (y_t − Π'x_t)ᵢ(y_t − Π'x_t)ⱼ`. -/
theorem eq_8_4_10 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (i j : M) :
    mvrOmegaHat Y X Pm i j =
      (n : ℝ)⁻¹ * ∑ t, (Y t - Pmᵀ *ᵥ X t) i * (Y t - Pmᵀ *ᵥ X t) j := by
  simp only [mvrOmegaHat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mvr_resid_row]

/-- Hayashi, (8.4.6), p. 523: the `N(Π'x, Ω)` density
`(2π)^{−M/2}|Ω|^{−1/2}exp[−½(y − Π'x)'Ω⁻¹(y − Π'x)]`. -/
noncomputable def mvrDens (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card M : ℝ) / 2) * Om.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2) * ((y - Pmᵀ *ᵥ x) ⬝ᵥ (Om⁻¹ *ᵥ (y - Pmᵀ *ᵥ x))))

/-- Hayashi, (8.4.7), p. 523: the log conditional likelihood for observation `t`,
`−(M/2)log(2π) + ½log(|Ω⁻¹|) − ½(y − Π'x)'Ω⁻¹(y − Π'x)`. -/
noncomputable def mvrLogF (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2) * Real.log Om⁻¹.det -
    (1 / 2) * ((y - Pmᵀ *ᵥ x) ⬝ᵥ (Om⁻¹ *ᵥ (y - Pmᵀ *ᵥ x)))

omit [DecidableEq K] in
/-- **Hayashi, (8.4.6)–(8.4.7)**, p. 523: for `Ω > 0` the log of the density (8.4.6) is (8.4.7),
using `−log|Ω| = log|Ω⁻¹|`. -/
theorem eq_8_4_6_7 (y : M → ℝ) (x : K → ℝ) (Pm : Matrix K M ℝ) {Om : Matrix M M ℝ}
    (hOm : Om.PosDef) : Real.log (mvrDens y x Pm Om) = mvrLogF y x Pm Om ∧
      -Real.log Om.det = Real.log Om⁻¹.det := by
  have hd := hOm.det_pos
  have hinv : Real.log Om⁻¹.det = -Real.log Om.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  refine ⟨?_, hinv.symm⟩
  rw [mvrDens, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hd, Real.log_exp, mvrLogF, hinv]
  ring

/-- Hayashi, (8.4.8), p. 523: the objective `Qₙ(Π, Ω) = (1/n)Σ_t log f(y_t | x_t; Π, Ω)`. -/
noncomputable def mvrQ {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, mvrLogF (Y t) (X t) Pm Om

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.4.9)** (Review Question 8.4.1, pp. 525–526):
`(1/(2n))Σ(y_t − Π'x_t)'Ω⁻¹(y_t − Π'x_t) = ½tr[Ω⁻¹Ω̂(Π)]` (scalar = its trace,
`tr(AB) = tr(BA)`). -/
theorem eq_8_4_9 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ) (Pm : Matrix K M ℝ)
    (A : Matrix M M ℝ) :
    (2 * n : ℝ)⁻¹ * ∑ t, (Y t - Pmᵀ *ᵥ X t) ⬝ᵥ (A *ᵥ (Y t - Pmᵀ *ᵥ X t)) =
      (1 / 2) * (A * mvrOmegaHat Y X Pm).trace := by
  set V := Y - X * Pm
  have hv : ∀ t, Y t - Pmᵀ *ᵥ X t = V t := fun t => (mvr_resid_row Y X Pm t).symm
  simp only [hv]
  have hR : (A * mvrOmegaHat Y X Pm).trace =
      (n : ℝ)⁻¹ * ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
    rw [mvrOmegaHat, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [trace, diag, Matrix.mul_apply, transpose_apply, V]
  have hL : ∑ t, V t ⬝ᵥ (A *ᵥ V t) = ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
    calc ∑ t, V t ⬝ᵥ (A *ᵥ V t) = ∑ t, ∑ i, ∑ j, V t i * (A i j * V t j) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ = ∑ i, ∑ t, ∑ j, V t i * (A i j * V t j) := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ t, V t i * (A i j * V t j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, A i j * ∑ t, V t j * V t i := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun t _ => by ring
  rw [hR, hL, mul_inv]
  ring

omit [DecidableEq K] in
/-- **Hayashi, (8.4.11)**, p. 523: `Qₙ(Π, Ω) = −(M/2)log(2π) + ½log(|Ω⁻¹|) − ½tr[Ω⁻¹Ω̂(Π)]`. -/
theorem eq_8_4_11 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ) :
    mvrQ Y X Pm Om = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) +
      (1 / 2) * Real.log Om⁻¹.det - (1 / 2) * (Om⁻¹ * mvrOmegaHat Y X Pm).trace := by
  rw [← eq_8_4_9, mvrQ]
  simp only [mvrLogF, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ### The trace–determinant inequality -/

/-- A positive definite `C` with `log|C| − tr C = −card` is the identity (all eigenvalues equal
one, since `log λ ≤ λ − 1` with equality only at `λ = 1`). -/
theorem mvr_eq_one_of_logdet_trace {C : Matrix M M ℝ} (hC : C.PosDef)
    (h : Real.log C.det - C.trace = -(Fintype.card M : ℝ)) : C = 1 := by
  have hH := hC.isHermitian
  rw [hH.det_eq_prod_eigenvalues, hH.trace_eq_sum_eigenvalues] at h
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [Real.log_prod (fun i _ => (hC.eigenvalues_pos i).ne'), ← Finset.sum_sub_distrib] at h
  have hle : ∀ i ∈ Finset.univ, Real.log (hH.eigenvalues i) - hH.eigenvalues i ≤ -1 :=
    fun i _ => by linarith [Real.log_le_sub_one_of_pos (hC.eigenvalues_pos i)]
  have hsum : ∑ i, (Real.log (hH.eigenvalues i) - hH.eigenvalues i) = ∑ _i : M, (-1 : ℝ) := by
    rw [h]
    simp
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  have h1 : ∀ i, hH.eigenvalues i = 1 := fun i => by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (hC.eigenvalues_pos i) hne
    linarith [heq i (Finset.mem_univ i)]
  have hdiag : diagonal hH.eigenvalues = 1 := by
    rw [show hH.eigenvalues = fun _ => (1 : ℝ) from funext h1]
    exact diagonal_one
  rw [(theorem_A_3 hH).1, hdiag, Matrix.mul_one]
  exact (eigen_H_orthonormal hH).2

/-- **Hayashi, p. 524** ("An Inequality Involving Trace and Determinant"; Johansen's Lemma A.6,
Magnus–Neudecker): for symmetric positive definite `A` and `B`,
`f(A) = log(|A|) − tr(AB)` is maximised uniquely by `A = B⁻¹`. The maximal value
`−log|B| − M` is F1's `calc_logdet_trace_max`; uniqueness is new here. -/
theorem mvr_logdet_trace {B : Matrix M M ℝ} (hB : B.PosDef) :
    IsGreatest {v | ∃ A : Matrix M M ℝ, A.PosDef ∧ v = Real.log A.det - (A * B).trace}
        (Real.log B⁻¹.det - (B⁻¹ * B).trace) ∧
      ∀ A : Matrix M M ℝ, A.PosDef →
        Real.log A.det - (A * B).trace = Real.log B⁻¹.det - (B⁻¹ * B).trace → A = B⁻¹ := by
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  have hval : Real.log B⁻¹.det - (B⁻¹ * B).trace = -Real.log B.det - Fintype.card M := by
    rw [nonsing_inv_mul B hBu, trace_one, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  rw [hval]
  refine ⟨calc_logdet_trace_max hB, fun A hA hA' => ?_⟩
  have hBh := hB.isHermitian
  set S := psdSqrt hBh with hS
  have hSt : Sᵀ = S := loewner_sqrt_transpose hBh
  have hSS : S * S = B := loewner_sqrt_mul_self hB.posSemidef
  have hSdet : S.det ≠ 0 := loewner_sqrt_det_ne_zero hB
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hSdet
  have hC : (S * A * S).PosDef := by
    have := hA.conjTranspose_mul_mul_same (B := S) ?_
    · rwa [conjTranspose_eq_transpose_of_trivial, hSt] at this
    · exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hSu)
  have htr : (A * B).trace = (S * A * S).trace := by
    rw [← hSS, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  have hdet : (S * A * S).det = A.det * B.det := by
    rw [det_mul, det_mul, ← hSS, det_mul]
    ring
  have hlog : Real.log (S * A * S).det = Real.log A.det + Real.log B.det := by
    rw [hdet, Real.log_mul hA.det_pos.ne' hB.det_pos.ne']
  have h1 : S * A * S = 1 := mvr_eq_one_of_logdet_trace hC (by rw [hlog, ← htr]; linarith)
  have hA1 : A = S⁻¹ * S⁻¹ := by
    calc A = S⁻¹ * (S * A * S) * S⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul,
            Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.mul_one]
      _ = S⁻¹ * S⁻¹ := by rw [h1, Matrix.mul_one]
  rw [hA1, ← hSS, Matrix.mul_inv_rev]

/-- Hayashi, Analytical Exercise 1, p. 552 ("Let `A` and `B` be two positive semidefinite
matrices of the same size. Then `|A + B| ≥ |A|`"), from F1's `loewner_det_mono` for `A > 0`, and
`|A| = 0 ≤ |A + B|` otherwise. -/
theorem mvr_det_add_le {A B : Matrix M M ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  by_cases hApd : A.PosDef
  · exact loewner_det_mono hApd (by rwa [add_sub_cancel_left])
  · have h0 : A.det = 0 := by
      by_contra h
      exact hApd (hA.posDef_iff_det_ne_zero.2 h)
    rw [h0]
    exact (hA.add hB).det_nonneg

/-- The strict form used in Analytical Exercise 3(c), p. 554: for `A > 0` and `B ≥ 0`,
`|A + B| = |A|` only if `B = 0`. -/
theorem mvr_det_add_strict {A B : Matrix M M ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (h : (A + B).det = A.det) : B = 0 := by
  have hAh := hA.isHermitian
  set S := psdSqrt hAh with hS
  have hSt : Sᵀ = S := loewner_sqrt_transpose hAh
  have hSS : S * S = A := loewner_sqrt_mul_self hA.posSemidef
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr (loewner_sqrt_det_ne_zero hA)
  set G := S⁻¹ * B * S⁻¹ with hG
  have hGpsd : G.PosSemidef := by
    have := hB.conjTranspose_mul_mul_same S⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hSt] at this
  have hAB : A + B = S * (1 + G) * S := by
    rw [hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ hSu, Matrix.mul_one]
  have hdet1 : (1 + G).det = 1 := by
    have hA' : (S * S).det ≠ 0 := by rw [hSS]; exact hA.det_pos.ne'
    rw [hAB, det_mul, det_mul, ← hSS, det_mul] at h
    have : S.det * S.det ≠ 0 := by rwa [← det_mul]
    have h' : (1 + G).det * (S.det * S.det) = 1 * (S.det * S.det) := by linear_combination h
    exact mul_right_cancel₀ this h'
  have hGh := hGpsd.isHermitian
  obtain ⟨hdec, -⟩ := theorem_A_3 hGh
  obtain ⟨hHH, hHH'⟩ := eigen_H_orthonormal hGh
  set H := eigenH hGh
  have h1G : 1 + G = H * diagonal (fun i => 1 + hGh.eigenvalues i) * Hᵀ := by
    conv_lhs => rw [hdec, ← hHH']
    rw [show diagonal (fun i => 1 + hGh.eigenvalues i) = 1 + diagonal hGh.eigenvalues by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij, one_apply]]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  have hprod : ∏ i, (1 + hGh.eigenvalues i) = 1 := by
    rw [h1G, det_mul, det_mul, det_diagonal] at hdet1
    have hH1 : H.det * Hᵀ.det = 1 := by rw [← det_mul, hHH', det_one]
    linear_combination hdet1 - (∏ i, (1 + hGh.eigenvalues i)) * hH1
  have hpos : ∀ i, 0 < 1 + hGh.eigenvalues i := fun i => by
    linarith [hGpsd.eigenvalues_nonneg i]
  have hlog : ∑ i, Real.log (1 + hGh.eigenvalues i) = 0 := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), hprod, Real.log_one]
  have hz : ∀ i, hGh.eigenvalues i = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Real.log_nonneg (by linarith [hGpsd.eigenvalues_nonneg i]))).1 hlog i (Finset.mem_univ i)
    have := Real.eq_one_of_pos_of_log_eq_zero (hpos i) h0
    linarith
  have hG0 : G = 0 := by
    rw [hdec, show hGh.eigenvalues = fun _ => 0 from funext hz, diagonal_zero, Matrix.mul_zero,
      Matrix.zero_mul]
  calc B = S * G * S := by
        rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.one_mul,
          Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.mul_one]
    _ = 0 := by rw [hG0, Matrix.mul_zero, Matrix.zero_mul]

/-- Hayashi, Analytical Exercise 3(c), p. 554 (needed hypothesis): the strict form of
`|A + B| ≥ |A|` (equality only if `B = 0`) requires `A` positive definite; for positive
semidefinite `A = B = diag(1, 0)`, `|A + B| = |A| = 0` with `B ≠ 0`. -/
theorem mvr_det_add_strict_needs_posDef :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef ∧ B.PosSemidef ∧ B ≠ 0 ∧
      (A + B).det = A.det := by
  refine ⟨diagonal ![1, 0], diagonal ![1, 0],
    PosSemidef.diagonal fun i => by fin_cases i <;> simp,
    PosSemidef.diagonal fun i => by fin_cases i <;> simp, fun h => ?_, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp at this
  · rw [diagonal_add, det_diagonal, det_diagonal]
    simp [Fin.prod_univ_two]

/-! ### Maximising the likelihood: ML = OLS -/

/-- The OLS (GMM) estimator `Π̂ = (X'X)⁻¹X'Y` of (8.4.5). -/
noncomputable def mvrPiHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ) :
    Matrix K M ℝ :=
  (Xᵀ * X)⁻¹ * (Xᵀ * Y)

omit [Fintype M] [DecidableEq M] in
/-- The normal equations `X'(Y − XΠ̂) = 0` (`Σx_tv̂_t' = 0`). -/
theorem mvr_normal_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) : Xᵀ * (Y - X * mvrPiHat Y X) = 0 := by
  rw [Matrix.mul_sub, mvrPiHat, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hX), Matrix.one_mul, sub_self]

omit [Fintype M] [DecidableEq M] in
/-- Hayashi, Analytical Exercise 1, p. 551 ("add and subtract"): with `v̂_t = y_t − Π̂'x_t`,
`Ω̂(Π) = Ω̂(Π̂) + (Π̂ − Π)'(X'X/n)(Π̂ − Π)`. -/
theorem mvr_omegaHat_decomp {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    mvrOmegaHat Y X Pm = mvrOmegaHat Y X (mvrPiHat Y X) +
      (n : ℝ)⁻¹ • ((mvrPiHat Y X - Pm)ᵀ * (Xᵀ * X) * (mvrPiHat Y X - Pm)) := by
  set V := Y - X * mvrPiHat Y X
  set D := mvrPiHat Y X - Pm
  have hN : Xᵀ * V = 0 := mvr_normal_eq Y X hX
  have hN' : Vᵀ * X = 0 := by rw [← transpose_transpose X, ← transpose_mul, hN, transpose_zero]
  have e : Y - X * Pm = V + X * D := by
    simp only [V, D, Matrix.mul_sub]
    abel
  rw [mvrOmegaHat, mvrOmegaHat, e, ← smul_add]
  congr 1
  rw [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc Vᵀ, hN', Matrix.zero_mul, Matrix.mul_assoc Dᵀ Xᵀ V, hN, Matrix.mul_zero]
  simp only [V, zero_add, add_zero, Matrix.mul_assoc]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `Ω̂(Π)` is positive semidefinite (a Gram matrix). -/
theorem mvr_omegaHat_psd [Finite M] {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) : (mvrOmegaHat Y X Pm).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (Y - X * Pm)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.smul (by positivity)

omit [DecidableEq K] in
/-- **Hayashi, (8.4.12)**, Step 1, p. 524: for fixed `Π` with `Ω̂(Π)` positive definite, the
objective `Qₙ(Π, Ω)` (over symmetric positive definite `Ω`) is maximised uniquely by
`Ω = Ω̂(Π)` (`mvr_logdet_trace` with `A = Ω⁻¹`, `B = Ω̂(Π)`). -/
theorem eq_8_4_12_step1 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (hB : (mvrOmegaHat Y X Pm).PosDef) {Om : Matrix M M ℝ}
    (hOm : Om.PosDef) :
    mvrQ Y X Pm Om ≤ mvrQ Y X Pm (mvrOmegaHat Y X Pm) ∧
      (mvrQ Y X Pm Om = mvrQ Y X Pm (mvrOmegaHat Y X Pm) → Om = mvrOmegaHat Y X Pm) := by
  obtain ⟨hmax, huniq⟩ := mvr_logdet_trace hB
  have hle := hmax.2 ⟨Om⁻¹, hOm.inv, rfl⟩
  rw [eq_8_4_11 hn, eq_8_4_11 hn]
  refine ⟨by linarith, fun he => ?_⟩
  have h1 : Om⁻¹ = (mvrOmegaHat Y X Pm)⁻¹ := huniq _ hOm.inv (by linarith)
  have hu1 : IsUnit Om.det := isUnit_iff_ne_zero.2 hOm.det_pos.ne'
  have hu2 : IsUnit (mvrOmegaHat Y X Pm).det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  rw [← nonsing_inv_nonsing_inv Om hu1, h1, nonsing_inv_nonsing_inv _ hu2]

omit [DecidableEq K] in
/-- **Hayashi, (8.4.13)**, p. 525: the concentrated log likelihood
`Qₙ*(Π) = Qₙ(Π, Ω̂(Π)) = −(M/2)log(2π) − ½log(|Ω̂(Π)|) − M/2`. -/
theorem eq_8_4_13 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (Pm : Matrix K M ℝ) (hB : (mvrOmegaHat Y X Pm).PosDef) :
    mvrQ Y X Pm (mvrOmegaHat Y X Pm) = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log (mvrOmegaHat Y X Pm).det - (Fintype.card M : ℝ) / 2 := by
  have hu : IsUnit (mvrOmegaHat Y X Pm).det := isUnit_iff_ne_zero.2 hB.det_pos.ne'
  rw [eq_8_4_11 hn, nonsing_inv_mul _ hu, trace_one, det_nonsing_inv, Ring.inverse_eq_inv',
    Real.log_inv]
  ring

/-- **Hayashi, (8.4.14)** and Analytical Exercise 1, pp. 525 and 551: `|Ω̂(Π)| ≥ |Ω̂(Π̂)|` for every
`Π`, so the OLS `Π̂` minimises `|Ω̂(Π)|`; when `Ω̂(Π̂)` is positive definite the minimiser is
unique. -/
theorem eq_8_4_14 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤ (mvrOmegaHat Y X Pm).det ∧
      ((mvrOmegaHat Y X (mvrPiHat Y X)).PosDef →
        (mvrOmegaHat Y X Pm).det = (mvrOmegaHat Y X (mvrPiHat Y X)).det →
        Pm = mvrPiHat Y X) := by
  set D := mvrPiHat Y X - Pm
  have hpsd : ((n : ℝ)⁻¹ • (Dᵀ * (Xᵀ * X) * D)).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (X * D)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ] at h
    rw [Matrix.mul_assoc]
    exact h.smul (by positivity)
  rw [mvr_omegaHat_decomp Y X hX Pm]
  refine ⟨mvr_det_add_le (mvr_omegaHat_psd Y X _) hpsd, fun hpd he => ?_⟩
  have h0 := mvr_det_add_strict hpd hpsd he
  by_cases hn : (n : ℝ)⁻¹ = 0
  · -- `n = 0`: then `X'X` is the zero `K × K` matrix, nonsingular only if `K` is empty
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    have hK : IsEmpty K := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨k⟩ := hne
      apply hX
      have hz : Xᵀ * X = 0 := by ext i j; simp [Matrix.mul_apply]
      have : Nonempty K := ⟨k⟩
      rw [hz, det_zero]
    ext k m
    exact isEmptyElim k
  · rw [smul_eq_zero_iff_right hn] at h0
    have hXD : X * D = 0 := by
      have h' : (X * D)ᴴ * (X * D) = 0 := by
        rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc]
        exact h0
      exact conjTranspose_mul_self_eq_zero.1 h'
    have hD : D = 0 := by
      have : (Xᵀ * X)⁻¹ * (Xᵀ * (X * D)) = D := by
        rw [← Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hX),
          Matrix.one_mul]
      rw [← this, hXD, Matrix.mul_zero, Matrix.mul_zero]
    exact (sub_eq_zero.1 hD).symm

/-- **Hayashi, §8.4, "Maximizing the Likelihood Function"** (pp. 524–525): ML = OLS. If `n ≥ 1`,
`X'X` is nonsingular and `Ω̂(Π̂)` is positive definite, then `(Π̂, Ω̂(Π̂))` maximises
`Qₙ(Π, Ω)` over `{(Π, Ω) : Ω symmetric positive definite}` ((8.4.12)), and it is the unique
maximiser. -/
theorem mvr_ml_eq_ols {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hpd : (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef) :
    (∀ (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ), Om.PosDef →
      mvrQ Y X Pm Om ≤ mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X))) ∧
    ∀ (Pm : Matrix K M ℝ) (Om : Matrix M M ℝ), Om.PosDef →
      mvrQ Y X Pm Om = mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) →
      Pm = mvrPiHat Y X ∧ Om = mvrOmegaHat Y X (mvrPiHat Y X) := by
  have hpdPi : ∀ Pm, (mvrOmegaHat Y X Pm).PosDef := fun Pm => by
    rw [mvr_omegaHat_decomp Y X hX Pm]
    refine loewner_posDef_add hpd ?_
    have h := posSemidef_conjTranspose_mul_self (X * (mvrPiHat Y X - Pm))
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Xᵀ] at h
    rw [Matrix.mul_assoc]
    exact h.smul (by positivity)
  have hdet : ∀ Pm, Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤
      Real.log (mvrOmegaHat Y X Pm).det := fun Pm =>
    Real.log_le_log hpd.det_pos (eq_8_4_14 Y X hX Pm).1
  refine ⟨fun Pm Om hOm => ?_, fun Pm Om hOm he => ?_⟩
  · have h1 := (eq_8_4_12_step1 hn Y X Pm (hpdPi Pm) hOm).1
    rw [eq_8_4_13 hn Y X Pm (hpdPi Pm)] at h1
    rw [eq_8_4_13 hn Y X _ hpd]
    linarith [hdet Pm]
  · obtain ⟨h1, h1u⟩ := eq_8_4_12_step1 hn Y X Pm (hpdPi Pm) hOm
    rw [eq_8_4_13 hn Y X Pm (hpdPi Pm)] at h1 h1u
    rw [eq_8_4_13 hn Y X _ hpd] at he
    have hlog : Real.log (mvrOmegaHat Y X Pm).det =
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det := by linarith [hdet Pm]
    have hdeq := Real.log_injOn_pos (hpdPi Pm).det_pos hpd.det_pos hlog
    have hPm := (eq_8_4_14 Y X hX Pm).2 hpd hdeq
    refine ⟨hPm, ?_⟩
    rw [← hPm]
    exact h1u (by rw [hlog]; exact he)

/-- Non-vacuity of `mvr_ml_eq_ols`: one equation, an intercept, `n = 2`, `y = (1, −1)'`:
`X'X = 2`, `Π̂ = 0`, `Ω̂(Π̂) = 1`. -/
theorem mvr_ml_eq_ols_instance :
    ∃ (Y : Matrix (Fin 2) (Fin 1) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      (Xᵀ * X).det ≠ 0 ∧ (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef := by
  set X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  set Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun t _ => if t = 0 then 1 else -1
  have hXY : Xᵀ * Y = 0 := by
    ext i j
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hPi : mvrPiHat Y X = 0 := by rw [mvrPiHat, hXY, Matrix.mul_zero]
  have hO : mvrOmegaHat Y X (mvrPiHat Y X) = 1 := by
    rw [hPi]
    ext i j
    fin_cases i
    fin_cases j
    simp [mvrOmegaHat, X, Y, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨Y, X, ?_, by rw [hO]; exact PosDef.one⟩
  rw [Matrix.det_unique]
  simp [X, Matrix.mul_apply]

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Full-information maximum likelihood (Hayashi, §8.5, pp. 526–537)

The complete system `Γ₀y_t + B₀x_t = ε_t` (`M` equations, `M` endogenous, `K` predetermined),
`ε_t | x_t ~ N(0, Σ₀)`, in data-matrix form: row `t` of `YΓ' + XB'` is `(Γy_t + Bx_t)'`.

* `eq_8_5_9_11`: the reduced form `y = Π₀'x + v`, `Π₀' = −Γ₀⁻¹B₀`, `v = Γ₀⁻¹ε`;
  `fiml_predetermined`: `E(x_tv_t') = 0`; `eq_8_5_14`: Example 8.1's `Γ₀`, `B₀`.
* `eq_8_5_17`, `eq_8_5_18`, `eq_8_5_19`: the log likelihood of the reduced form (8.5.16) equals
  `−(M/2)log(2π) + ½log(|Γ|²) − ½log|Σ| − ½(Γy + Bx)'Σ⁻¹(Γy + Bx)`.
* `eq_8_5_21_step`: for fixed `(Γ, B)` the objective (8.5.20) is maximised uniquely by
  `Σ̂(δ) = (1/n)Σ(Γy_t + Bx_t)(Γy_t + Bx_t)'` ((8.5.21)–(8.5.22)); `eq_8_5_23`: the concentrated
  likelihood equals the multivariate-regression one at `Π' = −Γ⁻¹B`.
* `eq_8_5_25`: `LR = 2n[Qₙ*(Π̂) − Qₙ*(δ̂)] = n[log|Ω̂(−(Γ̂⁻¹B̂)')| − log|Ω̂(Π̂)|] ≥ 0`;
  `eq_8_5_26`: `KM − ΣLₘ = Σ(K − Lₘ)`.
* `fiml_invariant`, `eq_8_5_28`: invariance of the FIML likelihood to a renormalisation of the
  equations, and the one-to-one map (8.5.28).
* SUR as FIML with `Γ = I` (pp. 535–537): `eq_8_5_30`, `eq_8_5_31` (score), `eq_8_5_32`
  (`δ̂(Σ)` is the unique maximiser for fixed `Σ`), `eq_8_5_33` (limits of the iterated SUR
  procedure are fixed points; fixed points solve the first-order conditions).

Not formalised: Proposition 8.1(a)–(b) (consistency, asymptotic normality and the asymptotic
equivalence to 3SLS), which Hayashi states without proof, citing Amemiya (1985) and Hausman
(1975); the asymptotic `χ²` law of Proposition 8.1(c) (its degrees of freedom are `eq_8_5_26`).
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra MeasureTheory Filter Topology
open scoped Kronecker

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-! ### Structural and reduced forms -/

omit [DecidableEq K] in
/-- **Hayashi, (8.5.8)–(8.5.11)**, p. 529: if `Γ₀` is nonsingular, the structural form
`Γ₀y + B₀x = ε` solves to the reduced form `y = Π₀'x + v` with `Π₀' = −Γ₀⁻¹B₀`, `v = Γ₀⁻¹ε`. -/
theorem eq_8_5_9_11 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ) (y : M → ℝ)
    (x : K → ℝ) (ε : M → ℝ) (h : G *ᵥ y + B *ᵥ x = ε) :
    y = (-(G⁻¹ * B)) *ᵥ x + G⁻¹ *ᵥ ε := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  rw [← h, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, neg_mulVec,
    ← mulVec_mulVec]
  abel

omit [Fintype K] [DecidableEq K] in
/-- Hayashi, p. 530: from `E(x_tε_t') = 0` and (8.5.11), `E(x_tv_t') = 0`: all regressors of the
reduced form are predetermined. -/
theorem fiml_predetermined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → K → ℝ}
    {ε : Ω → M → ℝ} (G : Matrix M M ℝ) (hxe : ∀ k m, Integrable (fun ω => x ω k * ε ω m) P)
    (h0 : ∀ k m, ∫ ω, x ω k * ε ω m ∂P = 0) (k : K) (m : M) :
    ∫ ω, x ω k * (G⁻¹ *ᵥ ε ω) m ∂P = 0 := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => (hxe k j).const_mul (G⁻¹ m j) |>.congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show (fun ω => x ω k * (G⁻¹ m j * ε ω j)) = fun ω => G⁻¹ m j * (x ω k * ε ω j) from
    funext fun ω => by ring, integral_const_mul, h0, mul_zero]

/-- **Hayashi, (8.5.14)**, p. 530 (Example 8.1): with `y = (p, q)'`, `x = (1, a, w)'`,
`Γ₀ = [−γ₁₁ 1; −γ₂₁ 1]`, `B₀ = [−β₁₁ −β₁₂ 0; −β₂₁ 0 −β₂₂]`, the structural form `Γ₀y + B₀x = ε`
is the demand equation (8.5.4) and the supply equation (8.5.5). -/
theorem eq_8_5_14 (g11 g21 b11 b12 b21 b22 p q a w : ℝ) :
    (!![-g11, 1; -g21, 1] *ᵥ ![p, q] + !![-b11, -b12, 0; -b21, 0, -b22] *ᵥ ![1, a, w]) =
      ![q - (g11 * p + b11 + b12 * a), q - (g21 * p + b21 + b22 * w)] := by
  ext i
  fin_cases i <;> simp <;> ring

/-! ### The FIML likelihood -/

/-- Hayashi, (8.5.19), p. 531: the FIML log likelihood for observation `t`,
`−(M/2)log(2π) + ½log(|Γ|²) − ½log(|Σ|) − ½(Γy + Bx)'Σ⁻¹(Γy + Bx)`. -/
noncomputable def fimlLogF (y : M → ℝ) (x : K → ℝ) (G : Matrix M M ℝ) (B : Matrix M K ℝ)
    (S : Matrix M M ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) + (1 / 2) * Real.log (G.det ^ 2) -
    (1 / 2) * Real.log S.det - (1 / 2) * ((G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)))

omit [Fintype K] [DecidableEq K] in
/-- Conjugation by `Γ` and `Γ⁻¹` cancel: `Γ⁻¹(ΓAΓ')(Γ⁻¹)' = A` and `Γ(Γ⁻¹A(Γ⁻¹)')Γ' = A`. -/
theorem fiml_conj {G : Matrix M M ℝ} (hG : G.det ≠ 0) (A : Matrix M M ℝ) :
    G⁻¹ * (G * A * Gᵀ) * (G⁻¹)ᵀ = A ∧ G * (G⁻¹ * A * (G⁻¹)ᵀ) * Gᵀ = A := by
  have hu := isUnit_iff_ne_zero.2 hG
  have h1 : Gᵀ * (G⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hu, transpose_one]
  have h2 : (G⁻¹)ᵀ * Gᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hu, transpose_one]
  constructor
  · simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [h2, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.17)**, p. 531: `[y + Γ⁻¹Bx]'[Γ⁻¹Σ(Γ⁻¹)']⁻¹[y + Γ⁻¹Bx] =
[Γy + Bx]'Σ⁻¹[Γy + Bx]` for nonsingular `Γ`. -/
theorem eq_8_5_17 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (S : Matrix M M ℝ) (B : Matrix M K ℝ)
    (y : M → ℝ) (x : K → ℝ) :
    (y + (G⁻¹ * B) *ᵥ x) ⬝ᵥ ((G⁻¹ * S * (G⁻¹)ᵀ)⁻¹ *ᵥ (y + (G⁻¹ * B) *ᵥ x)) =
      (G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hGtu : IsUnit Gᵀ.det := by rw [det_transpose]; exact hGu
  have hinv : (G⁻¹ * S * (G⁻¹)ᵀ)⁻¹ = Gᵀ * S⁻¹ * G := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv,
      nonsing_inv_nonsing_inv _ hGtu, nonsing_inv_nonsing_inv _ hGu, Matrix.mul_assoc]
  set u := y + (G⁻¹ * B) *ᵥ x
  have hv : G *ᵥ u = G *ᵥ y + B *ᵥ x := by
    rw [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
  rw [hinv, show (Gᵀ * S⁻¹ * G) *ᵥ u = Gᵀ *ᵥ (S⁻¹ *ᵥ (G *ᵥ u)) by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc], dotProduct_mulVec, vecMul_transpose, hv]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.18)**, p. 531: `|Γ⁻¹Σ(Γ⁻¹)'| = |Σ|/|Γ|²`. -/
theorem eq_8_5_18 {G : Matrix M M ℝ} (hG : G.det ≠ 0) (S : Matrix M M ℝ) :
    (G⁻¹ * S * (G⁻¹)ᵀ).det = S.det / G.det ^ 2 := by
  rw [det_mul, det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

omit [DecidableEq K] in
/-- The reduced-form variance `Γ⁻¹Σ(Γ⁻¹)'` is positive definite when `Σ` is. -/
theorem fiml_omega_posDef {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) :
    (G⁻¹ * S * (G⁻¹)ᵀ).PosDef := by
  have h := hS.conjTranspose_mul_mul_same (B := (G⁻¹)ᵀ) ?_
  · rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  · refine mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr ?_)
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.2 (inv_ne_zero hG)

omit [DecidableEq K] in
/-- **Hayashi, (8.5.15)–(8.5.19)**, p. 531: the log likelihood (8.5.16) of the reduced form
`y | x ~ N(−Γ⁻¹Bx, Γ⁻¹Σ(Γ⁻¹)')`, i.e. §8.4's `mvrLogF` at `Π' = −Γ⁻¹B`, `Ω = Γ⁻¹Σ(Γ⁻¹)'`, equals
(8.5.19). -/
theorem eq_8_5_19 {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ)
    (y : M → ℝ) (x : K → ℝ) :
    mvrLogF y x (-(G⁻¹ * B))ᵀ (G⁻¹ * S * (G⁻¹)ᵀ) = fimlLogF y x G B S := by
  have hdet := hS.det_pos
  have hO := (fiml_omega_posDef hG hS).det_pos
  have hlog : Real.log (G⁻¹ * S * (G⁻¹)ᵀ)⁻¹.det =
      Real.log (G.det ^ 2) - Real.log S.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, eq_8_5_18 hG,
      Real.log_div hdet.ne' (pow_ne_zero 2 hG)]
    ring
  have hy : y - ((-(G⁻¹ * B))ᵀ)ᵀ *ᵥ x = y + (G⁻¹ * B) *ᵥ x := by
    rw [transpose_transpose, neg_mulVec, sub_neg_eq_add]
  rw [mvrLogF, hy, eq_8_5_17 hG, hlog, fimlLogF]
  ring

/-- Hayashi, (8.5.20), p. 532: the FIML objective `Qₙ(δ, Σ) = (1/n)Σ_t log f(y_t | x_t; δ, Σ)`,
with `(Γ, B)` the structural coefficients implied by `δ`. -/
noncomputable def fimlQ {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) (S : Matrix M M ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, fimlLogF (Y t) (X t) G B S

/-- Hayashi, (8.5.21), p. 532: `Σ̂(δ) = (1/n)Σ(Γy_t + Bx_t)(Γy_t + Bx_t)'`. -/
noncomputable def fimlSigmaHat {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) : Matrix M M ℝ :=
  (n : ℝ)⁻¹ • ((Y * Gᵀ + X * Bᵀ)ᵀ * (Y * Gᵀ + X * Bᵀ))

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.5.22)**, p. 532: the `(m, h)` element of `Σ̂(δ)` is
`(1/n)Σ_t (Γy_t + Bx_t)_m(Γy_t + Bx_t)_h` (with the normalisation of row `m`,
`(Γy_t + Bx_t)_m = y_tm − z_tm'δ_m`). -/
theorem eq_8_5_22 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (G : Matrix M M ℝ) (B : Matrix M K ℝ) (m h : M) :
    fimlSigmaHat Y X G B m h =
      (n : ℝ)⁻¹ * ∑ t, (G *ᵥ Y t + B *ᵥ X t) m * (G *ᵥ Y t + B *ᵥ X t) h := by
  simp only [fimlSigmaHat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    Matrix.add_apply, Pi.add_apply, mulVec, dotProduct, mul_comm (G _ _), mul_comm (B _ _)]

omit [DecidableEq K] in
/-- `Σ̂(δ) = Γ Ω̂(Π) Γ'` with `Π' = −Γ⁻¹B` (§8.4's `Ω̂`). -/
theorem fiml_sigmaHat_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ) :
    fimlSigmaHat Y X G B = G * mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ * Gᵀ := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hE : Y * Gᵀ + X * Bᵀ = (Y - X * (-(G⁻¹ * B))ᵀ) * Gᵀ := by
    rw [transpose_neg, Matrix.mul_neg, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_assoc X,
      ← transpose_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
  rw [fimlSigmaHat, mvrOmegaHat, hE, transpose_mul, transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq K] in
/-- The FIML objective is the multivariate-regression objective of the implied reduced form. -/
theorem fiml_Q_eq {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ) :
    fimlQ Y X G B S = mvrQ Y X (-(G⁻¹ * B))ᵀ (G⁻¹ * S * (G⁻¹)ᵀ) := by
  simp only [fimlQ, mvrQ, eq_8_5_19 hG hS]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.21)**, p. 532 (the first step): for given `δ` with `Σ̂(δ)` positive definite,
`Qₙ(δ, Σ)` is maximised over symmetric positive definite `Σ` uniquely by `Σ = Σ̂(δ)`. -/
theorem eq_8_5_21 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) {S : Matrix M M ℝ} (hS : S.PosDef) :
    fimlQ Y X G B S ≤ fimlQ Y X G B (fimlSigmaHat Y X G B) ∧
      (fimlQ Y X G B S = fimlQ Y X G B (fimlSigmaHat Y X G B) → S = fimlSigmaHat Y X G B) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hback : G⁻¹ * fimlSigmaHat Y X G B * (G⁻¹)ᵀ = mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ := by
    rw [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1]
  have hpdO := fiml_omega_posDef hG hpd
  rw [hback] at hpdO
  obtain ⟨h1, h2⟩ := eq_8_4_12_step1 hn Y X _ hpdO (fiml_omega_posDef hG hS)
  rw [fiml_Q_eq Y X hG hS, fiml_Q_eq Y X hG hpd, hback]
  refine ⟨h1, fun he => ?_⟩
  have h3 := h2 he
  rw [← hback] at h3
  have hc : ∀ A : Matrix M M ℝ, G * (G⁻¹ * A * (G⁻¹)ᵀ) * Gᵀ = A := fun A => (fiml_conj hG A).2
  rw [← hc S, h3, hc]

omit [DecidableEq K] in
/-- **Hayashi, (8.5.23)**, p. 532: the FIML concentrated log likelihood
`Qₙ*(δ) = −(M/2)log(2π) − M/2 + ½log(|Γ|²) − ½log(|Σ̂(δ)|)
= −(M/2)log(2π) − M/2 − ½log|(1/n)Σ(y_t + Γ⁻¹Bx_t)(y_t + Γ⁻¹Bx_t)'|`, the multivariate
regression concentrated likelihood (8.4.13) at `Π' = −Γ⁻¹B`. -/
theorem eq_8_5_23 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) :
    fimlQ Y X G B (fimlSigmaHat Y X G B) = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
        (Fintype.card M : ℝ) / 2 + (1 / 2) * Real.log (G.det ^ 2) -
        (1 / 2) * Real.log (fimlSigmaHat Y X G B).det ∧
      fimlQ Y X G B (fimlSigmaHat Y X G B) = mvrQ Y X (-(G⁻¹ * B))ᵀ
        (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hback : G⁻¹ * fimlSigmaHat Y X G B * (G⁻¹)ᵀ = mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ := by
    rw [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1]
  have hpdO := fiml_omega_posDef hG hpd
  have e2 : fimlQ Y X G B (fimlSigmaHat Y X G B) = mvrQ Y X (-(G⁻¹ * B))ᵀ
      (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ) := by rw [fiml_Q_eq Y X hG hpd, hback]
  refine ⟨?_, e2⟩
  rw [hback] at hpdO
  rw [e2, eq_8_4_13 hn Y X _ hpdO, ← hback, eq_8_5_18 hG, Real.log_div hpd.det_pos.ne'
    (pow_ne_zero 2 hG)]
  ring

/-- **Hayashi, (8.5.24)–(8.5.25)**, p. 533: the likelihood ratio statistic for the
overidentifying restrictions `Γ₀Π₀' + B₀ = 0`,
`LR = 2n[Qₙ*(Π̂) − Qₙ*(δ̂)] = n[log|Ω̂(−(Γ̂⁻¹B̂)')| − log|Ω̂(Π̂)|]`, is nonnegative (`Π̂` maximises
the unrestricted concentrated likelihood). -/
theorem eq_8_5_25 {n : ℕ} (hn : 0 < n) (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hpdU : (mvrOmegaHat Y X (mvrPiHat Y X)).PosDef)
    {G : Matrix M M ℝ} (hG : G.det ≠ 0) (B : Matrix M K ℝ)
    (hpd : (fimlSigmaHat Y X G B).PosDef) :
    2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
        fimlQ Y X G B (fimlSigmaHat Y X G B)) =
      n * (Real.log (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).det -
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det) ∧
      0 ≤ 2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
        fimlQ Y X G B (fimlSigmaHat Y X G B)) := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hpdO : (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).PosDef := by
    have h := fiml_omega_posDef hG hpd
    rwa [fiml_sigmaHat_eq Y X hG B, (fiml_conj hG _).1] at h
  have e : 2 * n * (mvrQ Y X (mvrPiHat Y X) (mvrOmegaHat Y X (mvrPiHat Y X)) -
      fimlQ Y X G B (fimlSigmaHat Y X G B)) =
      n * (Real.log (mvrOmegaHat Y X (-(G⁻¹ * B))ᵀ).det -
        Real.log (mvrOmegaHat Y X (mvrPiHat Y X)).det) := by
    rw [(eq_8_5_23 hn Y X hG B hpd).2, eq_8_4_13 hn Y X _ hpdU, eq_8_4_13 hn Y X _ hpdO]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have := Real.log_le_log hpdU.det_pos (eq_8_4_14 Y X hX (-(G⁻¹ * B))ᵀ).1
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, (8.5.26)**, p. 533: the number of overidentifying restrictions,
`KM − Σₘ Lₘ = Σₘ (K − Lₘ)`. -/
theorem eq_8_5_26 (L : M → ℤ) (k : ℤ) :
    k * Fintype.card M - ∑ m, L m = ∑ m, (k - L m) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

omit [DecidableEq K] in
/-- Hayashi, p. 534 (invariance): renormalising the structural equations by a nonsingular `D`,
`(Γ, B, Σ) ↦ (DΓ, DB, DΣD')`, leaves the FIML log likelihood (8.5.19) unchanged, so the FIML
estimates of the new parameters are the transforms of the old ones (as for any ML estimator,
F6's `ml_invariant`). -/
theorem fiml_invariant {D G S : Matrix M M ℝ} (hD : D.det ≠ 0) (hG : G.det ≠ 0) (hS : S.det ≠ 0)
    (B : Matrix M K ℝ) (y : M → ℝ) (x : K → ℝ) :
    fimlLogF y x (D * G) (D * B) (D * S * Dᵀ) = fimlLogF y x G B S := by
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.2 hD
  have he : (D * G) *ᵥ y + (D * B) *ᵥ x = D *ᵥ (G *ᵥ y + B *ᵥ x) := by
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
  have hinv : (D * S * Dᵀ)⁻¹ = (D⁻¹)ᵀ * S⁻¹ * D⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]
  have hq : ((D * G) *ᵥ y + (D * B) *ᵥ x) ⬝ᵥ ((D * S * Dᵀ)⁻¹ *ᵥ ((D * G) *ᵥ y + (D * B) *ᵥ x)) =
      (G *ᵥ y + B *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (G *ᵥ y + B *ᵥ x)) := by
    set e := G *ᵥ y + B *ᵥ x
    rw [he, hinv, show ((D⁻¹)ᵀ * S⁻¹ * D⁻¹) *ᵥ (D *ᵥ e) = (D⁻¹)ᵀ *ᵥ (S⁻¹ *ᵥ e) by
      simp only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hDu, Matrix.mul_one],
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, nonsing_inv_mul _ hDu, one_mulVec]
  rw [fimlLogF, fimlLogF, hq, det_mul, det_mul, det_mul, det_transpose]
  have hS' : S.det ≠ 0 := hS
  rw [show (D.det * G.det) ^ 2 = D.det ^ 2 * G.det ^ 2 by ring,
    show D.det * S.det * D.det = D.det ^ 2 * S.det by ring,
    Real.log_mul (pow_ne_zero 2 hD) (pow_ne_zero 2 hG),
    Real.log_mul (pow_ne_zero 2 hD) hS']
  ring

/-- **Hayashi, (8.5.27)–(8.5.28)**, p. 534: the reparameterised supply equation
`p = γ̃₂₁q + β̃₂₁ + β̃₂₂w` is the old one `q = γ₂₁p + β₂₁ + β₂₂w` divided by `γ₂₁`, and the map
`(γ₂₁, β₂₁, β₂₂) ↦ (1/γ₂₁, −β₂₁/γ₂₁, −β₂₂/γ₂₁)` is one-to-one on `γ₂₁ ≠ 0` (it is its own
inverse). -/
theorem eq_8_5_28 {g b1 b2 : ℝ} (hg : g ≠ 0) :
    (∀ p q w : ℝ, q = g * p + b1 + b2 * w ↔ p = 1 / g * q + -b1 / g + -b2 / g * w) ∧
      (1 / (1 / g), -(-b1 / g) / (1 / g), -(-b2 / g) / (1 / g)) = (g, b1, b2) := by
  refine ⟨fun p q w => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [h]
    field_simp
    ring
  · rw [h]
    field_simp
    ring
  · simp only [Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp, by field_simp⟩

/-! ### ML estimation of the SUR model (pp. 535–537) -/

/-- The stacked weighting matrix `Σ⁻¹ ⊗ Iₙ`, observations stacked equation by equation. -/
noncomputable def surW (n : ℕ) (S : Matrix M M ℝ) : Matrix (M × Fin n) (M × Fin n) ℝ :=
  S⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

omit [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.30)**, p. 536: with the stacked residual `e = y − Zδ` (`e_{(m,t)}` the
residual of equation `m` at `t`), `Σ_t e_t'Σ⁻¹e_t = e'(Σ⁻¹ ⊗ Iₙ)e`. -/
theorem eq_8_5_30 [DecidableEq M] {n : ℕ} (S : Matrix M M ℝ) (e : M × Fin n → ℝ) :
    ∑ t, (fun m => e (m, t)) ⬝ᵥ (S⁻¹ *ᵥ fun m => e (m, t)) = e ⬝ᵥ (surW n S *ᵥ e) := by
  simp only [surW, dotProduct, mulVec, kroneckerMap_apply, Fintype.sum_prod_type, one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_ite, ite_mul]

/-- Hayashi, (8.5.29), p. 536: the SUR objective (FIML with `Γ = I`) in stacked form,
`−(M/2)log(2π) − ½log|Σ| − (1/(2n))(y − Zδ)'(Σ⁻¹ ⊗ Iₙ)(y − Zδ)`. -/
noncomputable def surQ {L : Type*} [Fintype L] (n : ℕ) (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) (S : Matrix M M ℝ) (δ : L → ℝ) : ℝ :=
  -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
    (2 * n : ℝ)⁻¹ * ((yv - Z *ᵥ δ) ⬝ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ)))

omit [Fintype K] [DecidableEq K] in
/-- `Σ⁻¹ ⊗ Iₙ` is symmetric when `Σ` is. -/
theorem surW_transpose {n : ℕ} {S : Matrix M M ℝ} (hS : Sᵀ = S) : (surW n S)ᵀ = surW n S := by
  rw [surW, ← kroneckerMap_transpose, transpose_nonsing_inv, hS, transpose_one]

omit [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.31)**, p. 536: the SUR score with respect to `δ`, along every direction `h`:
`∂Qₙ/∂δ = (1/n)Z'(Σ⁻¹ ⊗ Iₙ)(y − Zδ)` (for symmetric `Σ`). -/
theorem eq_8_5_31 {L : Type*} [Fintype L] {n : ℕ} (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) {S : Matrix M M ℝ} (hS : Sᵀ = S) (δ h : L → ℝ) :
    HasDerivAt (fun t : ℝ => surQ n yv Z S (δ + t • h))
      ((n : ℝ)⁻¹ * ((Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ))) ⬝ᵥ h)) 0 := by
  have e0 : ∀ t : ℝ, yv - Z *ᵥ (δ + t • h) = (yv - Z *ᵥ δ) - t • (Z *ᵥ h) := fun t => by
    rw [mulVec_add, mulVec_smul]
    abel
  set W := surW n S
  set r := yv - Z *ᵥ δ
  set u := Z *ᵥ h
  have hW : Wᵀ = W := surW_transpose hS
  have hsym : u ⬝ᵥ (W *ᵥ r) = r ⬝ᵥ (W *ᵥ u) := by
    rw [dotProduct_mulVec, ← hW, vecMul_transpose, hW, dotProduct_comm]
  have hexp : ∀ t : ℝ, (yv - Z *ᵥ (δ + t • h)) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ (δ + t • h))) =
      r ⬝ᵥ (W *ᵥ r) - 2 * t * (u ⬝ᵥ (W *ᵥ r)) + t ^ 2 * (u ⬝ᵥ (W *ᵥ u)) := fun t => by
    rw [e0, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
    simp only [smul_eq_mul]
    ring
  have hd : HasDerivAt (fun t : ℝ => -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (2 * n : ℝ)⁻¹ * (r ⬝ᵥ (W *ᵥ r) - 2 * t * (u ⬝ᵥ (W *ᵥ r)) +
        t ^ 2 * (u ⬝ᵥ (W *ᵥ u)))) ((n : ℝ)⁻¹ * (u ⬝ᵥ (W *ᵥ r))) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * (u ⬝ᵥ (W *ᵥ r)))).const_sub
      (r ⬝ᵥ (W *ᵥ r))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (u ⬝ᵥ (W *ᵥ u)))).const_mul
      (2 * n : ℝ)⁻¹
    have h2 := h1.const_sub (-((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det)
    convert h2 using 1
    · funext t
      simp only [id, Pi.add_apply]
      ring
    · by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · field_simp
        ring
  have e2 : (Zᵀ *ᵥ (W *ᵥ r)) ⬝ᵥ h = u ⬝ᵥ (W *ᵥ r) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]
  rw [e2]
  convert hd using 1
  funext t
  simp only [surQ, hexp, W, r, u]

/-- Hayashi, (8.5.32), p. 536: the SUR (GLS) estimator for given `Σ`,
`δ̂(Σ) = [Z'(Σ⁻¹ ⊗ Iₙ)Z]⁻¹Z'(Σ⁻¹ ⊗ Iₙ)y`. -/
noncomputable def surDelta {L : Type*} [Fintype L] [DecidableEq L] (n : ℕ) (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) (S : Matrix M M ℝ) : L → ℝ :=
  (Zᵀ * surW n S * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (surW n S *ᵥ yv))

omit [Fintype K] [DecidableEq K] in
/-- **Hayashi, (8.5.32)**, p. 536: if `Z'(Σ⁻¹ ⊗ Iₙ)Z` is nonsingular, `δ̂(Σ)` solves the first-order
condition `Z'(Σ⁻¹ ⊗ Iₙ)(y − Zδ) = 0`; it is the only solution; and for symmetric positive
definite `Σ` it maximises `Qₙ(·, Σ)`, uniquely. -/
theorem eq_8_5_32 {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} (yv : M × Fin n → ℝ)
    (Z : Matrix (M × Fin n) L ℝ) {S : Matrix M M ℝ} (hS : S.PosDef)
    (hZ : (Zᵀ * surW n S * Z).det ≠ 0) :
    Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ surDelta n yv Z S)) = 0 ∧
      (∀ δ, Zᵀ *ᵥ (surW n S *ᵥ (yv - Z *ᵥ δ)) = 0 → δ = surDelta n yv Z S) ∧
      ∀ δ, surQ n yv Z S δ ≤ surQ n yv Z S (surDelta n yv Z S) ∧
        (surQ n yv Z S δ = surQ n yv Z S (surDelta n yv Z S) → δ = surDelta n yv Z S) := by
  set W := surW n S
  set A := Zᵀ * W * Z
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hZ
  have hWpd : W.PosDef := hS.inv.kronecker PosDef.one
  have hW : Wᵀ = W := surW_transpose (by
    have := hS.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this)
  have hfoc : ∀ δ, Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ δ)) = Zᵀ *ᵥ (W *ᵥ yv) - A *ᵥ δ := fun δ => by
    simp only [A, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  have hd : surDelta n yv Z S = A⁻¹ *ᵥ (Zᵀ *ᵥ (W *ᵥ yv)) := rfl
  have hAA : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
  have hA'A : ∀ v, A⁻¹ *ᵥ (A *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec]
  have h1 : Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ surDelta n yv Z S)) = 0 := by
    rw [hfoc, hd, hAA, sub_self]
  have h2 : ∀ δ, Zᵀ *ᵥ (W *ᵥ (yv - Z *ᵥ δ)) = 0 → δ = surDelta n yv Z S := fun δ hδ => by
    rw [hfoc, sub_eq_zero] at hδ
    rw [hd, hδ, hA'A]
  refine ⟨h1, h2, fun δ => ?_⟩
  set d := surDelta n yv Z S
  -- the quadratic decomposition
  -- `(y − Zδ)'W(y − Zδ) = (y − Zδ̂)'W(y − Zδ̂) + (Z(δ̂ − δ))'W(Z(δ̂ − δ))`
  have hdec : (yv - Z *ᵥ δ) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ δ)) =
      (yv - Z *ᵥ d) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ d)) + (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) := by
    have e : yv - Z *ᵥ δ = (yv - Z *ᵥ d) + Z *ᵥ (d - δ) := by
      rw [mulVec_sub]
      abel
    have hcross : (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (yv - Z *ᵥ d)) = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h1, zero_dotProduct]
    have hcross' : (yv - Z *ᵥ d) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]
      exact hcross
    rw [e, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hcross, hcross']
    ring
  have hq : 0 ≤ (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) := by
    have := hWpd.posSemidef.dotProduct_mulVec_nonneg (Z *ᵥ (d - δ))
    simpa using this
  have hn : (0 : ℝ) ≤ (2 * n : ℝ)⁻¹ := by positivity
  have hQ : ∀ δ', surQ n yv Z S δ' = -((Fintype.card M : ℝ) / 2) * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (2 * n : ℝ)⁻¹ * ((yv - Z *ᵥ δ') ⬝ᵥ (W *ᵥ (yv - Z *ᵥ δ'))) :=
    fun _ => rfl
  refine ⟨?_, fun he => ?_⟩
  · rw [hQ, hQ, hdec]
    nlinarith
  · by_cases hn0 : n = 0
    · subst hn0
      have hA0 : A = 0 := by
        ext i j
        simp [A, Matrix.mul_apply]
      have hL : IsEmpty L := by
        by_contra hne
        rw [not_isEmpty_iff] at hne
        apply hZ
        rw [hA0]
        exact det_zero
      funext l
      exact isEmptyElim l
    · rw [hQ, hQ, hdec] at he
      have hpos : (0 : ℝ) < (2 * n : ℝ)⁻¹ := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        positivity
      have h0 : (Z *ᵥ (d - δ)) ⬝ᵥ (W *ᵥ (Z *ᵥ (d - δ))) = 0 := by
        have := mul_eq_zero.1 (show (2 * n : ℝ)⁻¹ * ((Z *ᵥ (d - δ)) ⬝ᵥ
          (W *ᵥ (Z *ᵥ (d - δ)))) = 0 by linarith)
        exact this.resolve_left hpos.ne'
      have hz : Z *ᵥ (d - δ) = 0 := by
        by_contra hne
        have := hWpd.dotProduct_mulVec_pos hne
        simp only [star_trivial] at this
        linarith
      have hAd : A *ᵥ (d - δ) = 0 := by
        rw [show A = Zᵀ * W * Z from rfl, ← mulVec_mulVec, hz, mulVec_zero]
      have : d - δ = 0 := by
        rw [← one_mulVec (d - δ), ← nonsing_inv_mul _ hAu, ← mulVec_mulVec, hAd, mulVec_zero]
      exact (sub_eq_zero.1 this).symm

/-- Hayashi, (8.5.33), p. 536: the iterated SUR procedure
`δ^(j+1) = δ̂(Σ^(j))`, `Σ^(j+1) = Σ̂(δ^(j+1))`: "if this process converges, the limit is a solution
to the first-order conditions" — a limit of the iteration is a fixed point `δ* = δ̂(Σ*)`,
`Σ* = Σ̂(δ*)` when `δ̂` and `Σ̂` are continuous at the limit. -/
theorem eq_8_5_33 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space A]
    [T2Space B] {F : B → A} {G : A → B} {a : ℕ → A} {b : ℕ → B} (ha : ∀ j, a (j + 1) = F (b j))
    (hb : ∀ j, b (j + 1) = G (a (j + 1))) {a₀ : A} {b₀ : B} (hla : Tendsto a atTop (𝓝 a₀))
    (hlb : Tendsto b atTop (𝓝 b₀)) (hF : ContinuousAt F b₀) (hG : ContinuousAt G a₀) :
    a₀ = F b₀ ∧ b₀ = G a₀ := by
  have h1 : Tendsto (fun j => a (j + 1)) atTop (𝓝 (F b₀)) := by
    simp only [ha]
    exact hF.tendsto.comp hlb
  have h2 : Tendsto (fun j => b (j + 1)) atTop (𝓝 (G a₀)) := by
    simp only [hb]
    exact hG.tendsto.comp ((tendsto_add_atTop_iff_nat 1).2 hla)
  exact ⟨tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hla) h1,
    tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hlb) h2⟩

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Limited-information maximum likelihood (Hayashi, §8.6, pp. 538–543)

* `eq_8_6_3`: the equation of interest `y_m = γ'ỹ + β'x̃ + ε_m` together with the reduced-form
  equations `ỹ = Π̃'x + ṽ` is the complete system `Γ̄ȳ + B̄x = ε̄` with `Γ̄ = [1 −γ'; 0 I]`;
  `eq_8_6_5`: `|Γ̄| = 1`; `eq_8_6_6`: the LIML objective is the FIML objective with
  `log|Γ̄|² = 0`.
* `kClass`, `eq_8_6_9`: the `k`-class estimator `[Z'(I − kM)Z]⁻¹Z'(I − kM)y`; `kclass_ols`
  (`k = 0` is OLS) and `kclass_tsls` (`k = 1` is 2SLS, (3.8.3′)).
* `liml_W_sub`: `W̃ − W = [y : Ỹ]'(P − P̃)[y : Ỹ]` is positive semidefinite when the included
  instruments are among the instruments (`X̃ = XC`), so the smallest root `k` of `W̃W⁻¹`
  (as the minimum of the variance ratio `b'W̃b/b'Wb`, `limlK`) satisfies `k ≥ 1`
  (`liml_k_ge_one`), and `k = 1` (`LR = n log k = 0`) when `W̃ − W` is singular
  (`liml_k_eq_one`).

Not formalised (Hayashi cites them): that the LIML estimator is the `k`-class estimator with this
`k` and that `LR = n log k` (8.6.12) (derivation in Davidson–MacKinnon 1993, pp. 645–649); that
`k = 1` in the just-identified case (Davidson–MacKinnon p. 647); the asymptotic equivalence of
LIML and 2SLS (Amemiya 1985, §7.3.4); the finite-sample moment facts of p. 542.
-/

namespace Hayashi.MaximumLikelihoodExamples

open Matrix Econometrics.MatrixAlgebra

variable {Mm K : Type*} [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K]

/-- Hayashi, (8.6.4), p. 539: `Γ̄ = [1 −γ'; 0 I]` for the system of `1 + Mₘ` equations
(rows and columns indexed by `Unit ⊕ Mₘ`, the first being `y_m`). -/
def limlGamma (γ : Mm → ℝ) : Matrix (Unit ⊕ Mm) (Unit ⊕ Mm) ℝ :=
  fromBlocks 1 (Matrix.of fun _ j => -γ j) 0 1

/-- Hayashi, (8.6.4), p. 539: `B̄ = [−β̄'; −Π̃']`, `β̄ = (β', 0')'` padding the included
predetermined variables to `x`. -/
def limlB (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) : Matrix (Unit ⊕ Mm) K ℝ :=
  Matrix.of (Sum.elim (fun _ => -bbar) fun j => -Ptᵀ j)

omit [DecidableEq K] in
/-- **Hayashi, (8.6.1)–(8.6.3)**, pp. 538–539: the first row of `Γ̄ȳ + B̄x` is
`y_m − γ'ỹ − β̄'x` (the structural equation (8.6.1)) and the other rows are `ỹ − Π̃'x`
(the reduced-form equations (8.6.2)). -/
theorem eq_8_6_3 (γ : Mm → ℝ) (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) (ym : ℝ) (yt : Mm → ℝ)
    (x : K → ℝ) :
    (limlGamma γ *ᵥ Sum.elim (fun _ => ym) yt + limlB bbar Pt *ᵥ x) (Sum.inl ()) =
        ym - γ ⬝ᵥ yt - bbar ⬝ᵥ x ∧
      ∀ j, (limlGamma γ *ᵥ Sum.elim (fun _ => ym) yt + limlB bbar Pt *ᵥ x) (Sum.inr j) =
        yt j - (Ptᵀ *ᵥ x) j := by
  refine ⟨?_, fun j => ?_⟩
  · simp only [limlGamma, limlB, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.univ_unit, Finset.sum_singleton, one_apply_eq, one_mul, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · simp only [limlGamma, limlB, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Sum.elim_inl, Sum.elim_inr,
      Fintype.univ_unit, Finset.sum_singleton, Matrix.zero_apply, zero_mul, zero_add, one_apply,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, transpose_apply]
    ring

omit [DecidableEq K] in
/-- **Hayashi, (8.6.5)**, p. 539: `|Γ̄| = 1 ≠ 0`, so (8.6.3) is a complete system. -/
theorem eq_8_6_5 (γ : Mm → ℝ) : (limlGamma γ).det = 1 := by
  rw [limlGamma, det_fromBlocks_zero₂₁, det_one, det_one, one_mul]

omit [DecidableEq K] in
/-- **Hayashi, (8.6.6)**, p. 539: with `|Γ̄| = 1`, the FIML log likelihood (8.5.19) of the
system (8.6.3) is `−((1 + Mₘ)/2)log(2π) − ½log|Σ̄| − ½(Γ̄ȳ + B̄x)'Σ̄⁻¹(Γ̄ȳ + B̄x)`: the LIML
objective (8.6.6) is the average of these terms. -/
theorem eq_8_6_6 (γ : Mm → ℝ) (bbar : K → ℝ) (Pt : Matrix K Mm ℝ) (yb : Unit ⊕ Mm → ℝ)
    (x : K → ℝ) (S : Matrix (Unit ⊕ Mm) (Unit ⊕ Mm) ℝ) :
    fimlLogF yb x (limlGamma γ) (limlB bbar Pt) S =
      -((Fintype.card (Unit ⊕ Mm) : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
        (1 / 2) * ((limlGamma γ *ᵥ yb + limlB bbar Pt *ᵥ x) ⬝ᵥ
          (S⁻¹ *ᵥ (limlGamma γ *ᵥ yb + limlB bbar Pt *ᵥ x))) := by
  rw [fimlLogF, eq_8_6_5, one_pow, Real.log_one, mul_zero, add_zero]

/-! ### The `k`-class estimator -/

/-- Hayashi, (8.6.9), p. 541: the `k`-class estimator `[Z'(I − kM)Z]⁻¹Z'(I − kM)y`,
`M = I − X(X'X)⁻¹X'` (F1's `annMat`). -/
noncomputable def kClass {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (k : ℝ) (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) : L → ℝ :=
  (Zᵀ * (1 - k • annMat X) * Z)⁻¹ *ᵥ (Zᵀ *ᵥ ((1 - k • annMat X) *ᵥ y))

omit [Fintype Mm] [DecidableEq Mm] in
/-- **Hayashi, p. 541**: the OLS estimator is the `k`-class estimator with `k = 0`. -/
theorem kclass_ols {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) :
    kClass 0 Z X y = (Zᵀ * Z)⁻¹ *ᵥ (Zᵀ *ᵥ y) := by
  simp [kClass]

omit [Fintype Mm] [DecidableEq Mm] in
/-- **Hayashi, p. 541** (with (3.8.3′), p. 230): the 2SLS estimator
`[Z'X(X'X)⁻¹X'Z]⁻¹Z'X(X'X)⁻¹X'y = (Z'PZ)⁻¹Z'Py` is the `k`-class estimator with `k = 1`; hence
LIML = 2SLS numerically when its `k` equals one (the just-identified case). -/
theorem kclass_tsls {n L : Type*} [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (Z : Matrix n L ℝ) (X : Matrix n K ℝ) (y : n → ℝ) :
    kClass 1 Z X y = (Zᵀ * projMat X * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (projMat X *ᵥ y)) ∧
      (Zᵀ * projMat X * Z)⁻¹ *ᵥ (Zᵀ *ᵥ (projMat X *ᵥ y)) =
        (Zᵀ * X * (Xᵀ * X)⁻¹ * Xᵀ * Z)⁻¹ *ᵥ ((Zᵀ * X * (Xᵀ * X)⁻¹ * Xᵀ) *ᵥ y) := by
  have h : (1 : Matrix n n ℝ) - (1 : ℝ) • annMat X = projMat X := by
    rw [one_smul, annMat, sub_sub_cancel]
  refine ⟨by rw [kClass, h], ?_⟩
  simp only [projMat, Matrix.mul_assoc, mulVec_mulVec]

/-! ### The LIML `k` -/

/-- Hayashi, (8.6.10), p. 541: the LIML `k`, the smallest characteristic root of `W̃W⁻¹`, as the
minimum of the variance ratio `b'W̃b/b'Wb` over `b ≠ 0` (the two agree for `W` positive
definite, the generalised Rayleigh principle, F1's `GenEigen`/`Rayleigh`). -/
noncomputable def limlK {ι : Type*} [Fintype ι] (Wt W : Matrix ι ι ℝ) : ℝ :=
  sInf {r | ∃ b : ι → ℝ, b ≠ 0 ∧ r = b ⬝ᵥ (Wt *ᵥ b) / b ⬝ᵥ (W *ᵥ b)}

omit [Fintype Mm] [DecidableEq Mm] in
/-- Hayashi, (8.6.11), p. 541: with `X̃ = XC` (the included predetermined variables are among
the instruments), `W̃ − W = [y : Ỹ]'(M̃ − M)[y : Ỹ] = (PM̃[y : Ỹ])'(PM̃[y : Ỹ])` is positive
semidefinite, `W̃ = [y : Ỹ]'M̃[y : Ỹ]`, `W = [y : Ỹ]'M[y : Ỹ]`. -/
theorem liml_W_sub {n Kt ι : Type*} [Fintype n] [DecidableEq n] [Fintype Kt] [DecidableEq Kt]
    [Finite ι] (X : Matrix n K ℝ) (hX : (Xᵀ * X).det ≠ 0) (C : Matrix K Kt ℝ)
    (hXt : ((X * C)ᵀ * (X * C)).det ≠ 0) (Yb : Matrix n ι ℝ) :
    Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb =
        (projMat X * annMat (X * C) * Yb)ᵀ * (projMat X * annMat (X * C) * Yb) ∧
      (Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb).PosSemidef := by
  have hPP : projMat X * projMat (X * C) = projMat (X * C) := by
    have hPX : projMat X * (X * C) = X * C := by
      rw [← Matrix.mul_assoc, idem_projMat_mul_self X hX]
    have e : projMat (X * C) = (X * C) * (((X * C)ᵀ * (X * C))⁻¹ * (X * C)ᵀ) := by
      rw [projMat, Matrix.mul_assoc]
    rw [e, ← Matrix.mul_assoc, hPX]
  have hPtP : projMat (X * C) * projMat X = projMat (X * C) := by
    have h := congrArg transpose hPP
    rwa [transpose_mul, idem_projMat_transpose, idem_projMat_transpose] at h
  have hPi : projMat X * projMat X = projMat X := idem_projMat_idempotent X hX
  have hPti : projMat (X * C) * projMat (X * C) = projMat (X * C) :=
    idem_projMat_idempotent (X * C) hXt
  have hkey : annMat (X * C) - annMat X =
      (projMat X * annMat (X * C))ᵀ * (projMat X * annMat (X * C)) := by
    rw [transpose_mul, idem_annMat_transpose, idem_projMat_transpose,
      show annMat (X * C) * projMat X * (projMat X * annMat (X * C)) =
        annMat (X * C) * (projMat X * projMat X) * annMat (X * C) by
        simp only [Matrix.mul_assoc], hPi]
    simp only [annMat, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPtP,
      hPP, hPti]
    abel
  have e : Ybᵀ * annMat (X * C) * Yb - Ybᵀ * annMat X * Yb =
      (projMat X * annMat (X * C) * Yb)ᵀ * (projMat X * annMat (X * C) * Yb) := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hkey, transpose_mul (projMat X * annMat (X * C))]
    simp only [Matrix.mul_assoc]
  refine ⟨e, ?_⟩
  rw [e]
  have h := posSemidef_conjTranspose_mul_self (projMat X * annMat (X * C) * Yb)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- Hayashi, p. 541: if `W` is positive definite and `W̃ − W` positive semidefinite, every variance
ratio is at least one, so `k ≥ 1` (hence `LR = n log k ≥ 0`). -/
theorem liml_k_ge_one {ι : Type*} [Fintype ι] [Nonempty ι] {Wt W : Matrix ι ι ℝ}
    (hW : W.PosDef) (h : (Wt - W).PosSemidef) : 1 ≤ limlK Wt W := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_csInf ⟨_, Pi.single i 1, by simp, rfl⟩ ?_
  rintro r ⟨b, hb, rfl⟩
  have hpos := hW.dotProduct_mulVec_pos hb
  simp only [star_trivial] at hpos
  have hq := h.dotProduct_mulVec_nonneg b
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hq
  rw [le_div_iff₀ hpos]
  linarith

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- Hayashi, (8.6.12), p. 541: if moreover `(W̃ − W)b = 0` for some `b ≠ 0` (`W̃ − W` singular,
which is what happens in the just-identified case), then `k = 1` and `LR = n log k = 0`. -/
theorem liml_k_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {Wt W : Matrix ι ι ℝ}
    (hW : W.PosDef) (h : (Wt - W).PosSemidef) {b : ι → ℝ} (hb : b ≠ 0)
    (hb0 : (Wt - W) *ᵥ b = 0) (n : ℝ) : limlK Wt W = 1 ∧ n * Real.log (limlK Wt W) = 0 := by
  have hpos := hW.dotProduct_mulVec_pos hb
  simp only [star_trivial] at hpos
  have heq : b ⬝ᵥ (Wt *ᵥ b) = b ⬝ᵥ (W *ᵥ b) := by
    have := congrArg (b ⬝ᵥ ·) hb0
    simp only [sub_mulVec, dotProduct_sub, dotProduct_zero] at this
    linarith
  have hk : limlK Wt W = 1 := le_antisymm
    (csInf_le ⟨1, fun r ⟨b', hb', hr⟩ => by
      have := liml_k_ge_one hW h
      have hpos' := hW.dotProduct_mulVec_pos hb'
      simp only [star_trivial] at hpos'
      have hq := h.dotProduct_mulVec_nonneg b'
      simp only [star_trivial, sub_mulVec, dotProduct_sub] at hq
      rw [hr, le_div_iff₀ hpos']
      linarith⟩ ⟨b, hb, by rw [heq, div_self hpos.ne']⟩)
    (liml_k_ge_one hW h)
  rw [hk, Real.log_one, mul_zero]
  exact ⟨rfl, rfl⟩

/-- The selection of the included predetermined variables `x̃` from `x = (x̃', x₂')'`. -/
def limlSel (Kt K2 : Type*) [DecidableEq Kt] [DecidableEq K2] : Matrix (Kt ⊕ K2) Kt ℝ :=
  Matrix.of fun a j => if a = Sum.inl j then 1 else 0

omit [Fintype Mm] [DecidableEq Mm] [Fintype K] [DecidableEq K] in
/-- **Hayashi, p. 541** ("`k = 1` in this case", cited to Davidson–MacKinnon, p. 647): if the
equation is just identified, i.e. the number of excluded predetermined variables equals the
number `Mₘ` of included endogenous variables (`K = Lₘ`), then `W̃ − W = (PM̃[y : Ỹ])'(PM̃[y : Ỹ])`
is singular (`X'M̃[y : Ỹ]` has at most `Mₘ` nonzero rows, as `X̃'M̃ = 0`, against `1 + Mₘ`
columns), so `k = 1` and `LR = n log k = 0`. -/
theorem liml_just_identified {n Kt K2 Mt : Type*} [Fintype n] [DecidableEq n] [Fintype Kt]
    [DecidableEq Kt] [Fintype K2] [DecidableEq K2] [Fintype Mt]
    (hcard : Fintype.card K2 = Fintype.card Mt) (X : Matrix n (Kt ⊕ K2) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (hXt : ((X * limlSel Kt K2)ᵀ * (X * limlSel Kt K2)).det ≠ 0)
    (Yb : Matrix n (Unit ⊕ Mt) ℝ) (hW : (Ybᵀ * annMat X * Yb).PosDef) (nn : ℝ) :
    limlK (Ybᵀ * annMat (X * limlSel Kt K2) * Yb) (Ybᵀ * annMat X * Yb) = 1 ∧
      nn * Real.log (limlK (Ybᵀ * annMat (X * limlSel Kt K2) * Yb) (Ybᵀ * annMat X * Yb)) = 0 := by
  classical
  set S := limlSel Kt K2
  set Mt' := annMat (X * S)
  obtain ⟨heq, hpsd⟩ := liml_W_sub X hX S hXt Yb
  have hXS : ∀ t j, (X * S) t j = X t (Sum.inl j) := fun t j => by
    simp [S, limlSel, Matrix.mul_apply]
  have hM0 : (X * S)ᵀ * Mt' = 0 := by
    have h := idem_annMat_mul_self (X * S) hXt
    have h' := congrArg transpose h
    rwa [transpose_mul, idem_annMat_transpose, transpose_zero] at h'
  have hrow : ∀ j c, (Xᵀ * Mt' * Yb) (Sum.inl j) c = 0 := fun j c => by
    have : (Xᵀ * Mt' * Yb) (Sum.inl j) c = ((X * S)ᵀ * Mt' * Yb) j c := by
      simp only [Matrix.mul_apply, transpose_apply, hXS]
    rw [this, hM0, Matrix.zero_mul, Matrix.zero_apply]
  set F : Matrix K2 (Unit ⊕ Mt) ℝ := Matrix.of fun k c => (Xᵀ * Mt' * Yb) (Sum.inr k) c
  have hdim : Module.finrank ℝ (K2 → ℝ) < Module.finrank ℝ (Unit ⊕ Mt → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨b, hbker, hb⟩ := Submodule.ne_bot_iff _ |>.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toLin' F) hdim)
  have hFb : F *ᵥ b = 0 := by simpa using hbker
  have hAb : (Xᵀ * Mt' * Yb) *ᵥ b = 0 := by
    funext a
    cases a with
    | inl j => simp [mulVec, dotProduct, hrow]
    | inr k => simpa [F, mulVec, dotProduct] using congrFun hFb k
  have hGb : (projMat X * Mt' * Yb) *ᵥ b = 0 := by
    rw [show projMat X * Mt' * Yb = X * (Xᵀ * X)⁻¹ * (Xᵀ * Mt' * Yb) by
      simp only [projMat, Matrix.mul_assoc], ← mulVec_mulVec, hAb, mulVec_zero]
  have hb0 : (Ybᵀ * Mt' * Yb - Ybᵀ * annMat X * Yb) *ᵥ b = 0 := by
    rw [heq, ← mulVec_mulVec, hGb, mulVec_zero]
  exact liml_k_eq_one hW hpsd hb hb0 nn

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises of Chapter 8 (Hayashi, pp. 551–555)

* `exercise_8_1`: `|(1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'| ≥ |(1/n)Σv̂_tv̂_t'|` via the
  add-and-subtract decomposition and `|A + B| ≥ |A|` for positive semidefinite `A`, `B`.
* `exercise_8_2_pop`, `exercise_8_2_posDef`, `exercise_8_2`: `E[(y − Π'x)(y − Π'x)'] =
  Ω₀ + (Π₀ − Π)'E(xx')(Π₀ − Π)`, positive definite, and (strong law) `Ω̂(Π)` is positive
  definite almost surely for all sufficiently large `n`.
* `exercise_8_3_a`: `E(x z_m') = E(xx')[Π₀S_m' : C_m']`, so the rank condition is that
  `[Π₀S_m' : C_m']` have full column rank; `exercise_8_3_c`: the limit
  `Γ₀⁻¹Σ₀(Γ₀⁻¹)' + [Π₀' + Γ⁻¹B]E(xx')[Π₀' + Γ⁻¹B]'` of `Ω̂(δ)` ((7), part (b) is
  `exercise_8_2_pop`) has its smallest determinant only where `ΓΠ₀' + B = 0`;
  `exercise_8_3_d`: (8) for Example 8.1; `exercise_8_3_e`: row `m` of `ΓΠ₀' + B = 0` is (10);
  `exercise_8_3_f`: `δ_m = δ₀ₘ` is the only solution iff the rank condition holds;
  `exercise_8_3_g`: then `(Γ₀, B₀)` is the only solution.
* `exercise_8_4`: an instrument `x_K` excluded from every equation changes neither the rank
  condition nor the 3SLS (= FIML) asymptotic variance (4.5.15).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.MatrixAlgebra Econometrics.Asymptotics

variable {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]

/-- **Hayashi, Analytical Exercise 1**, p. 551: if `X'X` is nonsingular, then for every `Π`,
`|(1/n)Σ(y_t − Π'x_t)(y_t − Π'x_t)'| ≥ |(1/n)Σv̂_tv̂_t'|` with `v̂_t = y_t − Π̂'x_t`: the
add-and-subtract decomposition (`mvr_omegaHat_decomp`) and `|A + B| ≥ |A|` for positive
semidefinite `A`, `B` (`mvr_det_add_le`). -/
theorem exercise_8_1 {n : ℕ} (Y : Matrix (Fin n) M ℝ) (X : Matrix (Fin n) K ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (Pm : Matrix K M ℝ) :
    mvrOmegaHat Y X Pm = mvrOmegaHat Y X (mvrPiHat Y X) +
        (n : ℝ)⁻¹ • ((mvrPiHat Y X - Pm)ᵀ * (Xᵀ * X) * (mvrPiHat Y X - Pm)) ∧
      (mvrOmegaHat Y X (mvrPiHat Y X)).det ≤ (mvrOmegaHat Y X Pm).det :=
  ⟨mvr_omegaHat_decomp Y X hX Pm, (eq_8_4_14 Y X hX Pm).1⟩

/-- The second-moment matrix `E[uu']` of a random vector, entry by entry. -/
noncomputable def exMom {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Ω → ι → ℝ)
    (w : Ω → κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => ∫ ω, u ω i * w ω j ∂P

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[(a + b)w'] = E[aw'] + E[bw']`. -/
theorem exMom_add_left {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → ι → ℝ}
    {w : Ω → κ → ℝ} (ha : ∀ i j, Integrable (fun ω => a ω i * w ω j) P)
    (hb : ∀ i j, Integrable (fun ω => b ω i * w ω j) P) :
    exMom P (fun ω => a ω + b ω) w = exMom P a w + exMom P b w := by
  ext i j
  simp only [exMom, of_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  exact integral_add (ha i j) (hb i j)

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[w(a + b)'] = E[wa'] + E[wb']`. -/
theorem exMom_add_right {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b : Ω → κ → ℝ}
    {w : Ω → ι → ℝ} (ha : ∀ i j, Integrable (fun ω => w ω i * a ω j) P)
    (hb : ∀ i j, Integrable (fun ω => w ω i * b ω j) P) :
    exMom P w (fun ω => a ω + b ω) = exMom P w a + exMom P w b := by
  ext i j
  simp only [exMom, of_apply, Matrix.add_apply, Pi.add_apply, mul_add]
  exact integral_add (ha i j) (hb i j)

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `E[(Au)w'] = A E[uw']`. -/
theorem exMom_mulVec_left {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {u : Ω → K → ℝ}
    {w : Ω → κ → ℝ} (h : ∀ k j, Integrable (fun ω => u ω k * w ω j) P) (A : Matrix ι K ℝ) :
    exMom P (fun ω => A *ᵥ u ω) w = A * exMom P u w := by
  ext i j
  simp only [exMom, of_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => ((h k j).const_mul (A i k)).congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ω
  ring

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- `E[w(Au)'] = E[wu']A'`. -/
theorem exMom_mulVec_right {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → K → ℝ} {w : Ω → ι → ℝ} (h : ∀ i k, Integrable (fun ω => w ω i * u ω k) P)
    (A : Matrix κ K ℝ) :
    exMom P w (fun ω => A *ᵥ u ω) = exMom P w u * Aᵀ := by
  ext i j
  simp only [exMom, of_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum,
    transpose_apply]
  rw [integral_finsetSum _ fun k _ => ((h i k).const_mul (A j k)).congr
    (ae_of_all _ fun ω => by ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_mul_const]
  congr 1
  funext ω
  ring

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552 (the population identity): if `y = Π₀'x + v` with
`E(xv') = 0` and square-integrable `x`, `v`, then for every `Π`,
`E[(y − Π'x)(y − Π'x)'] = E(vv') + (Π₀ − Π)'E(xx')(Π₀ − Π)`. (With `v = Γ₀⁻¹ε` and
`Π₀ − Π = −(Π₀' + Γ⁻¹B)'` this is also Analytical Exercise 3(b), (7).) -/
theorem exercise_8_2_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : Ω → K → ℝ}
    {v : Ω → M → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P) (hv : ∀ m, MemLp (fun ω => v ω m) 2 P)
    (horth : ∀ k m, ∫ ω, x ω k * v ω m ∂P = 0) (P0 Pm : Matrix K M ℝ) :
    exMom P (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω)
        (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω) =
      exMom P v v + (P0 - Pm)ᵀ * exMom P x x * (P0 - Pm) := by
  set D := P0 - Pm
  have hr : (fun ω => (P0ᵀ *ᵥ x ω + v ω) - Pmᵀ *ᵥ x ω) = fun ω => v ω + Dᵀ *ᵥ x ω := by
    funext ω
    simp only [D, transpose_sub, sub_mulVec]
    abel
  have hDx : ∀ m, MemLp (fun ω => (Dᵀ *ᵥ x ω) m) 2 P := fun m => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
  have hxv : exMom P x v = 0 := by ext k m; exact horth k m
  have hvx : exMom P v x = 0 := by
    ext m k
    simp only [exMom, of_apply, Matrix.zero_apply, mul_comm (v _ m)]
    exact horth k m
  have hvw : ∀ j, MemLp (fun ω => (v ω + Dᵀ *ᵥ x ω) j) 2 P := fun j => (hv j).add (hDx j)
  rw [hr, exMom_add_left (a := v) (b := fun ω => Dᵀ *ᵥ x ω)
      (fun i j => (hv i).integrable_mul (hvw j)) (fun i j => (hDx i).integrable_mul (hvw j)),
    exMom_add_right (a := v) (b := fun ω => Dᵀ *ᵥ x ω) (fun i j => (hv i).integrable_mul (hv j))
      (fun i j => (hv i).integrable_mul (hDx j)),
    exMom_add_right (a := v) (b := fun ω => Dᵀ *ᵥ x ω) (fun i j => (hDx i).integrable_mul (hv j))
      (fun i j => (hDx i).integrable_mul (hDx j)),
    exMom_mulVec_right (fun i k => (hv i).integrable_mul (hx k)),
    exMom_mulVec_left (fun k j => (hx k).integrable_mul (hv j)),
    exMom_mulVec_left (fun k j => (hx k).integrable_mul (hDx j)),
    exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), hvx, hxv, transpose_transpose]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.mul_assoc]

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552 (positive definiteness of the limit): if
`Ω₀ = E(vv')` is positive definite then so is `Ω₀ + (Π₀ − Π)'E(xx')(Π₀ − Π)` (`E(xx')` is
positive semidefinite, Ch 7's `ebas_quad`). -/
theorem exercise_8_2_posDef [Finite M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {x : Ω → Fin p → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P) {Om0 : Matrix M M ℝ}
    (hOm0 : Om0.PosDef) (D : Matrix (Fin p) M ℝ) :
    (Om0 + Dᵀ * exMom P x x * D).PosDef := by
  have := Fintype.ofFinite M
  classical
  refine loewner_posDef_add hOm0 ?_
  have hS : (exMom P x x).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun h => ?_
    · refine IsHermitian.ext fun i j => ?_
      simp only [exMom, of_apply, star_trivial, mul_comm]
    · rw [star_trivial]
      have := Hayashi.ExtremumEstimators.ebas_quad hx h
      rw [show exMom P x x = Hayashi.ExtremumEstimators.ebasMxx P x from rfl, this]
      exact integral_nonneg fun ω => sq_nonneg _
  have h := hS.conjTranspose_mul_mul_same D
  rwa [conjTranspose_eq_transpose_of_trivial] at h

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- The data matrix `Y` of the first `n` observations `(y_t, x_t)`. -/
def exYdat {Ω : Type*} (W : ℕ → Ω → (M → ℝ) × (K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) M ℝ := Matrix.of fun t m => (W t ω).1 m

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- The regressor data matrix `X` of the first `n` observations. -/
def exXdat {Ω : Type*} (W : ℕ → Ω → (M → ℝ) × (K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) K ℝ := Matrix.of fun t k => (W t ω).2 k

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 2**, p. 552: for an i.i.d. sample `(y_t, x_t)` with
`y_t = Π₀'x_t + v_t`, `E(x_tv_t') = 0`, square-integrable `x_t`, `v_t` and `Ω₀ = E(v_tv_t')`
positive definite, `Ω̂(Π)` is positive definite with probability one for all sufficiently large
`n` (strong law of large numbers, F4's `lln_slln`, plus continuity of the determinant). -/
theorem exercise_8_2 [Finite M] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {p : ℕ} {W : ℕ → Ω → (M → ℝ) × (Fin p → ℝ)} (hW : RandomSample P W)
    (P0 : Matrix (Fin p) M ℝ) (hx : ∀ k, MemLp (fun ω => (W 0 ω).2 k) 2 P)
    (hv : ∀ m, MemLp (fun ω => ((W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2) m) 2 P)
    (horth : ∀ k m, ∫ ω, (W 0 ω).2 k * ((W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2) m ∂P = 0)
    (hOm0 : (exMom P (fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2)
      (fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2)).PosDef) (Pm : Matrix (Fin p) M ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm).PosDef := by
  have := Fintype.ofFinite M
  classical
  set v : Ω → M → ℝ := fun ω => (W 0 ω).1 - P0ᵀ *ᵥ (W 0 ω).2
  set L := exMom P v v + (P0 - Pm)ᵀ * exMom P (fun ω => (W 0 ω).2) (fun ω => (W 0 ω).2) *
    (P0 - Pm)
  have hLpd : L.PosDef := exercise_8_2_posDef hx hOm0 (P0 - Pm)
  have hpop := exercise_8_2_pop (x := fun ω => (W 0 ω).2) (v := v) hx hv horth P0 Pm
  set g : (M → ℝ) × (Fin p → ℝ) → M → ℝ := fun w => w.1 - Pmᵀ *ᵥ w.2
  have hrw : (fun ω => (P0ᵀ *ᵥ (W 0 ω).2 + v ω) - Pmᵀ *ᵥ (W 0 ω).2) = fun ω => g (W 0 ω) := by
    funext ω
    simp only [v, g]
    abel
  rw [hrw] at hpop
  have hgm : Measurable g := by
    refine measurable_fst.sub ?_
    exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
      measurable_snd
  have hL2 : ∀ m, MemLp (fun ω => g (W 0 ω) m) 2 P := fun m => by
    have h2 : MemLp (fun ω => ((P0 - Pm)ᵀ *ᵥ (W 0 ω).2) m) 2 P := by
      simp only [mulVec, dotProduct]
      exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
    have e : (fun ω => g (W 0 ω) m) = fun ω => v ω m + ((P0 - Pm)ᵀ *ᵥ (W 0 ω).2) m := by
      funext ω
      simp only [g, v, Pi.sub_apply, transpose_sub, sub_mulVec]
      ring
    rw [e]
    exact (hv m).add h2
  have hslln : ∀ i j, ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean
      (fun t ω => g (W t ω) i * g (W t ω) j) n ω) atTop (𝓝 (L i j)) := fun i j => by
    have hrs : RandomSample P (fun t ω => g (W t ω) i * g (W t ω) j) :=
      hW.comp (((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply j).comp hgm))
    have h := lln_slln hrs ((hL2 i).integrable_mul (hL2 j))
    have hLij : L i j = ∫ ω, g (W 0 ω) i * g (W 0 ω) j ∂P := by
      rw [show L = exMom P (fun ω => g (W 0 ω)) (fun ω => g (W 0 ω)) from hpop.symm]
      rfl
    rw [hLij]
    exact h
  have hall : ∀ᵐ ω ∂P, ∀ ij : M × M, Tendsto (fun n => sampleMean
      (fun t ω => g (W t ω) ij.1 * g (W t ω) ij.2) n ω) atTop (𝓝 (L ij.1 ij.2)) :=
    ae_all_iff.2 fun ij => hslln ij.1 ij.2
  filter_upwards [hall] with ω hω
  have hent : ∀ n (i j : M), mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm i j =
      sampleMean (fun t ω => g (W t ω) i * g (W t ω) j) n ω := fun n i j => by
    rw [eq_8_4_10, sampleMean, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hT : Tendsto (fun n => mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm) atTop (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [hent]
    exact hω (i, j)
  have hdet := ((continuous_id.matrix_det).tendsto L).comp hT
  have hev : ∀ᶠ n in atTop, 0 < (mvrOmegaHat (exYdat W n ω) (exXdat W n ω) Pm).det :=
    hdet.eventually (lt_mem_nhds hLpd.det_pos)
  filter_upwards [hev] with n hn
  exact (mvr_omegaHat_psd _ _ Pm).posDef_iff_det_ne_zero.2 hn.ne'

/-! ### Analytical Exercise 3: identification in FIML -/

omit [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K] in
/-- `E[x(a', b')'] = [E(xa') : E(xb')]`. -/
theorem exMom_sumElim {Ω ι α β : Type*} [MeasurableSpace Ω] (P : Measure Ω) (x : Ω → ι → ℝ)
    (a : Ω → α → ℝ) (b : Ω → β → ℝ) :
    exMom P x (fun ω => Sum.elim (a ω) (b ω)) = Matrix.fromCols (exMom P x a) (exMom P x b) := by
  ext k c
  cases c <;> rfl

omit [DecidableEq M] in
/-- **Hayashi, Analytical Exercise 3(a)**, p. 553, (6): with `y = Π₀'x + v`, `E(xv') = 0` and
`z_m = (S_my, C_mx)`, `E(x z_m') = E(xx')[Π₀S_m' : C_m']`; hence (`E(xx')` nonsingular) the rank
condition for equation `m` holds iff `[Π₀S_m' : C_m']` has full column rank. -/
theorem exercise_8_3_a {Ω Mm Km : Type*} [MeasurableSpace Ω] [Fintype Mm] [Fintype Km]
    {P : Measure Ω} {x : Ω → K → ℝ} {v : Ω → M → ℝ} (hx : ∀ k, MemLp (fun ω => x ω k) 2 P)
    (hv : ∀ m, MemLp (fun ω => v ω m) 2 P) (horth : ∀ k m, ∫ ω, x ω k * v ω m ∂P = 0)
    (P0 : Matrix K M ℝ) (S : Matrix Mm M ℝ) (C : Matrix Km K ℝ) :
    exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω)) (C *ᵥ x ω)) =
        exMom P x x * Matrix.fromCols (P0 * Sᵀ) Cᵀ ∧
      ((exMom P x x).det ≠ 0 →
        (Function.Injective (exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω))
          (C *ᵥ x ω))).mulVec ↔ Function.Injective (Matrix.fromCols (P0 * Sᵀ) Cᵀ).mulVec)) := by
  have hPx : ∀ m, MemLp (fun ω => (P0ᵀ *ᵥ x ω) m) 2 P := fun m => by
    simp only [mulVec, dotProduct]
    exact memLp_finsetSum _ fun k _ => (hx k).const_mul _
  have hy : ∀ m, MemLp (fun ω => (P0ᵀ *ᵥ x ω + v ω) m) 2 P := fun m => (hPx m).add (hv m)
  have hxv : exMom P x v = 0 := by ext k m; exact horth k m
  have hxy : exMom P x (fun ω => P0ᵀ *ᵥ x ω + v ω) = exMom P x x * P0 := by
    rw [exMom_add_right (a := fun ω => P0ᵀ *ᵥ x ω) (b := v)
      (fun k m => (hx k).integrable_mul (hPx m)) (fun k m => (hx k).integrable_mul (hv m)),
      exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), hxv, add_zero,
      transpose_transpose]
  have e : exMom P x (fun ω => Sum.elim (S *ᵥ (P0ᵀ *ᵥ x ω + v ω)) (C *ᵥ x ω)) =
      exMom P x x * Matrix.fromCols (P0 * Sᵀ) Cᵀ := by
    rw [exMom_sumElim, exMom_mulVec_right (u := fun ω => P0ᵀ *ᵥ x ω + v ω)
      (fun k m => (hx k).integrable_mul (hy m)), hxy,
      exMom_mulVec_right (fun k l => (hx k).integrable_mul (hx l)), Matrix.mul_fromCols,
      Matrix.mul_assoc]
  refine ⟨e, fun hdet => ?_⟩
  have hu : IsUnit (exMom P x x).det := isUnit_iff_ne_zero.2 hdet
  rw [e]
  constructor
  · intro h a b hab
    exact h (by simp only [← mulVec_mulVec, hab])
  · intro h a b hab
    have hinv : ∀ z, (exMom P x x)⁻¹ *ᵥ (exMom P x x *ᵥ z) = z := fun z => by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    apply h
    have h2 := congrArg (fun z => (exMom P x x)⁻¹ *ᵥ z) hab
    simpa only [hinv] using h2

omit [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(c)**, p. 554: if `A = Γ₀⁻¹Σ₀(Γ₀⁻¹)'` and `E(xx')` are
positive definite and `Γ` nonsingular, the limit (7),
`A + [Π₀' + Γ⁻¹B]E(xx')[Π₀' + Γ⁻¹B]'`, has determinant at least `|A|`, with equality only if
`ΓΠ₀' + B = 0` (strict `|A + B| > |A|`, `mvr_det_add_strict`). -/
theorem exercise_8_3_c [DecidableEq M] {A : Matrix M M ℝ} {Sk : Matrix K K ℝ}
    (hA : A.PosDef) (hS : Sk.PosDef) {G : Matrix M M ℝ} (hG : G.det ≠ 0) (P0 : Matrix K M ℝ)
    (B : Matrix M K ℝ) :
    A.det ≤ (A + (P0ᵀ + G⁻¹ * B) * Sk * (P0ᵀ + G⁻¹ * B)ᵀ).det ∧
      ((A + (P0ᵀ + G⁻¹ * B) * Sk * (P0ᵀ + G⁻¹ * B)ᵀ).det = A.det → G * P0ᵀ + B = 0) := by
  set D := P0ᵀ + G⁻¹ * B
  have hpsd : (D * Sk * Dᵀ).PosSemidef := by
    have h := hS.posSemidef.conjTranspose_mul_mul_same Dᵀ
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  refine ⟨mvr_det_add_le hA.posSemidef hpsd, fun he => ?_⟩
  have h0 := mvr_det_add_strict hA hpsd he
  have hD : D = 0 := by
    have hcol : ∀ m, Dᵀ *ᵥ Pi.single m 1 = 0 := fun m => by
      by_contra hne
      have hpos := hS.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      have : Pi.single m 1 ⬝ᵥ ((D * Sk * Dᵀ) *ᵥ Pi.single m 1) = 0 := by rw [h0]; simp
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at this
      linarith
    ext m k
    have := congrFun (hcol m) k
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  calc G * P0ᵀ + B = G * D := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu, Matrix.one_mul]
    _ = 0 := by rw [hD, Matrix.mul_zero]

/-- **Hayashi, Analytical Exercise 3(d)**, p. 554, (8), for Example 8.1 with `y = (p, q)'`,
`x = (1, a, w)'`, `δ₁ = (γ₁₁, β₁₁, β₁₂)'`, `S₁ = [1 0]`, `C₁ = [1 0 0; 0 1 0]` and
`e₁' = (0, 1, 0, 0, 0)`: `e₁' − δ₁'diag(S₁, C₁) = (−γ₁₁, 1, −β₁₁, −β₁₂, 0)`, the first row of
`[Γ₀ : B₀]` in (8.5.14). -/
theorem exercise_8_3_d (g11 b11 b12 : ℝ) :
    ![0, 1, 0, 0, 0] - ![g11, b11, b12] ᵥ* !![1, 0, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0] =
      ![-g11, 1, -b11, -b12, 0] := by
  ext i
  fin_cases i <;> simp

omit [Fintype K] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(e)**, p. 554, (9)–(11): with row `m` of `[Γ : B]` equal to
`e_m' − (γ_m'S_m, β_m'C_m)`, row `m` of `ΓΠ₀' + B = [Γ : B][Π₀ : I]'` vanishes iff
`δ_m'[S_mΠ₀' ; C_m] = π₀ₘ'`, `π₀ₘ = Π₀e_m`; transposed:
`[Π₀S_m' : C_m'](γ_m, β_m) = π₀ₘ`. -/
theorem exercise_8_3_e {Mm Km : Type*} [Fintype Mm] [Fintype Km] (P0 : Matrix K M ℝ)
    (S : Matrix Mm M ℝ) (C : Matrix Km K ℝ) (em : M → ℝ) (γ : Mm → ℝ) (β : Km → ℝ) :
    P0 *ᵥ (em - Sᵀ *ᵥ γ) + -(Cᵀ *ᵥ β) = 0 ↔
      Matrix.fromCols (P0 * Sᵀ) Cᵀ *ᵥ Sum.elim γ β = P0 *ᵥ em := by
  rw [fromCols_mulVec_sumElim, mulVec_sub, ← mulVec_mulVec]
  constructor <;> intro h
  · apply eq_of_sub_eq_zero
    rw [show P0 *ᵥ (Sᵀ *ᵥ γ) + Cᵀ *ᵥ β - P0 *ᵥ em =
      -(P0 *ᵥ em - P0 *ᵥ (Sᵀ *ᵥ γ) + -(Cᵀ *ᵥ β)) by abel, h, neg_zero]
  · rw [← h]
    abel

/-- **Hayashi, Analytical Exercise 3(f)**, p. 554: if `Ax = y` has the solution `x₀`
(`δ_m = δ₀ₘ` solves (10)), it is the only solution iff `A` has full column rank (`Ax = 0 ⇒ x = 0`)
— with `A = [Π₀S_m' : C_m']`, iff the rank condition holds (`exercise_8_3_a`). -/
theorem exercise_8_3_f {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) {x₀ : κ → ℝ} {y : ι → ℝ}
    (h : A *ᵥ x₀ = y) : (∀ x, A *ᵥ x = y → x = x₀) ↔ Function.Injective A.mulVec := by
  constructor
  · intro hu a b hab
    have h1 : A *ᵥ (a - b + x₀) = y := by rw [mulVec_add, mulVec_sub, hab, sub_self, zero_add, h]
    have := hu _ h1
    have : a - b = 0 := by linear_combination this
    exact sub_eq_zero.1 this
  · intro hinj x hx
    exact hinj (hx.trans h.symm)

omit [Fintype K] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 3(g)**, p. 554: each element of `δ` appears in `(Γ, B)` once, so
if every row's coefficients are pinned down then so is `(Γ, B)`: if `ΓΠ₀' + B = 0` forces
`δ_m = δ₀ₘ` for every equation, then the only solution of `ΓΠ₀' + B = 0` within the
parameterisation is `(Γ₀, B₀)`. -/
theorem exercise_8_3_g {Mm Km : M → Type*} [∀ m, Fintype (Mm m)] [∀ m, Fintype (Km m)]
    (P0 : Matrix K M ℝ) (S : ∀ m, Matrix (Mm m) M ℝ) (C : ∀ m, Matrix (Km m) K ℝ)
    (em : M → M → ℝ) (γ₀ γ : ∀ m, Mm m → ℝ) (β₀ β : ∀ m, Km m → ℝ)
    (huniq : ∀ m (g : Mm m → ℝ) (b : Km m → ℝ),
      P0 *ᵥ (em m - (S m)ᵀ *ᵥ g) + -((C m)ᵀ *ᵥ b) = 0 → g = γ₀ m ∧ b = β₀ m)
    (h : ∀ m, P0 *ᵥ (em m - (S m)ᵀ *ᵥ γ m) + -((C m)ᵀ *ᵥ β m) = 0) :
    (fun m => em m - (S m)ᵀ *ᵥ γ m) = (fun m => em m - (S m)ᵀ *ᵥ γ₀ m) ∧
      (fun m => -((C m)ᵀ *ᵥ β m)) = fun m => -((C m)ᵀ *ᵥ β₀ m) := by
  refine ⟨funext fun m => ?_, funext fun m => ?_⟩
  · rw [(huniq m _ _ (h m)).1]
  · rw [(huniq m _ _ (h m)).2]

/-! ### Analytical Exercise 4: instruments outside the system -/

omit [Fintype M] [DecidableEq M] [DecidableEq K] in
/-- **Hayashi, Analytical Exercise 4**, p. 555: if an instrument (`none`, the last element `x_K`)
appears in no equation, the corresponding row of `G_m = [Π₀S_m' : C_m']` is zero
(`Π₀ = [Π̃₀; 0']`, the last row of `C_m'` is zero). Then dropping it changes neither the rank
condition (`G_m` and `G̃_m` have the same kernel) nor the blocks
`E(z_mx')E(xx')⁻¹E(xz_h') = G_m'E(xx')G_h = G̃_m'E(x̃x̃')G̃_h` of the 3SLS (= FIML) asymptotic
variance (4.5.15). -/
theorem exercise_8_4 {L L' : Type*} [Fintype L] (G : Matrix (Option K) L ℝ)
    (G' : Matrix (Option K) L' ℝ) (hG : ∀ l, G none l = 0) (hG' : ∀ l, G' none l = 0)
    (Sxx : Matrix (Option K) (Option K) ℝ) :
    (Function.Injective G.mulVec ↔ Function.Injective (G.submatrix some id).mulVec) ∧
      Gᵀ * Sxx * G' = (G.submatrix some id)ᵀ * Sxx.submatrix some some * G'.submatrix some id := by
  have hrow : ∀ v : L → ℝ,
      G *ᵥ v = fun o => Option.elim o 0 fun k => (G.submatrix some id *ᵥ v) k :=
    fun v => by
      funext o
      cases o with
      | none => simp [mulVec, dotProduct, hG]
      | some k => rfl
  refine ⟨⟨fun h a b hab => h ?_, fun h a b hab => h ?_⟩, ?_⟩
  · rw [hrow, hrow, hab]
  · funext k
    have := congrFun hab (some k)
    rwa [hrow, hrow] at this
  · ext l l'
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_option, hG, hG', zero_mul, mul_zero,
      zero_add, submatrix_apply, id]

end Hayashi.MaximumLikelihoodExamples

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions of Chapter 8 (Hayashi, pp. 510–551)

* `review_8_1_1_a`, `review_8_1_1_b`: score, Hessian and the conditional information matrix
  equality for a general binary model `f(y = 1 | x) = F(x'θ)` (in the index `v = x'θ`).
* `review_8_2_1`: `E(y² | x, in sample) = γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]`;
  `review_8_2_2_b`: the likelihood equations hold iff the `K + 1` GMM moment conditions do.
* `review_8_3_1`: `E(y | x) = [1 − Φ(v)][x'β₀ + σ₀λ(v)] + Φ(v)c` for the Tobit model;
  `review_8_3_2`: the Tobit Hessian (8.3.12) is negative semidefinite.
* `review_8_5_2`: with an excluded instrument the reduced-form projections on `x` and `x̃` agree.
* `review_8_5_1`: the change-of-variables formula for `y = Γ⁻¹(ε − Bx)`, and the resulting log
  likelihood is (8.5.16)/(8.5.19); `review_8_5_3`: in a SUR model no two dependent variables
  coincide.
* `review_8_1_3`: with serial correlation `Avar = Ψ⁻¹ΣΨ⁻¹ ≠ −Ψ⁻¹`; `review_8_6_1_a`: the SUR
  sampling error of Review Question 8.6.1.
* `review_8_6_1_b`: `σ¹¹σ₁₂ + σ¹²σ₂₂ = 0`, so the bias term of Review Question 8.6.1 vanishes.
* `review_8_7_1_a`, `review_8_7_1_b`: the AR(1) score, `E[s(w_t; θ₀) | y_{t−1}, …] = 0`, hence a
  martingale difference sequence (for AR(p) too: the regressors `x_t` are arbitrary
  past-measurable vectors).

Answered elsewhere: Review Question 8.1.2 is `eq_8_1_7`, `eq_8_1_8`; 8.1.3 is `logit_consistent`
(no random sample needed); 8.2.2(a) is `trunc_score_mean`; 8.4.1 is `eq_8_4_9`. Not
formalised: 8.3.3 (Tobit consistency for ergodic stationary data; concavity is
`tobit_concave`).
-/

namespace Hayashi.MaximumLikelihoodExamples

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.ExtremumEstimators
open scoped ENNReal NNReal

/-! ### §8.1 -/

/-- **Hayashi, Review Question 8.1.1(a)**, pp. 510–511: for `f(y = 1 | x) = F(v)`, `v = x'θ`, with
density `f = F'`, the index derivatives of `log f(y | x)` are the score factor
`(y − F)/(F(1 − F)) · f` and the Hessian factor
`−[(y − F)/(F(1 − F))]²f² + [(y − F)/(F(1 − F))]f'` (the score and Hessian are these times `x`
and `xx'`). -/
theorem review_8_1_1_a {F f : ℝ → ℝ} {f' v : ℝ} (hF : ∀ u, HasDerivAt F (f u) u)
    (hf : HasDerivAt f f' v) (h0 : ∀ u, 0 < F u) (h1 : ∀ u, F u < 1) (y : Bool) :
    HasDerivAt (fun u => if y then Real.log (F u) else Real.log (1 - F u))
        (((y.toNat : ℝ) - F v) / (F v * (1 - F v)) * f v) v ∧
      HasDerivAt (fun u => ((y.toNat : ℝ) - F u) / (F u * (1 - F u)) * f u)
        (-(((y.toNat : ℝ) - F v) / (F v * (1 - F v))) ^ 2 * f v ^ 2 +
          ((y.toNat : ℝ) - F v) / (F v * (1 - F v)) * f') v := by
  have hF0 := (h0 v).ne'
  have hF1 : 1 - F v ≠ 0 := by linarith [h1 v]
  have hFF : F v * (1 - F v) ≠ 0 := mul_ne_zero hF0 hF1
  have hden : HasDerivAt (fun u => F u * (1 - F u)) (f v * (1 - F v) + F v * -f v) v :=
    (hF v).mul ((hF v).const_sub 1)
  constructor
  · cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.cast_zero]
      convert ((hF v).const_sub 1).log hF1 using 1
      field_simp
      ring
    · simp only [↓reduceIte, Bool.toNat_true, Nat.cast_one]
      convert (hF v).log hF0 using 1
      field_simp
  · cases y
    · simp only [Bool.toNat_false, Nat.cast_zero]
      have h := (((hF v).const_sub (0 : ℝ)).div hden hFF).mul hf
      convert h using 1
      simp only [Pi.div_apply]
      field_simp
      ring
    · simp only [Bool.toNat_true, Nat.cast_one]
      have h := (((hF v).const_sub (1 : ℝ)).div hden hFF).mul hf
      convert h using 1
      simp only [Pi.div_apply]
      field_simp
      ring

/-- **Hayashi, Review Question 8.1.1(b)**, p. 511, conditional on `x`: with probabilities
`F(v)`, `1 − F(v)`, the expected second term of the Hessian vanishes and
`E[s² | x] = −E[H | x] = f²/[F(1 − F)]` (times `xx'`): the conditional information matrix
equality (8.1.12) for a general c.d.f. `F`. -/
theorem review_8_1_1_b (F f f' : ℝ) (h0 : 0 < F) (h1 : F < 1) :
    F * ((1 - F) / (F * (1 - F)) * f) ^ 2 + (1 - F) * ((0 - F) / (F * (1 - F)) * f) ^ 2 =
      -(F * (-((1 - F) / (F * (1 - F))) ^ 2 * f ^ 2 + (1 - F) / (F * (1 - F)) * f') +
        (1 - F) * (-((0 - F) / (F * (1 - F))) ^ 2 * f ^ 2 + (0 - F) / (F * (1 - F)) * f')) ∧
      F * ((1 - F) / (F * (1 - F)) * f') + (1 - F) * ((0 - F) / (F * (1 - F)) * f') = 0 ∧
      F * ((1 - F) / (F * (1 - F)) * f) ^ 2 + (1 - F) * ((0 - F) / (F * (1 - F)) * f) ^ 2 =
        f ^ 2 / (F * (1 - F)) := by
  have hF0 := h0.ne'
  have hF1 : 1 - F ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Hayashi, Review Question 8.1.3** (second half), p. 511: with serially correlated
observations the long-run variance of the score is `Σ = Γ₀ + Γ₁ + Γ₁' + ⋯` while the information
matrix equality only gives `Γ₀ = E[ss'] = −Ψ`, `Ψ = E[H]`; then the asymptotic variance
`Ψ⁻¹ΣΨ⁻¹` (Proposition 7.8) is not the "negative of the inverse Hessian" `−Ψ⁻¹` as soon as the
autocovariance terms do not cancel (here one lag, `Γ₁ + Γ₁' ≠ 0`). -/
theorem review_8_1_3 {p : ℕ} {Ψ G1 : Matrix (Fin p) (Fin p) ℝ} (hΨ : Ψ.det ≠ 0)
    (hG : G1 + G1ᵀ ≠ 0) : Ψ⁻¹ * (-Ψ + G1 + G1ᵀ) * Ψ⁻¹ ≠ -Ψ⁻¹ := by
  intro h
  have hu : IsUnit Ψ.det := isUnit_iff_ne_zero.2 hΨ
  set X := -Ψ + G1 + G1ᵀ
  have e1 : Ψ * (Ψ⁻¹ * X * Ψ⁻¹) * Ψ = X := by
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have e2 : Ψ * (-Ψ⁻¹) * Ψ = -Ψ := by
    rw [Matrix.mul_neg, mul_nonsing_inv _ hu, Matrix.neg_mul, Matrix.one_mul]
  have hX : X = -Ψ := by rw [← e1, h, e2]
  apply hG
  have e3 : G1 + G1ᵀ = X - -Ψ := by simp only [X]; abel
  rw [e3, hX, sub_self]

/-! ### §8.2 -/

/-- **Hayashi, Review Question 8.2.1**, p. 517: from (8.2.6)–(8.2.7), with `δ = β/σ`, `γ = 1/σ`,
`v = γc − x'δ`: `E(y² | x, in sample) = γ⁻²[1 + λ(v)γc + (x'δ)² + λ(v)x'δ]` (F3's
`tn_second_moment_Ioi` in the original parameters). -/
theorem review_8_2_1 {K : ℕ} (c : ℝ) (x : Fin K → ℝ) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    ∫ y, y ^ 2 ∂((gaussianReal (x ⬝ᵥ Fin.init l / l (Fin.last K))
      ((l (Fin.last K) ^ 2)⁻¹).toNNReal)[|Set.Ioi c]) =
      (l (Fin.last K))⁻¹ ^ 2 * (1 + millsUpper (l (Fin.last K) * c - x ⬝ᵥ Fin.init l) *
        l (Fin.last K) * c + (x ⬝ᵥ Fin.init l) ^ 2 +
          millsUpper (l (Fin.last K) * c - x ⬝ᵥ Fin.init l) * (x ⬝ᵥ Fin.init l)) := by
  set g := l (Fin.last K)
  set a := x ⬝ᵥ Fin.init l
  set v : ℝ≥0 := ((g ^ 2)⁻¹).toNNReal
  have hv : v ≠ 0 := by simp only [v]; positivity
  have hvv : (v : ℝ) = (g ^ 2)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hsv : √(v : ℝ) = g⁻¹ := by rw [hvv, Real.sqrt_inv, Real.sqrt_sq hl.le]
  have harg : (c - a / g) / √(v : ℝ) = g * c - a := by rw [hsv]; field_simp
  rw [tn_second_moment_Ioi (a / g) hv c, harg, hsv, hvv]
  have hg := hl.ne'
  field_simp
  ring

/-- **Hayashi, Review Question 8.2.2(b)**, pp. 517–518: for `γ > 0`, `(δ, γ)` satisfies the
likelihood equations `Σₜ s(w_t; δ, γ) = 0` iff it satisfies the `K + 1` orthogonality conditions
`Σₜ g₁(w_t; δ, γ) = 0`, `Σₜ g₂(w_t; δ, γ) = 0` ((8.2.19)–(8.2.20)), because `s₁ = γg₁` and
`s₂ = −γg₂ + δ'g₁` (`trunc_score_eq_g`). -/
theorem review_8_2_2_b {K n : ℕ} (c : ℝ) (w : Fin n → ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) :
    ∑ t, truncS c (w t) l = 0 ↔ ∑ t, truncG1 c (w t) l = 0 ∧ ∑ t, truncG2 c (w t) l = 0 := by
  have hg := hl.ne'
  have h1 : ∀ i, (∑ t, truncS c (w t) l) (Fin.castSucc i) =
      l (Fin.last K) * (∑ t, truncG1 c (w t) l) i := fun i => by
    simp only [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (trunc_score_eq_g c (w t) hl).1 i
  have h2 : (∑ t, truncS c (w t) l) (Fin.last K) =
      -(l (Fin.last K) * ∑ t, truncG2 c (w t) l) + Fin.init l ⬝ᵥ ∑ t, truncG1 c (w t) l := by
    simp only [Finset.sum_apply, Finset.mul_sum, dotProduct_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨-, f2, f3⟩ := trunc_score_eq_g c (w t) hl
    rw [← f3]
    linarith
  constructor
  · intro hs
    have hG1 : ∑ t, truncG1 c (w t) l = 0 := by
      funext i
      have := h1 i
      rw [hs, Pi.zero_apply] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h hg
      · simpa using h
    refine ⟨hG1, ?_⟩
    have := h2
    rw [hs, hG1, dotProduct_zero, add_zero, Pi.zero_apply] at this
    have h0 : l (Fin.last K) * ∑ t, truncG2 c (w t) l = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hg
    · exact h
  · rintro ⟨hG1, hG2⟩
    funext i
    induction i using Fin.lastCases with
    | last => rw [h2, hG1, hG2]; simp
    | cast j => rw [h1, hG1]; simp

/-! ### §8.3 -/

/-- **Hayashi, Review Question 8.3.1**, p. 521: for the Tobit model, `y = max{y*, c}` with
`y* | x ~ N(x'β₀, σ₀²)`, `E(y | x) = [1 − Φ(v)][x'β₀ + σ₀λ(v)] + Φ(v)c`, `v = (c − x'β₀)/σ₀`. -/
theorem review_8_3_1 (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (c : ℝ) :
    ∫ t, max t c ∂(gaussianReal μ v) =
      (1 - normCDF ((c - μ) / √(v : ℝ))) * (μ + √(v : ℝ) * millsUpper ((c - μ) / √(v : ℝ))) +
        normCDF ((c - μ) / √(v : ℝ)) * c := by
  have e : (fun t : ℝ => max t c) =
      fun t => (Set.Ioi c).indicator id t + (Set.Iic c).indicator (fun _ => c) t := by
    funext t
    by_cases ht : c < t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioi c from ht),
        Set.indicator_of_notMem (show t ∉ Set.Iic c from not_le.2 ht), max_eq_left ht.le]
      simp
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi c from ht),
        Set.indicator_of_mem (show t ∈ Set.Iic c from not_lt.1 ht), max_eq_right (not_lt.1 ht),
        zero_add]
  have hid : Integrable id (gaussianReal μ v) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [e, integral_add (hid.indicator measurableSet_Ioi)
      ((integrable_const c).indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic]
  simp only [id, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  rw [tn_partial_mean_Ioi μ hv c, tn_prob_Iic μ hv c, millsUpper]
  have hQ : 0 < 1 - normCDF ((c - μ) / √(v : ℝ)) := by
    linarith [ncdf_lt_one ((c - μ) / √(v : ℝ))]
  field_simp

/-- **Hayashi, Review Question 8.3.2**, p. 521: the Tobit Hessian (8.3.12) is negative
semidefinite, `h'H(w; δ, γ)h ≤ 0` (using `λ(−v) + v ≥ 0`, i.e. `λ(t) ≥ t`). -/
theorem review_8_3_2 {K : ℕ} (c : ℝ) (w : ℝ × (Fin K → ℝ)) (l h : Fin (K + 1) → ℝ) :
    h ⬝ᵥ (tobitH c w l *ᵥ h) ≤ 0 := by
  rw [tobit_quad]
  split_ifs
  · nlinarith [sq_nonneg (truncU w ⬝ᵥ h), sq_nonneg ((l (Fin.last K))⁻¹),
      sq_nonneg (truncE K ⬝ᵥ h), mul_nonneg (sq_nonneg ((l (Fin.last K))⁻¹))
        (sq_nonneg (truncE K ⬝ᵥ h))]
  · have h1 := ncdf_millsUpper_pos (truncK c w.2 ⬝ᵥ l)
    have h2 := tn_millsUpper_gt (truncK c w.2 ⬝ᵥ l)
    have h3 : 0 ≤ millsUpper (truncK c w.2 ⬝ᵥ l) *
        (millsUpper (truncK c w.2 ⬝ᵥ l) - truncK c w.2 ⬝ᵥ l) :=
      mul_nonneg h1.le (by linarith)
    nlinarith [sq_nonneg (truncK c w.2 ⬝ᵥ h), mul_nonneg h3 (sq_nonneg (truncK c w.2 ⬝ᵥ h))]

/-! ### §8.5 -/

/-- **Hayashi, Review Question 8.5.1**, p. 537 (the change-of-variable formula): if `ε` has density
`f_ε` and `y = g(ε) = Γ⁻¹(ε − Bx)` with `Γ` nonsingular, then `y` has density
`|det Γ| f_ε(Γy + Bx)`: for every nonnegative measurable `q`,
`∫ q(Γ⁻¹(ε − Bx)) f_ε(ε) dε = ∫ q(y) |det Γ| f_ε(Γy + Bx) dy`. -/
theorem review_8_5_1 {M : Type*} [Fintype M] [DecidableEq M] {G : Matrix M M ℝ}
    (hG : G.det ≠ 0) (b : M → ℝ) {fε q : (M → ℝ) → ℝ≥0∞} (hf : Measurable fε)
    (hq : Measurable q) :
    ∫⁻ e, q (G⁻¹ *ᵥ (e - b)) * fε e =
      ∫⁻ y, ENNReal.ofReal |G.det| * fε (G *ᵥ y + b) * q y := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  set hfun : (M → ℝ) → ℝ≥0∞ := fun e => q (G⁻¹ *ᵥ (e - b)) * fε e
  have hcont : Continuous fun e : M → ℝ => G⁻¹ *ᵥ (e - b) :=
    Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const)
  have hhm : Measurable hfun := (hq.comp hcont.measurable).mul hf
  have hsub : ∀ y, hfun (G *ᵥ y + b) = q y * fε (G *ᵥ y + b) := fun y => by
    simp only [hfun, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hGu, one_mulVec]
  have hLm : Measurable (Matrix.toLin' G) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (f := Matrix.toLin' G) (by rw [LinearMap.det_toLin']; exact hG)
  have key : ∫⁻ y, hfun (G *ᵥ y + b) = ENNReal.ofReal |(G.det)⁻¹| * ∫⁻ e, hfun e := by
    have h1 : ∫⁻ y, hfun (G *ᵥ y + b) =
        ∫⁻ e, hfun (e + b) ∂(Measure.map (Matrix.toLin' G) volume) := by
      rw [lintegral_map (f := fun e => hfun (e + b))
        (hhm.comp (measurable_id.add measurable_const)) hLm]
      rfl
    rw [h1, hmap, lintegral_smul_measure, LinearMap.det_toLin', lintegral_add_right_eq_self,
      smul_eq_mul]
  have hprod : ENNReal.ofReal |G.det| * ENNReal.ofReal |(G.det)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hG, abs_one,
      ENNReal.ofReal_one]
  calc ∫⁻ e, q (G⁻¹ *ᵥ (e - b)) * fε e = ∫⁻ e, hfun e := rfl
    _ = ENNReal.ofReal |G.det| * ∫⁻ y, hfun (G *ᵥ y + b) := by
        rw [key, ← mul_assoc, hprod, one_mul]
    _ = ∫⁻ y, ENNReal.ofReal |G.det| * fε (G *ᵥ y + b) * q y := by
        rw [← lintegral_const_mul (f := fun y => hfun (G *ᵥ y + b)) _
          (hhm.comp ((Continuous.matrix_mulVec continuous_const continuous_id).add
            continuous_const).measurable)]
        refine lintegral_congr fun y => ?_
        rw [hsub, mul_assoc, mul_comm (q y)]

/-- **Hayashi, Review Question 8.5.1**, p. 537 (the log likelihood): with `f_ε` the `N(0, Σ)`
density (8.4.6), the log of the density `|det Γ| f_ε(Γy + Bx)` of `y | x` is (8.5.19), i.e.
(8.5.16), using `log(abs|Γ|) = ½log(|Γ|²)`. -/
theorem review_8_5_1_loglik {M K : Type*} [Fintype M] [DecidableEq M] [Fintype K]
    {G S : Matrix M M ℝ} (hG : G.det ≠ 0) (hS : S.PosDef) (B : Matrix M K ℝ) (y : M → ℝ)
    (x : K → ℝ) :
    Real.log (|G.det| * mvrDens (G *ᵥ y + B *ᵥ x) x 0 S) = fimlLogF y x G B S := by
  have hd : 0 < mvrDens (G *ᵥ y + B *ᵥ x) x 0 S := by
    unfold mvrDens
    have := hS.det_pos
    positivity
  rw [Real.log_mul (abs_ne_zero.2 hG) hd.ne', (eq_8_4_6_7 _ x 0 hS).1, mvrLogF, fimlLogF,
    det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, Real.log_pow, Real.log_abs]
  simp only [transpose_zero, zero_mulVec, sub_zero]
  push_cast
  ring

/-- **Hayashi, Review Question 8.5.2**, p. 537 (instruments outside the system): if `x_K`
(`none`) appears in no equation, the reduced-form coefficients on it vanish (`Π₀ = [Π̃₀; 0']`), so
`Π₀'x = Π̃₀'x̃`. Since `y = Π₀'x + v` with `E(xv') = 0` (hence also `E(x̃v') = 0`), the least
squares projections agree: `Ê*(y_m | x) = Π₀'x = Π̃₀'x̃ = Ê*(y_m | x̃)`. -/
theorem review_8_5_2 {M K : Type*} [Fintype K] (P0 : Matrix (Option K) M ℝ)
    (h0 : ∀ m, P0 none m = 0) (x : Option K → ℝ) :
    P0ᵀ *ᵥ x = (P0.submatrix some id)ᵀ *ᵥ fun k => x (some k) := by
  ext m
  simp [mulVec, dotProduct, Fintype.sum_option, h0]

/-- **Hayashi, Review Question 8.5.3**, pp. 537–538: in the SUR model (`z_t1`, `z_t2` subvectors of
`x_t`) two dependent variables cannot coincide. If `y_t1 = y_t2` then `ε_t1 − ε_t2 = x_t'α`; the
orthogonality conditions `E(x_tε_t') = 0` and nonsingular `E(x_tx_t')` force `α = 0`, so
`E[(ε_t1 − ε_t2)²] = 0` and `Σ₀ = E(ε_tε_t')` is not positive definite. -/
theorem review_8_5_3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {x : Ω → Fin p → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (hdet : (ebasMxx P x).det ≠ 0) {e1 e2 : Ω → ℝ} (he1 : MemLp e1 2 P) (he2 : MemLp e2 2 P)
    (h1 : ∀ k, ∫ ω, x ω k * e1 ω ∂P = 0) (h2 : ∀ k, ∫ ω, x ω k * e2 ω ∂P = 0) (α : Fin p → ℝ)
    (hα : ∀ ω, e1 ω - e2 ω = x ω ⬝ᵥ α) :
    α = 0 ∧ ¬ (Matrix.of ![![∫ ω, e1 ω * e1 ω ∂P, ∫ ω, e1 ω * e2 ω ∂P],
      ![∫ ω, e2 ω * e1 ω ∂P, ∫ ω, e2 ω * e2 ω ∂P]]).PosDef := by
  have hα0 : α = 0 := by
    have hzero : ebasMxx P x *ᵥ α = 0 := by
      funext k
      rw [ebas_mulVec hx α k, Pi.zero_apply]
      have e : (fun ω => x ω k * (x ω ⬝ᵥ α)) = fun ω => x ω k * e1 ω - x ω k * e2 ω := by
        funext ω
        rw [← hα, mul_sub]
      have i1 : Integrable (fun ω => x ω k * e1 ω) P := (hx k).integrable_mul he1
      have i2 : Integrable (fun ω => x ω k * e2 ω) P := (hx k).integrable_mul he2
      rw [e, integral_sub i1 i2, h1, h2, sub_zero]
    have hu : IsUnit (ebasMxx P x).det := isUnit_iff_ne_zero.2 hdet
    rw [← one_mulVec α, ← nonsing_inv_mul _ hu, ← mulVec_mulVec, hzero, mulVec_zero]
  refine ⟨hα0, fun hpd => ?_⟩
  have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  have hpos := hpd.dotProduct_mulVec_pos hv
  have hdiff : ∀ ω, e1 ω - e2 ω = 0 := fun ω => by rw [hα, hα0, dotProduct_zero]
  have he : ∀ ω, e2 ω = e1 ω := fun ω => by linarith [hdiff ω]
  simp only [he, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero,
    cons_val_one] at hpos
  linarith

/-! ### §8.6 -/

/-- **Hayashi, Review Question 8.6.1(b)**, p. 543: with `σ^{mh}` the elements of `Σ₀⁻¹`,
`σ¹¹σ₁₂ + σ¹²σ₂₂ = 0`; hence if `(1/n)Σy_{t2}ε_{t1} → σ₁₂` and `(1/n)Σy_{t2}v_t → σ₂₂`, then
`σ¹¹(1/n)Σy_{t2}ε_{t1} + σ¹²(1/n)Σy_{t2}v_t → 0`. The limits are the population moments:
`E(y_{t2}ε_{t1}) = E(ε_{t1}v_t) = σ₁₂` when `y_{t2} = β₀x_t + v_t` and `E(x_tε_{t1}) = 0`. -/
theorem review_8_6_1_b {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det ≠ 0) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 (S 0 1))) (hb : Tendsto b atTop (𝓝 (S 1 1))) :
    S⁻¹ 0 0 * S 0 1 + S⁻¹ 0 1 * S 1 1 = 0 ∧
      Tendsto (fun n => S⁻¹ 0 0 * a n + S⁻¹ 0 1 * b n) atTop (𝓝 0) := by
  have h : S⁻¹ 0 0 * S 0 1 + S⁻¹ 0 1 * S 1 1 = 0 := by
    have := congrFun (congrFun (nonsing_inv_mul S (isUnit_iff_ne_zero.2 hS)) 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  refine ⟨h, ?_⟩
  have := (ha.const_mul (S⁻¹ 0 0)).add (hb.const_mul (S⁻¹ 0 1))
  rwa [h] at this

/-- **Hayashi, Review Question 8.6.1(a)**, p. 543: in the system `y₁ = γ₀y₂ + ε₁`,
`y₂ = β₀x + v` with the common instrument `x` and known `Σ₀` (`σ^{mh}` the elements of `Σ₀⁻¹`),
the SUR estimator `(γ̂, β̂)' = Â⁻¹ĉ` ((4.5.12) with (4.5.13′)–(4.5.14′)) has sampling error
`Â⁻¹[σ¹¹(1/n)Σy₂ε₁ + σ¹²(1/n)Σy₂v ; σ²¹(1/n)Σxε₁ + σ²²(1/n)Σxv]`. -/
theorem review_8_6_1_a {n : ℕ} (x e1 v : Fin n → ℝ) (g0 b0 s11 s12 s21 s22 : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (hAdef : A = !![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * x t);
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t)), s22 * ((n : ℝ)⁻¹ * ∑ t, x t * x t)]) :
    A⁻¹ *ᵥ ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (g0 * (b0 * x t + v t) + e1 t)) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (g0 * (b0 * x t + v t) + e1 t)) +
        s22 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t))] - ![g0, b0] =
    A⁻¹ *ᵥ ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * e1 t) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * v t),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * e1 t) + s22 * ((n : ℝ)⁻¹ * ∑ t, x t * v t)] := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  set d := ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * e1 t) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * v t),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * e1 t) + s22 * ((n : ℝ)⁻¹ * ∑ t, x t * v t)]
  have hc : ![s11 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (g0 * (b0 * x t + v t) + e1 t)) +
        s12 * ((n : ℝ)⁻¹ * ∑ t, (b0 * x t + v t) * (b0 * x t + v t)),
      s21 * ((n : ℝ)⁻¹ * ∑ t, x t * (g0 * (b0 * x t + v t) + e1 t)) +
        s22 * ((n : ℝ)⁻¹ * ∑ t, x t * (b0 * x t + v t))] = A *ᵥ ![g0, b0] + d := by
    rw [hAdef]
    ext i
    fin_cases i <;>
    · simp only [d, mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
  rw [hc, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, add_sub_cancel_left]

/-- Hayashi, Review Question 8.6.1(b), hint (p. 543): if `y₂ = β₀x + v` with `E(xε₁) = 0`, then
`E(y₂ε₁) = E(ε₁v)` (`= σ₁₂`) and `E(y₂v) = β₀E(xv) + E(v²)` (`= σ₂₂` when also `E(xv) = 0`). -/
theorem review_8_6_1_hint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x e1 v : Ω → ℝ}
    (hx : MemLp x 2 P) (he : MemLp e1 2 P) (hv : MemLp v 2 P) (β : ℝ)
    (h0 : ∫ ω, x ω * e1 ω ∂P = 0) (h0' : ∫ ω, x ω * v ω ∂P = 0) :
    ∫ ω, (β * x ω + v ω) * e1 ω ∂P = ∫ ω, e1 ω * v ω ∂P ∧
      ∫ ω, (β * x ω + v ω) * v ω ∂P = ∫ ω, v ω * v ω ∂P := by
  have e1' : (fun ω => (β * x ω + v ω) * e1 ω) = fun ω => β * (x ω * e1 ω) + e1 ω * v ω := by
    funext ω; ring
  have e2' : (fun ω => (β * x ω + v ω) * v ω) = fun ω => β * (x ω * v ω) + v ω * v ω := by
    funext ω; ring
  have i1 : Integrable (fun ω => β * (x ω * e1 ω)) P := (hx.integrable_mul he).const_mul β
  have i2 : Integrable (fun ω => e1 ω * v ω) P := he.integrable_mul hv
  have i3 : Integrable (fun ω => β * (x ω * v ω)) P := (hx.integrable_mul hv).const_mul β
  have i4 : Integrable (fun ω => v ω * v ω) P := hv.integrable_mul hv
  rw [e1', e2', integral_add i1 i2, integral_add i3 i4, integral_const_mul, integral_const_mul,
    h0, h0']
  simp

/-! ### §8.7 -/

/-- **Hayashi, Review Question 8.7.1(a)**, p. 550: the score of the conditional AR(1) log
likelihood (8.7.17) at observation `t` is that of the normal regression with `x_t = (1, y_{t−1})'`
(Ch 7's (7.3.17)): `s = [x_t(y_t − x_t'β)/σ²; −1/(2σ²) + (y_t − x_t'β)²/(2σ⁴)]`, as a derivative
along every direction `d`. -/
theorem review_8_7_1_a (y : ℕ → ℝ) (t : ℕ) {θ : (Fin 2 → ℝ) × ℝ} (hσ : 0 < θ.2)
    (d : (Fin 2 → ℝ) × ℝ) :
    HasDerivAt (fun s : ℝ => nrLogF (ar1W y t ()) (θ + s • d)) (rnScore (ar1W y t ()) θ d) 0 :=
  eq_7_3_17_score (ar1W y t ()) hσ d

/-- **Hayashi, Review Question 8.7.1(b)–(d)**, pp. 550–551: if `ε_t = y_t − x_t'β₀ ~ N(0, σ₀²)` is
independent of the past `F = σ(y_{t−1}, y_{t−2}, …)` and the regressors `x_t` (here
`(1, y_{t−1})'`, or `(1, y_{t−1}, …, y_{t−p})'` for AR(p)) are functions `φ` of the past, then
`E[s(w_t; θ₀) | F] = 0`: `E[x_tε_t/σ₀² | F] = 0` and `E[−1/(2σ₀²) + ε_t²/(2σ₀⁴) | F] = 0`. As
`s(w_t; θ₀)` is a function of `(y_t, y_{t−1}, …)`, `{s(w_t; θ₀)}` is a martingale difference
sequence. -/
theorem review_8_7_1_b {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {past : Ω → Z} (hpast : Measurable past)
    {ε : Ω → ℝ} (hεm : Measurable ε) {s2 : ℝ} (hs : 0 < s2)
    (hlaw : HasLaw ε (gaussianReal 0 (Real.toNNReal s2)) P)
    (hind : Indep (MeasurableSpace.comap ε inferInstance)
      (MeasurableSpace.comap past inferInstance) P)
    {p : ℕ} {φ : Z → Fin p → ℝ} (hφ : Measurable φ)
    (hxi : ∀ i, Integrable (fun ω => φ (past ω) i * (ε ω / s2)) P) :
    (∀ i, P[fun ω => φ (past ω) i * (ε ω / s2) | MeasurableSpace.comap past inferInstance]
        =ᵐ[P] 0) ∧
      P[fun ω => -1 / (2 * s2) + ε ω ^ 2 / (2 * s2 ^ 2) | MeasurableSpace.comap past inferInstance]
        =ᵐ[P] 0 := by
  have hle : MeasurableSpace.comap ε inferInstance ≤ mΩ := hεm.comap_le
  have hF : MeasurableSpace.comap past inferInstance ≤ mΩ := hpast.comap_le
  have hmom : ∀ a b c' : ℝ, ∫ ω, (a + b * ε ω + c' * ε ω ^ 2) ∂P = a + c' * s2 := fun a b c' => by
    have h := rn_gauss_moments hs a b c' 0 0
    simp only [zero_mul, add_zero, mul_zero] at h
    rw [← h]
    exact (hlaw.integral_comp (f := fun e => a + b * e + c' * e ^ 2)
      (by fun_prop : Continuous fun e : ℝ => a + b * e + c' * e ^ 2).aestronglyMeasurable)
  have hfun : ∀ ψ : ℝ → ℝ, Measurable ψ →
      StronglyMeasurable[MeasurableSpace.comap ε inferInstance] fun ω => ψ (ε ω) :=
    fun ψ hψ => (hψ.comp (comap_measurable ε)).stronglyMeasurable
  have hε : P[fun ω => ε ω / s2 | MeasurableSpace.comap past inferInstance] =ᵐ[P] 0 := by
    refine (condExp_indep_eq hle hF (hfun (fun e => e / s2) (by fun_prop)) hind).trans ?_
    refine ae_of_all _ fun ω => ?_
    have := hmom 0 (1 / s2) 0
    simp only [zero_add, zero_mul, add_zero, Pi.zero_apply] at this ⊢
    rw [← this]
    congr 1
    funext ω
    ring
  refine ⟨fun i => ?_, ?_⟩
  · have hεi : Integrable (fun ω => ε ω / s2) P := by
      have hid : Integrable id (P.map ε) := by
        rw [hlaw.map_eq]
        exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact ((integrable_map_measure aestronglyMeasurable_id hεm.aemeasurable).1 hid).div_const s2
    have hxm : StronglyMeasurable[MeasurableSpace.comap past inferInstance]
        fun ω => φ (past ω) i :=
      (((measurable_pi_apply i).comp hφ).comp (comap_measurable past)).stronglyMeasurable
    refine (condExp_mul_of_stronglyMeasurable_left hxm (hxi i) hεi).trans ?_
    filter_upwards [hε] with ω hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
  · refine (condExp_indep_eq hle hF
      (hfun (fun e => -1 / (2 * s2) + e ^ 2 / (2 * s2 ^ 2)) (by fun_prop)) hind).trans ?_
    refine ae_of_all _ fun ω => ?_
    have := hmom (-1 / (2 * s2)) 0 (1 / (2 * s2 ^ 2))
    simp only [zero_mul, add_zero, Pi.zero_apply] at this ⊢
    have e : (fun ω => -1 / (2 * s2) + ε ω ^ 2 / (2 * s2 ^ 2)) =
        fun ω => -1 / (2 * s2) + 1 / (2 * s2 ^ 2) * ε ω ^ 2 := by
      funext ω; ring
    rw [e, this]
    field_simp
    ring

end Hayashi.MaximumLikelihoodExamples

set_option linter.style.longLine false
#print axioms Hayashi.MaximumLikelihoodExamples.logitDensity
#print axioms Hayashi.MaximumLikelihoodExamples.logitM
#print axioms Hayashi.MaximumLikelihoodExamples.logitSp
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_1
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_2
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_3
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_4
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_5
#print axioms Hayashi.MaximumLikelihoodExamples.logit_one_sub
#print axioms Hayashi.MaximumLikelihoodExamples.logit_log_sigmoid
#print axioms Hayashi.MaximumLikelihoodExamples.logit_log_one_sub
#print axioms Hayashi.MaximumLikelihoodExamples.logit_m_eq
#print axioms Hayashi.MaximumLikelihoodExamples.logit_hasDerivAt_sp
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_6
#print axioms Hayashi.MaximumLikelihoodExamples.logit_var_bounds
#print axioms Hayashi.MaximumLikelihoodExamples.logit_sp_convexOn
#print axioms Hayashi.MaximumLikelihoodExamples.logit_concave
#print axioms Hayashi.MaximumLikelihoodExamples.logit_pos
#print axioms Hayashi.MaximumLikelihoodExamples.logit_density
#print axioms Hayashi.MaximumLikelihoodExamples.logit_measurable
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_9
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_10
#print axioms Hayashi.MaximumLikelihoodExamples.logit_sp_le
#print axioms Hayashi.MaximumLikelihoodExamples.logit_le_sp
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_11
#print axioms Hayashi.MaximumLikelihoodExamples.logit_abs_m_le
#print axioms Hayashi.MaximumLikelihoodExamples.logit_integrable
#print axioms Hayashi.MaximumLikelihoodExamples.logit_consistent
#print axioms Hayashi.MaximumLikelihoodExamples.logitL
#print axioms Hayashi.MaximumLikelihoodExamples.logitL_apply
#print axioms Hayashi.MaximumLikelihoodExamples.logitL_single
#print axioms Hayashi.MaximumLikelihoodExamples.logitDm
#print axioms Hayashi.MaximumLikelihoodExamples.logitD2
#print axioms Hayashi.MaximumLikelihoodExamples.logit_score
#print axioms Hayashi.MaximumLikelihoodExamples.logit_jac
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_7
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_8
#print axioms Hayashi.MaximumLikelihoodExamples.logit_hessian_nsd
#print axioms Hayashi.MaximumLikelihoodExamples.logit_hess_le
#print axioms Hayashi.MaximumLikelihoodExamples.mle_lintegral_count
#print axioms Hayashi.MaximumLikelihoodExamples.mle_lintegral_bool
#print axioms Hayashi.MaximumLikelihoodExamples.mle_integral_bool
#print axioms Hayashi.MaximumLikelihoodExamples.logitInfo
#print axioms Hayashi.MaximumLikelihoodExamples.logit_abs_resid_le
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_12
#print axioms Hayashi.MaximumLikelihoodExamples.logit_sum
#print axioms Hayashi.MaximumLikelihoodExamples.logit_moments
#print axioms Hayashi.MaximumLikelihoodExamples.footnote_2
#print axioms Hayashi.MaximumLikelihoodExamples.logitDom
#print axioms Hayashi.MaximumLikelihoodExamples.logit_dom
#print axioms Hayashi.MaximumLikelihoodExamples.logit_jac_continuous
#print axioms Hayashi.MaximumLikelihoodExamples.logit_jac_measurable
#print axioms Hayashi.MaximumLikelihoodExamples.logit_score_measurable
#print axioms Hayashi.MaximumLikelihoodExamples.logit_popJac
#print axioms Hayashi.MaximumLikelihoodExamples.logit_normal
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_1_13
#print axioms Hayashi.MaximumLikelihoodExamples.logit_coin_cond
#print axioms Hayashi.MaximumLikelihoodExamples.logit_consistent_instance
#print axioms Hayashi.MaximumLikelihoodExamples.logit_normal_instance
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_2
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_3_4
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_5
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_6_7
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_8
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_9
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_10
#print axioms Hayashi.MaximumLikelihoodExamples.truncDens
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_11
#print axioms Hayashi.MaximumLikelihoodExamples.truncLogF
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_12
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_snoc_dot
#print axioms Hayashi.MaximumLikelihoodExamples.truncU
#print axioms Hayashi.MaximumLikelihoodExamples.truncE
#print axioms Hayashi.MaximumLikelihoodExamples.truncK
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_u_dot
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_e_dot
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_k_dot
#print axioms Hayashi.MaximumLikelihoodExamples.truncLogFt
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_14
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_logFt_vec
#print axioms Hayashi.MaximumLikelihoodExamples.truncS
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_hasDerivAt_tail
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_15
#print axioms Hayashi.MaximumLikelihoodExamples.truncH
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_16
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_hess_blocks
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_quad
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_hess_not_nsd
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_ident_pointwise
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_ident
#print axioms Hayashi.MaximumLikelihoodExamples.truncG1
#print axioms Hayashi.MaximumLikelihoodExamples.truncG2
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_score_eq_g
#print axioms Hayashi.MaximumLikelihoodExamples.trunc_score_mean
#print axioms Hayashi.MaximumLikelihoodExamples.truncTauFlat
#print axioms Hayashi.MaximumLikelihoodExamples.truncJ
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_2_18
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_3
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_5
#print axioms Hayashi.MaximumLikelihoodExamples.tobitDens
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_7
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_6
#print axioms Hayashi.MaximumLikelihoodExamples.tobit_log_pdf
#print axioms Hayashi.MaximumLikelihoodExamples.tobitLogF
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_8
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_9
#print axioms Hayashi.MaximumLikelihoodExamples.tobitLogFt
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_10
#print axioms Hayashi.MaximumLikelihoodExamples.tobit_concave
#print axioms Hayashi.MaximumLikelihoodExamples.tobit_hasDerivAt_logcdf
#print axioms Hayashi.MaximumLikelihoodExamples.tobitS
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_11
#print axioms Hayashi.MaximumLikelihoodExamples.tobitH
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_3_12
#print axioms Hayashi.MaximumLikelihoodExamples.tobit_quad
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_5
#print axioms Hayashi.MaximumLikelihoodExamples.mvrOmegaHat
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_resid_row
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_10
#print axioms Hayashi.MaximumLikelihoodExamples.mvrDens
#print axioms Hayashi.MaximumLikelihoodExamples.mvrLogF
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_6_7
#print axioms Hayashi.MaximumLikelihoodExamples.mvrQ
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_9
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_11
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_eq_one_of_logdet_trace
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_logdet_trace
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_det_add_le
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_det_add_strict
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_det_add_strict_needs_posDef
#print axioms Hayashi.MaximumLikelihoodExamples.mvrPiHat
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_normal_eq
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_omegaHat_decomp
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_omegaHat_psd
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_12_step1
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_13
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_4_14
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_ml_eq_ols
#print axioms Hayashi.MaximumLikelihoodExamples.mvr_ml_eq_ols_instance
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_9_11
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_predetermined
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_14
#print axioms Hayashi.MaximumLikelihoodExamples.fimlLogF
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_conj
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_17
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_18
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_omega_posDef
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_19
#print axioms Hayashi.MaximumLikelihoodExamples.fimlQ
#print axioms Hayashi.MaximumLikelihoodExamples.fimlSigmaHat
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_22
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_sigmaHat_eq
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_Q_eq
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_21
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_23
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_25
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_26
#print axioms Hayashi.MaximumLikelihoodExamples.fiml_invariant
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_28
#print axioms Hayashi.MaximumLikelihoodExamples.surW
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_30
#print axioms Hayashi.MaximumLikelihoodExamples.surQ
#print axioms Hayashi.MaximumLikelihoodExamples.surW_transpose
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_31
#print axioms Hayashi.MaximumLikelihoodExamples.surDelta
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_32
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_5_33
#print axioms Hayashi.MaximumLikelihoodExamples.limlGamma
#print axioms Hayashi.MaximumLikelihoodExamples.limlB
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_6_3
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_6_5
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_6_6
#print axioms Hayashi.MaximumLikelihoodExamples.kClass
#print axioms Hayashi.MaximumLikelihoodExamples.kclass_ols
#print axioms Hayashi.MaximumLikelihoodExamples.kclass_tsls
#print axioms Hayashi.MaximumLikelihoodExamples.limlK
#print axioms Hayashi.MaximumLikelihoodExamples.liml_W_sub
#print axioms Hayashi.MaximumLikelihoodExamples.liml_k_ge_one
#print axioms Hayashi.MaximumLikelihoodExamples.liml_k_eq_one
#print axioms Hayashi.MaximumLikelihoodExamples.limlSel
#print axioms Hayashi.MaximumLikelihoodExamples.liml_just_identified
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_3
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_7
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_8
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_10
#print axioms Hayashi.MaximumLikelihoodExamples.ar_log_pdf
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_13
#print axioms Hayashi.MaximumLikelihoodExamples.ar1W
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_14
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_17
#print axioms Hayashi.MaximumLikelihoodExamples.arpW
#print axioms Hayashi.MaximumLikelihoodExamples.ar_p_condML
#print axioms Hayashi.MaximumLikelihoodExamples.varY
#print axioms Hayashi.MaximumLikelihoodExamples.varX
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_23
#print axioms Hayashi.MaximumLikelihoodExamples.eq_8_7_24
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_1
#print axioms Hayashi.MaximumLikelihoodExamples.exMom
#print axioms Hayashi.MaximumLikelihoodExamples.exMom_add_left
#print axioms Hayashi.MaximumLikelihoodExamples.exMom_add_right
#print axioms Hayashi.MaximumLikelihoodExamples.exMom_mulVec_left
#print axioms Hayashi.MaximumLikelihoodExamples.exMom_mulVec_right
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_2_pop
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_2_posDef
#print axioms Hayashi.MaximumLikelihoodExamples.exYdat
#print axioms Hayashi.MaximumLikelihoodExamples.exXdat
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_2
#print axioms Hayashi.MaximumLikelihoodExamples.exMom_sumElim
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_a
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_c
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_d
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_e
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_f
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_3_g
#print axioms Hayashi.MaximumLikelihoodExamples.exercise_8_4
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_1_1_a
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_1_1_b
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_1_3
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_2_1
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_2_2_b
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_3_1
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_3_2
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_5_1
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_5_1_loglik
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_5_2
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_5_3
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_6_1_b
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_6_1_a
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_6_1_hint
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_7_1_a
#print axioms Hayashi.MaximumLikelihoodExamples.review_8_7_1_b
