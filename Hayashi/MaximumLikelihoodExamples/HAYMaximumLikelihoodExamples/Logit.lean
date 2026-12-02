/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.ProbitNormality
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import EMFExtremumEstimators.ConditionalML
import EMFExtremumEstimators.AsymptoticNormality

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
