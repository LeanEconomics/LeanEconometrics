import Mathlib.Probability.CondVar
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.IntermediateValue
import EMFSamplingDistributions.NormalCdf
import HAYMaximumLikelihoodExamples.Logit
import Mathlib.Analysis.Convex.Deriv
import EMFSamplingDistributions.MillsRatio
import HAYExtremumEstimators.Probit
import EMFExtremumEstimators.Identification
import HANMEstimators.Consistency
import EMFExtremumEstimators.MeasurableArgmax
import HAYExtremumEstimators.ProbitNormality
import HANMEstimators.Normality
import EMFAsymptotics.DeltaMethod
import EMFAsymptotics.ContinuousMapping
import EMFSamplingDistributions.GaussianConditioning
import HAYExtremumEstimators.ReviewQuestions
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Binary choice models (Hansen, §§25.2–25.4, pp. 811–815)

The response probability, the binary regression error, the response models of §25.3 and the
latent variable interpretation of §25.4.

* `eq_25_1`, `eq_25_2`: with `P = E[Y | 𝓜]` for a binary `Y` and any sub-σ-algebra `𝓜` (the
  σ-algebra of `X` in the text), the error `e = Y − P` equals `1 − P` when `Y = 1` and `−P` when
  `Y = 0`, `P[Y = 1 | 𝓜] = P`, `E[e | 𝓜] = 0`, and `var[e | 𝓜] = var[Y | 𝓜] = P(1 − P)`
  (Mathlib's `condExp` and `condVar`).
* §25.3: `models_lpm_marginal`, `models_lpm_unbounded` (the linear probability model has
  marginal effect `β` and leaves `[0, 1]`), `models_index_marginal` (`∂G(x'β)/∂x = βg(x'β)`),
  `models_index_bounds`, `models_symm` (`G(−u) = 1 − G(u)` for `Φ` and `Λ = Real.sigmoid`),
  `models_logit_def`.
* §25.4: `latent_response` (`P[x'β + e > 0] = 1 − G(−x'β) = G(x'β)` for an error with
  symmetric distribution function `G`), `latent_scale` and `latent_scale_not_identified`
  (only `β/σ` is identified), `latent_identified` (ratios and marginal effects depend on `β/σ`
  only), `eq_25_4`, `eq_25_4_not_identified` (`G` and `m` are not separately identified),
  `latent_normal_wlog` (every response probability `1 − G(−m(x))` with values in `(0, 1)` is a
  probit `Φ(m'(x))`), `latent_logistic_scale` (`1.8 < π/√3 < 1.82`), `latent_normal_instance`.

Departures: the conditional statements of §25.2 are stated for an arbitrary sub-σ-algebra.
The latent-variable response probabilities of §25.4 are stated for a fixed regressor value `x`
(the probability of an event of the error `e`, which is `P[Y = 1 | X = x]` when `e` is
independent of `X`). The variance `π²/3` of the standard logistic law is not formalised.
-/

namespace Hansen.BinaryChoice

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples

/-! ### §25.2: the response probability and the binary regression error -/

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- A binary variable equals its square, `Y² = Y`. -/
theorem models_binary_sq {Y : Ω → ℝ} (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) : Y ^ 2 = Y := by
  funext ω
  rcases hY ω with h | h <;> simp [h]

/-- A measurable binary variable is square integrable. -/
theorem models_binary_memLp [IsFiniteMeasure μ] {Y : Ω → ℝ} (hYm : Measurable[m₀] Y)
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) : MemLp Y 2 μ :=
  MemLp.of_bound hYm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rcases hY ω with h | h <;> simp [h])

/-- **Hansen, (25.1)**, p. 812: for a binary `Y` with response probability `P = E[Y | 𝓜]`, the
error `e = Y − P` is two-point, `e = 1 − P` if `Y = 1` and `e = −P` if `Y = 0`; moreover
`P[Y = 1 | 𝓜] = E[1{Y = 1} | 𝓜] = P` and `E[e | 𝓜] = 0`. -/
theorem eq_25_1 [IsFiniteMeasure μ] (hm : m ≤ m₀) {Y : Ω → ℝ} (hYm : Measurable[m₀] Y)
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    (∀ ω, Y ω = 1 → Y ω - μ[Y | m] ω = 1 - μ[Y | m] ω) ∧
      (∀ ω, Y ω = 0 → Y ω - μ[Y | m] ω = -μ[Y | m] ω) ∧
      μ[{ω | Y ω = 1}.indicator 1 | m] = μ[Y | m] ∧
      μ[Y - μ[Y | m] | m] =ᵐ[μ] 0 := by
  have hYi : Integrable Y μ := (models_binary_memLp hYm hY).integrable one_le_two
  refine ⟨fun ω h => by rw [h], fun ω h => by rw [h, zero_sub], ?_, ?_⟩
  · congr 1
    funext ω
    rcases hY ω with h | h
    · rw [Set.indicator_of_notMem (by simp [h]), h]
    · rw [Set.indicator_of_mem (by simp [h]), h, Pi.one_apply]
  · filter_upwards [condExp_sub hYi integrable_condExp m] with ω hω
    rw [hω, condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp]
    simp

/-- **Hansen, (25.2)**, p. 812: the binary regression error is conditionally heteroskedastic,
`var[e | 𝓜] = var[Y | 𝓜] = P(1 − P)` with `P = E[Y | 𝓜]` (Mathlib's `condVar`). -/
theorem eq_25_2 [IsFiniteMeasure μ] (hm : m ≤ m₀) {Y : Ω → ℝ} (hYm : Measurable[m₀] Y)
    (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    condVar m (Y - μ[Y | m]) μ =ᵐ[μ] μ[Y | m] * (1 - μ[Y | m]) ∧
      condVar m Y μ =ᵐ[μ] μ[Y | m] * (1 - μ[Y | m]) := by
  have hY2 := models_binary_memLp (μ := μ) hYm hY
  have hvY : condVar m Y μ =ᵐ[μ] μ[Y | m] * (1 - μ[Y | m]) := by
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hm hY2] with ω hω
    rw [hω, models_binary_sq hY]
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.one_apply]
    ring
  refine ⟨?_, hvY⟩
  have he := (eq_25_1 (μ := μ) hm hYm hY).2.2.2
  have hcong : condVar m (Y - μ[Y | m]) μ =ᵐ[μ] condVar m Y μ := by
    unfold condVar
    refine condExp_congr_ae ?_
    filter_upwards [he] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply] at hω ⊢
    rw [hω, Pi.zero_apply, sub_zero]
  exact hcong.trans hvY

/-! ### §25.3: models for the response probability -/

/-- Hansen, §25.3, p. 812 (linear probability model): `P(x) = x'β` has marginal effect `β`,
`∂(x'β)/∂x · h = β'h`. -/
theorem models_lpm_marginal {k : ℕ} (β x : Fin k → ℝ) :
    HasFDerivAt (fun z : Fin k → ℝ => z ⬝ᵥ β) (logitL β) x := by
  have e : (fun z : Fin k → ℝ => z ⬝ᵥ β) = fun z => logitL β z :=
    funext fun z => by rw [logitL_apply, dotProduct_comm]
  rw [e]
  exact (logitL β).hasFDerivAt

/-- Hansen, §25.3, p. 813: the linear probability model "does not respect the `[0, 1]`
boundary": for every `β ≠ 0` some `x` has `x'β > 1` (and some `x` has `x'β < 0`). -/
theorem models_lpm_unbounded {k : ℕ} {β : Fin k → ℝ} (hβ : β ≠ 0) :
    (∃ x : Fin k → ℝ, 1 < x ⬝ᵥ β) ∧ ∃ x : Fin k → ℝ, x ⬝ᵥ β < 0 := by
  have hpos : 0 < β ⬝ᵥ β := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    have h1 : 0 < β i * β i := mul_self_pos.2 hi
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => β j * β j)
      (fun j _ => mul_self_nonneg (β j)) (Finset.mem_univ i))
  refine ⟨⟨(2 / (β ⬝ᵥ β)) • β, ?_⟩, ⟨(-1 : ℝ) • β, ?_⟩⟩
  · rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
    norm_num
  · rw [smul_dotProduct, smul_eq_mul]
    linarith

/-- Hansen, §25.3, p. 813 (index model): if `G` has derivative `g` at `x'β`, the response
probability `P(x) = G(x'β)` has marginal effect `∂P(x)/∂x = βg(x'β)`. -/
theorem models_index_marginal {k : ℕ} {G : ℝ → ℝ} {g : ℝ} (β x : Fin k → ℝ)
    (hG : HasDerivAt G g (x ⬝ᵥ β)) :
    HasFDerivAt (fun z : Fin k → ℝ => G (z ⬝ᵥ β)) (g • logitL β) x ∧
      ∀ j, (g • logitL β) (Pi.single j 1) = β j * g := by
  refine ⟨?_, fun j => ?_⟩
  · have e : (ContinuousLinearMap.toSpanSingleton ℝ g).comp (logitL β) = g • logitL β :=
      ContinuousLinearMap.ext fun h => by simp [mul_comm]
    exact (hG.hasFDerivAt.comp x (models_lpm_marginal β x)).congr_fderiv e
  · simp [logitL_single, mul_comm]

/-- Hansen, §25.3, p. 813: the probit and logit links respect the probability bounds,
`0 < Φ(u) < 1` and `0 < Λ(u) < 1`. -/
theorem models_index_bounds (u : ℝ) :
    0 < normCDF u ∧ normCDF u < 1 ∧ 0 < Real.sigmoid u ∧ Real.sigmoid u < 1 :=
  ⟨ncdf_pos u, ncdf_lt_one u, Real.sigmoid_pos u, Real.sigmoid_lt_one u⟩

/-- Hansen, §25.3, p. 813: the normal and logistic distribution functions are symmetric about
zero, `G(−u) = 1 − G(u)` (F3 `ncdf_neg`, Mathlib `Real.sigmoid_neg`). -/
theorem models_symm (u : ℝ) :
    normCDF (-u) = 1 - normCDF u ∧ Real.sigmoid (-u) = 1 - Real.sigmoid u :=
  ⟨ncdf_neg u, Real.sigmoid_neg u⟩

/-- Hansen, §25.3, p. 813 (logit model): `Λ(u) = (1 + exp(−u))⁻¹` (Mathlib's `Real.sigmoid`). -/
theorem models_logit_def (u : ℝ) : Real.sigmoid u = (1 + Real.exp (-u))⁻¹ :=
  Real.sigmoid_def u

/-! ### §25.4: the latent variable interpretation -/

/-- The scalar form of (25.3): for an error `e` with distribution function `G`,
`P[a + e > 0] = 1 − G(−a)`. -/
theorem latent_index {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℝ} (he : Measurable e) {G : ℝ → ℝ} (hG : ∀ t, μ.real {ω | e ω ≤ t} = G t)
    (a : ℝ) : μ.real {ω | 0 < a + e ω} = 1 - G (-a) := by
  have hs : {ω | 0 < a + e ω} = {ω | e ω ≤ -a}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    constructor <;> intro h <;> linarith
  rw [hs, probReal_compl_eq_one_sub (measurableSet_le he measurable_const), hG]

/-- **Hansen, §25.4, (25.3)**, p. 814: in the latent model `Y* = x'β + e`, `Y = 1{Y* > 0}`, with
`e` distributed as `G` symmetric about zero, the response probability is
`P[e > −x'β] = 1 − G(−x'β) = G(x'β)`: an index model with link `G`. -/
theorem latent_response {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℝ} (he : Measurable e) {G : ℝ → ℝ} (hG : ∀ t, μ.real {ω | e ω ≤ t} = G t)
    (hsym : ∀ u, G (-u) = 1 - G u) {k : ℕ} (x β : Fin k → ℝ) :
    μ.real {ω | 0 < x ⬝ᵥ β + e ω} = 1 - G (-(x ⬝ᵥ β)) ∧
      1 - G (-(x ⬝ᵥ β)) = G (x ⬝ᵥ β) := by
  refine ⟨latent_index he hG _, ?_⟩
  rw [hsym]
  ring

/-- **Hansen, §25.4**, p. 815 (scale): if `e = σε` with `ε` distributed as `G` (symmetric) and
`σ > 0`, then `P[Y = 1 | X = x] = P[σε > −x'β] = G(x'β/σ) = G(x'β*)` with `β* = β/σ`. -/
theorem latent_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : Ω → ℝ} (hε : Measurable ε) {G : ℝ → ℝ} (hG : ∀ t, μ.real {ω | ε ω ≤ t} = G t)
    (hsym : ∀ u, G (-u) = 1 - G u) {k : ℕ} (x β : Fin k → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    μ.real {ω | 0 < x ⬝ᵥ β + σ * ε ω} = G (x ⬝ᵥ (σ⁻¹ • β)) := by
  have hs : {ω | 0 < x ⬝ᵥ β + σ * ε ω} = {ω | 0 < x ⬝ᵥ (σ⁻¹ • β) + ε ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dotProduct_smul, smul_eq_mul]
    have e : σ⁻¹ * (x ⬝ᵥ β) + ε ω = σ⁻¹ * (x ⬝ᵥ β + σ * ε ω) := by
      field_simp
    rw [e]
    exact ⟨fun h => mul_pos (inv_pos.2 hσ) h, fun h => pos_of_mul_pos_right h (inv_pos.2 hσ).le⟩
  rw [hs]
  exact (latent_response hε hG hsym x _).1.trans (latent_response hε hG hsym x _).2

/-- **Hansen, §25.4**, p. 815: "`β` and `σ` are not separately identified". For every `c > 0`
the structural parameters `(cβ, cσ)` give the same response probability as `(β, σ)` at every
`x`, and they differ from `(β, σ)` when `c ≠ 1`. -/
theorem latent_scale_not_identified {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {k : ℕ} (β : Fin k → ℝ) {σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) :
    (∀ x : Fin k → ℝ, μ.real {ω | 0 < x ⬝ᵥ (c • β) + (c * σ) * ε ω} =
      μ.real {ω | 0 < x ⬝ᵥ β + σ * ε ω}) ∧ (c ≠ 1 → (c • β, c * σ) ≠ (β, σ)) := by
  refine ⟨fun x => ?_, fun h1 he => ?_⟩
  · congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, dotProduct_smul, smul_eq_mul]
    rw [show c * (x ⬝ᵥ β) + c * σ * ε ω = c * (x ⬝ᵥ β + σ * ε ω) by ring]
    exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  · have h2 : c * σ = σ := (Prod.ext_iff.1 he).2
    exact h1 (by nlinarith)

/-- **Hansen, §25.4**, p. 815: the identified parameters depend on `(β, σ)` only through
`β* = β/σ`: (2) ratios `β₁/β₂ = β*₁/β*₂`; (3) marginal effects `(β/σ)g(x'β/σ) = β*g(x'β*)`. -/
theorem latent_identified {k : ℕ} (β x : Fin k → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (g : ℝ → ℝ)
    (i j : Fin k) :
    (σ⁻¹ • β) i / (σ⁻¹ • β) j = β i / β j ∧
      g (σ⁻¹ * (x ⬝ᵥ β)) • (σ⁻¹ • β) = g (x ⬝ᵥ (σ⁻¹ • β)) • (σ⁻¹ • β) := by
  refine ⟨?_, by rw [dotProduct_smul, smul_eq_mul]⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hσ)]

/-- **Hansen, (25.4)**, p. 815: in the nonparametric latent model `Y* = m(x) + e`, the response
probability is `P(x) = 1 − G(−m(x))`. -/
theorem eq_25_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {e : Ω → ℝ} (he : Measurable e) {G : ℝ → ℝ} (hG : ∀ t, μ.real {ω | e ω ≤ t} = G t)
    {X : Type*} (mf : X → ℝ) (x : X) :
    μ.real {ω | 0 < mf x + e ω} = 1 - G (-mf x) :=
  latent_index he hG (mf x)

/-- **Hansen, §25.4**, p. 815: "if `G` and `m` are nonparametric they cannot be separately
identified". For `c > 0`, the error `ce` has distribution function `G(u/c)`, and
`(G(·/c), cm)` gives the same response probability (25.4) as `(G, m)` at every `x`; when
`c ≠ 1` and `m ≠ 0`, `cm ≠ m`. -/
theorem eq_25_4_not_identified {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {e : Ω → ℝ} {G : ℝ → ℝ} (hG : ∀ t, μ.real {ω | e ω ≤ t} = G t) {c : ℝ} (hc : 0 < c)
    {X : Type*} (mf : X → ℝ) :
    (∀ t, μ.real {ω | c * e ω ≤ t} = G (t / c)) ∧
      (∀ x, 1 - G (-(c * mf x) / c) = 1 - G (-mf x)) ∧
      (c ≠ 1 → mf ≠ 0 → (fun x => c * mf x) ≠ mf) := by
  refine ⟨fun t => ?_, fun x => ?_, fun h1 h0 he => ?_⟩
  · rw [← hG]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [le_div_iff₀ hc, mul_comm]
  · rw [neg_div, mul_div_cancel_left₀ _ hc.ne']
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    have h := congrFun he x
    exact h1 (mul_right_cancel₀ hx (by simpa using h))

/-- Hansen, §25.4, p. 815: "there is no loss of generality in setting `G(u)` equal to a specific
parametric distribution such as the normal so long as `m(x)` is treated nonparametrically":
every response probability `1 − G(−m(x))` with values in `(0, 1)` equals `Φ(m'(x))` for some
`m'` (by the intermediate value theorem). -/
theorem latent_normal_wlog {X : Type*} (G : ℝ → ℝ) (mf : X → ℝ)
    (h01 : ∀ x, 0 < 1 - G (-mf x) ∧ 1 - G (-mf x) < 1) :
    ∃ mf' : X → ℝ, ∀ x, normCDF (mf' x) = 1 - G (-mf x) := by
  have hex : ∀ x, ∃ t, normCDF t = 1 - G (-mf x) := fun x => by
    obtain ⟨h0, h1⟩ := h01 x
    have hlo : ∃ a, normCDF a ≤ 1 - G (-mf x) := by
      obtain ⟨a, ha⟩ := (ncdf_tendsto_atBot.eventually (gt_mem_nhds h0)).exists
      exact ⟨a, ha.le⟩
    have hhi : ∃ b, 1 - G (-mf x) ≤ normCDF b := by
      obtain ⟨b, hb⟩ := (ncdf_tendsto_atTop.eventually (lt_mem_nhds h1)).exists
      exact ⟨b, hb.le⟩
    exact mem_range_of_exists_le_of_exists_ge ncdf_continuous hlo hhi
  choose mf' hmf' using hex
  exact ⟨mf', hmf'⟩

/-- Hansen, §25.4, p. 815: the logit normalisation `σ = π/√3 ≃ 1.8` (the standard deviation of
the standard logistic law): `1.8 < π/√3 < 1.82`. -/
theorem latent_logistic_scale : 1.8 < Real.pi / √3 ∧ Real.pi / √3 < 1.82 := by
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hlo : (1.732 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : √3 < (1.7321 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ h3]
    nlinarith
  · rw [div_lt_iff₀ h3]
    nlinarith

/-- Non-vacuity of `latent_response`: a standard normal error (the identity on `(ℝ, N(0, 1))`)
has distribution function `Φ`, symmetric about zero, so the latent model is the probit model,
`P[x'β + e > 0] = Φ(x'β)`. -/
theorem latent_normal_instance {k : ℕ} (x β : Fin k → ℝ) :
    (∀ t, (gaussianReal 0 1).real {u : ℝ | id u ≤ t} = normCDF t) ∧
      (gaussianReal 0 1).real {u : ℝ | 0 < x ⬝ᵥ β + id u} = normCDF (x ⬝ᵥ β) := by
  have hG : ∀ t, (gaussianReal 0 1).real {u : ℝ | id u ≤ t} = normCDF t := fun t => by
    rw [normCDF, cdf_eq_real]
    rfl
  refine ⟨hG, ?_⟩
  obtain ⟨h1, h2⟩ := latent_response measurable_id hG ncdf_neg x β
  rw [h1, h2]

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The binary choice likelihood (Hansen, §25.5, pp. 816–817)

The conditional mass function of an index model, the log likelihood, its score and Hessian,
the logit and probit derivatives of `log G`, log-concavity, global concavity and uniqueness of
the maximum likelihood estimator.

* `zOf` (Hansen's `Z = X` if `Y = 1`, `Z = −X` if `Y = 0`), `linkDensity` (`π(Y | X)`),
  `logLik` (`ℓₙ(β) = Σ log G(Zᵢ'β)`); `eq_25_5`: `π(Y | X) = G(X'β)^Y(1 − G(X'β))^(1−Y)
  = G(X'β)^Y G(−X'β)^(1−Y) = G(Z'β)` for symmetric `G`; `lik_logit_density`,
  `lik_probit_density`: Hayashi's logit and probit densities are `linkDensity` with `Λ` and `Φ`.
* `lik_logit_h` (Exercise 25.5): `Λ' = Λ(1 − Λ)`, `h_logit = (log Λ)' = 1 − Λ`,
  `H_logit = −(log Λ)'' = Λ(1 − Λ) ∈ (0, 1/4]`; `lik_probit_h` (Exercise 25.6):
  `h_probit = (log Φ)' = λ = φ/Φ`, `H_probit = λ(x + λ) ∈ (0, 1)` (F3).
* `lik_logconcave_cdf` (p. 816): a positive differentiable log-concave density has a log-concave
  distribution function; `lik_normal_logconcave` (footnote 4) and the instance
  `lik_probit_logconcave` (`Φ` is log-concave); `lik_footnote_4` and the printed error
  `lik_footnote_4_printed_false` (`log φ(x) = −½ log(2π) − x²/2`, not `−log(2π) − x²/2`).
* `eq_25_6`, `eq_25_7`: the score `Sₙ(β) = Σ Zᵢh(Zᵢ'β)` and Hessian
  `Hₙ(β) = Σ XᵢXᵢ'H(Zᵢ'β)` (as Fréchet derivatives, `ZᵢZᵢ' = XᵢXᵢ'`); `lik_hessian_quad`:
  `δ'Hₙ(β)δ = Σ H(Zᵢ'β)(Xᵢ'δ)² ≥ 0`, positive when `H > 0` and the `Xᵢ` span.
* `lik_logG_concave`, `lik_logG_strictConcave`: `H ≥ 0` (`H > 0`) makes `log G` (strictly)
  concave; `lik_logLik_concave`: `ℓₙ` is then globally concave; `lik_mle_unique`: with `log G`
  strictly concave and regressors spanning `ℝᵏ`, the MLE is unique; `lik_logit_concave`,
  `lik_probit_concave`, `lik_logit_unique`, `lik_probit_unique`.
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set
open Econometrics.SamplingDistributions Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators

/-! ### (25.5): the conditional mass function -/

/-- Hansen, (25.5), p. 816: `Z = X` if `Y = 1` and `Z = −X` if `Y = 0`, for an observation
`w = (Y, X)` with `Y` a `Bool`. -/
def zOf {k : ℕ} (w : Bool × (Fin k → ℝ)) : Fin k → ℝ := if w.1 then w.2 else -w.2

/-- Hansen, §25.5, p. 816: the conditional mass function `π(Y | X)` of the index model
`P[Y = 1 | X] = G(X'β)`. -/
noncomputable def linkDensity {k : ℕ} (G : ℝ → ℝ) (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) : ℝ :=
  if w.1 then G (w.2 ⬝ᵥ β) else 1 - G (w.2 ⬝ᵥ β)

/-- Hansen, §25.5, p. 816: the log likelihood `ℓₙ(β) = Σᵢ log G(Zᵢ'β)` of a sample
`(Yᵢ, Xᵢ)`, `i < n`. -/
noncomputable def logLik {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : ℝ :=
  ∑ i, Real.log (G (zOf (ws i) ⬝ᵥ β))

/-- `Z'β = ±X'β`. -/
theorem lik_zOf_dot {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    zOf w ⬝ᵥ β = if w.1 then w.2 ⬝ᵥ β else -(w.2 ⬝ᵥ β) := by
  unfold zOf
  split_ifs <;> simp

/-- `ZZ' = XX'`: `ZᵢZⱼ = XᵢXⱼ`. -/
theorem lik_zOf_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (i j : Fin k) :
    zOf w i * zOf w j = w.2 i * w.2 j := by
  unfold zOf
  split_ifs <;> simp

/-- `(Z'δ)² = (X'δ)²`. -/
theorem lik_zOf_sq {k : ℕ} (w : Bool × (Fin k → ℝ)) (δ : Fin k → ℝ) :
    (zOf w ⬝ᵥ δ) ^ 2 = (w.2 ⬝ᵥ δ) ^ 2 := by
  rw [lik_zOf_dot]
  split_ifs <;> simp

/-- **Hansen, (25.5)**, p. 816 (Exercise 25.4): for a link `G` symmetric about zero,
`π(Y | X) = G(X'β)^Y(1 − G(X'β))^(1−Y) = G(X'β)^Y G(−X'β)^(1−Y) = G(Z'β)`. -/
theorem eq_25_5 {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u) (y : Bool)
    (x β : Fin k → ℝ) :
    linkDensity G (y, x) β = G (x ⬝ᵥ β) ^ y.toNat * (1 - G (x ⬝ᵥ β)) ^ (1 - y.toNat) ∧
      G (x ⬝ᵥ β) ^ y.toNat * (1 - G (x ⬝ᵥ β)) ^ (1 - y.toNat) =
        G (x ⬝ᵥ β) ^ y.toNat * G (-(x ⬝ᵥ β)) ^ (1 - y.toNat) ∧
      G (x ⬝ᵥ β) ^ y.toNat * G (-(x ⬝ᵥ β)) ^ (1 - y.toNat) = G (zOf (y, x) ⬝ᵥ β) := by
  refine ⟨?_, by rw [hsym], ?_⟩
  · cases y <;> simp [linkDensity]
  · cases y <;> simp [zOf]

/-- The log likelihood is the sum of the log conditional masses, `ℓₙ(β) = Σ log π(Yᵢ | Xᵢ)`. -/
theorem lik_logLik_eq {n k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logLik G ws β = ∑ i, Real.log (linkDensity G (ws i) β) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym (ws i).1 (ws i).2 β
  rw [← h3, ← h2, ← h1]

/-- Hansen, §25.5, p. 816: Hayashi's logit density (`HAYMaximumLikelihoodExamples`) is the
index-model mass function with `G = Λ`. -/
theorem lik_logit_density {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logitDensity w β = linkDensity Real.sigmoid w β := rfl

/-- Hansen, §25.5, p. 816: Hayashi's probit density (`HAYExtremumEstimators`) is the
index-model mass function with `G = Φ`. -/
theorem lik_probit_density {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    probDensity w β = linkDensity normCDF w β := rfl

/-- The logit log density is `log Λ(Z'β)`. -/
theorem lik_logitM_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    logitM w β = Real.log (Real.sigmoid (zOf w ⬝ᵥ β)) := by
  rw [logitM, lik_logit_density, ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).2.2,
    ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).2.1, ← (eq_25_5 Real.sigmoid_neg w.1 w.2 β).1]

/-- The probit log density is `log Φ(Z'β)`. -/
theorem lik_probitM_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    Real.log (probDensity w β) = Real.log (normCDF (zOf w ⬝ᵥ β)) := by
  rw [lik_probit_density, ← (eq_25_5 ncdf_neg w.1 w.2 β).2.2,
    ← (eq_25_5 ncdf_neg w.1 w.2 β).2.1, ← (eq_25_5 ncdf_neg w.1 w.2 β).1]

/-! ### `h` and `H` for the logit and probit links -/

/-- Hansen, §25.5, p. 816: `h_logit(x) = 1 − Λ(x)`. -/
noncomputable def hLogit (x : ℝ) : ℝ := 1 - Real.sigmoid x

/-- Hansen, §25.5, p. 816: `H_logit(x) = Λ(x)(1 − Λ(x))`. -/
noncomputable def HLogit (x : ℝ) : ℝ := Real.sigmoid x * (1 - Real.sigmoid x)

/-- Hansen, §25.5, p. 816: `H_probit(x) = λ(x)(x + λ(x))`. -/
noncomputable def HProbit (x : ℝ) : ℝ := millsLower x * (x + millsLower x)

/-- **Hansen, Exercise 25.5**, p. 827: (a) `Λ' = Λ(1 − Λ)`; (b) `h_logit = (log Λ)' = 1 − Λ`;
(c) `H_logit = −(log Λ)'' = Λ(1 − Λ)`; (d) `|H_logit| ≤ 1`, indeed `0 < H_logit ≤ 1/4`. -/
theorem lik_logit_h (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x ∧
      HasDerivAt (fun s => Real.log (Real.sigmoid s)) (hLogit x) x ∧
      HasDerivAt hLogit (-HLogit x) x ∧
      0 < HLogit x ∧ HLogit x ≤ 1 / 4 ∧ |HLogit x| ≤ 1 := by
  have hd := Real.hasDerivAt_sigmoid x
  have hp := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  have hpos : 0 < HLogit x := mul_pos hp (by linarith)
  have hq : HLogit x ≤ 1 / 4 := by
    unfold HLogit
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  refine ⟨hd, ?_, ?_, hpos, hq, by rw [abs_of_pos hpos]; linarith⟩
  · have h := hd.log hp.ne'
    convert h using 1
    unfold hLogit
    field_simp
  · exact hd.const_sub 1

/-- **Hansen, Exercise 25.6**, p. 827: (a) `h_probit = (log Φ)' = λ = φ/Φ`; (b)
`H_probit = −(log Φ)'' = λ(x + λ)`, which lies in `(0, 1)` (F3 `mills_hasDerivAt_logCdf`,
`mills_hasDerivAt_lower`, `mills_lower_factor`; the bound is P&S Theorem 5.7.7, cited by Hansen
on p. 826). -/
theorem lik_probit_h (x : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (millsLower x) x ∧
      millsLower x = normPDF x / normCDF x ∧
      HasDerivAt millsLower (-HProbit x) x ∧ 0 < HProbit x ∧ HProbit x < 1 :=
  ⟨mills_hasDerivAt_logCdf x, rfl, mills_hasDerivAt_lower x, (mills_lower_factor x).1,
    (mills_lower_factor x).2⟩

/-! ### Log-concave densities have log-concave distribution functions -/

/-- **Hansen, §25.5**, p. 816: "if a density `f(x)` is log concave then the distribution function
`F(x)` is log concave". Proved for a positive differentiable density `f = F'` with
`F > 0` and `F(x) → 0` as `x → −∞`: log-concavity makes `f'/f` decreasing, so
`k(t) = f(t) − (f'(x)/f(x))F(t)` is increasing on `(−∞, x]` and `k(t) ≥ −(f'(x)/f(x))F(t) → 0`,
giving `f'F ≤ f²`; hence `(log F)' = f/F` is decreasing. -/
theorem lik_logconcave_cdf {f F : ℝ → ℝ} (hfpos : ∀ x, 0 < f x) (hfd : Differentiable ℝ f)
    (hlc : ConcaveOn ℝ univ fun x => Real.log (f x)) (hF : ∀ x, HasDerivAt F (f x) x)
    (hFpos : ∀ x, 0 < F x) (hF0 : Tendsto F atBot (𝓝 0)) :
    ConcaveOn ℝ univ fun x => Real.log (F x) := by
  have hlogd : ∀ x, HasDerivAt (fun s => Real.log (f s)) (deriv f x / f x) x := fun x =>
    (hfd x).hasDerivAt.log (hfpos x).ne'
  have hanti : AntitoneOn (deriv fun s => Real.log (f s)) univ :=
    hlc.antitoneOn_deriv fun x _ => (hlogd x).differentiableAt
  have hratio : ∀ t x, t ≤ x → deriv f x / f x ≤ deriv f t / f t := fun t x htx => by
    have h := hanti (mem_univ t) (mem_univ x) htx
    rwa [(hlogd t).deriv, (hlogd x).deriv] at h
  -- the key inequality `f'(x)F(x) ≤ f(x)²`
  have key : ∀ x, deriv f x * F x ≤ f x ^ 2 := by
    intro x
    set c := deriv f x / f x with hc
    set k : ℝ → ℝ := fun t => f t - c * F t with hk
    have hkd : ∀ t, HasDerivAt k (deriv f t - c * f t) t := fun t =>
      (hfd t).hasDerivAt.sub ((hF t).const_mul c)
    have hmono : MonotoneOn k (Iic x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic x)
        (fun t _ => (hkd t).continuousAt.continuousWithinAt)
        (fun t _ => (hkd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Iic] at ht
      rw [(hkd t).deriv]
      have h1 := hratio t x (le_of_lt ht)
      have h2 : c * f t ≤ deriv f t := by
        rwa [le_div_iff₀ (hfpos t)] at h1
      linarith
    have hkx : 0 ≤ k x := by
      have hlim : Tendsto (fun t => -c * F t) atBot (𝓝 0) := by
        simpa using hF0.const_mul (-c)
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_le_atBot x] with t ht
      have := hmono ht (Set.mem_Iic.2 le_rfl) ht
      simp only [hk] at this ⊢
      linarith [hfpos t]
    have hx := hfpos x
    simp only [hk, hc] at hkx
    have : deriv f x / f x * F x ≤ f x := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hx] at this
    nlinarith
  -- `(log F)' = f/F` is decreasing
  have hlF : ∀ x, HasDerivAt (fun s => Real.log (F s)) (f x / F x) x := fun x =>
    (hF x).log (hFpos x).ne'
  have hq : ∀ x, HasDerivAt (fun s => f s / F s)
      ((deriv f x * F x - f x * f x) / F x ^ 2) x := fun x =>
    (hfd x).hasDerivAt.div (hF x) (hFpos x).ne'
  have hqa : Antitone fun s => f s / F s := by
    refine antitone_of_deriv_nonpos (fun x => (hq x).differentiableAt) fun x => ?_
    rw [(hq x).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [key x]
  have hderiv : deriv (fun s => Real.log (F s)) = fun s => f s / F s :=
    funext fun x => (hlF x).deriv
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun x _ => (hlF x).continuousAt.continuousWithinAt)
    (fun x _ => (hlF x).differentiableAt.differentiableWithinAt) ?_
  rw [hderiv]
  exact hqa.antitoneOn _

/-- Hansen, §25.5, footnote 4, p. 816: the standard normal density is log concave (its log has
derivative `−x`, which is decreasing). -/
theorem lik_normal_logconcave : ConcaveOn ℝ univ fun x => Real.log (normPDF x) := by
  have hd : ∀ x, HasDerivAt (fun s => Real.log (normPDF s)) (-x) x := fun x => by
    have h := (ncdf_hasDerivAt_pdf x).log (ncdf_pdf_pos x).ne'
    convert h using 1
    field_simp [(ncdf_pdf_pos x).ne']
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  have e : deriv (fun s => Real.log (normPDF s)) = fun x => -x := funext fun x => (hd x).deriv
  rw [e]
  exact fun a _ b _ hab => neg_le_neg hab

/-- Hansen, §25.5, footnote 4, p. 816, corrected: `log φ(x) = −½ log(2π) − x²/2`. -/
theorem lik_footnote_4 (x : ℝ) :
    Real.log (normPDF x) = -(1 / 2) * Real.log (2 * Real.pi) - x ^ 2 / 2 := by
  rw [ncdf_pdf_eq, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt (by positivity)]
  ring

/-- **Printed error**, Hansen, footnote 4, p. 816: "`log φ(x) = −log(2π) − x²/2`" is false at
every `x` (the constant is `−½ log(2π)`, `lik_footnote_4`); the concavity claim is unaffected. -/
theorem lik_footnote_4_printed_false (x : ℝ) :
    Real.log (normPDF x) ≠ -Real.log (2 * Real.pi) - x ^ 2 / 2 := by
  rw [lik_footnote_4]
  have h : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  intro he
  linarith

/-- Hansen, §25.5, p. 816: "`φ(x)` is log concave, implying that `Φ(x)` is log concave" — the
instance of `lik_logconcave_cdf` with `f = φ`, `F = Φ` (it also follows from F3's strict
version `mills_logCdf_strictConcaveOn`). -/
theorem lik_probit_logconcave : ConcaveOn ℝ univ fun x => Real.log (normCDF x) :=
  lik_logconcave_cdf ncdf_pdf_pos (fun x => (ncdf_hasDerivAt_pdf x).differentiableAt)
    lik_normal_logconcave ncdf_hasDerivAt ncdf_pos ncdf_tendsto_atBot

/-! ### (25.6)–(25.7): score and Hessian -/

/-- **Hansen, (25.6)**, p. 817: if `(log G)' = h`, the log likelihood has derivative
`Sₙ(β)'·d = Σᵢ h(Zᵢ'β)Zᵢ'd`, i.e. the score is `Sₙ(β) = Σᵢ Zᵢ h(Zᵢ'β)`. -/
theorem eq_25_6 {n k : ℕ} {G h : ℝ → ℝ} (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    HasFDerivAt (logLik G ws) (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun b => Real.log (G (zOf (ws i) ⬝ᵥ b)))
        (h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β := fun i _ => by
    have e : (ContinuousLinearMap.toSpanSingleton ℝ (h (zOf (ws i) ⬝ᵥ β))).comp
        (logitL (zOf (ws i))) = h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i)) :=
      ContinuousLinearMap.ext fun d => by simp [mul_comm]
    have hc := (hh (zOf (ws i) ⬝ᵥ β)).hasFDerivAt.comp β (logitL (zOf (ws i))).hasFDerivAt
    exact hc.congr_fderiv e
  have := HasFDerivAt.fun_sum hi
  exact this

/-- The score in coordinate `j`: `Sₙ(β)ⱼ = Σᵢ h(Zᵢ'β)Zᵢⱼ`. -/
theorem lik_score_apply {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) (j : Fin k) :
    (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) (Pi.single j 1) =
      ∑ i, h (zOf (ws i) ⬝ᵥ β) * zOf (ws i) j := by
  simp [logitL_single]

/-- **Hansen, (25.7)**, p. 817: if `h' = −H`, the `j`-th score coordinate has derivative
`−Σᵢ H(Zᵢ'β)Xᵢⱼ Xᵢ'·d`: the Hessian is `−Hₙ(β)` with `Hₙ(β) = Σᵢ XᵢXᵢ'H(Zᵢ'β)` (using
`ZᵢⱼZᵢ = XᵢⱼXᵢ`). -/
theorem eq_25_7 {n k : ℕ} {h H : ℝ → ℝ} (hH : ∀ t, HasDerivAt h (-H t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (fun b => ∑ i, h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
      (-∑ i, (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2) β := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun b => h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
        (-((H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2)) β := fun i _ => by
    have hc := ((hH (zOf (ws i) ⬝ᵥ β)).hasFDerivAt.comp β
      (logitL (zOf (ws i))).hasFDerivAt).mul_const (zOf (ws i) j)
    refine hc.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
    have hz : zOf (ws i) ⬝ᵥ d * zOf (ws i) j = (ws i).2 ⬝ᵥ d * (ws i).2 j := by
      unfold zOf
      split_ifs <;> simp
    simp [logitL_apply]
    linear_combination (H (zOf (ws i) ⬝ᵥ β)) * hz
  have := HasFDerivAt.fun_sum hi
  rw [← Finset.sum_neg_distrib]
  exact this

/-- Hansen, §25.5, p. 817 (Exercise 25.7(b)): `δ'Hₙ(β)δ = Σᵢ H(Zᵢ'β)(Xᵢ'δ)²`, which is `≥ 0`
when `H ≥ 0` and `> 0` for `δ ≠ 0` when `H > 0` and the regressors span `ℝᵏ`; so `H > 0`
gives `Hₙ(β) > 0` globally in `β`. -/
theorem lik_hessian_quad {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) :
    ∑ j, δ j * ∑ i, H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ) =
        ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2 ∧
      ((∀ t, 0 ≤ H t) → 0 ≤ ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2) ∧
      ((∀ t, 0 < H t) → (∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) →
        0 < ∑ i, H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2) := by
  refine ⟨?_, fun hH => Finset.sum_nonneg fun i _ => mul_nonneg (hH _) (sq_nonneg _),
    fun hH ⟨i₀, hi₀⟩ => ?_⟩
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, δ j * (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ)) =
        H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) * ∑ j, (ws i).2 j * δ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, sq]
    simp only [dotProduct]
    ring
  · refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
      H (zOf (ws i) ⬝ᵥ β) * ((ws i).2 ⬝ᵥ δ) ^ 2)
      (fun i _ => mul_nonneg (hH _).le (sq_nonneg _)) (Finset.mem_univ i₀))
    exact mul_pos (hH _) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi₀)))

/-! ### Global concavity and uniqueness of the MLE -/

/-- Hansen, §25.5, p. 816: `H = −(log G)'' ≥ 0` makes `log G` concave. -/
theorem lik_logG_concave {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 ≤ H t) : ConcaveOn ℝ univ fun t => Real.log (G t) := by
  have hd : deriv (fun s => Real.log (G s)) = h := funext fun t => (hh t).deriv
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (fun t _ => (hh t).continuousAt.continuousWithinAt)
    (fun t _ => (hh t).differentiableAt.differentiableWithinAt) ?_
  rw [hd]
  refine (antitone_of_deriv_nonpos (fun t => (hH t).differentiableAt) fun t => ?_).antitoneOn _
  rw [(hH t).deriv]
  linarith [hpos t]

/-- Hansen, §25.5, p. 817: `H > 0` makes `log G` strictly concave. -/
theorem lik_logG_strictConcave {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 < H t) : StrictConcaveOn ℝ univ fun t => Real.log (G t) := by
  have hd : deriv (fun s => Real.log (G s)) = h := funext fun t => (hh t).deriv
  refine StrictAntiOn.strictConcaveOn_of_deriv convex_univ
    (fun t _ => (hh t).continuousAt.continuousWithinAt) ?_
  rw [hd]
  refine (strictAnti_of_deriv_neg fun t => ?_).strictAntiOn _
  rw [(hH t).deriv]
  linarith [hpos t]

/-- **Hansen, §25.5**, p. 817 (Exercise 25.7(c)): if `log G` is concave (as when `H ≥ 0`,
`lik_logG_concave`), the log likelihood `ℓₙ(β)` is globally concave in `β`. -/
theorem lik_logLik_concave {n k : ℕ} {G : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ)) :
    ConcaveOn ℝ univ (logLik G ws) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [logLik, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hg.2 (mem_univ (zOf (ws i) ⬝ᵥ a)) (mem_univ (zOf (ws i) ⬝ᵥ b)) hs ht hst
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- A strictly concave `log G` makes the average of `ℓₙ` at two points strictly smaller than its
value at the midpoint, if some regressor separates them. -/
theorem lik_logLik_mid {n k : ℕ} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ))
    {β₁ β₂ : Fin k → ℝ} (hsep : ∃ i, (ws i).2 ⬝ᵥ (β₁ - β₂) ≠ 0) :
    (1 / 2 : ℝ) * logLik G ws β₁ + (1 / 2 : ℝ) * logLik G ws β₂ <
      logLik G ws ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) := by
  obtain ⟨i₀, hi₀⟩ := hsep
  simp only [logLik, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 / 2 : ℝ) * Real.log (G (zOf (ws i) ⬝ᵥ β₁)) +
          (1 / 2 : ℝ) * Real.log (G (zOf (ws i) ⬝ᵥ β₂)) ≤
        Real.log (G (zOf (ws i) ⬝ᵥ ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂))) := fun i _ => by
    have := hg.concaveOn.2 (mem_univ (zOf (ws i) ⬝ᵥ β₁)) (mem_univ (zOf (ws i) ⬝ᵥ β₂))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ _, ?_⟩
  have hne : zOf (ws i₀) ⬝ᵥ β₁ ≠ zOf (ws i₀) ⬝ᵥ β₂ := by
    intro he
    apply hi₀
    have h0 : zOf (ws i₀) ⬝ᵥ (β₁ - β₂) = 0 := by rw [dotProduct_sub, he, sub_self]
    have h1 := lik_zOf_sq (ws i₀) (β₁ - β₂)
    rw [h0] at h1
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [← h1]; norm_num)
  have := hg.2 (mem_univ (zOf (ws i₀) ⬝ᵥ β₁)) (mem_univ (zOf (ws i₀) ⬝ᵥ β₂)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **Hansen, §25.5**, p. 817: with `log G` strictly concave and regressors spanning `ℝᵏ`
(`Xᵢ'δ ≠ 0` for some `i` whenever `δ ≠ 0`), the maximiser of `ℓₙ(β)` is unique. -/
theorem lik_mle_unique {n k : ℕ} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t)) (ws : Fin n → Bool × (Fin k → ℝ))
    (hspan : ∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) {β₁ β₂ : Fin k → ℝ}
    (h₁ : IsMaxOn (logLik G ws) univ β₁) (h₂ : IsMaxOn (logLik G ws) univ β₂) : β₁ = β₂ := by
  by_contra hne
  have hlt := lik_logLik_mid hg ws (hspan (β₁ - β₂) (sub_ne_zero.2 hne))
  have e1 := isMaxOn_iff.1 h₁ β₂ (mem_univ _)
  have e2 := isMaxOn_iff.1 h₂ β₁ (mem_univ _)
  have e3 := isMaxOn_iff.1 h₁ ((1 / 2 : ℝ) • β₁ + (1 / 2 : ℝ) • β₂) (mem_univ _)
  linarith

/-- **Hansen, §25.5**, p. 817: the logit log likelihood `ℓₙ^logit(β)` is globally concave and,
with spanning regressors, has at most one maximiser `β̂_logit` (`H_logit > 0`). -/
theorem lik_logit_concave {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) :
    StrictConcaveOn ℝ univ (fun t => Real.log (Real.sigmoid t)) ∧
      ConcaveOn ℝ univ (logLik Real.sigmoid ws) ∧
      ((∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) → ∀ β₁ β₂,
        IsMaxOn (logLik Real.sigmoid ws) univ β₁ → IsMaxOn (logLik Real.sigmoid ws) univ β₂ →
          β₁ = β₂) := by
  have hs : StrictConcaveOn ℝ univ (fun t => Real.log (Real.sigmoid t)) :=
    lik_logG_strictConcave (fun t => (lik_logit_h t).2.1) (fun t => (lik_logit_h t).2.2.1)
      fun t => (lik_logit_h t).2.2.2.1
  exact ⟨hs, lik_logLik_concave hs.concaveOn ws,
    fun hspan β₁ β₂ h₁ h₂ => lik_mle_unique hs ws hspan h₁ h₂⟩

/-- **Hansen, §25.5**, p. 817: the probit log likelihood `ℓₙ^probit(β)` is globally concave and,
with spanning regressors, has at most one maximiser `β̂_probit` (`H_probit > 0`, F3). -/
theorem lik_probit_concave {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) :
    StrictConcaveOn ℝ univ (fun t => Real.log (normCDF t)) ∧
      ConcaveOn ℝ univ (logLik normCDF ws) ∧
      ((∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) → ∀ β₁ β₂,
        IsMaxOn (logLik normCDF ws) univ β₁ → IsMaxOn (logLik normCDF ws) univ β₂ →
          β₁ = β₂) := by
  have hs : StrictConcaveOn ℝ univ (fun t => Real.log (normCDF t)) :=
    lik_logG_strictConcave (fun t => (lik_probit_h t).1) (fun t => (lik_probit_h t).2.2.1)
      fun t => (lik_probit_h t).2.2.2.1
  exact ⟨hs, lik_logLik_concave hs.concaveOn ws,
    fun hspan β₁ β₂ h₁ h₂ => lik_mle_unique hs ws hspan h₁ h₂⟩

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Pseudo-true values (Hansen, §25.6, pp. 817–818)

The expected log mass function `ℓ(β) = E log G(Z'β)`, its maximiser under correct
specification, its concavity, and the uniqueness of its maximiser under the full rank condition
(25.9).

* `popLik` (`ℓ(β)`), `qMat` (`Q(β) = E[XX'H(Z'β)]`).
* `eq_25_8`: under correct specification `P[Y = 1 | X] = G(X'β₀)` (in F6's `IsCondDensity`
  form), `β₀` maximises `ℓ(β)` (the Kullback–Leibler inequality, F6 `eq_7_2_12`);
  `eq_25_8_logit`, `eq_25_8_probit` with `E‖X‖² < ∞`.
* `pt_concave`: `log G` concave makes `ℓ(β)` concave; `pt_Q_quad`: `δ'Q(β)δ = E[H(Z'β)(X'δ)²]
  ≥ 0` when `H ≥ 0`.
* `eq_25_9`: with `log G` strictly concave and `X'δ ≠ 0` with positive probability for every
  `δ ≠ 0`, a maximiser `β₀` of `ℓ` over `ℝᵏ` is the unique one; `pt_ident_of_Q`: the full rank
  condition (25.9), `Q(β₀) > 0`, gives that condition; `eq_25_9_Q` combines them.
* `eq_25_10`: `H_logit` is symmetric, so `H_logit(Z'β) = Λ(X'β)(1 − Λ(X'β))` and `Q_logit` is
  Hayashi's logit information matrix `E[XX'Λ(1 − Λ)]`; `eq_25_11` (the probit `Q`).
* Printed errors: "For the probit model `H_logit(−x) = H_logit(x)`" concerns the logit model —
  `H_probit` is not symmetric (`pt_HProbit_not_symm`); "the minimizer (25.8) is unique" should be
  "maximizer" (`eq_25_9` is stated for the maximiser).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §25.6, p. 817: the expected log mass function `ℓ(β) = E log G(Z'β)` for a draw
`W = (Y, X)`. -/
noncomputable def popLik {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (G : ℝ → ℝ)
    (β : Fin k → ℝ) : ℝ :=
  ∫ ω, Real.log (G (zOf (W ω) ⬝ᵥ β)) ∂P

/-- Hansen, §25.6, p. 817: `Q(β) = −∂²ℓ(β)/∂β∂β' = E[XX'H(Z'β)]`. -/
noncomputable def qMat {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (H : ℝ → ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ ω, H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j) ∂P

/-- For a continuous link `G` the mass function `π(y | x)` is measurable in the data. -/
theorem pt_link_measurable {k : ℕ} {G : ℝ → ℝ} (hGc : Continuous G) (β : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => linkDensity G w β := by
  have hc : Continuous fun x : Fin k → ℝ => G (x ⬝ᵥ β) :=
    hGc.comp (continuous_id.dotProduct continuous_const)
  have hs : MeasurableSet {w : Bool × (Fin k → ℝ) | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  exact Measurable.ite hs (hc.measurable.comp measurable_snd)
    ((measurable_const.sub hc.measurable).comp measurable_snd)

/-- For `0 < G < 1` the mass function is positive and sums to one over `y ∈ {0, 1}`. -/
theorem pt_link_density {k : ℕ} {G : ℝ → ℝ} (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1)
    (β : Fin k → ℝ) :
    (∀ w, 0 < linkDensity G w β) ∧
      ∀ x : Fin k → ℝ, ∫⁻ y, ENNReal.ofReal (linkDensity G (y, x) β) ∂Measure.count = 1 := by
  refine ⟨fun w => ?_, fun x => ?_⟩
  · unfold linkDensity
    split_ifs
    · exact hG0 _
    · linarith [hG1 (w.2 ⬝ᵥ β)]
  · rw [lintegral_fintype]
    simp only [linkDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
      Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_add (hG0 _).le (by linarith [hG1 (x ⬝ᵥ β)])]
    simp

/-- `log π(y | x) = log G(z'β)` for a symmetric link. -/
theorem pt_log_link {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    Real.log (linkDensity G w β) = Real.log (G (zOf w ⬝ᵥ β)) := by
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym w.1 w.2 β
  rw [← h3, ← h2, ← h1]

/-- **Hansen, (25.8)**, p. 817: if the model is correctly specified,
`P[Y = 1 | X] = G(X'β₀)` (the conditional mass function of `Y` given `X` is `π(· | X; β₀)`),
then `β₀` maximises `ℓ(β) = E log G(Z'β)` (the Kullback–Leibler inequality, F6 `eq_7_2_12`). -/
theorem eq_25_8 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {G : ℝ → ℝ} (hGc : Continuous G)
    (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1) (hsym : ∀ u, G (-u) = 1 - G u)
    {μx : Measure (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => linkDensity G w β₀)
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) (β : Fin k → ℝ) :
    popLik P W G β ≤ popLik P W G β₀ := by
  have hl : ∀ b, (fun ω => Real.log (linkDensity G (W ω) b)) =
      fun ω => Real.log (G (zOf (W ω) ⬝ᵥ b)) := fun b => funext fun ω => pt_log_link hsym _ b
  have key := eq_7_2_12 (f := fun b w => linkDensity G w b) (θ₀ := β₀) (θ := β) hW hcond
    (pt_link_measurable hGc β₀) (pt_link_measurable hGc β) ((pt_link_density hG0 hG1 β₀).1)
    ((pt_link_density hG0 hG1 β).1) ((pt_link_density hG0 hG1 β₀).2)
    ((pt_link_density hG0 hG1 β).2) (by rw [hl]; exact hint β₀) (by rw [hl]; exact hint β)
  simp only [hl] at key
  unfold popLik
  by_cases h : P {ω | linkDensity G (W ω) β ≠ linkDensity G (W ω) β₀} = 0
  · exact (key.2 h).le
  · exact (key.1 h).le

/-- Hansen, (25.8), p. 817, for the logit model: under correct specification with
`E‖X‖² < ∞`, `β₀` maximises `ℓ_logit(β) = E log Λ(Z'β)` (integrability: Hayashi
`logit_integrable`). -/
theorem eq_25_8_logit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => logitDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (β : Fin k → ℝ) :
    popLik P W Real.sigmoid β ≤ popLik P W Real.sigmoid β₀ := by
  refine eq_25_8 hW continuous_sigmoid Real.sigmoid_pos Real.sigmoid_lt_one Real.sigmoid_neg
    hcond (fun b => ?_) β
  have h := logit_integrable (y := fun ω => (W ω).1) (measurable_fst.comp hW) hx b
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [lik_logitM_eq]

/-- Hansen, (25.8), p. 817, for the probit model: under correct specification with
`E‖X‖² < ∞`, `β₀` maximises `ℓ_probit(β) = E log Φ(Z'β)` (integrability: Hayashi
`example_7_9_integrable`). -/
theorem eq_25_8_probit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => probDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (β : Fin k → ℝ) :
    popLik P W normCDF β ≤ popLik P W normCDF β₀ := by
  refine eq_25_8 hW ncdf_continuous ncdf_pos ncdf_lt_one ncdf_neg hcond (fun b => ?_) β
  have h := example_7_9_integrable (y := fun ω => (W ω).1) (measurable_fst.comp hW) hx b
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only
  rw [lik_probitM_eq]

/-- **Hansen, §25.6**, p. 817: when `log G` is concave (probit, logit) the expected log mass
function `ℓ(β)` is globally concave (a property of the model, not of the true distribution). -/
theorem pt_concave {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) :
    ConcaveOn ℝ univ (popLik P W G) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [popLik, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint a).const_mul s) ((hint b).const_mul t)]
  refine integral_mono (((hint a).const_mul s).add ((hint b).const_mul t)) (hint _) fun ω => ?_
  have := hg.2 (mem_univ (zOf (W ω) ⬝ᵥ a)) (mem_univ (zOf (W ω) ⬝ᵥ b)) hs ht hst
  simp only [smul_eq_mul] at this
  rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Hansen, §25.6, p. 817: `δ'Q(β)δ = E[H(Z'β)(X'δ)²]`, so `H ≥ 0` gives `Q(β) ≥ 0` (Hayashi
`ebas_weighted_quad`). -/
theorem pt_Q_quad {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {H : ℝ → ℝ}
    {β : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j)) P)
    (δ : Fin k → ℝ) :
    δ ⬝ᵥ (qMat P W H β *ᵥ δ) = ∫ ω, H (zOf (W ω) ⬝ᵥ β) * ((W ω).2 ⬝ᵥ δ) ^ 2 ∂P ∧
      ((∀ t, 0 ≤ H t) → 0 ≤ δ ⬝ᵥ (qMat P W H β *ᵥ δ)) := by
  have e := ebas_weighted_quad (x := fun ω => (W ω).2) (c := fun ω => H (zOf (W ω) ⬝ᵥ β)) hi δ
  refine ⟨e, fun hH => ?_⟩
  rw [qMat, e]
  exact integral_nonneg fun ω => mul_nonneg (hH _) (sq_nonneg _)

/-- Hansen, (25.9), p. 817: the full rank condition `Q(β₀) = E[XX'H(Z'β₀)] > 0` (with `H > 0`
and integrable entries) implies that for every `δ ≠ 0`, `X'δ ≠ 0` with positive probability. -/
theorem pt_ident_of_Q {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {H : ℝ → ℝ}
    {β₀ : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 i * (W ω).2 j)) P)
    (hQ : (qMat P W H β₀).PosDef) {δ : Fin k → ℝ} (hδ : δ ≠ 0) :
    P {ω | (W ω).2 ⬝ᵥ δ ≠ 0} ≠ 0 := by
  intro h0
  have hae : ∀ᵐ ω ∂P, (W ω).2 ⬝ᵥ δ = 0 := by
    rw [ae_iff]
    simpa only [ne_eq] using h0
  have hq := (pt_Q_quad hi δ).1
  have hz : ∫ ω, H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 ⬝ᵥ δ) ^ 2 ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with ω hω
    simp [hω]
  have hpos := (posDef_iff_dotProduct_mulVec.1 hQ).2 hδ
  simp only [star_trivial] at hpos
  linarith

/-- **Hansen, §25.6**, p. 817 (uniqueness of the pseudo-true value): if `log G` is strictly
concave, `ℓ(β)` is finite for all `β`, and `X'δ ≠ 0` with positive probability for every
`δ ≠ 0`, then a maximiser `β₀` of `ℓ` over `ℝᵏ` is unique: `ℓ(β) < ℓ(β₀)` for `β ≠ β₀`. -/
theorem eq_25_9 {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W ω).2 ⬝ᵥ δ ≠ 0} ≠ 0) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W G β ≤ popLik P W G β₀) {β : Fin k → ℝ} (hne : β ≠ β₀) :
    popLik P W G β < popLik P W G β₀ := by
  set mid : Fin k → ℝ := (1 / 2 : ℝ) • β + (1 / 2 : ℝ) • β₀
  set d : Ω → ℝ := fun ω => Real.log (G (zOf (W ω) ⬝ᵥ mid)) -
    ((1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) + (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)))
    with hd
  have hdi : Integrable d P :=
    (hint mid).sub (((hint β).const_mul _).add ((hint β₀).const_mul _))
  have hconc : ∀ ω, (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
      (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)) ≤ Real.log (G (zOf (W ω) ⬝ᵥ mid)) :=
    fun ω => by
      have := hg.concaveOn.2 (mem_univ (zOf (W ω) ⬝ᵥ β)) (mem_univ (zOf (W ω) ⬝ᵥ β₀))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnn : 0 ≤ᵐ[P] d := ae_of_all _ fun ω => by
    simp only [hd, Pi.zero_apply]
    linarith [hconc ω]
  have hsupp : {ω | (W ω).2 ⬝ᵥ (β - β₀) ≠ 0} ⊆ Function.support d := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hne' : zOf (W ω) ⬝ᵥ β ≠ zOf (W ω) ⬝ᵥ β₀ := by
      intro he
      apply hω
      have h0 : zOf (W ω) ⬝ᵥ (β - β₀) = 0 := by rw [dotProduct_sub, he, sub_self]
      have h1 := lik_zOf_sq (W ω) (β - β₀)
      rw [h0] at h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [← h1]; norm_num)
    have := hg.2 (mem_univ (zOf (W ω) ⬝ᵥ β)) (mem_univ (zOf (W ω) ⬝ᵥ β₀)) hne'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    simp only [Function.mem_support, hd]
    have : (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
        (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀)) <
        Real.log (G (zOf (W ω) ⬝ᵥ mid)) := by
      simp only [mid, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact this
    linarith
  have hpos : 0 < ∫ ω, d ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hdi]
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hid _ (sub_ne_zero.2 hne))) (measure_mono hsupp)
  have hsplit : ∫ ω, d ω ∂P = popLik P W G mid -
      ((1 / 2 : ℝ) * popLik P W G β + (1 / 2 : ℝ) * popLik P W G β₀) := by
    have hsum : Integrable (fun ω => (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β)) +
        (1 / 2 : ℝ) * Real.log (G (zOf (W ω) ⬝ᵥ β₀))) P :=
      ((hint β).const_mul _).add ((hint β₀).const_mul _)
    simp only [hd, popLik]
    rw [integral_sub (hint mid) hsum,
      integral_add ((hint β).const_mul _) ((hint β₀).const_mul _), integral_const_mul,
      integral_const_mul]
  have := hmax mid
  linarith

/-- **Hansen, (25.9)**, p. 817: under the full rank condition `E[XX'H(X'β₀)] > 0` (here
`Q(β₀) = E[XX'H(Z'β₀)] > 0`, `H > 0`), with `log G` strictly concave and `ℓ` finite, the
maximiser `β₀` of `ℓ(β)` is unique. -/
theorem eq_25_9_Q {k : ℕ} {P : Measure Ω} {W : Ω → Bool × (Fin k → ℝ)} {G H : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ univ fun t => Real.log (G t))
    (hint : ∀ β, Integrable (fun ω => Real.log (G (zOf (W ω) ⬝ᵥ β))) P) {β₀ : Fin k → ℝ}
    (hi : ∀ i j, Integrable (fun ω => H (zOf (W ω) ⬝ᵥ β₀) * ((W ω).2 i * (W ω).2 j)) P)
    (hQ : (qMat P W H β₀).PosDef) (hmax : ∀ β, popLik P W G β ≤ popLik P W G β₀)
    {β : Fin k → ℝ} (hne : β ≠ β₀) : popLik P W G β < popLik P W G β₀ :=
  eq_25_9 hg hint (fun _ hδ => pt_ident_of_Q hi hQ hδ) hmax hne

/-- `H_logit` is symmetric about zero: `H_logit(−x) = H_logit(x)`. -/
theorem pt_HLogit_neg (x : ℝ) : HLogit (-x) = HLogit x := by
  unfold HLogit
  rw [Real.sigmoid_neg]
  ring

/-- **Hansen, (25.10)**, p. 818: since `H_logit` is symmetric, `H_logit(Z'β) = H_logit(X'β)
= Λ(X'β)(1 − Λ(X'β))`, and `Q_logit = E[XX'Λ(X'β)(1 − Λ(X'β))]`, Hayashi's logit information
matrix `logitInfo`. (The text introduces this with "For the probit model"; it is the logit
model, see `pt_HProbit_not_symm`.) -/
theorem eq_25_10 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (∀ w : Bool × (Fin k → ℝ), HLogit (zOf w ⬝ᵥ β) =
      Real.sigmoid (w.2 ⬝ᵥ β) * (1 - Real.sigmoid (w.2 ⬝ᵥ β))) ∧
      qMat P W HLogit β = logitInfo P (fun ω => (W ω).2) β := by
  have hw : ∀ w : Bool × (Fin k → ℝ), HLogit (zOf w ⬝ᵥ β) =
      Real.sigmoid (w.2 ⬝ᵥ β) * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) := fun w => by
    rw [lik_zOf_dot]
    split_ifs
    · rfl
    · rw [pt_HLogit_neg]
      rfl
  refine ⟨hw, ?_⟩
  ext i j
  simp only [qMat, logitInfo, of_apply, hw]

/-- Hansen, (25.11), p. 818: `Q_probit = E[XX'H_probit(Z'β)]`, `H_probit(t) = λ(t)(t + λ(t))`
(the definition `qMat` with `H = HProbit`). -/
theorem eq_25_11 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qMat P W HProbit β i j = ∫ ω, millsLower (zOf (W ω) ⬝ᵥ β) *
      (zOf (W ω) ⬝ᵥ β + millsLower (zOf (W ω) ⬝ᵥ β)) * ((W ω).2 i * (W ω).2 j) ∂P := rfl

/-- **Printed error**, Hansen, p. 818: "For the probit model `H_logit(−x) = H_logit(x)`" — the
symmetry belongs to the logit model (`pt_HLogit_neg`); `H_probit` is not symmetric. If it were,
`λ(t) + λ(−t)` would have derivative `H(−t) − H(t) = 0` and be constant, but
`λ(−t) = φ(t)/(1 − Φ(t)) > t` makes it unbounded. -/
theorem pt_HProbit_not_symm : ∃ t, HProbit (-t) ≠ HProbit t := by
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun t => millsLower t + millsLower (-t) with hf
  have hd : ∀ t, HasDerivAt f (-HProbit t + HProbit (-t)) t := fun t => by
    have h1 := (lik_probit_h t).2.2.1
    have h2 := (lik_probit_h (-t)).2.2.1.comp t (hasDerivAt_neg t)
    convert h1.add h2 using 1
    · rfl
    · ring
  have hconst : ∀ t, f t = f 0 := fun t => by
    refine is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => ?_) t 0
    rw [(hd x).deriv, hcon x]
    ring
  have hgt : f 0 < f (f 0) := by
    have h1 : f 0 < millsLower (-f 0) := by
      rw [← ncdf_millsUpper_eq]
      exact tn_millsUpper_gt (f 0)
    have h2 := ncdf_millsLower_pos (f 0)
    simp only [hf] at h1 h2 ⊢
    linarith
  linarith [hconst (f 0)]

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of logit and probit estimation (Hansen, §25.7 and §25.14, pp. 818, 825–826)

Theorems 25.1 and 25.2: the logit and probit maximum likelihood estimators over a compact
parameter space are consistent for the pseudo-true values, by Hansen's Theorem 22.3
(`Hansen.MEstimators.theorem_22_3`) with `ρ = −log G(Z'β)`, the identification from the
uniqueness result `eq_25_9`, and the envelopes of the proofs in §25.14.

* `asy_abs_dot_le`: `|x'β| ≤ (Σ|xᵢ|)‖β‖` (sup norm on `ℝᵏ`); `asy_min_of_max`: maximising
  `ℓₙ` is minimising `−ℓₙ`.
* `proof_25_1_bound` (p. 825): `|log Λ(t)| = −log Λ(t) = log(1 + e^{−t}) ≤ log(1 + e^{|t|})
  ≤ log 2 + |t|`; `asy_logit_integrable`: `E|log Λ(Z'β)| < ∞` when `E‖X‖ < ∞`.
* `proof_25_2_bound` (p. 826): `|log Φ(t)| ≤ log √(2π) + t²/2 + |t|` (F3 `mills_neg_log_cdf_le`,
  which rests on (25.17), `eq_25_17`).
* `theorem_25_1_ident`, `theorem_25_1`: logit consistency under (1) i.i.d., (2) `E‖X‖ < ∞`,
  (3) `Q_logit > 0` and (4) `B` compact; `theorem_25_2_ident`, `theorem_25_2`: probit
  consistency under `E‖X‖² < ∞`. The `_ident` forms take, in place of (3), its consequence
  "`X'δ ≠ 0` with positive probability for `δ ≠ 0`" (`pt_ident_of_Q`), which needs no moments of
  `XX'`.
* Non-vacuity: `asy_coin_cond` (a fair coin with an intercept follows every index model with
  `G(0) = 1/2` at `β₀ = 0`), `asy_coin_Q`, `theorem_25_1_instance`, `theorem_25_2_instance`.

Departures: the pseudo-true value `β₀` is a maximiser of `ℓ(β)` over `ℝᵏ` lying in `B` (as in
the text, `β = argmax_β ℓ(β)`); the estimators are maximisers of `ℓₙ` over `B` (`B` compact, as
in condition (4)).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `|x'β| ≤ (Σᵢ|xᵢ|)‖β‖` with the sup norm on `ℝᵏ`. -/
theorem asy_abs_dot_le {k : ℕ} (x β : Fin k → ℝ) : |x ⬝ᵥ β| ≤ (∑ i, |x i|) * ‖β‖ := by
  unfold dotProduct
  calc |∑ i, x i * β i| ≤ ∑ i, |x i * β i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |x i| * ‖β‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm β i
    _ = (∑ i, |x i|) * ‖β‖ := by rw [Finset.sum_mul]

/-- `|Z'β| = |X'β|`. -/
theorem asy_abs_zOf_dot {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    |zOf w ⬝ᵥ β| = |w.2 ⬝ᵥ β| := by
  rw [lik_zOf_dot]
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
/-- Maximising `ℓₙ = (1/n)Σ m` over `Θ` is minimising `(1/n)Σ(−m)` (F6 `isMEstimatorMin_iff`). -/
theorem asy_min_of_max {E : Type*} {k : ℕ} {m : E → (Fin k → ℝ) → ℝ} {W : ℕ → Ω → E}
    {Θ : Set (Fin k → ℝ)} {θh : ℕ → Ω → (Fin k → ℝ)}
    (h : IsExtremumEstimator (mObjective m W) Θ θh) :
    IsMEstimatorMin (mObjective (fun w β => -m w β) W) Θ θh := by
  rw [isMEstimatorMin_iff]
  have e : (fun n ω θ => -mObjective (fun w θ => -m w θ) W n ω θ) = mObjective m W := by
    funext n ω θ
    rw [mObjective_neg, neg_neg]
  rw [e]
  exact h

/-- The logit log density is continuous in `β`. -/
theorem asy_logitM_continuous {k : ℕ} (w : Bool × (Fin k → ℝ)) : Continuous (logitM w) := by
  have e : logitM w = fun β => Real.log (Real.sigmoid (zOf w ⬝ᵥ β)) :=
    funext fun β => lik_logitM_eq w β
  rw [e]
  exact (continuous_sigmoid.comp (continuous_const.dotProduct continuous_id)).log
    fun β => (Real.sigmoid_pos _).ne'

/-- The probit log density is continuous in `β`. -/
theorem asy_probitM_continuous {k : ℕ} (w : Bool × (Fin k → ℝ)) :
    Continuous fun β => Real.log (probDensity w β) := by
  have e : (fun β => Real.log (probDensity w β)) =
      fun β => Real.log (normCDF (zOf w ⬝ᵥ β)) := funext fun β => lik_probitM_eq w β
  rw [e]
  exact (ncdf_continuous.comp (continuous_const.dotProduct continuous_id)).log
    fun β => (ncdf_pos _).ne'

/-- `log Λ` is strictly concave (`H_logit > 0`). -/
theorem asy_logit_strictConcave : StrictConcaveOn ℝ univ fun t => Real.log (Real.sigmoid t) :=
  lik_logG_strictConcave (fun t => (lik_logit_h t).2.1) (fun t => (lik_logit_h t).2.2.1)
    fun t => (lik_logit_h t).2.2.2.1

/-- **Hansen, proof of Theorem 25.1**, p. 825: `|log Λ(t)| = −log Λ(t) = log(1 + exp(−t))
≤ log(1 + exp(|t|)) ≤ log 2 + |t|`. -/
theorem proof_25_1_bound (t : ℝ) :
    |Real.log (Real.sigmoid t)| = -Real.log (Real.sigmoid t) ∧
      -Real.log (Real.sigmoid t) = Real.log (1 + Real.exp (-t)) ∧
      Real.log (1 + Real.exp (-t)) ≤ Real.log (1 + Real.exp |t|) ∧
      Real.log (1 + Real.exp |t|) ≤ Real.log 2 + |t| := by
  have hneg : Real.log (Real.sigmoid t) < 0 :=
    Real.log_neg (Real.sigmoid_pos t) (Real.sigmoid_lt_one t)
  refine ⟨abs_of_neg hneg, by rw [Real.sigmoid_def, Real.log_inv, neg_neg], ?_, ?_⟩
  · refine Real.log_le_log (by positivity) ?_
    have := Real.exp_le_exp.2 (neg_le_abs t)
    linarith
  · have h := logit_sp_le |t|
    rwa [max_eq_left (abs_nonneg t)] at h

/-- `E|log Λ(Z'β)| < ∞` when `E‖X‖ < ∞` (by `proof_25_1_bound`). -/
theorem asy_logit_integrable {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, Integrable (fun ω => (W₀ ω).2 i) P) (β : Fin k → ℝ) :
    Integrable (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) P := by
  have hdom : Integrable (fun ω => Real.log 2 + (∑ i, |(W₀ ω).2 i|) * ‖β‖) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => (hX i).abs).mul_const _)
  have hm : AEStronglyMeasurable (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) P := by
    have e : (fun ω => Real.log (Real.sigmoid (zOf (W₀ ω) ⬝ᵥ β))) =
        fun ω => logitM (W₀ ω) β := funext fun ω => (lik_logitM_eq _ β).symm
    rw [e]
    exact ((logit_measurable β).log.comp hW).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨h1, h2, h3, h4⟩ := proof_25_1_bound (zOf (W₀ ω) ⬝ᵥ β)
  have h5 := asy_abs_dot_le (W₀ ω).2 β
  rw [asy_abs_zOf_dot] at h3 h4
  linarith

/-- **Theorem 25.1** (Hansen, p. 818), identification form: if (1) `(Yᵢ, Xᵢ)` are i.i.d.,
(2) `E‖X‖ < ∞`, (3') `X'δ ≠ 0` with positive probability for every `δ ≠ 0`, and (4) `B` is
compact and contains the pseudo-true value `β_logit = argmax_β ℓ_logit(β)`, then the logit MLE
over `B` is consistent, `β̂_logit →p β_logit` (Theorem 22.3 with the envelope of
`proof_25_1_bound` and identification by `eq_25_9`). -/
theorem theorem_25_1_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W 0 ω).2 ⬝ᵥ δ ≠ 0} ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  obtain ⟨B, hB⟩ := hΘ.isBounded.exists_norm_le
  have hint := fun β => asy_logit_integrable (hW.measurable 0) hX β
  have hS : ∀ θ, ∫ ω, -logitM (W 0 ω) θ ∂P = -popLik P (W 0) Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  refine Hansen.MEstimators.theorem_22_3 hW (ρ := fun w θ => -logitM w θ)
    (G := fun w => Real.log 2 + B * ∑ i, |w.2 i|)
    (ae_of_all _ fun w => (asy_logitM_continuous w).neg.continuousOn)
    ((integrable_const _).add ((integrable_finsetSum _ fun i _ => (hX i).abs).const_mul B))
    (fun w θ hθ => ?_) hΘ (fun θ _ => (logit_measurable θ).log.neg)
    ⟨hβ₀, fun θ _ hne => ?_⟩ (asy_min_of_max hθh)
  · rw [abs_neg]
    have h1 := logit_abs_m_le w θ
    have h2 := asy_abs_dot_le w.2 θ
    have h3 : (∑ i, |w.2 i|) * ‖θ‖ ≤ B * ∑ i, |w.2 i| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB θ hθ) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    linarith
  · beta_reduce
    rw [hS, hS, neg_lt_neg_iff]
    exact eq_25_9 asy_logit_strictConcave hint hid hmax hne

/-- **Theorem 25.1** (Hansen, p. 818): if (1) `(Yᵢ, Xᵢ)` are i.i.d., (2) `E‖X‖ < ∞`,
(3) `Q_logit = E[XX'Λ(X'β_logit)(1 − Λ(X'β_logit))] > 0` (the matrix existing), and (4) `B` is
compact (containing the pseudo-true `β_logit`), then `β̂_logit →p β_logit`. -/
theorem theorem_25_1 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hQi : ∀ i j, Integrable
      (fun ω => HLogit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P)
    (hQ : (qMat P (W 0) HLogit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) :=
  theorem_25_1_ident hW hX hmax (fun _ hδ => pt_ident_of_Q hQi hQ hδ) hΘ hβ₀ hθh

/-- **Hansen, (25.17)**, p. 826 (P&S Theorem 5.7.6): `d log Φ(t)/dt = λ(t) = φ(t)/Φ(t)
≤ 1 + |t|` (F3 `mills_hasDerivAt_logCdf`, `mills_lower_le`). -/
theorem eq_25_17 (t : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (millsLower t) t ∧ millsLower t ≤ 1 + |t| :=
  ⟨mills_hasDerivAt_logCdf t, mills_lower_le t⟩

/-- **Hansen, proof of Theorem 25.2**, p. 826: `|log Φ(t)| = −log Φ(t) ≤ log √(2π) + t²/2 +
log(1 + |t|) ≤ log √(2π) + t²/2 + |t|` (F3 `mills_neg_log_cdf_le`). -/
theorem proof_25_2_bound (t : ℝ) :
    |Real.log (normCDF t)| = -Real.log (normCDF t) ∧
      -Real.log (normCDF t) ≤ Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ∧
      Real.log √(2 * Real.pi) + t ^ 2 / 2 + Real.log (1 + |t|) ≤
        Real.log √(2 * Real.pi) + t ^ 2 / 2 + |t| :=
  mills_neg_log_cdf_le t

/-- **Theorem 25.2** (Hansen, p. 818), identification form: if (1) `(Yᵢ, Xᵢ)` are i.i.d.,
(2) `E‖X‖² < ∞`, (3') `X'δ ≠ 0` with positive probability for every `δ ≠ 0`, and (4) `B` is
compact and contains `β_probit = argmax_β ℓ_probit(β)`, then `β̂_probit →p β_probit`
(Theorem 22.3 with the envelope `log √(2π) + B̄²‖X‖²/2 + B̄‖X‖` of `proof_25_2_bound`). -/
theorem theorem_25_2_ident {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hid : ∀ δ : Fin k → ℝ, δ ≠ 0 → P {ω | (W 0 ω).2 ⬝ᵥ δ ≠ 0} ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  obtain ⟨B, hB⟩ := hΘ.isBounded.exists_norm_le
  have hint : ∀ β, Integrable (fun ω => Real.log (normCDF (zOf (W 0 ω) ⬝ᵥ β))) P := fun β => by
    refine (example_7_9_integrable (y := fun ω => (W 0 ω).1)
      (measurable_fst.comp (hW.measurable 0)) hX β).congr (ae_of_all _ fun ω => ?_)
    simp only
    rw [lik_probitM_eq]
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W 0 ω) θ) ∂P = -popLik P (W 0) normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  have hs2 : MemLp (fun ω => ∑ i, |(W 0 ω).2 i|) 2 P :=
    memLp_finsetSum _ fun i _ => (hX i).abs
  have hGi : Integrable (fun ω => Real.log √(2 * Real.pi) +
      B ^ 2 * (∑ i, |(W 0 ω).2 i|) ^ 2 / 2 + B * ∑ i, |(W 0 ω).2 i|) P :=
    ((integrable_const _).add ((hs2.integrable_sq.const_mul (B ^ 2)).div_const 2)).add
      ((hs2.integrable one_le_two).const_mul B)
  refine Hansen.MEstimators.theorem_22_3 hW (ρ := fun w θ => -Real.log (probDensity w θ))
    (G := fun w => Real.log √(2 * Real.pi) + B ^ 2 * (∑ i, |w.2 i|) ^ 2 / 2 +
      B * ∑ i, |w.2 i|)
    (ae_of_all _ fun w => (asy_probitM_continuous w).neg.continuousOn) hGi
    (fun w θ hθ => ?_) hΘ (fun θ _ => (prob_measurable θ).log.neg)
    ⟨hβ₀, fun θ _ hne => ?_⟩ (asy_min_of_max hθh)
  · rw [abs_neg, lik_probitM_eq]
    obtain ⟨h1, h2, h3⟩ := proof_25_2_bound (zOf w ⬝ᵥ θ)
    have h4 := asy_abs_dot_le w.2 θ
    rw [← asy_abs_zOf_dot w θ] at h4
    have hs0 : 0 ≤ ∑ i, |w.2 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h5 : (∑ i, |w.2 i|) * ‖θ‖ ≤ B * ∑ i, |w.2 i| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hB θ hθ) hs0
    have h6 : (zOf w ⬝ᵥ θ) ^ 2 ≤ B ^ 2 * (∑ i, |w.2 i|) ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h4.trans (by linarith)) 2
    linarith
  · beta_reduce
    rw [hS, hS, neg_lt_neg_iff]
    exact eq_25_9 mills_logCdf_strictConcaveOn hint hid hmax hne

/-- **Theorem 25.2** (Hansen, p. 818): if (1) `(Yᵢ, Xᵢ)` are i.i.d., (2) `E‖X‖² < ∞`,
(3) `Q_probit = E[XX'H_probit(Z'β_probit)] > 0`, and (4) `B` is compact (containing the
pseudo-true `β_probit`), then `β̂_probit →p β_probit`. -/
theorem theorem_25_2 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hQ : (qMat P (W 0) HProbit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  have hQi : ∀ i j, Integrable
      (fun ω => HProbit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P := fun i j => by
    have hm : AEStronglyMeasurable (fun ω => HProbit (zOf (W 0 ω) ⬝ᵥ β₀)) P := by
      have hc : Continuous HProbit := by
        unfold HProbit
        have hl : Continuous millsLower :=
          continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
        exact hl.mul (continuous_id.add hl)
      have hz : Measurable fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β₀ := by
        have e : (fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β₀) =
            fun w => if w.1 then w.2 ⬝ᵥ β₀ else -(w.2 ⬝ᵥ β₀) := funext fun w => lik_zOf_dot w β₀
        rw [e]
        have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ β₀ :=
          (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
        exact Measurable.ite (measurable_fst (measurableSet_singleton true)) hd hd.neg
      exact (hc.measurable.comp (hz.comp (hW.measurable 0))).aestronglyMeasurable
    refine (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).bdd_mul (c := 1) hm
      (ae_of_all _ fun ω => ?_)
    obtain ⟨h1, h2⟩ := mills_lower_factor (zOf (W 0 ω) ⬝ᵥ β₀)
    rw [Real.norm_eq_abs, abs_le]
    unfold HProbit
    constructor <;> linarith
  exact theorem_25_2_ident hW hX hmax (fun _ hδ => pt_ident_of_Q hQi hQ hδ) hΘ hβ₀ hθh

/-! ### Non-vacuity -/

/-- The fair coin. -/
noncomputable abbrev asyP : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => probCoin

/-- The coin-toss sample with an intercept, `Wₜ = (Yₜ, 1)`. -/
def asyW : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)

/-- The coin-toss sample is a random sample. -/
theorem asy_randomSample : IsProbabilityMeasure asyP ∧ RandomSample asyP asyW := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨hrs, -⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  exact ⟨inferInstance, hrs.comp hg⟩

/-- Non-vacuity of correct specification: a fair coin `Y` with the intercept `X = 1` follows
every index model with `G(0) = 1/2` at `β₀ = 0` (`P[Y = 1 | X] = G(0) = 1/2`). -/
theorem asy_coin_cond {G : ℝ → ℝ} (hG : G 0 = 1 / 2) :
    IsCondDensity asyP (asyW 0) (Measure.dirac fun _ => 1) Measure.count
      (fun w => linkDensity G w 0) := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨-, hsf⟩ := randomSample_coord probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  intro g hgm
  have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have h2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h1]
  have hmap : asyP.map (fun ω : ℕ → Bool => ω 0) = probCoin := (hsf 0).map_eq
  have hc : Measurable fun b : Bool => g (b, fun _ => 1) := hgm.comp hg
  rw [show (∫⁻ ω, g (asyW 0 ω) ∂asyP) = ∫⁻ b, g (b, fun _ => 1) ∂(asyP.map fun ω => ω 0) from
    (lintegral_map hc (measurable_pi_apply 0)).symm, hmap, lintegral_dirac,
    probCoin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_fintype]
  simp only [linkDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one, smul_eq_mul, dotProduct_zero, hG, h1, h2]

/-- In the coin model, `Q(0) = E[XX'H(0)] = H(0)` (a `1 × 1` matrix), positive definite when
`H(0) > 0`. -/
theorem asy_coin_Q {H : ℝ → ℝ} (hH : 0 < H 0) :
    (qMat asyP (asyW 0) H 0).PosDef ∧
      ∀ i j, Integrable (fun ω => H (zOf (asyW 0 ω) ⬝ᵥ 0) * ((asyW 0 ω).2 i * (asyW 0 ω).2 j))
        asyP := by
  have := asy_randomSample.1
  have hq : qMat asyP (asyW 0) H 0 = Matrix.of fun _ _ => H 0 := by
    ext i j
    simp [qMat, asyW]
  refine ⟨?_, fun i j => by simp [asyW]⟩
  rw [hq, posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Subsingleton.elim i j], fun x hx => ?_⟩
  have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  simp only [star_trivial, dotProduct, mulVec, of_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]
  have : 0 < x 0 * x 0 := mul_self_pos.2 hx0
  nlinarith

/-- A measurable maximiser of a continuous objective over the compact `[−1, 1]` exists for the
coin-toss sample (F6 `lemma_7_1`). -/
theorem asy_coin_estimator {m : Bool × (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ}
    (hmc : ∀ w, Continuous (m w)) (hmm : ∀ θ, Measurable fun w => m w θ) :
    ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ), (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective m asyW) (closedBall 0 1) θh := by
  have hW := asy_randomSample.2
  have hex : ∀ n, ∃ θh : (ℕ → Bool) → (Fin 1 → ℝ), Measurable θh ∧
      ∀ ω, θh ω ∈ closedBall (0 : Fin 1 → ℝ) 1 ∧
        IsMaxOn (mObjective m asyW n ω) (closedBall 0 1) (θh ω) := fun n =>
    lemma_7_1 (isCompact_closedBall 0 1) ⟨0, mem_closedBall_self zero_le_one⟩
      (fun ω => (continuous_const.mul (continuous_finsetSum _ fun t _ =>
        hmc (asyW t ω))).continuousOn)
      (fun θ _ => measurable_const.mul (Finset.measurable_sum _ fun t _ =>
        (hmm θ).comp (hW.measurable t)))
  choose θh hθm hθh using hex
  exact ⟨θh, hθm, hθh⟩

/-- Non-vacuity of **Theorem 25.1**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`;
`β_logit = 0` (correct specification, `eq_25_8_logit`), `Q_logit = 1/4 > 0`, a measurable logit
MLE exists, and it is consistent. -/
theorem theorem_25_1_instance : ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective logitM asyW) (closedBall 0 1) θh ∧
      TendstoInMeasure asyP θh atTop (fun _ => 0) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_logitM_continuous
    (fun θ => (logit_measurable θ).log)
  have hmax := eq_25_8_logit (hW.measurable 0) (asy_coin_cond (G := Real.sigmoid)
    (by rw [Real.sigmoid_zero]; norm_num)) (fun i => memLp_const 1)
  obtain ⟨hQ, hQi⟩ := asy_coin_Q (H := HLogit) (lik_logit_h 0).2.2.2.1
  exact ⟨θh, hθm, hθh, theorem_25_1 hW (fun i => integrable_const 1) hmax hQi hQ
    (isCompact_closedBall 0 1) (mem_closedBall_self zero_le_one) hθh⟩

/-- Non-vacuity of **Theorem 25.2**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`;
`β_probit = 0` (`eq_25_8_probit`, `Φ(0) = 1/2`), `Q_probit = λ(0)² > 0`, a measurable probit
MLE exists, and it is consistent. -/
theorem theorem_25_2_instance : ∃ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ),
    (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) asyW)
        (closedBall 0 1) θh ∧
      TendstoInMeasure asyP θh atTop (fun _ => 0) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_probitM_continuous
    (fun θ => (prob_measurable θ).log)
  have hmax := eq_25_8_probit (hW.measurable 0) (asy_coin_cond (G := normCDF) ncdf_zero)
    (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HProbit) (lik_probit_h 0).2.2.2.1
  exact ⟨θh, hθm, hθh, theorem_25_2 hW (fun i => memLp_const 1) hmax hQ
    (isCompact_closedBall 0 1) (mem_closedBall_self zero_le_one) hθh⟩

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The asymptotic variance and its estimation (Hansen, §§25.7–25.8, pp. 818–820)

The score variance `Ω = E[XX'h(Z'β)²]`, the identity (25.14) and its logit and probit forms,
the information matrix simplification (25.15), the covariance matrix estimators of §25.8, and
the moment bounds of the proofs of Theorems 25.3–25.4 (§25.14).

* `omegaMat` (`Ω = E[XX'h(Z'β)²]`); `eq_25_12` (`Ω_logit = E[XX'(Y − Λ(X'β))²]`), `eq_25_13`.
* `eq_25_14`: `h(Z'β)² = g²/G² Y + g²/(1 − G)² (1 − Y) = g²(Y − G)²/(G²(1 − G)²)` for a
  symmetric link with symmetric density; `eq_25_14_logit` (Exercise 25.11: `(Y − Λ(X'β))²`);
  `eq_25_14_probit` (`λ(Z'β)² = λ(X'β)λ(−X'β)(Y − Φ)²/(Φ(1 − Φ))`).
* `var_probScore_eq`, `var_probHess_eq`: Hayashi's probit score and Hessian factors are
  `±λ(Z'β)` and `−H_probit(Z'β)`.
* `eq_25_15`: under correct specification `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]` (Hayashi
  `eq_7_3_24`); `var_logit_correct_spec`: `Ω_logit = Q_logit` (Hayashi `logit_moments`);
  `var_sandwich_eq`: then `V = Q⁻¹ΩQ⁻¹ = Q⁻¹`.
* §25.8: `qHat`, `omegaHat`, `vHat`, `var_qHat_logit`, `var_omegaHat_logit`, `var_qHat_probit`,
  `var_qHat0_probit`, `var_qHat_psd`, `var_omegaHat_psd`.
* §25.14: `proof_25_3_bound` (`|h_logit| ≤ 1`, `|H_logit| ≤ 1`), `proof_25_4_bound`
  (`|H_probit| ≤ 1`, P&S Theorem 5.7.7), and the corrected moment bound
  `proof_25_4_moment` (`‖X‖²(1 + |X'β|)² ≤ 2‖X‖² + 2‖β‖²‖X‖⁴`); the printed bound
  `E[‖X‖²(1 + |X'β|)²] ≤ E‖X‖² + ‖β‖²E‖X‖⁴` drops the cross term and is false
  (`proof_25_4_printed_false`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §25.7, p. 818: the variance of the score, `Ω = E[XX'h(Z'β)²]`. -/
noncomputable def omegaMat {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (h : ℝ → ℝ)
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ∫ ω, h (zOf (W ω) ⬝ᵥ β) ^ 2 * ((W ω).2 i * (W ω).2 j) ∂P

/-! ### (25.14) -/

/-- **Hansen, (25.14)**, p. 819 (Exercise 25.11): for a link `G` symmetric about zero with
symmetric density `g` and `h = g/G`, `h(Z'β)² = g(X'β)²/G(X'β)² Y + g(X'β)²/(1 − G(X'β))² (1 − Y)
= g(X'β)²(Y − G(X'β))²/(G(X'β)²(1 − G(X'β))²)`. -/
theorem eq_25_14 {k : ℕ} {G g : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u) (hg : ∀ u, g (-u) = g u)
    (hG0 : ∀ u, 0 < G u) (hG1 : ∀ u, G u < 1) (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (g (zOf w ⬝ᵥ β) / G (zOf w ⬝ᵥ β)) ^ 2 =
        g (w.2 ⬝ᵥ β) ^ 2 / G (w.2 ⬝ᵥ β) ^ 2 * w.1.toNat +
          g (w.2 ⬝ᵥ β) ^ 2 / (1 - G (w.2 ⬝ᵥ β)) ^ 2 * (1 - w.1.toNat) ∧
      g (w.2 ⬝ᵥ β) ^ 2 / G (w.2 ⬝ᵥ β) ^ 2 * w.1.toNat +
          g (w.2 ⬝ᵥ β) ^ 2 / (1 - G (w.2 ⬝ᵥ β)) ^ 2 * (1 - w.1.toNat) =
        g (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - G (w.2 ⬝ᵥ β)) ^ 2 /
          (G (w.2 ⬝ᵥ β) ^ 2 * (1 - G (w.2 ⬝ᵥ β)) ^ 2) := by
  obtain ⟨y, x⟩ := w
  have h0 := (hG0 (x ⬝ᵥ β)).ne'
  have h1 : 1 - G (x ⬝ᵥ β) ≠ 0 := by linarith [hG1 (x ⬝ᵥ β)]
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, hsym, hg,
      Bool.toNat_false, Nat.cast_zero]
    constructor
    · field_simp
      ring
    · field_simp
      ring
  · simp only [zOf, ↓reduceIte, Bool.toNat_true, Nat.cast_one]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- **Hansen, (25.14)** in the logit model, p. 819 (Exercise 25.11): with `g = Λ(1 − Λ)`,
`h_logit(Z'β) = g/G = 1 − Λ(Z'β)` and the right side of (25.14) simplifies to
`(Y − Λ(X'β))²`. -/
theorem eq_25_14_logit {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    hLogit (zOf w ⬝ᵥ β) = HLogit (zOf w ⬝ᵥ β) / Real.sigmoid (zOf w ⬝ᵥ β) ∧
      HLogit (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 /
          (Real.sigmoid (w.2 ⬝ᵥ β) ^ 2 * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2) =
        (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 ∧
      hLogit (zOf w ⬝ᵥ β) ^ 2 = (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 := by
  have hp := Real.sigmoid_pos (zOf w ⬝ᵥ β)
  have hq := Real.sigmoid_pos (w.2 ⬝ᵥ β)
  have hq1 : 1 - Real.sigmoid (w.2 ⬝ᵥ β) ≠ 0 := by linarith [Real.sigmoid_lt_one (w.2 ⬝ᵥ β)]
  refine ⟨by unfold hLogit HLogit; field_simp, by unfold HLogit; field_simp, ?_⟩
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [hLogit, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, Real.sigmoid_neg,
      Bool.toNat_false, Nat.cast_zero]
    ring
  · simp only [hLogit, zOf, ↓reduceIte, Bool.toNat_true, Nat.cast_one]

/-- **Hansen, p. 819**, (25.14) in the probit model: `λ(Z'β)² = λ(X'β)λ(−X'β)
(Y − Φ(X'β))²/(Φ(X'β)(1 − Φ(X'β)))`. -/
theorem eq_25_14_probit {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    millsLower (zOf w ⬝ᵥ β) ^ 2 = millsLower (w.2 ⬝ᵥ β) * millsLower (-(w.2 ⬝ᵥ β)) *
      (w.1.toNat - normCDF (w.2 ⬝ᵥ β)) ^ 2 /
        (normCDF (w.2 ⬝ᵥ β) * (1 - normCDF (w.2 ⬝ᵥ β))) := by
  obtain ⟨y, x⟩ := w
  have h0 := (ncdf_pos (x ⬝ᵥ β)).ne'
  have h1 : 1 - normCDF (x ⬝ᵥ β) ≠ 0 := by linarith [ncdf_lt_one (x ⬝ᵥ β)]
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, millsLower, ncdf_neg,
      ncdf_pdf_neg, Bool.toNat_false, Nat.cast_zero]
    field_simp
    ring
  · simp only [zOf, ↓reduceIte, millsLower, ncdf_neg, ncdf_pdf_neg, Bool.toNat_true,
      Nat.cast_one]
    field_simp

/-- **Hansen, (25.12)**, p. 818: in the logit model `Ω_logit = E[XX'h_logit(Z'β)²]
= E[XX'(Y − Λ(X'β))²]`. -/
theorem eq_25_12 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaMat P W hLogit β i j = ∫ ω, ((W ω).2 i * (W ω).2 j) *
      (((W ω).1.toNat : ℝ) - Real.sigmoid ((W ω).2 ⬝ᵥ β)) ^ 2 ∂P := by
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  rw [(eq_25_14_logit (W ω) β).2.2]
  ring

/-- Hansen, (25.13), p. 819: `Ω_probit = E[XX'λ(Z'β)²]` (the definition `omegaMat` with
`h = λ`). -/
theorem eq_25_13 {k : ℕ} (P : Measure Ω) (W : Ω → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaMat P W millsLower β i j =
      ∫ ω, ((W ω).2 i * (W ω).2 j) * millsLower (zOf (W ω) ⬝ᵥ β) ^ 2 ∂P := by
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  ring

/-! ### Hayashi's probit factors -/

/-- Hayashi's probit score factor is `±λ(Z'β)`: `s(w; β) = λ(Z'β)Z`. -/
theorem var_probScore_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (i : Fin k) :
    probScoreFac w.1 (w.2 ⬝ᵥ β) * w.2 i = millsLower (zOf w ⬝ᵥ β) * zOf w i := by
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [prob_scoreFac_false, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct,
      Pi.neg_apply, ← ncdf_millsUpper_eq]
    ring
  · simp only [prob_scoreFac_true, zOf, ↓reduceIte]

/-- Hayashi's probit Hessian factor is `−H_probit(Z'β)`. -/
theorem var_probHess_eq {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    probHessFac w.1 (w.2 ⬝ᵥ β) = -HProbit (zOf w ⬝ᵥ β) := by
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [prob_hessFac_false, zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, HProbit,
      ncdf_millsUpper_eq]
    ring
  · simp only [prob_hessFac_true, zOf, ↓reduceIte, HProbit]

/-- **Hansen, (25.15)**, p. 819: under correct specification `E[Y | X] = Φ(X'β)` (conditional
expectation given `X`), `Ω_probit = Q_probit = E[XX'λ(X'β)λ(−X'β)]`, entry by entry, the
expectations existing (Hayashi `eq_7_3_24`, the information matrix equality). -/
theorem eq_25_15 {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → Bool × (Fin k → ℝ)}
    (hW : Measurable W) {β : Fin k → ℝ}
    (hcm : P[fun ω => (((W ω).1).toNat : ℝ) | MeasurableSpace.comap (fun ω => (W ω).2)
      inferInstance] =ᵐ[P] fun ω => normCDF ((W ω).2 ⬝ᵥ β))
    (hs : ∀ b i j, Integrable
      (fun ω => probScoreFac b ((W ω).2 ⬝ᵥ β) ^ 2 * ((W ω).2 i * (W ω).2 j)) P)
    (hH : ∀ b i j, Integrable
      (fun ω => probHessFac b ((W ω).2 ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j)) P) (i j : Fin k) :
    omegaMat P W millsLower β i j = qMat P W HProbit β i j ∧
      qMat P W HProbit β i j = ∫ ω, millsLower ((W ω).2 ⬝ᵥ β) *
        millsLower (-((W ω).2 ⬝ᵥ β)) * ((W ω).2 i * (W ω).2 j) ∂P := by
  obtain ⟨h1, h2⟩ := eq_7_3_24 (measurable_fst.comp hW) (measurable_snd.comp hW) hcm hs hH i j
  simp only [Function.comp_apply] at h1 h2
  have eΩ : omegaMat P W millsLower β i j = ∫ ω, (probScoreFac (W ω).1 ((W ω).2 ⬝ᵥ β) *
      (W ω).2 i) * (probScoreFac (W ω).1 ((W ω).2 ⬝ᵥ β) * (W ω).2 j) ∂P := by
    simp only [omegaMat, of_apply]
    congr 1
    funext ω
    rw [var_probScore_eq, var_probScore_eq]
    have := lik_zOf_mul (W ω) i j
    linear_combination (-(millsLower (zOf (W ω) ⬝ᵥ β)) ^ 2) * this
  have eQ : qMat P W HProbit β i j =
      -∫ ω, probHessFac (W ω).1 ((W ω).2 ⬝ᵥ β) * ((W ω).2 i * (W ω).2 j) ∂P := by
    simp only [qMat, of_apply, ← integral_neg]
    congr 1
    funext ω
    rw [var_probHess_eq]
    ring
  refine ⟨by rw [eΩ, eQ, h1], ?_⟩
  rw [eQ, h1, h2]
  congr 1
  funext ω
  rw [ncdf_millsUpper_eq, ncdf_millsUpper_eq, neg_neg]
  ring

/-- Hansen, p. 819: under correct specification the logit information matrix equality holds,
`Ω_logit = Q_logit` (Hayashi `logit_moments`, with `E‖X‖² < ∞`). -/
theorem var_logit_correct_spec {k : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {W : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W) {μx : Measure (Fin k → ℝ)}
    {β₀ : Fin k → ℝ}
    (hcond : IsCondDensity P W μx Measure.count fun w => logitDensity w β₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) :
    omegaMat P W hLogit β₀ = qMat P W HLogit β₀ := by
  have h := (logit_moments hW hcond hx).2.1
  have hq := (eq_25_10 P W β₀).2
  ext i j
  rw [hq, ← h i j]
  simp only [omegaMat, of_apply]
  congr 1
  funext ω
  rw [logit_score, logit_score, (eq_25_14_logit (W ω) β₀).2.2]
  ring

/-- Hansen, p. 819: when `Ω = Q` (correct specification, the information matrix equality) the
sandwich simplifies, `V = Q⁻¹ΩQ⁻¹ = Q⁻¹`. -/
theorem var_sandwich_eq {k : ℕ} {Q Ωm : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.det ≠ 0)
    (h : Ωm = Q) : Q⁻¹ * Ωm * Q⁻¹ = Q⁻¹ := by
  rw [h, Matrix.nonsing_inv_mul Q (Ne.isUnit hQ), Matrix.one_mul]

/-! ### §25.8: covariance matrix estimation -/

/-- Hansen, §25.8, p. 820: `Q̂ = n⁻¹ Σᵢ XᵢXᵢ'H(Zᵢ'β̂)`. -/
noncomputable def qHat {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of fun i j => ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)

/-- Hansen, §25.8, p. 820: `Ω̂ = n⁻¹ Σᵢ XᵢXᵢ'h(Zᵢ'β̂)²`. -/
noncomputable def omegaHat {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of fun i j => ∑ l, h (zOf (ws l) ⬝ᵥ β) ^ 2 * ((ws l).2 i * (ws l).2 j)

/-- Hansen, §25.8, p. 820: the sandwich estimator `V̂ = Q̂⁻¹Ω̂Q̂⁻¹`. -/
noncomputable def vHat {n k : ℕ} (H h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (qHat H ws β)⁻¹ * omegaHat h ws β * (qHat H ws β)⁻¹

/-- Hansen, §25.8, p. 820: `Q̂_logit = n⁻¹ Σ XᵢXᵢ'Λ̂ᵢ(1 − Λ̂ᵢ)`, `Λ̂ᵢ = Λ(Xᵢ'β̂)`. -/
theorem var_qHat_logit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat HLogit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (Real.sigmoid ((ws l).2 ⬝ᵥ β) * (1 - Real.sigmoid ((ws l).2 ⬝ᵥ β))) := by
  simp only [qHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(eq_25_10 (0 : Measure Unit) (fun _ => ws l) β).1 (ws l)]
  ring

/-- Hansen, §25.8, p. 820: `Ω̂_logit = n⁻¹ Σ XᵢXᵢ'(Yᵢ − Λ̂ᵢ)²`. -/
theorem var_omegaHat_logit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    omegaHat hLogit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (((ws l).1.toNat : ℝ) - Real.sigmoid ((ws l).2 ⬝ᵥ β)) ^ 2 := by
  simp only [omegaHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(eq_25_14_logit (ws l) β).2.2]
  ring

/-- Hansen, §25.8, p. 820: `Q̂_probit = n⁻¹ Σ XᵢXᵢ'λ̂ᵢ(μ̂ᵢ + λ̂ᵢ)` with `μ̂ᵢ = Zᵢ'β̂`,
`λ̂ᵢ = λ(μ̂ᵢ)`, and `Ω̂_probit = n⁻¹ Σ XᵢXᵢ'λ̂ᵢ²`. -/
theorem var_qHat_probit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat HProbit ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
      (millsLower (zOf (ws l) ⬝ᵥ β) * (zOf (ws l) ⬝ᵥ β + millsLower (zOf (ws l) ⬝ᵥ β))) ∧
      omegaHat millsLower ws β i j = (n : ℝ)⁻¹ * ∑ l, (ws l).2 i * (ws l).2 j *
        millsLower (zOf (ws l) ⬝ᵥ β) ^ 2 := by
  simp only [qHat, omegaHat, Matrix.smul_apply, of_apply, smul_eq_mul, HProbit]
  constructor <;> congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

/-- Hansen, §25.8, p. 820: under correct specification, `Q̂⁰_probit = n⁻¹ Σ XᵢXᵢ'λ(Xᵢ'β̂)
λ(−Xᵢ'β̂)`, and `V̂⁰ = (Q̂⁰)⁻¹`; this is `qHat` with the symmetric weight `λ(t)λ(−t)`
(`λ(Z'β)λ(−Z'β) = λ(X'β)λ(−X'β)`). -/
theorem var_qHat0_probit {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ)
    (i j : Fin k) :
    qHat (fun t => millsLower t * millsLower (-t)) ws β i j = (n : ℝ)⁻¹ * ∑ l,
      (ws l).2 i * (ws l).2 j * (millsLower ((ws l).2 ⬝ᵥ β) * millsLower (-((ws l).2 ⬝ᵥ β))) := by
  simp only [qHat, Matrix.smul_apply, of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lik_zOf_dot]
  split_ifs
  · ring
  · rw [neg_neg]
    ring

/-- The quadratic forms of `Q̂` and `Ω̂`: `δ'Q̂δ = n⁻¹ Σ H(Zᵢ'β̂)(Xᵢ'δ)²` and
`δ'Ω̂δ = n⁻¹ Σ h(Zᵢ'β̂)²(Xᵢ'δ)²`. -/
theorem var_hat_quad {n k : ℕ} (H : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) :
    δ ⬝ᵥ (qHat H ws β *ᵥ δ) = (n : ℝ)⁻¹ * ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 ⬝ᵥ δ) ^ 2 := by
  have hM : (Matrix.of fun i j => ∑ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)) =
      Matrix.of fun i j => ∫ l, H (zOf (ws l) ⬝ᵥ β) * ((ws l).2 i * (ws l).2 j)
        ∂(Measure.count : Measure (Fin n)) := by
    ext i j
    simp [integral_fintype]
  have e := ebas_weighted_quad (P := (Measure.count : Measure (Fin n)))
    (x := fun l => (ws l).2) (c := fun l => H (zOf (ws l) ⬝ᵥ β))
    (fun i j => Integrable.of_finite) δ
  simp only [qHat, smul_mulVec, dotProduct_smul, smul_eq_mul, hM]
  rw [e]
  simp [integral_fintype]

/-- Hansen, §25.8: `Q̂ ≥ 0` when `H ≥ 0` (logit, probit). -/
theorem var_qHat_psd {n k : ℕ} {H : ℝ → ℝ} (hH : ∀ t, 0 ≤ H t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β δ : Fin k → ℝ) : 0 ≤ δ ⬝ᵥ (qHat H ws β *ᵥ δ) := by
  rw [var_hat_quad]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun l _ => mul_nonneg (hH _) (sq_nonneg _))

/-- Hansen, §25.8: `Ω̂ ≥ 0`. -/
theorem var_omegaHat_psd {n k : ℕ} (h : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β δ : Fin k → ℝ) : 0 ≤ δ ⬝ᵥ (omegaHat h ws β *ᵥ δ) := by
  have e : omegaHat h ws β = qHat (fun t => h t ^ 2) ws β := rfl
  rw [e]
  exact var_qHat_psd (fun t => sq_nonneg (h t)) ws β δ

/-! ### §25.14: the moment bounds of the proofs of Theorems 25.3 and 25.4 -/

/-- **Hansen, proof of Theorem 25.3**, p. 826 (Exercise 25.5(d)): `|h_logit(t)| ≤ 1` and
`|H_logit(t)| ≤ 1`, so `E‖Zh_logit(Z'β)‖² ≤ E‖X‖²`. -/
theorem proof_25_3_bound (t : ℝ) : |hLogit t| ≤ 1 ∧ |HLogit t| ≤ 1 := by
  have h0 := Real.sigmoid_pos t
  have h1 := Real.sigmoid_lt_one t
  refine ⟨?_, (lik_logit_h t).2.2.2.2.2⟩
  unfold hLogit
  rw [abs_le]
  constructor <;> linarith

/-- **Hansen, proof of Theorem 25.4**, p. 826 (P&S Theorem 5.7.7): `|H_probit(t)| ≤ 1`, and
`λ(t) ≤ 1 + |t|` ((25.17)). -/
theorem proof_25_4_bound (t : ℝ) : |HProbit t| ≤ 1 ∧ millsLower t ≤ 1 + |t| := by
  obtain ⟨h1, h2⟩ := mills_lower_factor t
  refine ⟨?_, mills_lower_le t⟩
  unfold HProbit
  rw [abs_le]
  constructor <;> linarith

/-- **Hansen, proof of Theorem 25.4**, p. 826, corrected: with `n = ‖X‖`, `a = X'β` and
`|a| ≤ ‖β‖n`, `n²(1 + |a|)² ≤ 2n² + 2‖β‖²n⁴` (from `(1 + a)² ≤ 2 + 2a²`), so
`E‖Zλ(Z'β)‖² ≤ E[‖X‖²(1 + |X'β|)²] ≤ 2E‖X‖² + 2‖β‖²E‖X‖⁴ < ∞`. -/
theorem proof_25_4_moment {n a c : ℝ} (ha : |a| ≤ c * n) :
    n ^ 2 * (1 + |a|) ^ 2 ≤ 2 * n ^ 2 + 2 * c ^ 2 * n ^ 4 := by
  have h1 : (1 + |a|) ^ 2 ≤ 2 + 2 * |a| ^ 2 := by nlinarith [sq_nonneg (1 - |a|)]
  have h2 : |a| ^ 2 ≤ c ^ 2 * n ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hn : 0 ≤ n ^ 2 := sq_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_le_mul_of_nonneg_left h2 hn]

/-- **Printed error**, Hansen, proof of Theorem 25.4, p. 826: the bound
`E[‖X‖²(1 + |X'β|)²] ≤ E‖X‖² + ‖β‖²E‖X‖⁴` drops the cross term `2E[‖X‖²|X'β|]` and is false:
for `X ≡ 1` (`k = 1`) and `β = 1` the left side is `4` and the right side `2`. The corrected
bound is `proof_25_4_moment`; the conclusion of the theorem is unaffected. -/
theorem proof_25_4_printed_false {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω')
    [IsProbabilityMeasure P] :
    ¬ ∀ (X : Ω' → ℝ) (β : ℝ), ∫ ω, X ω ^ 2 * (1 + |X ω * β|) ^ 2 ∂P ≤
      ∫ ω, X ω ^ 2 ∂P + β ^ 2 * ∫ ω, X ω ^ 4 ∂P := by
  intro h
  have := h (fun _ => 1) 1
  simp only [integral_const, probReal_univ, smul_eq_mul] at this
  norm_num at this

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of logit and probit estimation (Hansen, §25.7 and §25.14,
pp. 818–819, 826)

Theorems 25.3 and 25.4: `√n(β̂ − β) →d N(0, Q⁻¹ΩQ⁻¹)` for the logit and probit maximum
likelihood estimators, misspecification-robust (pseudo-true `β`), by Hansen's Theorem 22.4
(`Hansen.MEstimators.theorem_22_4`, the smooth form of F6) with `ρ = −log G(Z'β)`; and the
population first-order condition of Exercise 25.8 by Hansen's (22.3).

* `norm_logitL_continuous`, `norm_logitL_le` (`‖x'·‖ ≤ Σ|xᵢ|`); `norm_logit_negjac`,
  `norm_logit_score_mul`: the logit Hessian and score products are `H_logit(Z'β)XX'` and
  `h_logit(Z'β)²XX'`.
* `probDm`, `probD2`: the probit score `h ↦ s(w; β)'h` and Hessian rows as continuous linear
  maps (Hayashi's factors `probScoreFac`, `probHessFac`); `norm_prob_hasFDerivAt`,
  `norm_prob_hasFDerivAt2`, `norm_prob_negjac` (`H_probit(Z'β)XX'`), `norm_prob_score_mul`
  (`λ(Z'β)²XX'`), `norm_probScore_abs_le` (`|λ| ≤ 1 + |t|`).
* `theorem_25_3`: logit, `V_logit = Q_logit⁻¹Ω_logit Q_logit⁻¹` with `Ω_logit` as in (25.12);
  `theorem_25_4`: probit, `V_probit = Q_probit⁻¹Ω_probit Q_probit⁻¹` with (25.13).
* `exercise_25_8_logit`, `exercise_25_8_probit`: `E[Zh(Z'β₀)] = 0` at the pseudo-true value.
* Non-vacuity: `theorem_25_3_instance`, `theorem_25_4_instance` (fair coin with an intercept,
  `B = [−1, 1]`, `V = Q⁻¹ = 4` and `V = λ(0)⁻²`).

Departures: Hansen's Assumption 4 of Theorem 22.4 is replaced by the smooth sufficient
conditions of `Hansen.MEstimators.theorem_22_4` (Hessian entries continuous and dominated near
`β`), which are verified here; `theorem_25_3` needs only `E‖X‖² < ∞` (the text assumes
`E‖X‖⁴ < ∞`, which implies it); `theorem_25_4` uses `E‖X‖⁴ < ∞`, as in the text, for
`E‖Zλ(Z'β)‖² < ∞` (with the corrected bound `proof_25_4_moment`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix Metric ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Linear functionals -/

/-- `x'h = Σᵢ xᵢhᵢ` as a sum of coordinate projections. -/
theorem norm_logitL_eq_sum {k : ℕ} (x : Fin k → ℝ) :
    logitL x = ∑ i, x i • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.ext fun h => by simp [logitL_apply, dotProduct]

/-- `x ↦ x'·` is continuous. -/
theorem norm_logitL_continuous {k : ℕ} : Continuous fun x : Fin k → ℝ => logitL x := by
  have e : (fun x : Fin k → ℝ => logitL x) =
      fun x => ∑ i, x i • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ) :=
    funext norm_logitL_eq_sum
  rw [e]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

/-- `‖x'·‖ ≤ Σᵢ|xᵢ|` (operator norm for the sup norm). -/
theorem norm_logitL_le {k : ℕ} (x : Fin k → ℝ) : ‖logitL x‖ ≤ ∑ i, |x i| :=
  ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h => by
    rw [logitL_apply, Real.norm_eq_abs]
    exact asy_abs_dot_le x h

/-- `w ↦ Z'β` is measurable. -/
theorem norm_zOf_dot_measurable {k : ℕ} (β : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β := by
  have e : (fun w : Bool × (Fin k → ℝ) => zOf w ⬝ᵥ β) =
      fun w => if w.1 then w.2 ⬝ᵥ β else -(w.2 ⬝ᵥ β) := funext fun w => lik_zOf_dot w β
  rw [e]
  have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ β :=
    (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) hd hd.neg

/-- `‖β‖ ≤ ‖β₀‖ + r` on the ball `B(β₀, r)`. -/
theorem norm_ball_le {k : ℕ} {β₀ θ : Fin k → ℝ} {r : ℝ} (hθ : θ ∈ ball β₀ r) :
    ‖θ‖ ≤ ‖β₀‖ + r := by
  have h := mem_ball_iff_norm.1 hθ
  have := norm_le_insert' θ β₀
  linarith

/-- `H_logit` is continuous. -/
theorem norm_HLogit_continuous : Continuous HLogit :=
  continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

/-- `H_probit` is continuous. -/
theorem norm_HProbit_continuous : Continuous HProbit := by
  have hl : Continuous millsLower :=
    continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
  exact hl.mul (continuous_id.add hl)

/-! ### Logit -/

/-- The logit Hessian of `−log Λ(Z'β)`: `H_logit(Z'β)xᵢxⱼ`. -/
theorem norm_logit_negjac {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    gm_jacobian (fun i => -logitD2 w θ i) i j = HLogit (zOf w ⬝ᵥ θ) * (w.2 i * w.2 j) := by
  change -(gm_jacobian (logitD2 w θ) i j) = _
  rw [logit_jac, (eq_25_10 (0 : Measure Unit) (fun _ => w) θ).1 w]
  ring

/-- The logit score products: `sᵢsⱼ = h_logit(Z'β)²xᵢxⱼ`. -/
theorem norm_logit_score_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    (-logitDm w θ) (Pi.single i 1) * (-logitDm w θ) (Pi.single j 1) =
      hLogit (zOf w ⬝ᵥ θ) ^ 2 * (w.2 i * w.2 j) := by
  change (-(logitDm w θ (Pi.single i 1))) * (-(logitDm w θ (Pi.single j 1))) = _
  rw [logit_score, logit_score, (eq_25_14_logit w θ).2.2]
  ring

/-- The logit score coordinates: `s(w; β)ᵢ = h_logit(Z'β)Zᵢ`. -/
theorem norm_logit_score_z {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    logitDm w θ (Pi.single i 1) = hLogit (zOf w ⬝ᵥ θ) * zOf w i := by
  rw [logit_score]
  obtain ⟨y, x⟩ := w
  cases y
  · simp only [zOf, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, hLogit, Real.sigmoid_neg,
      Bool.toNat_false, Nat.cast_zero, Pi.neg_apply]
    ring
  · simp [zOf, hLogit]

/-- The logit score is measurable as a continuous-linear-map-valued function of the data. -/
theorem norm_logitDm_aesm {k : ℕ} {P : Measure Ω} {W₀ : Ω → Bool × (Fin k → ℝ)}
    (hW : Measurable W₀) (θ : Fin k → ℝ) :
    AEStronglyMeasurable (fun ω => -logitDm (W₀ ω) θ) P := by
  have hc : Continuous fun x : Fin k → ℝ => Real.sigmoid (x ⬝ᵥ θ) :=
    continuous_sigmoid.comp (continuous_id.dotProduct continuous_const)
  have hcm : Measurable fun w : Bool × (Fin k → ℝ) =>
      ((w.1.toNat : ℝ) - Real.sigmoid (w.2 ⬝ᵥ θ)) :=
    ((measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp measurable_fst).sub
      (hc.measurable.comp measurable_snd)
  have h1 : AEStronglyMeasurable (fun ω => ((W₀ ω).1.toNat : ℝ) -
      Real.sigmoid ((W₀ ω).2 ⬝ᵥ θ)) P := (hcm.comp hW).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω => logitL (W₀ ω).2) P :=
    norm_logitL_continuous.comp_aestronglyMeasurable
      (measurable_snd.comp hW).aestronglyMeasurable
  exact (h1.smul h2).neg

/-- **Theorem 25.3** (Hansen, p. 819): if the conditions of Theorem 25.1 hold with
`E‖X‖² < ∞` (implied by the text's `E‖X‖⁴ < ∞`) and `β_logit` is in the interior of `B`, then
`√n(β̂_logit − β_logit) →d N(0, V_logit)`, `V_logit = Q_logit⁻¹Ω_logit Q_logit⁻¹`, with
`Q_logit = E[XX'Λ(1 − Λ)]` (25.10) and `Ω_logit = E[XX'(Y − Λ(X'β))²]` (25.12) (Theorem 22.4
with `ψ = −Zh_logit(Z'β)`, `|h_logit| ≤ 1`, `|H_logit| ≤ 1`). -/
theorem theorem_25_3 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) Real.sigmoid β ≤ popLik P (W 0) Real.sigmoid β₀)
    (hQ : (qMat P (W 0) HLogit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {r : ℝ} (hr : 0 < r) (hball : ball β₀ r ⊆ Θ)
    {θh : ℕ → Ω → (Fin k → ℝ)} (hθh : IsExtremumEstimator (mObjective logitM W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 ((qMat P (W 0) HLogit β₀)⁻¹ *
        omegaMat P (W 0) hLogit β₀ * (qMat P (W 0) HLogit β₀)⁻¹)) := by
  have hW0 := hW.measurable 0
  have hβ₀ : β₀ ∈ Θ := hball (mem_ball_self hr)
  have hX1 : ∀ i, Integrable (fun ω => (W 0 ω).2 i) P := fun i => (hX i).integrable one_le_two
  have hQi : ∀ i j, Integrable
      (fun ω => HLogit (zOf (W 0 ω) ⬝ᵥ β₀) * ((W 0 ω).2 i * (W 0 ω).2 j)) P := fun i j =>
    (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).bdd_mul (c := 1)
      ((norm_HLogit_continuous.measurable.comp
        ((norm_zOf_dot_measurable β₀).comp hW0)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact (proof_25_3_bound _).2)
  have hcons := theorem_25_1 hW hX1 hmax hQi hQ hΘ hβ₀ hθh
  have hS : ∀ θ, ∫ ω, -logitM (W 0 ω) θ ∂P = -popLik P (W 0) Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  have hJ : gm_popJac P W (fun w θ i => -logitD2 w θ i) β₀ = qMat P (W 0) HLogit β₀ := by
    ext i j
    simp only [gm_popJac, qMat, of_apply]
    congr 1
    funext ω
    exact norm_logit_negjac _ _ i j
  have hC : gm_covMat P W (fun x i => (-logitDm x β₀) (Pi.single i 1)) =
      omegaMat P (W 0) hLogit β₀ := by
    ext i j
    simp only [gm_covMat, omegaMat, of_apply]
    congr 1
    funext ω
    exact norm_logit_score_mul _ _ i j
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).abs
  have hL2 : ∀ i, MemLp (fun ω => (-logitDm (W 0 ω) β₀) (Pi.single i 1)) 2 P := fun i => by
    refine (hX i).of_le (((measurable_pi_apply i).comp
      ((logit_score_measurable β₀).comp hW0)).neg.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    change ‖-(logitDm (W 0 ω) β₀ (Pi.single i 1))‖ ≤ _
    rw [norm_neg, logit_score, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (logit_abs_resid_le _ _)
  have key := Hansen.MEstimators.theorem_22_4 hW (asy_min_of_max hθh) hθm hcons
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) hr hball
    (Dρ := fun w θ => -logitDm w θ) (D2ρ := fun w θ i => -logitD2 w θ i)
    (fun x θ _ => (eq_8_1_7 x θ).neg) (fun x θ _ i => (eq_8_1_8 x θ i).neg)
    (fun θ _ => ((asy_logit_integrable hW0 hX1 θ).neg).congr (ae_of_all _ fun ω => by
      simp only [Pi.neg_apply, lik_logitM_eq]))
    (norm_logitDm_aesm hW0 β₀) (b := fun ω => ∑ i, |(W 0 ω).2 i|)
    (integrable_finsetSum _ fun i _ => (hX1 i).abs)
    (fun ω θ _ => by
      change ‖-(((((W 0 ω).1.toNat : ℝ) - Real.sigmoid ((W 0 ω).2 ⬝ᵥ θ))) •
        logitL (W 0 ω).2)‖ ≤ _
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (logit_abs_resid_le _ _)).trans
        (norm_logitL_le _))
    (ρ₀ := r / 2) (by linarith) (by linarith)
    (fun x i j => by
      simp only [norm_logit_negjac]
      exact ((norm_HLogit_continuous.comp (continuous_const.dotProduct continuous_id)).mul
        continuous_const).continuousOn)
    (fun θ _ i j => by
      simp only [norm_logit_negjac]
      exact (norm_HLogit_continuous.measurable.comp (norm_zOf_dot_measurable θ)).mul
        (((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_snd)))
    (d := logitDom) hdi
    (fun x θ _ i j => by
      change |-(gm_jacobian (logitD2 x θ) i j)| ≤ _
      rw [abs_neg]
      exact logit_dom x θ i j)
    (Measurable.of_eval fun i => ((measurable_pi_apply i).comp (logit_score_measurable β₀)).neg)
    hL2 (by rw [hJ]; exact hQ)
  rwa [hJ, hC] at key

/-! ### Probit -/

/-- The probit score `h ↦ s(w; β)'h`, `s = [(y − Φ)φ/(Φ(1 − Φ))](x'β)·x` (Hayashi (7.3.21)). -/
noncomputable def probDm {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  probScoreFac w.1 (w.2 ⬝ᵥ θ) • logitL w.2

/-- Row `i` of the probit Hessian, `h ↦ {braces}(x'β) xᵢ x'h` (Hayashi (7.3.22)). -/
noncomputable def probD2 {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  (probHessFac w.1 (w.2 ⬝ᵥ θ) * w.2 i) • logitL w.2

/-- The probit log density has Fréchet derivative `probDm`. -/
theorem norm_prob_hasFDerivAt {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) :
    HasFDerivAt (fun θ => Real.log (probDensity w θ)) (probDm w θ) θ := by
  have h := (prob_hasDerivAt_log w.1 (logitL w.2 θ)).comp_hasFDerivAt θ
    (logitL w.2).hasFDerivAt
  convert h using 1
  · funext θ'
    obtain ⟨y, x⟩ := w
    cases y <;> simp [probDensity, logitL_apply]
  · rfl

/-- The score coordinates of the probit model: `sᵢ = {score factor}(x'β)xᵢ`. -/
theorem norm_prob_score {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    probDm w θ (Pi.single i 1) = probScoreFac w.1 (w.2 ⬝ᵥ θ) * w.2 i := by
  simp [probDm, logitL_single]

/-- The probit score coordinates have Fréchet derivative `probD2`. -/
theorem norm_prob_hasFDerivAt2 {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i : Fin k) :
    HasFDerivAt (fun θ' => probDm w θ' (Pi.single i 1)) (probD2 w θ i) θ := by
  have hg : HasDerivAt (fun v => probScoreFac w.1 v * w.2 i)
      (probHessFac w.1 (logitL w.2 θ) * w.2 i) (logitL w.2 θ) :=
    (prob_hasDerivAt_scoreFac _ _).mul_const _
  have h := hg.comp_hasFDerivAt θ (logitL w.2).hasFDerivAt
  convert h using 1
  · funext θ'
    simp only [norm_prob_score, Function.comp_apply, logitL_apply]
  · rfl

/-- The probit Hessian of `−log Φ(Z'β)`: `H_probit(Z'β)xᵢxⱼ`. -/
theorem norm_prob_negjac {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    gm_jacobian (fun i => -probD2 w θ i) i j = HProbit (zOf w ⬝ᵥ θ) * (w.2 i * w.2 j) := by
  change -((probHessFac w.1 (w.2 ⬝ᵥ θ) * w.2 i) * logitL w.2 (Pi.single j 1)) = _
  rw [logitL_single, var_probHess_eq]
  ring

/-- The probit score products: `sᵢsⱼ = λ(Z'β)²xᵢxⱼ`. -/
theorem norm_prob_score_mul {k : ℕ} (w : Bool × (Fin k → ℝ)) (θ : Fin k → ℝ) (i j : Fin k) :
    (-probDm w θ) (Pi.single i 1) * (-probDm w θ) (Pi.single j 1) =
      millsLower (zOf w ⬝ᵥ θ) ^ 2 * (w.2 i * w.2 j) := by
  change (-(probDm w θ (Pi.single i 1))) * (-(probDm w θ (Pi.single j 1))) = _
  rw [norm_prob_score, norm_prob_score, var_probScore_eq, var_probScore_eq]
  have := lik_zOf_mul w i j
  linear_combination (millsLower (zOf w ⬝ᵥ θ)) ^ 2 * this

/-- `|{score factor}(y, t)| = λ(±t) ≤ 1 + |t|` ((25.17)). -/
theorem norm_probScore_abs_le (y : Bool) (t : ℝ) : |probScoreFac y t| ≤ 1 + |t| := by
  cases y
  · rw [prob_scoreFac_false, abs_neg, abs_of_pos (ncdf_millsUpper_pos t), ncdf_millsUpper_eq]
    have := mills_lower_le (-t)
    rwa [abs_neg] at this
  · rw [prob_scoreFac_true, abs_of_pos (ncdf_millsLower_pos t)]
    exact mills_lower_le t

/-- The probit score factor is measurable in the data. -/
theorem norm_probScore_measurable {k : ℕ} (θ : Fin k → ℝ) :
    Measurable fun w : Bool × (Fin k → ℝ) => probScoreFac w.1 (w.2 ⬝ᵥ θ) := by
  have hl : Continuous millsLower :=
    continuous_iff_continuousAt.2 fun t => (mills_hasDerivAt_lower t).continuousAt
  have e : (fun w : Bool × (Fin k → ℝ) => probScoreFac w.1 (w.2 ⬝ᵥ θ)) =
      fun w => if w.1 then millsLower (w.2 ⬝ᵥ θ) else -millsLower (-(w.2 ⬝ᵥ θ)) := by
    funext w
    cases w.1
    · simp [prob_scoreFac_false, ncdf_millsUpper_eq]
    · simp [prob_scoreFac_true]
  rw [e]
  have hd : Measurable fun w : Bool × (Fin k → ℝ) => w.2 ⬝ᵥ θ :=
    (continuous_id.dotProduct continuous_const).measurable.comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) (hl.measurable.comp hd)
    (hl.measurable.comp hd.neg).neg

/-- **Theorem 25.4** (Hansen, p. 819): if the conditions of Theorem 25.2 hold plus
`E‖X‖⁴ < ∞` and `β_probit` is in the interior of `B`, then
`√n(β̂_probit − β_probit) →d N(0, V_probit)`, `V_probit = Q_probit⁻¹Ω_probit Q_probit⁻¹`, with
`Q_probit = E[XX'H_probit(Z'β)]` (25.11) and `Ω_probit = E[XX'λ(Z'β)²]` (25.13) (Theorem 22.4,
with (25.17) for the score and `|H_probit| ≤ 1` for the Hessian). -/
theorem theorem_25_4 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W)
    (hX4 : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 4 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P (W 0) normCDF β ≤ popLik P (W 0) normCDF β₀)
    (hQ : (qMat P (W 0) HProbit β₀).PosDef)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) {r : ℝ} (hr : 0 < r) (hball : ball β₀ r ⊆ Θ)
    {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) W) Θ θh)
    (hθm : ∀ n, Measurable (θh n)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β₀)))
      atTop id (fun _ => P) (multivariateGaussian 0 ((qMat P (W 0) HProbit β₀)⁻¹ *
        omegaMat P (W 0) millsLower β₀ * (qMat P (W 0) HProbit β₀)⁻¹)) := by
  have hW0 := hW.measurable 0
  have hβ₀ : β₀ ∈ Θ := hball (mem_ball_self hr)
  have hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i =>
    (hX4 i).mono_exponent (by norm_num)
  have hcons := theorem_25_2 hW hX hmax hQ hΘ hβ₀ hθh
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W 0 ω) θ) ∂P = -popLik P (W 0) normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  have hJ : gm_popJac P W (fun w θ i => -probD2 w θ i) β₀ = qMat P (W 0) HProbit β₀ := by
    ext i j
    simp only [gm_popJac, qMat, of_apply]
    congr 1
    funext ω
    exact norm_prob_negjac _ _ i j
  have hC : gm_covMat P W (fun x i => (-probDm x β₀) (Pi.single i 1)) =
      omegaMat P (W 0) millsLower β₀ := by
    ext i j
    simp only [gm_covMat, omegaMat, of_apply]
    congr 1
    funext ω
    exact norm_prob_score_mul _ _ i j
  set s : Ω → ℝ := fun ω => ∑ i, |(W 0 ω).2 i| with hs
  have hs2 : MemLp s 2 P := memLp_finsetSum _ fun i _ => (hX i).abs
  have hs4 : MemLp s 4 P := memLp_finsetSum _ fun i _ => (hX4 i).abs
  have hs4i : Integrable (fun ω => s ω ^ 4) P := by
    have h := hs4.integrable_norm_pow (p := 4) (by norm_num)
    refine h.congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
  have hdi : Integrable (fun ω => logitDom (W 0 ω)) P :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (ebas_integrable_mul (x := fun ω => (W 0 ω).2) hX i j).abs
  have hxi_le : ∀ ω i, |(W 0 ω).2 i| ≤ s ω := fun ω i =>
    Finset.single_le_sum (f := fun i => |(W 0 ω).2 i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  have hscore_m : ∀ i, AEStronglyMeasurable
      (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) P := fun i => by
    have e : (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) =
        fun ω => -(probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀) * (W 0 ω).2 i) := by
      funext ω
      change -(probDm (W 0 ω) β₀ (Pi.single i 1)) = _
      rw [norm_prob_score]
    rw [e]
    exact (((norm_probScore_measurable β₀).mul
      ((measurable_pi_apply i).comp measurable_snd)).neg.comp hW0).aestronglyMeasurable
  have hL2 : ∀ i, MemLp (fun ω => (-probDm (W 0 ω) β₀) (Pi.single i 1)) 2 P := fun i => by
    refine (memLp_two_iff_integrable_sq (hscore_m i)).2 ?_
    refine ((hs2.integrable_sq.const_mul 2).add (hs4i.const_mul (2 * ‖β₀‖ ^ 2))).mono'
      ((hscore_m i).pow 2) (ae_of_all _ fun ω => ?_)
    change ‖(-(probDm (W 0 ω) β₀ (Pi.single i 1))) ^ 2‖ ≤ _
    rw [norm_prob_score, Real.norm_eq_abs, neg_sq, abs_of_nonneg (sq_nonneg _), mul_pow]
    have ha : |(W 0 ω).2 ⬝ᵥ β₀| ≤ ‖β₀‖ * s ω := by
      rw [mul_comm]
      exact asy_abs_dot_le _ β₀
    have hm := proof_25_4_moment (n := s ω) ha
    have h1 : probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀) ^ 2 ≤
        (1 + |(W 0 ω).2 ⬝ᵥ β₀|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_probScore_abs_le _ _) 2
    have h2 : (W 0 ω).2 i ^ 2 ≤ s ω ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hxi_le ω i) 2
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    simp only [Pi.add_apply]
    nlinarith
  have hb : ∀ ω, ∀ θ ∈ ball β₀ r, ‖-probDm (W 0 ω) θ‖ ≤ s ω + (‖β₀‖ + r) * s ω ^ 2 := by
    intro ω θ hθ
    rw [norm_neg, probDm, norm_smul, Real.norm_eq_abs]
    have h1 := norm_probScore_abs_le (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ θ)
    have h2 := asy_abs_dot_le (W 0 ω).2 θ
    have h3 := norm_ball_le hθ
    have h4 := norm_logitL_le (W 0 ω).2
    have hs0 : 0 ≤ s ω := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h5 : |(W 0 ω).2 ⬝ᵥ θ| ≤ s ω * (‖β₀‖ + r) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
    calc |probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ θ)| * ‖logitL (W 0 ω).2‖
        ≤ (1 + s ω * (‖β₀‖ + r)) * s ω :=
          mul_le_mul (h1.trans (by linarith)) h4 (norm_nonneg _) (by positivity)
      _ = s ω + (‖β₀‖ + r) * s ω ^ 2 := by ring
  have hDm : AEStronglyMeasurable (fun ω => -probDm (W 0 ω) β₀) P := by
    have h1 : AEStronglyMeasurable (fun ω => probScoreFac (W 0 ω).1 ((W 0 ω).2 ⬝ᵥ β₀)) P :=
      ((norm_probScore_measurable β₀).comp hW0).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω => logitL (W 0 ω).2) P :=
      norm_logitL_continuous.comp_aestronglyMeasurable
        (measurable_snd.comp hW0).aestronglyMeasurable
    exact (h1.smul h2).neg
  have key := Hansen.MEstimators.theorem_22_4 hW (asy_min_of_max hθh) hθm hcons
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) hr hball
    (Dρ := fun w θ => -probDm w θ) (D2ρ := fun w θ i => -probD2 w θ i)
    (fun x θ _ => (norm_prob_hasFDerivAt x θ).neg)
    (fun x θ _ i => (norm_prob_hasFDerivAt2 x θ i).neg)
    (fun θ _ => (example_7_9_integrable (y := fun ω => (W 0 ω).1)
      (measurable_fst.comp hW0) hX θ).neg) hDm
    (b := fun ω => s ω + (‖β₀‖ + r) * s ω ^ 2)
    ((hs2.integrable one_le_two).add (hs2.integrable_sq.const_mul _)) hb
    (ρ₀ := r / 2) (by linarith) (by linarith)
    (fun x i j => by
      simp only [norm_prob_negjac]
      exact ((norm_HProbit_continuous.comp (continuous_const.dotProduct continuous_id)).mul
        continuous_const).continuousOn)
    (fun θ _ i j => by
      simp only [norm_prob_negjac]
      exact (norm_HProbit_continuous.measurable.comp (norm_zOf_dot_measurable θ)).mul
        (((measurable_pi_apply i).comp measurable_snd).mul
          ((measurable_pi_apply j).comp measurable_snd)))
    (d := logitDom) hdi
    (fun x θ _ i j => by
      rw [norm_prob_negjac, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (proof_25_4_bound _).1).trans ?_
      refine (Finset.single_le_sum (f := fun j => |x.2 i * x.2 j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun i => ∑ j, |x.2 i * x.2 j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    (Measurable.of_eval fun i => by
      have e : (fun x : Bool × (Fin k → ℝ) => (-probDm x β₀) (Pi.single i 1)) =
          fun x => -(probScoreFac x.1 (x.2 ⬝ᵥ β₀) * x.2 i) := by
        funext x
        change -(probDm x β₀ (Pi.single i 1)) = _
        rw [norm_prob_score]
      rw [e]
      exact ((norm_probScore_measurable β₀).mul
        ((measurable_pi_apply i).comp measurable_snd)).neg)
    hL2 (by rw [hJ]; exact hQ)
  rwa [hJ, hC] at key

/-! ### Exercise 25.8: the population first-order condition -/

/-- **Hansen, Exercise 25.8**, p. 827, for the logit model: at the pseudo-true value (a maximiser
of `ℓ_logit` over `ℝᵏ`, `E‖X‖ < ∞`), the first-order condition of (25.8) is
`E[Zh_logit(Z'β₀)] = E[X(Y − Λ(X'β₀))] = 0` (Hansen's (22.3), differentiating under the
integral with the bound `‖Zh_logit‖ ≤ Σ|Xᵢ|`). -/
theorem exercise_25_8_logit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, Integrable (fun ω => (W₀ ω).2 i) P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W₀ Real.sigmoid β ≤ popLik P W₀ Real.sigmoid β₀) (i : Fin k) :
    ∫ ω, hLogit (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i ∂P = 0 := by
  have hS : ∀ θ, ∫ ω, -logitM (W₀ ω) θ ∂P = -popLik P W₀ Real.sigmoid θ := fun θ => by
    rw [integral_neg]
    simp only [lik_logitM_eq, popLik]
  have h := Hansen.MEstimators.eq_22_3 (W₀ := W₀) (ρ := fun w θ => -logitM w θ)
    (Dρ := fun w θ => -logitDm w θ) (θ₀ := β₀) one_pos
    (fun θ _ => ((asy_logit_integrable hW hX θ).neg).congr (ae_of_all _ fun ω => by
      simp only [Pi.neg_apply, lik_logitM_eq]))
    (norm_logitDm_aesm hW β₀) (b := fun ω => ∑ i, |(W₀ ω).2 i|)
    (integrable_finsetSum _ fun i _ => (hX i).abs)
    (fun ω θ _ => by
      change ‖-(((((W₀ ω).1.toNat : ℝ) - Real.sigmoid ((W₀ ω).2 ⬝ᵥ θ))) •
        logitL (W₀ ω).2)‖ ≤ _
      rw [norm_neg, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (logit_abs_resid_le _ _)).trans
        (norm_logitL_le _))
    (fun x θ _ => (eq_8_1_7 x θ).neg)
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) i
  have e : (fun ω => (-logitDm (W₀ ω) β₀) (Pi.single i 1)) =
      fun ω => -(hLogit (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i) := by
    funext ω
    change -(logitDm (W₀ ω) β₀ (Pi.single i 1)) = _
    rw [norm_logit_score_z]
  simp only [e, integral_neg, neg_eq_zero] at h
  exact h

/-- **Hansen, Exercise 25.8**, p. 827, for the probit model: at the pseudo-true value (a
maximiser of `ℓ_probit` over `ℝᵏ`, `E‖X‖² < ∞`), `E[Zλ(Z'β₀)] = 0`. -/
theorem exercise_25_8_probit {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Ω → Bool × (Fin k → ℝ)} (hW : Measurable W₀)
    (hX : ∀ i, MemLp (fun ω => (W₀ ω).2 i) 2 P) {β₀ : Fin k → ℝ}
    (hmax : ∀ β, popLik P W₀ normCDF β ≤ popLik P W₀ normCDF β₀) (i : Fin k) :
    ∫ ω, millsLower (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i ∂P = 0 := by
  have hS : ∀ θ, ∫ ω, -Real.log (probDensity (W₀ ω) θ) ∂P = -popLik P W₀ normCDF θ :=
    fun θ => by
      rw [integral_neg]
      simp only [lik_probitM_eq, popLik]
  set s : Ω → ℝ := fun ω => ∑ i, |(W₀ ω).2 i| with hs
  have hs2 : MemLp s 2 P := memLp_finsetSum _ fun i _ => (hX i).abs
  have hDm : AEStronglyMeasurable (fun ω => -probDm (W₀ ω) β₀) P := by
    have h1 : AEStronglyMeasurable (fun ω => probScoreFac (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ β₀)) P :=
      ((norm_probScore_measurable β₀).comp hW).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω => logitL (W₀ ω).2) P :=
      norm_logitL_continuous.comp_aestronglyMeasurable
        (measurable_snd.comp hW).aestronglyMeasurable
    exact (h1.smul h2).neg
  have h := Hansen.MEstimators.eq_22_3 (W₀ := W₀)
    (ρ := fun w θ => -Real.log (probDensity w θ)) (Dρ := fun w θ => -probDm w θ) (θ₀ := β₀)
    one_pos
    (fun θ _ => (example_7_9_integrable (y := fun ω => (W₀ ω).1)
      (measurable_fst.comp hW) hX θ).neg) hDm
    (b := fun ω => s ω + (‖β₀‖ + 1) * s ω ^ 2)
    ((hs2.integrable one_le_two).add (hs2.integrable_sq.const_mul _))
    (fun ω θ hθ => by
      rw [norm_neg, probDm, norm_smul, Real.norm_eq_abs]
      have h1 := norm_probScore_abs_le (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ θ)
      have h2 := asy_abs_dot_le (W₀ ω).2 θ
      have h3 := norm_ball_le hθ
      have h4 := norm_logitL_le (W₀ ω).2
      have hs0 : 0 ≤ s ω := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h5 : |(W₀ ω).2 ⬝ᵥ θ| ≤ s ω * (‖β₀‖ + 1) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hs0)
      calc |probScoreFac (W₀ ω).1 ((W₀ ω).2 ⬝ᵥ θ)| * ‖logitL (W₀ ω).2‖
          ≤ (1 + s ω * (‖β₀‖ + 1)) * s ω :=
            mul_le_mul (h1.trans (by linarith)) h4 (norm_nonneg _) (by positivity)
        _ = s ω + (‖β₀‖ + 1) * s ω ^ 2 := by ring)
    (fun x θ _ => (norm_prob_hasFDerivAt x θ).neg)
    (fun θ _ => by rw [hS, hS, neg_le_neg_iff]; exact hmax θ) i
  have e : (fun ω => (-probDm (W₀ ω) β₀) (Pi.single i 1)) =
      fun ω => -(millsLower (zOf (W₀ ω) ⬝ᵥ β₀) * zOf (W₀ ω) i) := by
    funext ω
    change -(probDm (W₀ ω) β₀ (Pi.single i 1)) = _
    rw [norm_prob_score, var_probScore_eq]
  simp only [e, integral_neg, neg_eq_zero] at h
  exact h

/-! ### Non-vacuity -/

/-- Non-vacuity of **Theorem 25.3**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`,
`β_logit = 0`, `Q_logit = 1/4`; a measurable logit MLE exists and
`√n β̂ →d N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem theorem_25_3_instance : ∃ (_ : IsProbabilityMeasure asyP)
    (θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧ IsExtremumEstimator (mObjective logitM asyW) (closedBall 0 1) θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - 0)))
        atTop id (fun _ => asyP) (multivariateGaussian 0 ((qMat asyP (asyW 0) HLogit 0)⁻¹ *
          omegaMat asyP (asyW 0) hLogit 0 * (qMat asyP (asyW 0) HLogit 0)⁻¹)) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_logitM_continuous
    (fun θ => (logit_measurable θ).log)
  have hmax := eq_25_8_logit (hW.measurable 0) (asy_coin_cond (G := Real.sigmoid)
    (by rw [Real.sigmoid_zero]; norm_num)) (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HLogit) (lik_logit_h 0).2.2.2.1
  exact ⟨hP, θh, hθm, hθh, theorem_25_3 hW (fun i => memLp_const (μ := asyP) 1) hmax hQ
    (isCompact_closedBall 0 1) one_pos ball_subset_closedBall hθh hθm⟩

/-- Non-vacuity of **Theorem 25.4**: i.i.d. fair coin tosses with an intercept, `B = [−1, 1]`,
`β_probit = 0`; a measurable probit MLE exists and `√n β̂ →d N(0, Q⁻¹ΩQ⁻¹)`. -/
theorem theorem_25_4_instance : ∃ (_ : IsProbabilityMeasure asyP)
    (θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ)),
    (∀ n, Measurable (θh n)) ∧
      IsExtremumEstimator (mObjective (fun w β => Real.log (probDensity w β)) asyW)
        (closedBall 0 1) θh ∧
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - 0)))
        atTop id (fun _ => asyP) (multivariateGaussian 0 ((qMat asyP (asyW 0) HProbit 0)⁻¹ *
          omegaMat asyP (asyW 0) millsLower 0 * (qMat asyP (asyW 0) HProbit 0)⁻¹)) := by
  obtain ⟨hP, hW⟩ := asy_randomSample
  obtain ⟨θh, hθm, hθh⟩ := asy_coin_estimator asy_probitM_continuous
    (fun θ => (prob_measurable θ).log)
  have hmax := eq_25_8_probit (hW.measurable 0) (asy_coin_cond (G := normCDF) ncdf_zero)
    (fun i => memLp_const 1)
  obtain ⟨hQ, -⟩ := asy_coin_Q (H := HProbit) (lik_probit_h 0).2.2.2.1
  exact ⟨hP, θh, hθm, hθh, theorem_25_4 hW (fun i => memLp_const (μ := asyP) 1) hmax hQ
    (isCompact_closedBall 0 1) one_pos ball_subset_closedBall hθh hθm⟩

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Marginal effects (Hansen, §25.9, pp. 820–821)

The marginal effect `δ(x) = βg(x'β)` of an index model, the average marginal effect, their
estimators, the marginal effect in a polynomial index, and (beyond the text) the consistency and
delta-method asymptotic distribution of the estimated marginal effect.

* `me_delta_eq` (`δ(x) = ∂P(x)/∂x = βg(x'β)`, from `models_index_marginal`);
  `me_ame` (`AME = E[δ(X)] = βE g(X'β)`); `me_ame_hat` (`n⁻¹Σδ̂(Xᵢ) = β̂ n⁻¹Σ g(Xᵢ'β̂)`).
* `me_poly`: in `P[Y = 1 | X = x] = G(β₀ + β₁x + ⋯ + β_p x^p)` the marginal effect is
  `(β₁ + 2β₂x + ⋯ + pβ_p x^{p−1}) g(β₀ + β₁x + ⋯ + β_p x^p)`.
* `me_jacobian`: the coordinate `δⱼ(x; β) = βⱼ g(x'β)` has derivative in `β`
  `d ↦ g(x'β)dⱼ + βⱼ g'(x'β)x'd`; `me_consistent`: `δ̂ⱼ(x) →p δⱼ(x)` when `β̂ →p β`
  (Theorem 6.6, F4); `me_delta`: if `√n(β̂ − β) →d N(0, V)` then
  `√n(δ̂ⱼ(x) − δⱼ(x)) →d N(0, DVD')` with `D = g(x'β)eⱼ' + βⱼ g'(x'β)x'` (Theorem 6.8, F4) — the
  standard errors of Table 25.1.

The delta-method variance is not stated in the text (Hansen reports robust standard errors for
the AMEs in Table 25.1 without a formula); it is proved here for `δⱼ(x)` at a fixed `x`.
-/

namespace Hansen.BinaryChoice

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Miao.StructuralEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §25.9**, p. 820: for the index model `P(x) = G(x'β)` (no nonlinear
transformations in `x`) the marginal effect is `δ(x) = ∂P(x)/∂x = βg(x'β)`: coordinate `j` is
`βⱼg(x'β)`. -/
theorem me_delta_eq {k : ℕ} {G : ℝ → ℝ} {g : ℝ} (β x : Fin k → ℝ)
    (hG : HasDerivAt G g (x ⬝ᵥ β)) (j : Fin k) :
    HasDerivAt (fun t : ℝ => G ((x + t • Pi.single j 1) ⬝ᵥ β)) (β j * g) 0 := by
  have h := (models_index_marginal β x hG).1
  have hl : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : Fin k → ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : Fin k → ℝ)).const_add x
  have hc := h.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [(models_index_marginal β x hG).2 j] at hc
  exact hc

/-- **Hansen, §25.9**, p. 820: the average marginal effect
`AME = E[δ(X)] = E[βg(X'β)] = βE[g(X'β)]`. -/
theorem me_ame {k : ℕ} (P : Measure Ω) (X : Ω → Fin k → ℝ) (g : ℝ → ℝ) (β : Fin k → ℝ) :
    ∫ ω, g (X ω ⬝ᵥ β) • β ∂P = (∫ ω, g (X ω ⬝ᵥ β) ∂P) • β :=
  integral_smul_const _ β

/-- Hansen, §25.9, p. 821: the AME estimator `n⁻¹Σδ̂(Xᵢ) = β̂ n⁻¹Σ g(Xᵢ'β̂)`, with
`δ̂(x) = β̂g(x'β̂)`. -/
theorem me_ame_hat {n k : ℕ} (X : Fin n → Fin k → ℝ) (g : ℝ → ℝ) (βh : Fin k → ℝ) :
    (n : ℝ)⁻¹ • ∑ i, g (X i ⬝ᵥ βh) • βh = ((n : ℝ)⁻¹ * ∑ i, g (X i ⬝ᵥ βh)) • βh := by
  rw [← Finset.sum_smul, smul_smul]

/-- **Hansen, §25.9**, p. 821: in the model `P[Y = 1 | X = x] = G(β₀ + β₁x + ⋯ + β_p x^p)`
the marginal effect is `δ(x) = (β₁ + 2β₂x + ⋯ + pβ_p x^{p−1}) g(β₀ + β₁x + ⋯ + β_p x^p)`
(coefficients `β : Fin (p + 1) → ℝ`, `βₘ` multiplying `x^m`). -/
theorem me_poly {p : ℕ} {G : ℝ → ℝ} {g : ℝ} (β : Fin (p + 1) → ℝ) (x : ℝ)
    (hG : HasDerivAt G g (∑ m : Fin (p + 1), β m * x ^ (m : ℕ))) :
    HasDerivAt (fun t => G (∑ m : Fin (p + 1), β m * t ^ (m : ℕ)))
      ((∑ m : Fin (p + 1), β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) * g) x := by
  have hu : HasDerivAt (fun t => ∑ m : Fin (p + 1), β m * t ^ (m : ℕ))
      (∑ m : Fin (p + 1), β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) x := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (m : Fin (p + 1)) t => β m * t ^ (m : ℕ))
      (A' := fun m => β m * ((m : ℕ) * x ^ ((m : ℕ) - 1))) fun m _ =>
        (hasDerivAt_pow (m : ℕ) x).const_mul (β m)
    exact this
  have h := hG.comp x hu
  rw [mul_comm] at h
  exact h

/-! ### Estimated marginal effects: consistency and the delta method -/

/-- The `j`-th marginal effect at `x` as a function of the coefficients, `δⱼ(x; β) = βⱼg(x'β)`.
-/
noncomputable def meCoord {k : ℕ} (g : ℝ → ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) : ℝ :=
  β j * g (x ⬝ᵥ β)

/-- The derivative of `δⱼ(x; β)` in `β`: `d ↦ g(x'β)dⱼ + βⱼg'(x'β)x'd`. -/
noncomputable def meDeriv {k : ℕ} (gβ g'β : ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) :
    (Fin k → ℝ) →L[ℝ] ℝ :=
  gβ • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ) + (β j * g'β) • logitL x

/-- The Jacobian of the marginal effect: `δⱼ(x; β)` has Fréchet derivative `meDeriv`. -/
theorem me_jacobian {k : ℕ} {g : ℝ → ℝ} {g' : ℝ} (x : Fin k → ℝ) (j : Fin k)
    (β : Fin k → ℝ) (hg : HasDerivAt g g' (x ⬝ᵥ β)) :
    HasFDerivAt (meCoord g x j) (meDeriv (g (x ⬝ᵥ β)) g' x j β) β := by
  have h1 : HasFDerivAt (fun b : Fin k → ℝ => b j)
      (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ) β :=
    (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hlin : HasFDerivAt (fun b : Fin k → ℝ => x ⬝ᵥ b) (logitL x) β := (logitL x).hasFDerivAt
  have h2 : HasFDerivAt (fun b : Fin k → ℝ => g (x ⬝ᵥ b)) (g' • logitL x) β := by
    have e : (ContinuousLinearMap.toSpanSingleton ℝ g').comp (logitL x) = g' • logitL x :=
      ContinuousLinearMap.ext fun d => by simp [mul_comm]
    exact (hg.hasFDerivAt.comp β hlin).congr_fderiv e
  have h := h1.mul h2
  refine h.congr_fderiv (ContinuousLinearMap.ext fun d => ?_)
  simp [meDeriv, logitL_apply]
  ring

/-- Consistency of the estimated marginal effect (Theorem 6.6, F4): if `β̂ →p β` and `g` is
continuous, `δ̂ⱼ(x) = β̂ⱼg(x'β̂) →p βⱼg(x'β) = δⱼ(x)`. -/
theorem me_consistent {k : ℕ} {P : Measure Ω} {θh : ℕ → Ω → Fin k → ℝ} {β : Fin k → ℝ}
    (hcons : TendstoInMeasure P θh atTop (fun _ => β)) {g : ℝ → ℝ} (hgc : Continuous g)
    (x : Fin k → ℝ) (j : Fin k) :
    TendstoInMeasure P (fun n ω => meCoord g x j (θh n ω)) atTop
      (fun _ => meCoord g x j β) :=
  theorem_6_6 hcons ((continuous_apply j).mul
    (hgc.comp (continuous_const.dotProduct continuous_id))).continuousAt

/-- The `1 × k` Jacobian matrix `D = g(x'β)eⱼ' + βⱼg'(x'β)x'` of `δⱼ(x; β)`. -/
noncomputable def meD {k : ℕ} (gβ g'β : ℝ) (x : Fin k → ℝ) (j : Fin k) (β : Fin k → ℝ) :
    Matrix (Fin 1) (Fin k) ℝ :=
  Matrix.of fun _ l => meDeriv gβ g'β x j β (Pi.single l 1)

/-- The delta method for an estimated marginal effect (Theorem 6.8, F4): if
`√n(β̂ − β) →d N(0, V)` (for instance Theorems 25.3–25.4) and `g` is continuous and
differentiable at `x'β`, then `√n(δ̂ⱼ(x) − δⱼ(x)) →d N(0, DVD')`,
`D = g(x'β)eⱼ' + βⱼg'(x'β)x'`. -/
theorem me_delta {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {θh : ℕ → Ω → Fin k → ℝ} (hθm : ∀ n, Measurable (θh n)) {β : Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    (hN : TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)))
      atTop id (fun _ => P) (multivariateGaussian 0 V))
    {g : ℝ → ℝ} {g' : ℝ} (hgc : Continuous g) (x : Fin k → ℝ) (j : Fin k)
    (hg : HasDerivAt g g' (x ⬝ᵥ β)) :
    TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2
        (Real.sqrt n • (fun _ : Fin 1 => meCoord g x j (θh n ω) - meCoord g x j β)))
      atTop id (fun _ => P)
      (multivariateGaussian 0 (meD (g (x ⬝ᵥ β)) g' x j β * V *
        (meD (g (x ⬝ᵥ β)) g' x j β).transpose)) := by
  set L := meDeriv (g (x ⬝ᵥ β)) g' x j β
  set f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin 1) :=
    fun b => WithLp.toLp 2 (fun _ : Fin 1 => meCoord g x j (WithLp.ofLp b)) with hf
  set G : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun _ : Fin 1 => L).comp
        (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap) with hGdef
  have hfd : HasFDerivAt f G (WithLp.toLp 2 β) := by
    have h0 := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap.hasFDerivAt
      (x := WithLp.toLp 2 β)
    have h1 : HasFDerivAt (meCoord g x j) L
        ((EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap (WithLp.toLp 2 β)) :=
      me_jacobian x j β hg
    have h2 := hasFDerivAt_pi.2 (fun _ : Fin 1 => h1.comp (WithLp.toLp 2 β) h0)
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp _ h2
  have hG : ∀ v, G v = mulVecE (meD (g (x ⬝ᵥ β)) g' x j β) v := fun v => by
    ext i
    change L (WithLp.ofLp v) = ∑ l, meD (g (x ⬝ᵥ β)) g' x j β i l * WithLp.ofLp v l
    rw [gm_clm_apply_eq_sum L (WithLp.ofLp v)]
    rfl
  have hfc : Continuous f :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ((continuous_apply j).mul
      (hgc.comp (continuous_const.dotProduct continuous_id))).comp (PiLp.continuous_ofLp 2 _))
  have eN : (fun (n : ℕ) ω => Real.sqrt n • (WithLp.toLp 2 (θh n ω) - WithLp.toLp 2 β)) =
      fun (n : ℕ) ω => WithLp.toLp 2 (Real.sqrt n • (θh n ω - β)) := by
    funext n ω
    simp only [WithLp.toLp_smul, WithLp.toLp_sub]
  have hN' : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n •
      (WithLp.toLp 2 (θh n ω) - WithLp.toLp 2 β)) atTop id (fun _ => P)
      (multivariateGaussian 0 V) := by
    rw [eN]
    exact hN
  have h := theorem_6_8_gaussian hV hN' hfd hG fun n =>
    (hfc.measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp (hθm n))).aemeasurable
  have eF : (fun (n : ℕ) ω => Real.sqrt n • (f (WithLp.toLp 2 (θh n ω)) - f (WithLp.toLp 2 β))) =
      fun (n : ℕ) ω => WithLp.toLp 2
        (Real.sqrt n • (fun _ : Fin 1 => meCoord g x j (θh n ω) - meCoord g x j β)) := by
    funext n ω
    simp only [hf, WithLp.toLp_smul]
    rfl
  rw [← eF]
  exact h

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# IV probit (Hansen, §25.12, p. 823, and Exercise 25.13)

The latent model `Y₁* = X'β₁ + Y₂β₂ + e₁`, `Y₂ = X'γ₁ + Z'γ₂ + e₂`, `Y₁ = 1{Y₁* > 0}` with
`(e₁, e₂) | (X, Z)` bivariate normal, `var(e₁) = 1`, `cov(e₁, e₂) = σ₁₂`, `var(e₂) = σ₂²`.
The regressors and instruments are held fixed (the conditioning on `(X, Z)`).

* `ivp_decomp` (Exercise 25.13(b)): `e₁ = ρe₂ + ε` with `ρ = σ₁₂/σ₂²`, `ε` independent of `e₂`
  and of `Y₂`, `ε ~ N(0, σ_ε²)`, `σ_ε² = 1 − σ₁₂²/σ₂²` (F3 `gc_biv_indep`, `gc_biv_resid_law`).
* `eq_25_16` (Exercise 25.13(a)): `Y₁* = μ(θ) + ε`,
  `μ(θ) = X'β₁ + Y₂β₂ + ρ(Y₂ − X'γ₁ − Z'γ₂)` (the text prints `Xβ₁` for `X'β₁`).
* `ivp_condDistrib` (Exercise 25.13(c)): the conditional distribution of `Y₁*` given `Y₂` is
  `N(μ(θ), σ_ε²)`; `ivp_gauss_pos`, `ivp_prob`: `P[Y₁ = 1 | Y₂] = Φ(μ(θ)/σ_ε)`.
* `ivp_density`, `ivp_loglik`: the joint density `Φ(μ/σ_ε)^{Y₁}(1 − Φ(μ/σ_ε))^{1−Y₁}
  σ₂⁻¹φ((Y₂ − X'γ₁ − Z'γ₂)/σ₂)` and the log likelihood `ℓₙ(θ)`.
* Identification. The text lists `σ_ε²` as a free parameter in
  `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)`. With `σ_ε²` free, `θ` is not identified:
  `ivp_not_identified` (scaling `(β₁, β₂, ρ, σ_ε)` by `c > 0` leaves the likelihood unchanged).
  With `var(e₁) = 1`, `σ₁₂ = ρσ₂²` and `σ_ε² = 1 − ρ²σ₂²` is not free, and then
  `ivp_identified`: the index `μ/σ_ε` (for all `(X, Y₂, Z)`) determines `(β₁, β₂, ρ)` when
  `γ₂ ≠ 0`; `ivp_sigma_eps` relates the two parametrisations.
-/

namespace Hansen.BinaryChoice

open MeasureTheory ProbabilityTheory Filter Topology Set
open Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §25.12**, p. 823 (Exercise 25.13(b)): for jointly normal mean-zero `(e₁, e₂)` with
`var(e₁) = 1` and `var(e₂) = σ₂² ≠ 0`, the regression of `e₁` on `e₂` is `e₁ = ρe₂ + ε` with
`ρ = σ₁₂/σ₂²`, `ε` independent of `e₂` and of `Y₂ = a + e₂` (for any value `a = X'γ₁ + Z'γ₂`),
and `ε ~ N(0, σ_ε²)` with `σ_ε² = 1 − σ₁₂²/σ₂²`. -/
theorem ivp_decomp {P : Measure Ω} {e₁ e₂ : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (a : ℝ) :
    (∀ ω, e₁ ω = cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω +
      (e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)) ∧
    IndepFun e₂ (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    IndepFun (fun ω => a + e₂ ω) (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    HasLaw (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)
      (gaussianReal 0 (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal) P := by
  have hi := gc_biv_indep hJ hv
  have hl := gc_biv_resid_law hJ hv
  refine ⟨fun ω => by ring, hi, ?_, ?_⟩
  · exact hi.comp (measurable_const_add a) measurable_id
  · rw [hm₁, hm₂, hv₁, mul_zero, sub_zero, covariance_comm e₂ e₁] at hl
    exact hl

/-- The IV probit index `μ(θ) = X'β₁ + Y₂β₂ + ρ(Y₂ − X'γ₁ − Z'γ₂)`. -/
noncomputable def ivMu {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (y₂ : ℝ) (z : Fin kz → ℝ) : ℝ :=
  x ⬝ᵥ β₁ + y₂ * β₂ + ρ * (y₂ - x ⬝ᵥ γ₁ - z ⬝ᵥ γ₂)

/-- **Hansen, (25.16)**, p. 823 (Exercise 25.13(a)): if `Y₁* = X'β₁ + Y₂β₂ + e₁`,
`Y₂ = X'γ₁ + Z'γ₂ + e₂` and `e₁ = ρe₂ + ε`, then `Y₁* = μ(θ) + ε`. -/
theorem eq_25_16 {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ : ℝ) (γ₁ : Fin kx → ℝ) (γ₂ : Fin kz → ℝ)
    (x : Fin kx → ℝ) (z : Fin kz → ℝ) {y₁s y₂ e₁ e₂ ε : ℝ}
    (h₁ : y₁s = x ⬝ᵥ β₁ + y₂ * β₂ + e₁) (h₂ : y₂ = x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂)
    (he : e₁ = ρ * e₂ + ε) : y₁s = ivMu β₁ β₂ ρ γ₁ γ₂ x y₂ z + ε := by
  unfold ivMu
  rw [h₁, he]
  have : e₂ = y₂ - x ⬝ᵥ γ₁ - z ⬝ᵥ γ₂ := by linarith
  rw [this]
  ring

/-- **Hansen, §25.12**, p. 823 (Exercise 25.13(c)): with the regressors `x` and instruments `z`
fixed, `Y₂ = x'γ₁ + z'γ₂ + e₂` and `Y₁* = x'β₁ + Y₂β₂ + e₁`, the conditional distribution of
`Y₁*` given `Y₂ = y` is `N(μ(θ), σ_ε²)` for almost every `y`, with `ρ = σ₁₂/σ₂²` and
`σ_ε² = 1 − σ₁₂²/σ₂²` (F3 `gc_condDistrib_add`). -/
theorem ivp_condDistrib {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (β₁ : Fin kx → ℝ) (β₂ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y =
      gaussianReal (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z)
        (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal := by
  set ρ := cov[e₁, e₂; P] / Var[e₂; P]
  set Y₂ : Ω → ℝ := fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω with hY₂
  set ε : Ω → ℝ := fun ω => e₁ ω - ρ * e₂ ω with hε
  obtain ⟨-, -, hind, hlaw⟩ := ivp_decomp hJ hv hm₁ hm₂ hv₁ (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂)
  have hY₂m : Measurable Y₂ := measurable_const.add hm₂'
  have hεm : Measurable ε := hm₁'.sub (measurable_const.mul hm₂')
  have key := gc_condDistrib_add hY₂m hεm hind (f := fun y => ivMu β₁ β₂ ρ γ₁ γ₂ x y z)
    (by unfold ivMu; fun_prop)
  have e : (fun ω => ε ω + ivMu β₁ β₂ ρ γ₁ γ₂ x (Y₂ ω) z) =
      fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω := by
    funext ω
    simp only [hε, hY₂, ivMu]
    ring
  rw [e] at key
  filter_upwards [key] with y hy
  rw [hy, hlaw.map_eq, gaussianReal_map_add_const, zero_add]

/-- `P[N(m, s²) > 0] = Φ(m/s)` for `s > 0`. -/
theorem ivp_gauss_pos (m : ℝ) {s : ℝ} (hs : 0 < s) {v : NNReal} (hv : (v : ℝ) = s ^ 2) :
    (gaussianReal m v).real (Set.Ioi 0) = normCDF (m / s) := by
  have hmap : gaussianReal m v = ((gaussianReal 0 1).map (s * ·)).map (· + m) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
    congr 1
    exact NNReal.eq (by simp [hv])
  rw [hmap, map_measureReal_apply (measurable_add_const m) measurableSet_Ioi,
    map_measureReal_apply (measurable_const_mul s)
    (measurableSet_Ioi.preimage (measurable_add_const m))]
  have hset : (fun x => s * x) ⁻¹' ((fun x => x + m) ⁻¹' Set.Ioi 0) =
      (Set.Iic (-(m / s)))ᶜ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Iic, not_le]
    rw [neg_lt_iff_pos_add]
    have e : t + m / s = (s * t + m) / s := by field_simp
    rw [e, div_pos_iff_of_pos_right hs]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, ← normCDF, ncdf_neg]
  ring

/-- **Hansen, §25.12**, p. 823: `P[Y₁ = 1 | Y₂] = P[μ(θ) + ε > 0 | Y₂] = Φ(μ(θ)/σ_ε)`
(almost every `Y₂ = y`, with `σ_ε² = 1 − σ₁₂²/σ₂² > 0`). -/
theorem ivp_prob {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) {σε : ℝ} (hσ : 0 < σε)
    (hσε : σε ^ 2 = 1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]) (β₁ : Fin kx → ℝ) (β₂ : ℝ)
    (γ₁ : Fin kx → ℝ) (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      (condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y).real (Set.Ioi 0) =
      normCDF (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z / σε) := by
  filter_upwards [ivp_condDistrib hm₁' hm₂' hJ hv hm₁ hm₂ hv₁ β₁ β₂ γ₁ γ₂ x z] with y hy
  rw [hy]
  refine ivp_gauss_pos _ hσ ?_
  rw [Real.coe_toNNReal _ (by rw [← hσε]; exact sq_nonneg _), hσε]

/-- **Hansen, §25.12**, p. 823: the joint density of `(Y₁, Y₂)` factors as the probit mass
`Φ(μ/σ_ε)^{Y₁}(1 − Φ(μ/σ_ε))^{1−Y₁}` times the `N(X'γ₁ + Z'γ₂, σ₂²)` density of `Y₂`, which is
`σ₂⁻¹φ((Y₂ − X'γ₁ − Z'γ₂)/σ₂)` (Mathlib's `gaussianPDFReal`). -/
theorem ivp_density (a y : ℝ) {σ₂ : ℝ} (hσ : 0 < σ₂) :
    gaussianPDFReal a (σ₂ ^ 2).toNNReal y = σ₂⁻¹ * normPDF ((y - a) / σ₂) := by
  rw [gaussianPDFReal_def, ncdf_pdf_eq]
  simp only [Real.coe_toNNReal _ (sq_nonneg σ₂)]
  have h1 : √(2 * Real.pi * σ₂ ^ 2) = √(2 * Real.pi) * σ₂ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [h1, mul_inv, div_pow]
  have h2 : -(y - a) ^ 2 / (2 * σ₂ ^ 2) = -((y - a) ^ 2 / σ₂ ^ 2) / 2 := by
    field_simp
  rw [h2]
  ring

/-- **Hansen, §25.12**, p. 823: the IV probit log likelihood of `n` observations
`(Y₁ᵢ, Y₂ᵢ)` with indices `μᵢ` and reduced-form residuals `rᵢ = Y₂ᵢ − Xᵢ'γ₁ − Zᵢ'γ₂`:
`Σ log[Φ(μᵢ/σ_ε)^{Y₁ᵢ}(1 − Φ(μᵢ/σ_ε))^{1−Y₁ᵢ} σ₂⁻¹φ(rᵢ/σ₂)] =
Σ[Y₁ᵢ log Φ(μᵢ/σ_ε) + (1 − Y₁ᵢ) log(1 − Φ(μᵢ/σ_ε))] − (n/2)log(2π) − (n/2)log σ₂² −
(2σ₂²)⁻¹ Σ rᵢ²`. -/
theorem ivp_loglik {n : ℕ} (y₁ : Fin n → Bool) (μ r : Fin n → ℝ) {σε σ₂ : ℝ} (hσ : 0 < σ₂) :
    ∑ i, Real.log ((if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) *
        (σ₂⁻¹ * normPDF (r i / σ₂))) =
      ∑ i, (((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
        (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε))) -
        n / 2 * Real.log (2 * Real.pi) - n / 2 * Real.log (σ₂ ^ 2) -
        1 / (2 * σ₂ ^ 2) * ∑ i, r i ^ 2 := by
  have hterm : ∀ i, Real.log ((if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) *
      (σ₂⁻¹ * normPDF (r i / σ₂))) =
      (((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
        (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε))) -
        1 / 2 * Real.log (2 * Real.pi) - 1 / 2 * Real.log (σ₂ ^ 2) -
        1 / (2 * σ₂ ^ 2) * r i ^ 2 := fun i => by
    have hp : 0 < (if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) := by
      split_ifs
      · exact ncdf_pos _
      · linarith [ncdf_lt_one (μ i / σε)]
    rw [Real.log_mul hp.ne' (mul_pos (inv_pos.2 hσ) (ncdf_pdf_pos _)).ne',
      Real.log_mul (inv_pos.2 hσ).ne' (ncdf_pdf_pos _).ne', lik_footnote_4, Real.log_inv,
      Real.log_pow, div_pow]
    have hlog : Real.log (if y₁ i then normCDF (μ i / σε) else 1 - normCDF (μ i / σε)) =
        ((y₁ i).toNat : ℝ) * Real.log (normCDF (μ i / σε)) +
          (1 - ((y₁ i).toNat : ℝ)) * Real.log (1 - normCDF (μ i / σε)) := by
      cases y₁ i <;> simp
    rw [hlog]
    field_simp
    ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### Identification -/

/-- The probit index of the IV probit likelihood, `μ(θ)/σ_ε`. -/
noncomputable def ivIndex {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ σε : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (y₂ : ℝ) (z : Fin kz → ℝ) : ℝ :=
  ivMu β₁ β₂ ρ γ₁ γ₂ x y₂ z / σε

/-- **Printed error / non-identification**, Hansen, §25.12, p. 823: with `σ_ε²` a free parameter
in `θ = (β₁, β₂, γ₁, γ₂, ρ, σ_ε², σ₂²)`, `θ` is not identified: for every `c > 0` the
parameters `(cβ₁, cβ₂, cρ, cσ_ε)` give the same probit index `μ/σ_ε` at every `(X, Y₂, Z)`
(and the `Y₂` part of the likelihood involves only `(γ₁, γ₂, σ₂²)`), so the likelihood is
unchanged; when `σ_ε > 0` and `c ≠ 1` the parameters differ. The implied
`var(e₁) = σ_ε² + ρ²σ₂²` is multiplied by `c²`, breaking the normalisation `var(e₁) = 1`. -/
theorem ivp_not_identified {kx kz : ℕ} (β₁ : Fin kx → ℝ) (β₂ ρ σε : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) {c : ℝ} (hc : 0 < c) :
    (∀ x y₂ z, ivIndex (c • β₁) (c * β₂) (c * ρ) (c * σε) γ₁ γ₂ x y₂ z =
      ivIndex β₁ β₂ ρ σε γ₁ γ₂ x y₂ z) ∧
      (0 < σε → c ≠ 1 → c * σε ≠ σε) ∧
      ∀ σ₂sq : ℝ, (c * σε) ^ 2 + (c * ρ) ^ 2 * σ₂sq = c ^ 2 * (σε ^ 2 + ρ ^ 2 * σ₂sq) := by
  refine ⟨fun x y₂ z => ?_, fun hσ h1 he => h1 ?_, fun _ => by ring⟩
  · unfold ivIndex ivMu
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hσ : σε = 0
    · simp [hσ]
    · field_simp
  · have := mul_right_cancel₀ hσ.ne' (he.trans (one_mul σε).symm)
    exact this

/-- Hansen, §25.12, p. 823: with `var(e₁) = 1`, `ρ = σ₁₂/σ₂²` and `σ_ε² = 1 − σ₁₂²/σ₂²`, the
error variance is `σ_ε² = 1 − ρ²σ₂²`: not a free parameter. -/
theorem ivp_sigma_eps {σ₁₂ σ₂sq : ℝ} (h : σ₂sq ≠ 0) :
    1 - σ₁₂ ^ 2 / σ₂sq = 1 - (σ₁₂ / σ₂sq) ^ 2 * σ₂sq := by
  field_simp

/-- `t ↦ t/√(1 − st²)` is injective on `st² < 1`. -/
theorem ivp_ratio_inj {s t t' : ℝ} (hs : 0 ≤ s) (ht : s * t ^ 2 < 1) (ht' : s * t' ^ 2 < 1)
    (h : t / √(1 - s * t ^ 2) = t' / √(1 - s * t' ^ 2)) : t = t' := by
  have hup : 0 < √(1 - s * t ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hup' : 0 < √(1 - s * t' ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hu2 : √(1 - s * t ^ 2) ^ 2 = 1 - s * t ^ 2 := Real.sq_sqrt (by linarith)
  have hu2' : √(1 - s * t' ^ 2) ^ 2 = 1 - s * t' ^ 2 := Real.sq_sqrt (by linarith)
  have htc : t = t / √(1 - s * t ^ 2) * √(1 - s * t ^ 2) :=
    (div_mul_cancel₀ _ hup.ne').symm
  have htc' : t' = t / √(1 - s * t ^ 2) * √(1 - s * t' ^ 2) := by
    rw [h]
    exact (div_mul_cancel₀ _ hup'.ne').symm
  generalize t / √(1 - s * t ^ 2) = c at htc htc'
  generalize √(1 - s * t ^ 2) = u at hup hu2 htc
  generalize √(1 - s * t' ^ 2) = u' at hup' hu2' htc'
  -- `t² = c²/(1 + sc²)` for both
  have e1 : t ^ 2 * (1 + s * c ^ 2) = c ^ 2 := by
    have : t ^ 2 = c ^ 2 * (1 - s * t ^ 2) := by rw [← hu2, htc]; ring
    nlinarith
  have e2 : t' ^ 2 * (1 + s * c ^ 2) = c ^ 2 := by
    have : t' ^ 2 = c ^ 2 * (1 - s * t' ^ 2) := by rw [← hu2', htc']; ring
    nlinarith
  have hpos : 0 < 1 + s * c ^ 2 := by positivity
  have hsq : t ^ 2 = t' ^ 2 := mul_right_cancel₀ hpos.ne' (e1.trans e2.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with he | he
  · exact he
  · -- `t = −t'`, and `t`, `t'` have the sign of `c`
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have h1 : t < 0 := by rw [htc]; exact mul_neg_of_neg_of_pos hc0 hup
      have h2 : t' < 0 := by rw [htc']; exact mul_neg_of_neg_of_pos hc0 hup'
      linarith
    · rw [htc, htc', hc0, zero_mul, zero_mul]
    · have h1 : 0 < t := by rw [htc]; exact mul_pos hc0 hup
      have h2 : 0 < t' := by rw [htc']; exact mul_pos hc0 hup'
      linarith

/-- **Hansen, §25.12**, corrected (identification): impose `var(e₁) = 1`, so
`σ_ε = √(1 − ρ²σ₂²)` (`ivp_sigma_eps`), with `ρ²σ₂² < 1`. If the excluded instruments are
relevant, `γ₂ ≠ 0`, and two parameter values with the same reduced form `(γ₁, γ₂, σ₂²)` give
the same probit index `μ/σ_ε` at every `(X, Y₂, Z)`, then they have the same `(β₁, β₂, ρ)`. -/
theorem ivp_identified {kx kz : ℕ} {β₁ β₁' : Fin kx → ℝ} {β₂ β₂' ρ ρ' σ₂sq : ℝ}
    {γ₁ : Fin kx → ℝ} {γ₂ : Fin kz → ℝ} (hs : 0 ≤ σ₂sq) (hγ : γ₂ ≠ 0)
    (hρ : σ₂sq * ρ ^ 2 < 1) (hρ' : σ₂sq * ρ' ^ 2 < 1)
    (h : ∀ x y₂ z, ivIndex β₁ β₂ ρ (√(1 - σ₂sq * ρ ^ 2)) γ₁ γ₂ x y₂ z =
      ivIndex β₁' β₂' ρ' (√(1 - σ₂sq * ρ' ^ 2)) γ₁ γ₂ x y₂ z) :
    β₁ = β₁' ∧ β₂ = β₂' ∧ ρ = ρ' := by
  set u := √(1 - σ₂sq * ρ ^ 2) with hu
  set u' := √(1 - σ₂sq * ρ' ^ 2) with hu'
  have hup : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hup' : 0 < u' := Real.sqrt_pos.2 (by linarith)
  -- the instrument coefficient: `ρ/σ_ε`
  have hgg : 0 < γ₂ ⬝ᵥ γ₂ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
    have h1 : 0 < γ₂ i * γ₂ i := mul_self_pos.2 hi
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j => γ₂ j * γ₂ j)
      (fun j _ => mul_self_nonneg (γ₂ j)) (Finset.mem_univ i))
  have hz := h 0 0 γ₂
  simp only [ivIndex, ivMu, zero_dotProduct, zero_mul, zero_add, neg_zero, zero_sub] at hz
  have hr : ρ / u = ρ' / u' := by
    have e1 : ρ * -(γ₂ ⬝ᵥ γ₂) / u = -(γ₂ ⬝ᵥ γ₂) * (ρ / u) := by ring
    have e2 : ρ' * -(γ₂ ⬝ᵥ γ₂) / u' = -(γ₂ ⬝ᵥ γ₂) * (ρ' / u') := by ring
    rw [e1, e2] at hz
    exact mul_left_cancel₀ (neg_ne_zero.2 hgg.ne') hz
  have hρρ : ρ = ρ' := ivp_ratio_inj hs hρ hρ' hr
  have huu : u = u' := by rw [hu, hu', hρρ]
  -- the coefficient on `Y₂`: `(β₂ + ρ)/σ_ε`
  have hy := h 0 1 0
  simp only [ivIndex, ivMu, zero_dotProduct, zero_add, sub_zero, one_mul, mul_one] at hy
  rw [← huu, ← hρρ] at hy
  have hβ₂ : β₂ = β₂' := by
    have := (div_left_inj' hup.ne').1 hy
    linarith
  refine ⟨funext fun j => ?_, hβ₂, hρρ⟩
  have hx := h (Pi.single j 1) 0 0
  simp only [ivIndex, ivMu, zero_mul, add_zero, zero_sub, single_dotProduct, one_mul] at hx
  rw [← huu, ← hρρ] at hx
  have := (div_left_inj' hup.ne').1 hx
  linarith

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Binary panel data: Chamberlain's conditional logit (Hansen, §25.13, pp. 824–825)

The fixed-effects logit model `P[Yᵢₜ = 1] = Λ(Xᵢₜ'β + uᵢ)` with `T = 2` and the two periods
independent given `(Xᵢ, uᵢ)`. `chamP t y` is `P[Yᵢₜ = y]` with index `aₜ = Xᵢₜ'β + uᵢ`;
`chamJoint` is the joint probability of `(Yᵢ₁, Yᵢ₂)` and `chamCond` the conditional probability
given `Nᵢ = Yᵢ₁ + Yᵢ₂`.

* `panel_choice`: `P[Y = 0] = exp(−a)/(1 + exp(−a))`, `P[Y = 1] = 1/(1 + exp(−a))`,
  `P[Y = 0]/P[Y = 1] = exp(−a)`.
* `panel_odds_ratio`: `P[Y₁ = 0]P[Y₂ = 1]/(P[Y₁ = 1]P[Y₂ = 0]) = exp((X₂ − X₁)'β)`, free of
  `uᵢ`.
* `panel_cond_one`: `P[Y₁ = 1 | N = 1] = 1/(1 + exp(ΔX'β)) = 1 − Λ(ΔX'β)` and
  `P[Y₁ = 0 | N = 1] = Λ(ΔX'β)`.
* `panel_cond_zero`, `panel_cond_two`: `P[Yₜ = 0 | N = 0] = 1` and `P[Yₜ = 1 | N = 2] = 1`;
  `panel_cond_zero_printed_false`: the printed "`P[Yᵢₜ = 0 | Nᵢ = 0] = 0`" is false.
* `panel_loglik_term`, `panel_loglik`: the conditional log likelihood
  `ℓₙ(β) = Σ 1{Nᵢ = 1}[(1 − Yᵢ₁)Yᵢ₂ log Λ(ΔXᵢ'β) + Yᵢ₁(1 − Yᵢ₂) log(1 − Λ(ΔXᵢ'β))]` is the sum of
  the log conditional probabilities of the switchers, for every value of the fixed effects.
* `panel_time_invariant`: coefficients of time-invariant regressors are not identified;
  `panel_diff_not_free`: the probability of `ΔYᵢₜ = 1` depends on `uᵢ`.
-/

namespace Hansen.BinaryChoice

open Real Hayashi.MaximumLikelihoodExamples

/-- `P[Yₜ = y]` in the logit model with index `a = Xₜ'β + u`. -/
noncomputable def chamP (a : ℝ) (y : Bool) : ℝ := if y then sigmoid a else 1 - sigmoid a

/-- The joint probability of `(Y₁, Y₂)` for independent periods with indices `a₁`, `a₂`. -/
noncomputable def chamJoint (a₁ a₂ : ℝ) (y₁ y₂ : Bool) : ℝ := chamP a₁ y₁ * chamP a₂ y₂

/-- The conditional probability of `(Y₁, Y₂)` given `N = Y₁ + Y₂ = y₁ + y₂`. -/
noncomputable def chamCond (a₁ a₂ : ℝ) (y₁ y₂ : Bool) : ℝ :=
  chamJoint a₁ a₂ y₁ y₂ / ∑ p ∈ (Finset.univ : Finset (Bool × Bool)).filter
    (fun p => p.1.toNat + p.2.toNat = y₁.toNat + y₂.toNat), chamJoint a₁ a₂ p.1 p.2

/-- `P[Y = y] > 0`. -/
theorem panel_chamP_pos (a : ℝ) (y : Bool) : 0 < chamP a y := by
  unfold chamP
  split_ifs
  · exact sigmoid_pos a
  · linarith [sigmoid_lt_one a]

/-- **Hansen, §25.13**, p. 824: the logit choice probabilities
`P[Yᵢₜ = 0] = exp(−X'β − u)/(1 + exp(−X'β − u))`, `P[Yᵢₜ = 1] = 1/(1 + exp(−X'β − u))`, and
their ratio `P[Yᵢₜ = 0]/P[Yᵢₜ = 1] = exp(−X'β − u)`. -/
theorem panel_choice (a : ℝ) :
    chamP a false = exp (-a) / (1 + exp (-a)) ∧ chamP a true = 1 / (1 + exp (-a)) ∧
      chamP a false / chamP a true = exp (-a) := by
  have h := exp_pos (-a)
  have h1 : chamP a false = exp (-a) / (1 + exp (-a)) := by
    simp only [chamP, Bool.false_eq_true, ↓reduceIte, sigmoid_def]
    field_simp
    ring
  have h2 : chamP a true = 1 / (1 + exp (-a)) := by
    simp only [chamP, ↓reduceIte, sigmoid_def, one_div]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp

/-- **Hansen, §25.13**, p. 824: the odds ratio
`P[Y₁ = 0]P[Y₂ = 1]/(P[Y₁ = 1]P[Y₂ = 0]) = exp(−X₁'β − u)/exp(−X₂'β − u) = exp((X₂ − X₁)'β)`
does not depend on the fixed effect `u`. -/
theorem panel_odds_ratio {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true /
        (chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false) =
      exp ((x₂ - x₁) ⬝ᵥ β) := by
  have r1 := (panel_choice (x₁ ⬝ᵥ β + u)).2.2
  have r2 := (panel_choice (x₂ ⬝ᵥ β + u)).2.2
  have p1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) true
  have p2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) false
  have q2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) true
  have e : chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true /
      (chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false) =
      (chamP (x₁ ⬝ᵥ β + u) false / chamP (x₁ ⬝ᵥ β + u) true) /
        (chamP (x₂ ⬝ᵥ β + u) false / chamP (x₂ ⬝ᵥ β + u) true) := by
    field_simp
  rw [e, r1, r2, ← exp_sub, sub_dotProduct]
  congr 1
  ring

/-- The pairs with `N = 1`. -/
theorem panel_filter_one :
    (Finset.univ : Finset (Bool × Bool)).filter (fun p => p.1.toNat + p.2.toNat = 1) =
      {(true, false), (false, true)} := by decide

/-- **Hansen, §25.13**, p. 825: `P[Y₁ = 1 | N = 1] = P[Y₁ = 1]P[Y₂ = 0]/(P[Y₁ = 1]P[Y₂ = 0] +
P[Y₁ = 0]P[Y₂ = 1]) = 1/(1 + exp(ΔX'β)) = 1 − Λ(ΔX'β)`, and similarly
`P[Y₁ = 0 | N = 1] = Λ(ΔX'β)`, `ΔX = X₂ − X₁`; neither depends on `u`. -/
theorem panel_cond_one {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) :
    chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) true false =
        1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) ∧
      1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) = 1 - sigmoid ((x₂ - x₁) ⬝ᵥ β) ∧
      chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) false true = sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
  have hodds := panel_odds_ratio x₁ x₂ β u
  have p1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) true
  have p2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) false
  have q1 := panel_chamP_pos (x₁ ⬝ᵥ β + u) false
  have q2 := panel_chamP_pos (x₂ ⬝ᵥ β + u) true
  have hden : ∀ y₁ y₂ : Bool, y₁.toNat + y₂.toNat = 1 →
      ∑ p ∈ (Finset.univ : Finset (Bool × Bool)).filter
        (fun p => p.1.toNat + p.2.toNat = y₁.toNat + y₂.toNat),
          chamJoint (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) p.1 p.2 =
        chamP (x₁ ⬝ᵥ β + u) true * chamP (x₂ ⬝ᵥ β + u) false +
          chamP (x₁ ⬝ᵥ β + u) false * chamP (x₂ ⬝ᵥ β + u) true := by
    intro y₁ y₂ h
    rw [h, panel_filter_one, Finset.sum_pair (by decide)]
    rfl
  have hc1 : chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) true false =
      1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) := by
    rw [chamCond, hden true false (by decide), ← hodds]
    simp only [chamJoint]
    field_simp
  have hc0 : chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) false true = sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
    rw [chamCond, hden false true (by decide), eq_8_1_2, ← hodds]
    simp only [chamJoint]
    field_simp
  have hl : 1 / (1 + exp ((x₂ - x₁) ⬝ᵥ β)) = 1 - sigmoid ((x₂ - x₁) ⬝ᵥ β) := by
    rw [← sigmoid_neg, sigmoid_def, neg_neg, one_div]
  exact ⟨hc1, hl, hc0⟩

/-- **Hansen, §25.13**, p. 824, corrected: when `Nᵢ = 0` both choices are `0`, so
`P[Yᵢ₁ = 0, Yᵢ₂ = 0 | Nᵢ = 0] = 1` (hence `P[Yᵢₜ = 0 | Nᵢ = 0] = 1`), for all `β` and `u`. -/
theorem panel_cond_zero (a₁ a₂ : ℝ) : chamCond a₁ a₂ false false = 1 := by
  have hf : (Finset.univ : Finset (Bool × Bool)).filter
      (fun p => p.1.toNat + p.2.toNat = (false.toNat + false.toNat)) = {(false, false)} := by
    decide
  rw [chamCond, hf, Finset.sum_singleton]
  exact div_self (mul_pos (panel_chamP_pos _ _) (panel_chamP_pos _ _)).ne'

/-- **Printed error**, Hansen, §25.13, p. 824: "`P[Yᵢₜ = 0 | Nᵢ = 0] = 0`" is false; the
conditional probability is `1` (`panel_cond_zero`). -/
theorem panel_cond_zero_printed_false (a₁ a₂ : ℝ) : chamCond a₁ a₂ false false ≠ 0 := by
  rw [panel_cond_zero]
  exact one_ne_zero

/-- **Hansen, §25.13**, p. 824: when `Nᵢ = 2`, `P[Yᵢ₁ = 1, Yᵢ₂ = 1 | Nᵢ = 2] = 1`. -/
theorem panel_cond_two (a₁ a₂ : ℝ) : chamCond a₁ a₂ true true = 1 := by
  have hf : (Finset.univ : Finset (Bool × Bool)).filter
      (fun p => p.1.toNat + p.2.toNat = (true.toNat + true.toNat)) = {(true, true)} := by
    decide
  rw [chamCond, hf, Finset.sum_singleton]
  exact div_self (mul_pos (panel_chamP_pos _ _) (panel_chamP_pos _ _)).ne'

/-- **Hansen, §25.13**, p. 825: for a switcher (`N = 1`) the log conditional probability of the
observed `(Y₁, Y₂)` is `(1 − Y₁)Y₂ log Λ(ΔX'β) + Y₁(1 − Y₂) log(1 − Λ(ΔX'β))`, whatever the
fixed effect `u`. -/
theorem panel_loglik_term {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (u : ℝ) (y₁ y₂ : Bool)
    (hN : y₁.toNat + y₂.toNat = 1) :
    Real.log (chamCond (x₁ ⬝ᵥ β + u) (x₂ ⬝ᵥ β + u) y₁ y₂) =
      (1 - (y₁.toNat : ℝ)) * y₂.toNat * Real.log (sigmoid ((x₂ - x₁) ⬝ᵥ β)) +
        y₁.toNat * (1 - (y₂.toNat : ℝ)) * Real.log (1 - sigmoid ((x₂ - x₁) ⬝ᵥ β)) := by
  obtain ⟨h1, h2, h3⟩ := panel_cond_one x₁ x₂ β u
  cases y₁ <;> cases y₂
  · simp at hN
  · simp [h3]
  · rw [h1, h2]
    simp
  · simp at hN

/-- **Hansen, §25.13**, p. 825: Chamberlain's conditional log likelihood. Summing the log
conditional probabilities over the switchers (`Nᵢ = 1`; non-switchers have conditional
probability one and are dropped),
`Σᵢ 1{Nᵢ = 1} log P[Yᵢ₁, Yᵢ₂ | Nᵢ] = Σᵢ 1{Nᵢ = 1}[(1 − Yᵢ₁)Yᵢ₂ log Λ(ΔXᵢ'β) +
Yᵢ₁(1 − Yᵢ₂) log(1 − Λ(ΔXᵢ'β))]`, which is free of the fixed effects `uᵢ`. -/
theorem panel_loglik {n k : ℕ} (x₁ x₂ : Fin n → Fin k → ℝ) (y₁ y₂ : Fin n → Bool)
    (u : Fin n → ℝ) (β : Fin k → ℝ) :
    ∑ i, (if (y₁ i).toNat + (y₂ i).toNat = 1 then
        Real.log (chamCond (x₁ i ⬝ᵥ β + u i) (x₂ i ⬝ᵥ β + u i) (y₁ i) (y₂ i)) else 0) =
      ∑ i, (if (y₁ i).toNat + (y₂ i).toNat = 1 then
        (1 - ((y₁ i).toNat : ℝ)) * (y₂ i).toNat * Real.log (sigmoid ((x₂ i - x₁ i) ⬝ᵥ β)) +
          (y₁ i).toNat * (1 - ((y₂ i).toNat : ℝ)) *
            Real.log (1 - sigmoid ((x₂ i - x₁ i) ⬝ᵥ β)) else 0) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact panel_loglik_term _ _ β (u i) _ _ h
  · rfl

/-- **Hansen, §25.13**, p. 825: "coefficients for time-invariant regressors are not
identified": if regressor `j` does not change over time (`ΔXᵢⱼ = 0`), the conditional
likelihood is the same at `β` and at `β + c eⱼ` for every `c`. -/
theorem panel_time_invariant {k : ℕ} (x₁ x₂ β : Fin k → ℝ) (j : Fin k) (hj : x₂ j = x₁ j)
    (c : ℝ) : (x₂ - x₁) ⬝ᵥ (β + c • Pi.single j 1) = (x₂ - x₁) ⬝ᵥ β := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_single, Pi.sub_apply, hj, sub_self,
    zero_mul, smul_zero, add_zero]

/-- **Hansen, §25.13**, p. 824: the transformation `ΔYᵢₜ` "does not eliminate `uᵢ`": with
`X₁'β = X₂'β = 0`, `P[ΔY = 1] = P[Y₂ = 1]P[Y₁ = 0] = Λ(u)(1 − Λ(u))` takes the value `1/4` at
`u = 0` and a different value at `u = 1`. -/
theorem panel_diff_not_free :
    chamP 0 true * chamP 0 false = 1 / 4 ∧ chamP 1 true * chamP 1 false ≠ 1 / 4 := by
  refine ⟨by simp only [chamP, ↓reduceIte, Bool.false_eq_true, sigmoid_zero]; norm_num, ?_⟩
  simp only [chamP, ↓reduceIte, Bool.false_eq_true]
  intro h
  have h1 : sigmoid 1 ≠ 1 / 2 := by
    rw [← inv_eq_one_div, ← sigmoid_zero]
    exact fun he => one_ne_zero (sigmoid_injective he)
  have : (sigmoid 1 - 1 / 2) ^ 2 = 0 := by nlinarith
  exact h1 (by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this])

end Hansen.BinaryChoice

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises (Hansen, §25.15, pp. 826–828)

The analytic exercises of Chapter 25. Exercises 25.15–25.19 are empirical (not formalised).

* 25.1 `exercise_25_1`: relabelling `Y ↦ 1 − Y` in a probit (any symmetric link) flips the sign
  of every coefficient: `ℓₙ^J(−β) = ℓₙ^E(β)`, so `β̂_J = −β̂_E`.
* 25.2 `exercise_25_2`, `exercise_25_2_thousand`: measuring a regressor in thousands of
  dollars multiplies its coefficient by 1000 (for any link, in particular logit).
* 25.3 `exercise_25_3` ((25.1), (25.2)); 25.4 `exercise_25_4` ((25.5)); 25.5 `exercise_25_5`;
  25.6 `exercise_25_6`; 25.7 `exercise_25_7_a`, `exercise_25_7_b`, `exercise_25_7_c`;
  25.8 `exercise_25_8_logit`, `exercise_25_8_probit` (in `Normality`);
  25.9 `exercise_25_9` (`Σ Xᵢ(Yᵢ − Λ(Xᵢ'β̂)) = 0`); 25.10 `exercise_25_10`
  (`Σ Zᵢλ(Zᵢ'β̂) = 0`); 25.11 `exercise_25_11`.
* 25.12 `exercise_25_12`: probit by NLLS — under `E[Y | X] = Φ(X'β₀)` the NLLS estimator over a
  compact set is consistent (Theorem 22.3 with envelope `1`; identification by F6 `eq_7_2_9` and
  Hayashi `review_7_2_4`).
* 25.13 `exercise_25_13` ((a) (25.16), (b) independence and law of `ε`, (c) the conditional law).
* 25.14 `exercise_25_14_a`–`exercise_25_14_d`, and the printed error
  `exercise_25_14_printed_false` (`Y = Y*1{Y* > 0}` is not binary; the binary choice outcome is
  `Y = 1{Y* > 0}`).
-/

namespace Hansen.BinaryChoice

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Hayashi.MaximumLikelihoodExamples Hayashi.ExtremumEstimators

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Exercises 25.1–25.2 -/

/-- Relabelled data `(1 − Y, X)`. -/
def exFlip {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) : Fin n → Bool × (Fin k → ℝ) :=
  fun i => (!(ws i).1, (ws i).2)

/-- **Hansen, Exercise 25.1**, p. 826: Jacob codes `Y = 1` for no purchase. For a symmetric link
(probit) his log likelihood at `−β` equals Emily's at `β` (`Z ↦ −Z`), so `β` maximises Emily's
likelihood iff `−β` maximises Jacob's: all estimated coefficients (slopes and intercept) change
sign, `β̂_J = −β̂_E`. -/
theorem exercise_25_1 {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    (β : Fin k → ℝ) :
    logLik G (exFlip ws) (-β) = logLik G ws β ∧
      (IsMaxOn (logLik G (exFlip ws)) univ (-β) ↔ IsMaxOn (logLik G ws) univ β) := by
  have key : ∀ b, logLik G (exFlip ws) (-b) = logLik G ws b := fun b => by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    simp only [exFlip, zOf]
    rcases Bool.eq_false_or_eq_true ((ws i).1) with hb | hb <;> simp [hb]
  refine ⟨key β, ⟨fun h => isMaxOn_iff.2 fun b _ => ?_, fun h => isMaxOn_iff.2 fun b _ => ?_⟩⟩
  · rw [← key b, ← key β]
    exact isMaxOn_iff.1 h (-b) (mem_univ _)
  · have := isMaxOn_iff.1 h (-b) (mem_univ _)
    rw [← key (-b), neg_neg, ← key β] at this
    exact this

/-- Data with regressor `l` rescaled by `d l ≠ 0`. -/
def exScale {n k : ℕ} (d : Fin k → ℝ) (ws : Fin n → Bool × (Fin k → ℝ)) :
    Fin n → Bool × (Fin k → ℝ) :=
  fun i => ((ws i).1, fun l => d l * (ws i).2 l)

/-- **Hansen, Exercise 25.2**, p. 827: rescaling regressor `l` by `d l ≠ 0` divides its
coefficient by `d l`: `ℓₙ'(β/d) = ℓₙ(β)` and `β` maximises the original likelihood iff `β/d`
maximises the rescaled one (any link, in particular logit). -/
theorem exercise_25_2 {n k : ℕ} (G : ℝ → ℝ) (ws : Fin n → Bool × (Fin k → ℝ))
    {d : Fin k → ℝ} (hd : ∀ l, d l ≠ 0) (β : Fin k → ℝ) :
    logLik G (exScale d ws) (fun l => β l / d l) = logLik G ws β ∧
      (IsMaxOn (logLik G (exScale d ws)) univ (fun l => β l / d l) ↔
        IsMaxOn (logLik G ws) univ β) := by
  have key : ∀ b : Fin k → ℝ, logLik G (exScale d ws) (fun l => b l / d l) = logLik G ws b :=
    fun b => by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp only [exScale, zOf]
      have e : ∀ x : Fin k → ℝ, (fun l => d l * x l) ⬝ᵥ (fun l => b l / d l) = x ⬝ᵥ b :=
        fun x => Finset.sum_congr rfl fun l _ => by field_simp [hd l]
      rcases Bool.eq_false_or_eq_true ((ws i).1) with hb | hb
      · simp only [hb, ↓reduceIte, e]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, neg_dotProduct, e]
  have hsurj : ∀ c : Fin k → ℝ, (fun l => c l * d l / d l) = c := fun c =>
    funext fun l => by field_simp [hd l]
  refine ⟨key β, ⟨fun h => isMaxOn_iff.2 fun b _ => ?_, fun h => isMaxOn_iff.2 fun c _ => ?_⟩⟩
  · rw [← key b, ← key β]
    exact isMaxOn_iff.1 h _ (mem_univ _)
  · have := isMaxOn_iff.1 h (fun l => c l * d l) (mem_univ _)
    rw [← key (fun l => c l * d l), hsurj, ← key β] at this
    exact this

/-- **Hansen, Exercise 25.2**, p. 827: Julie measures regressor `l` in thousands of dollars
(`x_l/1000`); her slope coefficient is `1000` times Jackson's. -/
theorem exercise_25_2_thousand {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) (l : Fin k)
    (β : Fin k → ℝ) :
    (fun m => β m / Function.update (fun _ => (1 : ℝ)) l (1 / 1000) m) l = 1000 * β l ∧
      (IsMaxOn (logLik Real.sigmoid (exScale (Function.update (fun _ => 1) l (1 / 1000)) ws))
        univ (fun m => β m / Function.update (fun _ => (1 : ℝ)) l (1 / 1000) m) ↔
        IsMaxOn (logLik Real.sigmoid ws) univ β) := by
  refine ⟨by simp only [Function.update_self]; ring, (exercise_25_2 _ ws (fun m => ?_) β).2⟩
  by_cases h : m = l
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-! ### Exercises 25.3–25.7 -/

omit [MeasurableSpace Ω] in
/-- **Hansen, Exercise 25.3**, p. 827: show (25.1) and (25.2) (`eq_25_1`, `eq_25_2`). -/
theorem exercise_25_3 {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {Y : Ω → ℝ} (hYm : Measurable[m₀] Y) (hY : ∀ ω, Y ω = 0 ∨ Y ω = 1) :
    μ[Y - μ[Y | m] | m] =ᵐ[μ] 0 ∧
      condVar m (Y - μ[Y | m]) μ =ᵐ[μ] μ[Y | m] * (1 - μ[Y | m]) :=
  ⟨(eq_25_1 hm hYm hY).2.2.2, (eq_25_2 hm hYm hY).1⟩

/-- **Hansen, Exercise 25.4**, p. 827: `π(Y | X) = G(Z'β)` ((25.5), `eq_25_5`). -/
theorem exercise_25_4 {k : ℕ} {G : ℝ → ℝ} (hsym : ∀ u, G (-u) = 1 - G u)
    (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) : linkDensity G w β = G (zOf w ⬝ᵥ β) := by
  obtain ⟨h1, h2, h3⟩ := eq_25_5 hsym w.1 w.2 β
  rw [h1, h2, h3]

/-- **Hansen, Exercise 25.5**, p. 827 (`lik_logit_h`): (a) `Λ' = Λ(1 − Λ)`; (b) `(log Λ)' = 1 − Λ`;
(c) `−(log Λ)'' = Λ(1 − Λ)`; (d) `|H_logit| ≤ 1`. -/
theorem exercise_25_5 (x : ℝ) :
    HasDerivAt Real.sigmoid (Real.sigmoid x * (1 - Real.sigmoid x)) x ∧
      HasDerivAt (fun s => Real.log (Real.sigmoid s)) (1 - Real.sigmoid x) x ∧
      HasDerivAt (fun s => 1 - Real.sigmoid s) (-(Real.sigmoid x * (1 - Real.sigmoid x))) x ∧
      |Real.sigmoid x * (1 - Real.sigmoid x)| ≤ 1 :=
  ⟨(lik_logit_h x).1, (lik_logit_h x).2.1, (lik_logit_h x).2.2.1,
    (lik_logit_h x).2.2.2.2.2⟩

/-- **Hansen, Exercise 25.6**, p. 827 (`lik_probit_h`): (a) `(log Φ)' = λ = φ/Φ`;
(b) `−(log Φ)'' = λ(x + λ)`. -/
theorem exercise_25_6 (x : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (normPDF x / normCDF x) x ∧
      HasDerivAt (fun s => normPDF s / normCDF s) (-(millsLower x * (x + millsLower x))) x :=
  ⟨(lik_probit_h x).1, (lik_probit_h x).2.2.1⟩

/-- **Hansen, Exercise 25.7(a)**, p. 827: (25.6) and (25.7) (`eq_25_6`, `eq_25_7`). -/
theorem exercise_25_7_a {n k : ℕ} {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) (β : Fin k → ℝ) (j : Fin k) :
    HasFDerivAt (logLik G ws) (∑ i, h (zOf (ws i) ⬝ᵥ β) • logitL (zOf (ws i))) β ∧
      HasFDerivAt (fun b => ∑ i, h (zOf (ws i) ⬝ᵥ b) * zOf (ws i) j)
        (-∑ i, (H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j) • logitL (ws i).2) β :=
  ⟨eq_25_6 hh ws β, eq_25_7 hH ws β j⟩

/-- **Hansen, Exercise 25.7(b)**, p. 827: `H > 0` implies `Hₙ(β) > 0` globally in `β` (with
spanning regressors; `lik_hessian_quad`). -/
theorem exercise_25_7_b {n k : ℕ} {H : ℝ → ℝ} (hH : ∀ t, 0 < H t)
    (ws : Fin n → Bool × (Fin k → ℝ))
    (hspan : ∀ δ : Fin k → ℝ, δ ≠ 0 → ∃ i, (ws i).2 ⬝ᵥ δ ≠ 0) (β : Fin k → ℝ)
    {δ : Fin k → ℝ} (hδ : δ ≠ 0) :
    0 < ∑ j, δ j * ∑ i, H (zOf (ws i) ⬝ᵥ β) * (ws i).2 j * ((ws i).2 ⬝ᵥ δ) := by
  rw [(lik_hessian_quad H ws β δ).1]
  exact (lik_hessian_quad H ws β δ).2.2 hH (hspan δ hδ)

/-- **Hansen, Exercise 25.7(c)**, p. 827: `H ≥ 0` (in particular part (b)) implies that `ℓₙ(β)`
is globally concave (`lik_logG_concave`, `lik_logLik_concave`). -/
theorem exercise_25_7_c {n k : ℕ} {G h H : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t) (hH : ∀ t, HasDerivAt h (-H t) t)
    (hpos : ∀ t, 0 ≤ H t) (ws : Fin n → Bool × (Fin k → ℝ)) :
    ConcaveOn ℝ univ (logLik G ws) :=
  lik_logLik_concave (lik_logG_concave hh hH hpos) ws

/-! ### Exercises 25.9–25.11 -/

/-- The first-order condition at a maximiser of `ℓₙ` over `ℝᵏ`: `Σᵢ Zᵢh(Zᵢ'β̂) = 0`. -/
theorem ex_foc {n k : ℕ} {G h : ℝ → ℝ} (hh : ∀ t, HasDerivAt (fun s => Real.log (G s)) (h t) t)
    (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ} (hmax : IsMaxOn (logLik G ws) univ βh)
    (j : Fin k) : ∑ i, h (zOf (ws i) ⬝ᵥ βh) * zOf (ws i) j = 0 := by
  have h0 := (hmax.isLocalMax Filter.univ_mem).hasFDerivAt_eq_zero (eq_25_6 hh ws βh)
  have this : (∑ i, h (zOf (ws i) ⬝ᵥ βh) • logitL (zOf (ws i))) (Pi.single j 1) = 0 := by
    rw [h0]
    rfl
  rw [← lik_score_apply]
  exact this

/-- **Hansen, Exercise 25.9**, p. 827: the first-order condition of the logit MLE,
`Σᵢ Xᵢ(Yᵢ − Λ(Xᵢ'β̂_logit)) = 0`. -/
theorem exercise_25_9 {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ}
    (hmax : IsMaxOn (logLik Real.sigmoid ws) univ βh) (j : Fin k) :
    ∑ i, (ws i).2 j * (((ws i).1.toNat : ℝ) - Real.sigmoid ((ws i).2 ⬝ᵥ βh)) = 0 := by
  have h := ex_foc (fun t => (lik_logit_h t).2.1) ws hmax j
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_logit_score_z, logit_score]
  ring

/-- **Hansen, Exercise 25.10**, p. 827: the first-order condition of the probit MLE,
`Σᵢ Zᵢλ(Zᵢ'β̂_probit) = 0`. -/
theorem exercise_25_10 {n k : ℕ} (ws : Fin n → Bool × (Fin k → ℝ)) {βh : Fin k → ℝ}
    (hmax : IsMaxOn (logLik normCDF ws) univ βh) (j : Fin k) :
    ∑ i, zOf (ws i) j * millsLower (zOf (ws i) ⬝ᵥ βh) = 0 := by
  have h := ex_foc (fun t => (lik_probit_h t).1) ws hmax j
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Hansen, Exercise 25.11**, p. 827: (25.14), and its logit form `(Y − Λ(X'β))²`
(`eq_25_14`, `eq_25_14_logit`). -/
theorem exercise_25_11 {k : ℕ} (w : Bool × (Fin k → ℝ)) (β : Fin k → ℝ) :
    (HLogit (zOf w ⬝ᵥ β) / Real.sigmoid (zOf w ⬝ᵥ β)) ^ 2 =
        HLogit (w.2 ⬝ᵥ β) ^ 2 * (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 /
          (Real.sigmoid (w.2 ⬝ᵥ β) ^ 2 * (1 - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2) ∧
      hLogit (zOf w ⬝ᵥ β) ^ 2 = (w.1.toNat - Real.sigmoid (w.2 ⬝ᵥ β)) ^ 2 := by
  have h := eq_25_14 (G := Real.sigmoid) (g := HLogit) Real.sigmoid_neg pt_HLogit_neg
    Real.sigmoid_pos Real.sigmoid_lt_one w β
  exact ⟨h.1.trans h.2, (eq_25_14_logit w β).2.2⟩

/-! ### Exercise 25.12: probit by NLLS -/

/-- **Hansen, Exercise 25.12**, p. 827: "use NLLS to estimate a probit model". Under correct
specification `E[Y | X] = Φ(X'β₀)` with `E‖X‖² < ∞` and `E[XX']` nonsingular, the NLLS estimator
minimising `n⁻¹Σ(Yᵢ − Φ(Xᵢ'β))²` over a compact `B ∋ β₀` is consistent (Hansen's Theorem 22.3
with the envelope `1`; identification: F6 `eq_7_2_9`, Hayashi `review_7_2_4`). -/
theorem exercise_25_12 {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin k → ℝ)} (hW : RandomSample P W) {β₀ : Fin k → ℝ}
    (hcm : P[fun ω => (((W 0 ω).1).toNat : ℝ) | MeasurableSpace.comap (fun ω => (W 0 ω).2)
      inferInstance] =ᵐ[P] fun ω => normCDF ((W 0 ω).2 ⬝ᵥ β₀))
    (hX : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0)
    {Θ : Set (Fin k → ℝ)} (hΘ : IsCompact Θ) (hβ₀ : β₀ ∈ Θ) {θh : ℕ → Ω → (Fin k → ℝ)}
    (hθh : IsMEstimatorMin
      (mObjective (fun w β => ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ β)) ^ 2) W) Θ θh) :
    TendstoInMeasure P θh atTop (fun _ => β₀) := by
  have hW0 := hW.measurable 0
  have hx : Measurable fun ω => (W 0 ω).2 := measurable_snd.comp hW0
  have hy : Measurable fun ω => (((W 0 ω).1).toNat : ℝ) :=
    (measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp (measurable_fst.comp hW0)
  have hφm : ∀ θ : Fin k → ℝ, Measurable fun z : Fin k → ℝ => normCDF (z ⬝ᵥ θ) := fun θ =>
    (ncdf_continuous.comp (continuous_id.dotProduct continuous_const)).measurable
  have hbound : ∀ (b : Bool) (v : ℝ), |(b.toNat : ℝ) - normCDF v| ≤ 1 := fun b v => by
    have h0 := ncdf_pos v
    have h1 := ncdf_lt_one v
    rw [abs_le]
    cases b <;> simp <;> constructor <;> linarith
  have hyL : MemLp (fun ω => (((W 0 ω).1).toNat : ℝ)) 2 P :=
    MemLp.of_bound hy.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      cases (W 0 ω).1 <;> simp)
  have hφL : ∀ θ : Fin k → ℝ, MemLp (fun ω => normCDF ((W 0 ω).2 ⬝ᵥ θ)) 2 P := fun θ =>
    MemLp.of_bound ((hφm θ).comp hx).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (ncdf_pos _)]
      exact (ncdf_lt_one _).le)
  refine Hansen.MEstimators.theorem_22_3 hW
    (ρ := fun w β => ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ β)) ^ 2) (G := fun _ => 1)
    (ae_of_all _ fun w => ((continuous_const.sub (ncdf_continuous.comp
      (continuous_const.dotProduct continuous_id))).pow 2).continuousOn)
    (integrable_const 1) (fun w θ _ => ?_) hΘ
    (fun θ _ => (((measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp
      measurable_fst).sub ((hφm θ).comp measurable_snd)).pow_const 2)
    ⟨hβ₀, fun θ _ hne => ?_⟩ hθh
  · rw [abs_of_nonneg (sq_nonneg _)]
    have := hbound w.1 (w.2 ⬝ᵥ θ)
    nlinarith [abs_nonneg ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ θ)),
      sq_abs ((w.1.toNat : ℝ) - normCDF (w.2 ⬝ᵥ θ))]
  · exact (eq_7_2_9 (y := fun ω => (((W 0 ω).1).toNat : ℝ)) (φ := fun z θ => normCDF (z ⬝ᵥ θ))
      hx (hφm β₀) (hφm θ) hcm hyL (hφL β₀) (hφL θ)).1 (review_7_2_4 hX hdet hne)

/-! ### Exercises 25.13–25.14 -/

/-- **Hansen, Exercise 25.13**, p. 827: (a) (25.16) (`eq_25_16`); (b) `ε = e₁ − ρe₂` is
independent of `e₂` and of `Y₂` (`ivp_decomp`); (c) the conditional distribution of `Y₁*`
given `Y₂` is `N(μ(θ), σ_ε²)` (`ivp_condDistrib`). -/
theorem exercise_25_13 {P : Measure Ω} [IsProbabilityMeasure P] {kx kz : ℕ} {e₁ e₂ : Ω → ℝ}
    (hm₁' : Measurable e₁) (hm₂' : Measurable e₂)
    (hJ : HasGaussianLaw (fun ω => (e₂ ω, e₁ ω)) P) (hv : Var[e₂; P] ≠ 0) (hm₁ : P[e₁] = 0)
    (hm₂ : P[e₂] = 0) (hv₁ : Var[e₁; P] = 1) (β₁ : Fin kx → ℝ) (β₂ : ℝ) (γ₁ : Fin kx → ℝ)
    (γ₂ : Fin kz → ℝ) (x : Fin kx → ℝ) (z : Fin kz → ℝ) :
    (∀ ω, x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω =
      ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) z +
        (e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω)) ∧
    IndepFun (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω)
      (fun ω => e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) P ∧
    ∀ᵐ y ∂(P.map fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω),
      condDistrib (fun ω => x ⬝ᵥ β₁ + (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) * β₂ + e₁ ω)
        (fun ω => x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) P y =
      gaussianReal (ivMu β₁ β₂ (cov[e₁, e₂; P] / Var[e₂; P]) γ₁ γ₂ x y z)
        (1 - cov[e₁, e₂; P] ^ 2 / Var[e₂; P]).toNNReal :=
  ⟨fun ω => eq_25_16 (y₂ := x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂ + e₂ ω) (e₁ := e₁ ω) (e₂ := e₂ ω)
      (ε := e₁ ω - cov[e₁, e₂; P] / Var[e₂; P] * e₂ ω) β₁ β₂ _ γ₁ γ₂ x z rfl rfl (by ring),
    (ivp_decomp hJ hv hm₁ hm₂ hv₁ (x ⬝ᵥ γ₁ + z ⬝ᵥ γ₂)).2.2.1,
    ivp_condDistrib hm₁' hm₂' hJ hv hm₁ hm₂ hv₁ β₁ β₂ γ₁ γ₂ x z⟩

/-- **Hansen, Exercise 25.14(a)**, p. 828: in `Y* = m(X) + e`, `e | X ~ N(0, σ²(X))`,
`Y = 1{Y* > 0}`, the response probability is `P(x) = P[N(m(x), σ²(x)) > 0] = Φ(m(x)/σ(x))`. -/
theorem exercise_25_14_a {X : Type*} (mf σ : X → ℝ) (hσ : ∀ x, 0 < σ x) (x : X) :
    (gaussianReal (mf x) (σ x ^ 2).toNNReal).real (Set.Ioi 0) = normCDF (mf x / σ x) :=
  ivp_gauss_pos (mf x) (hσ x) (Real.coe_toNNReal _ (sq_nonneg _))

/-- **Hansen, Exercise 25.14(b)**, p. 828: `m(x)` and `σ²(x)` are not both identified:
`(cm, cσ)` gives the same response probability as `(m, σ)` for every `c > 0`. -/
theorem exercise_25_14_b {X : Type*} (mf σ : X → ℝ) {c : ℝ} (hc : 0 < c)
    (x : X) : normCDF (c * mf x / (c * σ x)) = normCDF (mf x / σ x) := by
  rw [mul_div_mul_left _ _ hc.ne']

/-- **Hansen, Exercise 25.14(c)**, p. 828: the normalisation `σ(x) ≡ 1` achieves identification:
`Φ(m₁(x)) = Φ(m₂(x))` for all `x` forces `m₁ = m₂`. -/
theorem exercise_25_14_c {X : Type*} {m₁ m₂ : X → ℝ}
    (h : ∀ x, normCDF (m₁ x / 1) = normCDF (m₂ x / 1)) : m₁ = m₂ :=
  funext fun x => by simpa using ncdf_strictMono.injective (h x)

/-- **Hansen, Exercise 25.14(d)**, p. 828: "allowing for heteroskedasticity" is not meaningful:
every heteroskedastic model `(m, σ)` is observationally equivalent to the homoskedastic model
`(m/σ, 1)`. -/
theorem exercise_25_14_d {X : Type*} (mf σ : X → ℝ) (x : X) :
    normCDF ((mf x / σ x) / 1) = normCDF (mf x / σ x) := by
  rw [div_one]

/-- **Printed error**, Hansen, Exercise 25.14, p. 828: the outcome is printed
`Y = Y*1{Y* > 0}` (a censored outcome), which is not binary: `Y* = 2` gives `Y = 2`. The binary
choice model has `Y = 1{Y* > 0}`, as in §25.4. -/
theorem exercise_25_14_printed_false :
    ∃ ys : ℝ, ys * (if 0 < ys then 1 else 0) ≠ 0 ∧ ys * (if 0 < ys then 1 else 0) ≠ 1 :=
  ⟨2, by norm_num, by norm_num⟩

end Hansen.BinaryChoice

set_option linter.style.longLine false
#print axioms Hansen.BinaryChoice.models_binary_sq
#print axioms Hansen.BinaryChoice.models_binary_memLp
#print axioms Hansen.BinaryChoice.eq_25_1
#print axioms Hansen.BinaryChoice.eq_25_2
#print axioms Hansen.BinaryChoice.models_lpm_marginal
#print axioms Hansen.BinaryChoice.models_lpm_unbounded
#print axioms Hansen.BinaryChoice.models_index_marginal
#print axioms Hansen.BinaryChoice.models_index_bounds
#print axioms Hansen.BinaryChoice.models_symm
#print axioms Hansen.BinaryChoice.models_logit_def
#print axioms Hansen.BinaryChoice.latent_index
#print axioms Hansen.BinaryChoice.latent_response
#print axioms Hansen.BinaryChoice.latent_scale
#print axioms Hansen.BinaryChoice.latent_scale_not_identified
#print axioms Hansen.BinaryChoice.latent_identified
#print axioms Hansen.BinaryChoice.eq_25_4
#print axioms Hansen.BinaryChoice.eq_25_4_not_identified
#print axioms Hansen.BinaryChoice.latent_normal_wlog
#print axioms Hansen.BinaryChoice.latent_logistic_scale
#print axioms Hansen.BinaryChoice.latent_normal_instance
#print axioms Hansen.BinaryChoice.zOf
#print axioms Hansen.BinaryChoice.linkDensity
#print axioms Hansen.BinaryChoice.logLik
#print axioms Hansen.BinaryChoice.lik_zOf_dot
#print axioms Hansen.BinaryChoice.lik_zOf_mul
#print axioms Hansen.BinaryChoice.lik_zOf_sq
#print axioms Hansen.BinaryChoice.eq_25_5
#print axioms Hansen.BinaryChoice.lik_logLik_eq
#print axioms Hansen.BinaryChoice.lik_logit_density
#print axioms Hansen.BinaryChoice.lik_probit_density
#print axioms Hansen.BinaryChoice.lik_logitM_eq
#print axioms Hansen.BinaryChoice.lik_probitM_eq
#print axioms Hansen.BinaryChoice.hLogit
#print axioms Hansen.BinaryChoice.HLogit
#print axioms Hansen.BinaryChoice.HProbit
#print axioms Hansen.BinaryChoice.lik_logit_h
#print axioms Hansen.BinaryChoice.lik_probit_h
#print axioms Hansen.BinaryChoice.lik_logconcave_cdf
#print axioms Hansen.BinaryChoice.lik_normal_logconcave
#print axioms Hansen.BinaryChoice.lik_footnote_4
#print axioms Hansen.BinaryChoice.lik_footnote_4_printed_false
#print axioms Hansen.BinaryChoice.lik_probit_logconcave
#print axioms Hansen.BinaryChoice.eq_25_6
#print axioms Hansen.BinaryChoice.lik_score_apply
#print axioms Hansen.BinaryChoice.eq_25_7
#print axioms Hansen.BinaryChoice.lik_hessian_quad
#print axioms Hansen.BinaryChoice.lik_logG_concave
#print axioms Hansen.BinaryChoice.lik_logG_strictConcave
#print axioms Hansen.BinaryChoice.lik_logLik_concave
#print axioms Hansen.BinaryChoice.lik_logLik_mid
#print axioms Hansen.BinaryChoice.lik_mle_unique
#print axioms Hansen.BinaryChoice.lik_logit_concave
#print axioms Hansen.BinaryChoice.lik_probit_concave
#print axioms Hansen.BinaryChoice.popLik
#print axioms Hansen.BinaryChoice.qMat
#print axioms Hansen.BinaryChoice.pt_link_measurable
#print axioms Hansen.BinaryChoice.pt_link_density
#print axioms Hansen.BinaryChoice.pt_log_link
#print axioms Hansen.BinaryChoice.eq_25_8
#print axioms Hansen.BinaryChoice.eq_25_8_logit
#print axioms Hansen.BinaryChoice.eq_25_8_probit
#print axioms Hansen.BinaryChoice.pt_concave
#print axioms Hansen.BinaryChoice.pt_Q_quad
#print axioms Hansen.BinaryChoice.pt_ident_of_Q
#print axioms Hansen.BinaryChoice.eq_25_9
#print axioms Hansen.BinaryChoice.eq_25_9_Q
#print axioms Hansen.BinaryChoice.pt_HLogit_neg
#print axioms Hansen.BinaryChoice.eq_25_10
#print axioms Hansen.BinaryChoice.eq_25_11
#print axioms Hansen.BinaryChoice.pt_HProbit_not_symm
#print axioms Hansen.BinaryChoice.asy_abs_dot_le
#print axioms Hansen.BinaryChoice.asy_abs_zOf_dot
#print axioms Hansen.BinaryChoice.asy_min_of_max
#print axioms Hansen.BinaryChoice.asy_logitM_continuous
#print axioms Hansen.BinaryChoice.asy_probitM_continuous
#print axioms Hansen.BinaryChoice.asy_logit_strictConcave
#print axioms Hansen.BinaryChoice.proof_25_1_bound
#print axioms Hansen.BinaryChoice.asy_logit_integrable
#print axioms Hansen.BinaryChoice.theorem_25_1_ident
#print axioms Hansen.BinaryChoice.theorem_25_1
#print axioms Hansen.BinaryChoice.eq_25_17
#print axioms Hansen.BinaryChoice.proof_25_2_bound
#print axioms Hansen.BinaryChoice.theorem_25_2_ident
#print axioms Hansen.BinaryChoice.theorem_25_2
#print axioms Hansen.BinaryChoice.asyP
#print axioms Hansen.BinaryChoice.asyW
#print axioms Hansen.BinaryChoice.asy_randomSample
#print axioms Hansen.BinaryChoice.asy_coin_cond
#print axioms Hansen.BinaryChoice.asy_coin_Q
#print axioms Hansen.BinaryChoice.asy_coin_estimator
#print axioms Hansen.BinaryChoice.theorem_25_1_instance
#print axioms Hansen.BinaryChoice.theorem_25_2_instance
#print axioms Hansen.BinaryChoice.omegaMat
#print axioms Hansen.BinaryChoice.eq_25_14
#print axioms Hansen.BinaryChoice.eq_25_14_logit
#print axioms Hansen.BinaryChoice.eq_25_14_probit
#print axioms Hansen.BinaryChoice.eq_25_12
#print axioms Hansen.BinaryChoice.eq_25_13
#print axioms Hansen.BinaryChoice.var_probScore_eq
#print axioms Hansen.BinaryChoice.var_probHess_eq
#print axioms Hansen.BinaryChoice.eq_25_15
#print axioms Hansen.BinaryChoice.var_logit_correct_spec
#print axioms Hansen.BinaryChoice.var_sandwich_eq
#print axioms Hansen.BinaryChoice.qHat
#print axioms Hansen.BinaryChoice.omegaHat
#print axioms Hansen.BinaryChoice.vHat
#print axioms Hansen.BinaryChoice.var_qHat_logit
#print axioms Hansen.BinaryChoice.var_omegaHat_logit
#print axioms Hansen.BinaryChoice.var_qHat_probit
#print axioms Hansen.BinaryChoice.var_qHat0_probit
#print axioms Hansen.BinaryChoice.var_hat_quad
#print axioms Hansen.BinaryChoice.var_qHat_psd
#print axioms Hansen.BinaryChoice.var_omegaHat_psd
#print axioms Hansen.BinaryChoice.proof_25_3_bound
#print axioms Hansen.BinaryChoice.proof_25_4_bound
#print axioms Hansen.BinaryChoice.proof_25_4_moment
#print axioms Hansen.BinaryChoice.proof_25_4_printed_false
#print axioms Hansen.BinaryChoice.norm_logitL_eq_sum
#print axioms Hansen.BinaryChoice.norm_logitL_continuous
#print axioms Hansen.BinaryChoice.norm_logitL_le
#print axioms Hansen.BinaryChoice.norm_zOf_dot_measurable
#print axioms Hansen.BinaryChoice.norm_ball_le
#print axioms Hansen.BinaryChoice.norm_HLogit_continuous
#print axioms Hansen.BinaryChoice.norm_HProbit_continuous
#print axioms Hansen.BinaryChoice.norm_logit_negjac
#print axioms Hansen.BinaryChoice.norm_logit_score_mul
#print axioms Hansen.BinaryChoice.norm_logit_score_z
#print axioms Hansen.BinaryChoice.norm_logitDm_aesm
#print axioms Hansen.BinaryChoice.theorem_25_3
#print axioms Hansen.BinaryChoice.probDm
#print axioms Hansen.BinaryChoice.probD2
#print axioms Hansen.BinaryChoice.norm_prob_hasFDerivAt
#print axioms Hansen.BinaryChoice.norm_prob_score
#print axioms Hansen.BinaryChoice.norm_prob_hasFDerivAt2
#print axioms Hansen.BinaryChoice.norm_prob_negjac
#print axioms Hansen.BinaryChoice.norm_prob_score_mul
#print axioms Hansen.BinaryChoice.norm_probScore_abs_le
#print axioms Hansen.BinaryChoice.norm_probScore_measurable
#print axioms Hansen.BinaryChoice.theorem_25_4
#print axioms Hansen.BinaryChoice.exercise_25_8_logit
#print axioms Hansen.BinaryChoice.exercise_25_8_probit
#print axioms Hansen.BinaryChoice.theorem_25_3_instance
#print axioms Hansen.BinaryChoice.theorem_25_4_instance
#print axioms Hansen.BinaryChoice.me_delta_eq
#print axioms Hansen.BinaryChoice.me_ame
#print axioms Hansen.BinaryChoice.me_ame_hat
#print axioms Hansen.BinaryChoice.me_poly
#print axioms Hansen.BinaryChoice.meCoord
#print axioms Hansen.BinaryChoice.meDeriv
#print axioms Hansen.BinaryChoice.me_jacobian
#print axioms Hansen.BinaryChoice.me_consistent
#print axioms Hansen.BinaryChoice.meD
#print axioms Hansen.BinaryChoice.me_delta
#print axioms Hansen.BinaryChoice.ivp_decomp
#print axioms Hansen.BinaryChoice.ivMu
#print axioms Hansen.BinaryChoice.eq_25_16
#print axioms Hansen.BinaryChoice.ivp_condDistrib
#print axioms Hansen.BinaryChoice.ivp_gauss_pos
#print axioms Hansen.BinaryChoice.ivp_prob
#print axioms Hansen.BinaryChoice.ivp_density
#print axioms Hansen.BinaryChoice.ivp_loglik
#print axioms Hansen.BinaryChoice.ivIndex
#print axioms Hansen.BinaryChoice.ivp_not_identified
#print axioms Hansen.BinaryChoice.ivp_sigma_eps
#print axioms Hansen.BinaryChoice.ivp_ratio_inj
#print axioms Hansen.BinaryChoice.ivp_identified
#print axioms Hansen.BinaryChoice.chamP
#print axioms Hansen.BinaryChoice.chamJoint
#print axioms Hansen.BinaryChoice.chamCond
#print axioms Hansen.BinaryChoice.panel_chamP_pos
#print axioms Hansen.BinaryChoice.panel_choice
#print axioms Hansen.BinaryChoice.panel_odds_ratio
#print axioms Hansen.BinaryChoice.panel_filter_one
#print axioms Hansen.BinaryChoice.panel_cond_one
#print axioms Hansen.BinaryChoice.panel_cond_zero
#print axioms Hansen.BinaryChoice.panel_cond_zero_printed_false
#print axioms Hansen.BinaryChoice.panel_cond_two
#print axioms Hansen.BinaryChoice.panel_loglik_term
#print axioms Hansen.BinaryChoice.panel_loglik
#print axioms Hansen.BinaryChoice.panel_time_invariant
#print axioms Hansen.BinaryChoice.panel_diff_not_free
#print axioms Hansen.BinaryChoice.exFlip
#print axioms Hansen.BinaryChoice.exercise_25_1
#print axioms Hansen.BinaryChoice.exScale
#print axioms Hansen.BinaryChoice.exercise_25_2
#print axioms Hansen.BinaryChoice.exercise_25_2_thousand
#print axioms Hansen.BinaryChoice.exercise_25_3
#print axioms Hansen.BinaryChoice.exercise_25_4
#print axioms Hansen.BinaryChoice.exercise_25_5
#print axioms Hansen.BinaryChoice.exercise_25_6
#print axioms Hansen.BinaryChoice.exercise_25_7_a
#print axioms Hansen.BinaryChoice.exercise_25_7_b
#print axioms Hansen.BinaryChoice.exercise_25_7_c
#print axioms Hansen.BinaryChoice.ex_foc
#print axioms Hansen.BinaryChoice.exercise_25_9
#print axioms Hansen.BinaryChoice.exercise_25_10
#print axioms Hansen.BinaryChoice.exercise_25_11
#print axioms Hansen.BinaryChoice.exercise_25_12
#print axioms Hansen.BinaryChoice.exercise_25_13
#print axioms Hansen.BinaryChoice.exercise_25_14_a
#print axioms Hansen.BinaryChoice.exercise_25_14_b
#print axioms Hansen.BinaryChoice.exercise_25_14_c
#print axioms Hansen.BinaryChoice.exercise_25_14_d
#print axioms Hansen.BinaryChoice.exercise_25_14_printed_false
