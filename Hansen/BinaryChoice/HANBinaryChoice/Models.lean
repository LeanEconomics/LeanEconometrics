/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.CondVar
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Order.IntermediateValue
import EMFSamplingDistributions.NormalCdf
import HAYMaximumLikelihoodExamples.Logit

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
