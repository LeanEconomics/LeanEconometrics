/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Selection
import HANBinaryChoice.IVProbit
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import HAYMaximumLikelihoodExamples.Tobit

/-!
# Heckman's model (Hansen, §27.10, pp. 863–865)

`Y* = X'β + e`, `S* = Z'γ + u`, `S = 1{S* > 0}`, `Y = Y*` if `S = 1` (missing otherwise), with
`(e, u)` jointly normal, mean zero, `var e = σ²`, `var u = 1`, `cov(e, u) = σ₂₁`. The regressors
are held fixed at `(X, Z) = (x, z)`.

* `eq_27_7` (Exercise 27.8): `E[Y | X, Z, S = 1] = X'β + σ₂₁λ(Z'γ)` (`Selection`'s
  `sel_h1_normal`).
* `heck_selection_prob`: `P[S = 1 | x, z] = Φ(z'γ)` and `P[S = 0 | x, z] = 1 − Φ(z'γ)`. The text
  calls `P[S = 0 | x, z]` "the selection probability"; it is the non-selection probability
  (corrections).
* `heck_condDistrib`: the conditional law of `S*` given `Y* = y` is
  `N(z'γ + σ₂₁σ⁻²(y − x'β), 1 − σ₂₁²/σ²)` (F3 `gc_biv_indep`, `gc_biv_resid_law`,
  `gc_condDistrib_add`). The text prints the variance `1 − σ₂₁/σ²` (in the display, the joint
  density and the log likelihood); `heck_var_printed_false` refutes it (`e = 2u`: the true
  conditional variance is `0`, the printed one `1/2`) (corrections).
* `heck_joint`: the joint mixed density, corrected. The text's
  `f(y, S = 1 | x, z) = ∫₀^∞ f(s* | y)f(y) ds* = (1 − F(s* | y, x, z))f(y | x, z)` should read
  `(1 − F(0 | y, x, z))f(y | x, z)`: `P[Y* ∈ A, S = 1] = ∫_A (1 − F(0 | y))dN(x'β, σ²)(y)` with
  `1 − F(0 | y) = Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))` (`heck_cond_prob`; corrections).
* `heckDens`, `heckLogLik`, `heck_loglik`: the joint density and the log likelihood with the
  corrected variance.
* `heckit_moment`: the population moment of the second Heckit step: at the true `γ`,
  `E[S(Y − X'β − σ₂₁λ(Z'γ)) | X, Z] = 0`, so the regression of `Y` on `(X, λ(Z'γ))` in the
  selected sample identifies `(β, σ₂₁)`; `heckitW` is the generated regressor
  `(X', λ(Z'γ̂))'` of step 3.
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Econometrics.SamplingDistributions Hansen.BinaryChoice Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, (27.7)**, p. 864 (Exercise 27.8): in Heckman's model,
`E[Y | X = x, Z = z, S = 1] = x'β + σ₂₁λ(z'γ)`, `σ₂₁ = cov(e, u)`. -/
theorem eq_27_7 {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ) := by
  have hP := hJ.isProbabilityMeasure
  have hset : (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0 = u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hPA : P (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [hset, sel_cef hJ.snd.integrable hPA, ← sel_h1_normal hJ hu hum hem he0]
  rfl

/-- **Hansen, Exercise 27.8**, p. 868: show (27.7). -/
theorem exercise_27_8 {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|(fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ) :=
  eq_27_7 hJ hu hum hem he0 x β z γ

/-- **Hansen, §27.10**, p. 864, corrected wording: the selection probability is
`P[S = 1 | x, z] = P[z'γ + u > 0] = Φ(z'γ)`; the probability the text names,
`P[S = 0 | x, z] = 1 − Φ(z'γ)`, is the non-selection probability. -/
theorem heck_selection_prob {P : Measure Ω} [IsProbabilityMeasure P] {l : ℕ} {u : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (z γ : Fin l → ℝ) :
    P.real {ω | 0 < z ⬝ᵥ γ + u ω} = normCDF (z ⬝ᵥ γ) ∧
      P.real {ω | ¬ 0 < z ⬝ᵥ γ + u ω} = 1 - normCDF (z ⬝ᵥ γ) := by
  have hset : {ω | 0 < z ⬝ᵥ γ + u ω} = u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have h1 : P.real {ω | 0 < z ⬝ᵥ γ + u ω} = normCDF (z ⬝ᵥ γ) := by
    rw [hset, sel_propensity hu hum]
  refine ⟨h1, ?_⟩
  have hc : {ω | ¬ 0 < z ⬝ᵥ γ + u ω} = {ω | 0 < z ⬝ᵥ γ + u ω}ᶜ := rfl
  rw [hc, probReal_compl_eq_one_sub (by rw [hset]; exact hum measurableSet_Ioi), h1]

/-- **Hansen, §27.10**, p. 864, corrected: in Heckman's model the conditional law of
`S* = z'γ + u` given `Y* = x'β + e = y` is `N(z'γ + σ₂₁σ⁻²(y − x'β), 1 − σ₂₁²/σ²)` for almost
every `y` (`σ² = var e`, `σ₂₁ = cov(u, e)`, `var u = 1`). The text prints the variance
`1 − σ₂₁/σ²`. -/
theorem heck_condDistrib {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) :
    ∀ᵐ y ∂(P.map fun ω ↦ x ⬝ᵥ β + e ω),
      condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y =
        gaussianReal (z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β))
          (1 - cov[u, e; P] ^ 2 / Var[e; P]).toNNReal := by
  set ρ := cov[u, e; P] / Var[e; P]
  set Ys : Ω → ℝ := fun ω ↦ x ⬝ᵥ β + e ω with hYs
  set ε : Ω → ℝ := fun ω ↦ u ω - ρ * e ω with hε
  have hind : IndepFun e ε P := gc_biv_indep hJ hve
  have hlaw := gc_biv_resid_law hJ hve
  rw [he0, hu0, hvu, mul_zero, sub_zero, covariance_comm e u] at hlaw
  have hYsm : Measurable Ys := measurable_const.add hem
  have hεm : Measurable ε := hum.sub (measurable_const.mul hem)
  have hind' : IndepFun Ys ε P := hind.comp (measurable_const_add _) measurable_id
  have key := gc_condDistrib_add hYsm hεm hind' (f := fun y ↦ z ⬝ᵥ γ + ρ * (y - x ⬝ᵥ β))
    (by fun_prop)
  have e1 : (fun ω ↦ ε ω + (z ⬝ᵥ γ + ρ * (Ys ω - x ⬝ᵥ β))) = fun ω ↦ z ⬝ᵥ γ + u ω := by
    funext ω
    simp only [hε, hYs]
    ring
  rw [e1] at key
  filter_upwards [key] with y hy
  rw [hy, hlaw.map_eq, gaussianReal_map_add_const, zero_add]

/-- **Hansen, §27.10**, p. 864, corrected: `P[S = 1 | Y* = y] = 1 − F(0 | y, x, z)
= Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))` for almost every `y` (the text's
`1 − F(s* | y, x, z)` should read `1 − F(0 | y, x, z)`). -/
theorem heck_cond_prob {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    {sv : ℝ} (hs : 0 < sv) (hsv : sv ^ 2 = 1 - cov[u, e; P] ^ 2 / Var[e; P])
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) :
    ∀ᵐ y ∂(P.map fun ω ↦ x ⬝ᵥ β + e ω),
      (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y).real (Set.Ioi 0) =
          1 - cdf (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y) 0 ∧
        (condDistrib (fun ω ↦ z ⬝ᵥ γ + u ω) (fun ω ↦ x ⬝ᵥ β + e ω) P y).real (Set.Ioi 0) =
          normCDF ((z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β)) / sv) := by
  filter_upwards [heck_condDistrib hem hum hJ hve he0 hu0 hvu x β z γ] with y hy
  refine ⟨?_, ?_⟩
  · rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  · rw [hy]
    refine ivp_gauss_pos _ hs ?_
    rw [Real.coe_toNNReal _ (by rw [← hsv]; positivity), hsv]

/-- **Hansen, §27.10**, p. 864, the joint mixed density, corrected: for every Borel set `A`,
`P[Y* ∈ A, S = 1] = ∫_A Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²)) dN(x'β, σ²)(y)`, i.e.
`f(y, S = 1 | x, z) = (1 − F(0 | y, x, z))σ⁻¹φ((y − x'β)/σ)`. -/
theorem heck_joint {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hem : Measurable e) (hum : Measurable u) (hJ : HasGaussianLaw (fun ω ↦ (e ω, u ω)) P)
    (hve : Var[e; P] ≠ 0) (he0 : P[e] = 0) (hu0 : P[u] = 0) (hvu : Var[u; P] = 1)
    {sv : ℝ} (hs : 0 < sv) (hsv : sv ^ 2 = 1 - cov[u, e; P] ^ 2 / Var[e; P])
    (x β : Fin k → ℝ) (z γ : Fin l → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    P ((fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' A ∩ (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0) =
      ∫⁻ y in A, ENNReal.ofReal
        (normCDF ((z ⬝ᵥ γ + cov[u, e; P] / Var[e; P] * (y - x ⬝ᵥ β)) / sv))
        ∂(gaussianReal (x ⬝ᵥ β) (Var[e; P]).toNNReal) := by
  have hYsm : Measurable fun ω ↦ x ⬝ᵥ β + e ω := measurable_const.add hem
  have hSsm : Measurable fun ω ↦ z ⬝ᵥ γ + u ω := measurable_const.add hum
  have hlawY : P.map (fun ω ↦ x ⬝ᵥ β + e ω) = gaussianReal (x ⬝ᵥ β) (Var[e; P]).toNNReal := by
    have hG : HasGaussianLaw (fun ω ↦ x ⬝ᵥ β + e ω) P := by
      have h1 := hJ.fst.map_fun (ContinuousLinearMap.id ℝ ℝ)
      have h2 : HasLaw (fun t : ℝ ↦ x ⬝ᵥ β + t) (gaussianReal (x ⬝ᵥ β + P[e]) (Var[e; P]).toNNReal)
          (P.map e) := by
        refine ⟨(measurable_const_add _).aemeasurable, ?_⟩
        rw [hJ.fst.map_eq_gaussianReal, show (fun t : ℝ ↦ x ⬝ᵥ β + t) = (fun t ↦ t + x ⬝ᵥ β)
          from funext fun t ↦ add_comm _ _, gaussianReal_map_add_const, add_comm]
      exact (h2.comp ⟨hem.aemeasurable, rfl⟩).hasGaussianLaw
    rw [hG.map_eq_gaussianReal, integral_add (integrable_const _) hJ.fst.integrable,
      integral_const, probReal_univ, one_smul, he0, add_zero]
    congr 1
    rw [variance_const_add hem.aestronglyMeasurable]
  have hpre : (fun ω ↦ x ⬝ᵥ β + e ω) ⁻¹' A ∩ (fun ω ↦ z ⬝ᵥ γ + u ω) ⁻¹' Set.Ioi 0 =
      (fun ω ↦ (x ⬝ᵥ β + e ω, z ⬝ᵥ γ + u ω)) ⁻¹' (A ×ˢ Set.Ioi 0) := rfl
  rw [hpre, ← Measure.map_apply (hYsm.prodMk hSsm) (hA.prod measurableSet_Ioi),
    ← compProd_map_condDistrib hYsm.aemeasurable hSsm.aemeasurable,
    Measure.compProd_apply_prod hA measurableSet_Ioi, ← hlawY]
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [heck_cond_prob hem hum hJ hve he0 hu0 hvu hs hsv x β z γ] with y hy _
  rw [← hy.2, ofReal_measureReal]

/-- **Hansen, §27.10**, pp. 864–865, the printed conditional variance `1 − σ₂₁/σ²` is false.
Take `u ~ N(0, 1)` and `e = 2u` (so `σ² = 4`, `σ₂₁ = 2`, `x'β = z'γ = 0`): the conditional law of
`S* = u` given `Y* = e = y` is `N(y/2, 0)` (`heck_condDistrib`: `1 − σ₂₁²/σ² = 0`), not the
printed `N(y/2, 1 − σ₂₁/σ²) = N(y/2, 1/2)`. -/
theorem heck_var_printed_false :
    ¬ ∀ᵐ y ∂((gaussianReal 0 1).map fun ω : ℝ ↦ 2 * ω),
      condDistrib (fun ω : ℝ ↦ ω) (fun ω ↦ 2 * ω) (gaussianReal 0 1) y =
        gaussianReal (2 / 4 * y) (1 - 2 / 4 : ℝ).toNNReal := by
  intro hpr
  have hJ : HasGaussianLaw (fun ω : ℝ ↦ (2 * ω, ω)) (gaussianReal 0 1) := by
    have := (IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1)).map_fun
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
    simpa using this
  have hv1 : Var[fun ω : ℝ ↦ ω; gaussianReal 0 1] = 1 := by
    have := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    exact this
  have hve : Var[fun ω : ℝ ↦ 2 * ω; gaussianReal 0 1] = 4 := by
    rw [variance_const_mul, hv1]
    norm_num
  have hcov : cov[fun ω : ℝ ↦ ω, fun ω ↦ 2 * ω; gaussianReal 0 1] = 2 := by
    rw [covariance_const_mul_right, covariance_self (X := fun ω : ℝ ↦ ω) aemeasurable_id', hv1]
    norm_num
  have hm2 : (gaussianReal 0 1)[fun ω : ℝ ↦ 2 * ω] = 0 := by
    rw [integral_const_mul, integral_id_gaussianReal, mul_zero]
  have hm1 : (gaussianReal 0 1)[fun ω : ℝ ↦ ω] = 0 := integral_id_gaussianReal
  have h := heck_condDistrib (k := 0) (l := 0) (P := gaussianReal 0 1) (e := fun ω ↦ 2 * ω)
    (u := fun ω ↦ ω) (by fun_prop) measurable_id hJ (by rw [hve]; norm_num) hm2 hm1 hv1
    0 0 0 0
  simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, zero_add, sub_zero, hcov,
    hve] at h
  have hb : (ae ((gaussianReal 0 1).map fun ω : ℝ ↦ 2 * ω)).NeBot :=
    ae_neBot.2 (Measure.map_ne_zero_iff (by fun_prop : Measurable fun ω : ℝ ↦ 2 * ω).aemeasurable
      |>.2 (IsProbabilityMeasure.ne_zero _))
  obtain ⟨y, hy1, hy2⟩ := (h.and hpr).exists
  rw [hy1] at hy2
  have hvar := congrArg (fun μ ↦ Var[id; μ]) hy2
  simp only [variance_id_gaussianReal] at hvar
  norm_num at hvar

/-- **Hansen, §27.10**, p. 864, the joint mixed density of `(S, Y)` (corrected variance):
`f(s, y | x, z) = (1 − Φ(z'γ))^{1−s}[Φ((z'γ + σ₂₁σ⁻²(y − x'β))/√(1 − σ₂₁²/σ²))σ⁻¹φ((y − x'β)/σ)]^s`,
with `θ = (β, σ²)` and `s ∈ {false, true}`. -/
noncomputable def heckDens {k l : ℕ} (γ : Fin l → ℝ) (σ21 : ℝ) (s : Bool) (y : ℝ)
    (x : Fin k → ℝ) (z : Fin l → ℝ) (θ : (Fin k → ℝ) × ℝ) : ℝ :=
  if s then normCDF ((z ⬝ᵥ γ + σ21 / θ.2 * (y - x ⬝ᵥ θ.1)) / √(1 - σ21 ^ 2 / θ.2)) *
      ((√θ.2)⁻¹ * normPDF ((y - x ⬝ᵥ θ.1) / √θ.2))
  else 1 - normCDF (z ⬝ᵥ γ)

/-- **Hansen, §27.10**, p. 865, the log likelihood (corrected variance):
`ℓₙ = Σ_{Sᵢ=0} log(1 − Φ(Zᵢ'γ)) + Σ_{Sᵢ=1}[log Φ((Zᵢ'γ + σ₂₁σ⁻²(Yᵢ − Xᵢ'β))/√(1 − σ₂₁²/σ²))
− ½log(2πσ²) − (Yᵢ − Xᵢ'β)²/(2σ²)]`. -/
noncomputable def heckLogLik {k l : ℕ} (S : ℕ → Bool) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ)
    (Z : ℕ → Fin l → ℝ) (n : ℕ) (β : Fin k → ℝ) (γ : Fin l → ℝ) (σ2 σ21 : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range n).filter (fun i ↦ S i = false), Real.log (1 - normCDF (Z i ⬝ᵥ γ)) +
    ∑ i ∈ (Finset.range n).filter (fun i ↦ S i = true),
      (Real.log (normCDF ((Z i ⬝ᵥ γ + σ21 / σ2 * (Y i - X i ⬝ᵥ β)) / √(1 - σ21 ^ 2 / σ2))) -
        (1 / 2) * Real.log (2 * Real.pi * σ2) - (Y i - X i ⬝ᵥ β) ^ 2 / (2 * σ2))

/-- **Hansen, §27.10**, p. 865: the log likelihood is the sum of the log joint densities. -/
theorem heck_loglik {k l : ℕ} (S : ℕ → Bool) (Y : ℕ → ℝ) (X : ℕ → Fin k → ℝ)
    (Z : ℕ → Fin l → ℝ) (n : ℕ) (β : Fin k → ℝ) (γ : Fin l → ℝ) {σ2 : ℝ} (hσ : 0 < σ2)
    (σ21 : ℝ) :
    ∑ i ∈ Finset.range n, Real.log (heckDens γ σ21 (S i) (Y i) (X i) (Z i) (β, σ2)) =
      heckLogLik S Y X Z n β γ σ2 σ21 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ S i = false)]
  unfold heckLogLik
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [heckDens, (Finset.mem_filter.1 hi).2]
  · have hf : (Finset.range n).filter (fun i ↦ ¬ S i = false) =
        (Finset.range n).filter (fun i ↦ S i = true) := by
      ext i
      simp
    rw [hf]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hS : S i = true := (Finset.mem_filter.1 hi).2
    simp only [heckDens, hS, ↓reduceIte]
    rw [Real.log_mul (ncdf_pos _).ne' (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hσ))
      (ncdf_pdf_pos _)).ne', tobit_log_pdf (Y i, X i) (θ := (β, σ2)) hσ, nrLogF]
    simp only
    rw [Real.log_mul (by positivity) hσ.ne']
    ring

/-- **Hansen, §27.10**, p. 864, step 3: the generated regressor vector `(X', λ(Z'γ))'` of the
second Heckit step. -/
noncomputable def heckitW {k l : ℕ} (x : Fin k → ℝ) (z γ : Fin l → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc x (millsLower (z ⬝ᵥ γ))

/-- Hansen, p. 864: `(X', λ(Z'γ))'(β', σ₂₁)' = X'β + σ₂₁λ(Z'γ)`. -/
theorem heckitW_dot {k l : ℕ} (x β : Fin k → ℝ) (z γ : Fin l → ℝ) (σ21 : ℝ) :
    heckitW x z γ ⬝ᵥ Fin.snoc β σ21 = x ⬝ᵥ β + σ21 * millsLower (z ⬝ᵥ γ) := by
  simp only [heckitW, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **Hansen, §27.10**, p. 864, the population moment behind the two-step estimator: at the true
`γ`, `E[S(Y − (X', λ(Z'γ))(β', σ₂₁)') | X = x, Z = z] = 0` (with `S = 1{z'γ + u > 0}`), since
`E[Se] = σ₂₁φ(z'γ) = σ₂₁λ(z'γ)P[S = 1]`. So least squares of `Y` on `(X, λ(Z'γ))` in the selected
sample identifies `(β, σ₂₁)`. -/
theorem heckit_moment {P : Measure Ω} {k l : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, (u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))).indicator (fun ω ↦ x ⬝ᵥ β + e ω -
      heckitW x z γ ⬝ᵥ Fin.snoc β (cov[e, u; P])) ω ∂P = 0 := by
  have hP := hJ.isProbabilityMeasure
  set A := u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))
  have hA : MeasurableSet A := hum measurableSet_Ioi
  have hPA : P A ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  have hei : Integrable e P := hJ.snd.integrable
  simp only [heckitW_dot]
  have e1 : (fun ω ↦ x ⬝ᵥ β + e ω - (x ⬝ᵥ β + cov[e, u; P] * millsLower (z ⬝ᵥ γ))) =
      fun ω ↦ e ω - cov[e, u; P] * millsLower (z ⬝ᵥ γ) := by
    funext ω
    ring
  rw [e1, integral_indicator hA, integral_sub hei.integrableOn (integrable_const _).integrableOn,
    setIntegral_const]
  -- `∫_A e = P(A) E[e | A] = P(A) σ₂₁λ(z'γ)`
  have hcond := sel_h1_normal hJ hu hum hem he0 (z ⬝ᵥ γ)
  rw [selH1, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul] at hcond
  have hPr : P.real A ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.2 ⟨hPA, measure_ne_top P A⟩
  have hinv : (P A)⁻¹.toReal = (P.real A)⁻¹ := by rw [ENNReal.toReal_inv, measureReal_def]
  rw [hinv] at hcond
  field_simp at hcond
  rw [smul_eq_mul, hcond]
  ring

end Hansen.CensoringSelection
