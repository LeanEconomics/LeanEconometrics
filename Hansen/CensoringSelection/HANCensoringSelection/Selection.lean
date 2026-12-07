/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.Censoring
import EMFSamplingDistributions.GaussianConditioning
import Mathlib.Probability.Independence.Integration

/-!
# Sample selection bias and nonparametric selection (Hansen, §§27.9, 27.11, pp. 862–866)

Selection `S = 1{X'γ + u > 0}`, outcome `Y = X'β + e`. The regressors are held fixed at `X = x`
(the conditioning on `X`; the errors are independent of `X`), and the selected-sample mean is the
mean under Mathlib's conditional measure `P[|S = 1]`, `S = 1` being the event `u > −x'γ`.

* `sel_cef`: `E[Y | X, S = 1] = X'β + E[e | u > −X'γ]` (p. 862).
* `sel_projection`: with `e = ρu + ε`, `ε` independent of `u`, `E ε = 0`:
  `E[e | u > −v] = ρE[u | u > −v] = ρg(v)` (p. 863).
* `sel_mills`: for `u ~ N(0, 1)`, `g(v) = E[u | u > −v] = φ(v)/Φ(v) = λ(v)`;
  `eq_27_6`: `E[Y | X, S = 1] = X'β + ρλ(X'γ)`.
* `sel_eq_27_3`: (27.6) with `ρ = σ`, `γ = β/σ` is the truncated mean (27.3).
* `sel_no_bias_iff`: under normality, the selection term vanishes iff `ρ = 0` ("sample selection
  bias arises if (and only if) selection is correlated with the equation error");
  `sel_intercept_shift`: with `X'γ = γ₀` constant, selection shifts only the intercept.
* `exercise_27_7`: for jointly normal `(e, u)` with `var u = 1`, `cov(e, u) = σ₂₁`,
  `E[Y | X, S = 1] = X'β + σ₂₁λ(X'γ)` (F3 `gc_biv_indep`).
* §27.11: `sel_propensity` (`p(Z) = P[S = 1 | Z] = Φ(Z'γ)`), `sel_propensity_identifies`
  (`Φ` injective, so `g(Z) = Z'γ` is identified from `p`), `eq_27_8`, and the representations
  `eq_27_9` (`h₂ = h₁ ∘ Φ⁻¹`) and `eq_27_10` (`h₃ = h₁ ∘ λ⁻¹`, `λ` strictly decreasing); in the
  normal case `h₁ = σ₂₁λ` so `h₃(t) = σ₂₁t` is linear (`sel_h3_normal`).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open Econometrics.SamplingDistributions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Hansen, §27.9**, p. 862: with `Y = x'β + e` and selection event `A = {S = 1}` of positive
probability, `E[Y | X = x, S = 1] = x'β + E[e | X = x, S = 1]`. -/
theorem sel_cef {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} (hei : Integrable e P)
    {A : Set Ω} (hPA : P A ≠ 0) (a : ℝ) :
    ∫ ω, a + e ω ∂(P[|A]) = a + ∫ ω, e ω ∂(P[|A]) := by
  have := cond_isProbabilityMeasure hPA
  have hi : Integrable e (P[|A]) := by
    rw [ProbabilityTheory.cond]
    exact (hei.restrict).smul_measure (ENNReal.inv_ne_top.2 hPA)
  rw [integral_add (integrable_const a) hi, integral_const, probReal_univ, one_smul]

/-- **Hansen, §27.9**, p. 863: if `e = ρu + ε` with `ε` independent of `u` and `E ε = 0`, then
`E[e | u > −v] = ρE[u | u > −v]`. -/
theorem sel_projection {P : Measure Ω} [IsProbabilityMeasure P] {u ε : Ω → ℝ}
    (hu : Measurable u) (hε : Measurable ε) (hui : Integrable u P) (hεi : Integrable ε P)
    (hind : IndepFun u ε P) (hε0 : ∫ ω, ε ω ∂P = 0) (ρ v : ℝ) :
    ∫ ω, ρ * u ω + ε ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) = ρ * ∫ ω, u ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) := by
  set A := u ⁻¹' Set.Ioi (-v)
  have hA : MeasurableSet A := hu measurableSet_Ioi
  have hε0' : ∫ ω in A, ε ω ∂P = 0 := by
    rw [← integral_indicator hA]
    have e1 : A.indicator ε =
        fun ω ↦ (Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ)) (u ω) * ε ω := by
      funext ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show u ω ∈ Set.Ioi (-v) from h),
          one_mul]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (show u ω ∉ Set.Ioi (-v) from h), zero_mul]
    have hgm : Measurable ((Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Ioi
    have hi2 : IndepFun (fun ω ↦ (Set.Ioi (-v)).indicator (fun _ ↦ (1 : ℝ)) (u ω)) ε P :=
      hind.comp hgm measurable_id
    rw [e1, hi2.integral_fun_mul_eq_mul_integral (hgm.comp hu).aestronglyMeasurable
      hε.aestronglyMeasurable, hε0, mul_zero]
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
    integral_add ((hui.restrict).const_mul ρ) hεi.restrict, integral_const_mul, hε0', add_zero,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Hansen, §27.9**, p. 863: for `u ~ N(0, 1)`, `g(v) = E[u | u > −v] = φ(v)/Φ(v) = λ(v)`
(F3 `tn_mean_Ioi`). -/
theorem sel_mills {P : Measure Ω} {u : Ω → ℝ} (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (v : ℝ) :
    ∫ ω, u ω ∂(P[|u ⁻¹' Set.Ioi (-v)]) = millsLower v := by
  have h := tn_hasLaw_cond hu hum (measurableSet_Ioi (a := -v))
  rw [h.integral_eq, tn_mean_Ioi 0 one_ne_zero (-v), ncdf_millsUpper_eq]
  simp

/-- **Hansen, (27.6)**, p. 863: with `e = ρu + ε`, `ε` independent of `u`, `E ε = 0` and
`u ~ N(0, 1)`, the selected-sample CEF is `E[Y | X = x, S = 1] = x'β + ρλ(x'γ)`. -/
theorem eq_27_6 {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {u ε : Ω → ℝ}
    (hu : HasLaw u (gaussianReal 0 1) P) (hum : Measurable u) (hε : Measurable ε)
    (hεi : Integrable ε P) (hind : IndepFun u ε P) (hε0 : ∫ ω, ε ω ∂P = 0) (ρ : ℝ)
    (x β γ : Fin k → ℝ) :
    ∫ ω, x ⬝ᵥ β + (ρ * u ω + ε ω) ∂(P[|u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))]) =
      x ⬝ᵥ β + ρ * millsLower (x ⬝ᵥ γ) := by
  have hui : Integrable u P := hu.hasGaussianLaw.integrable
  have hPA : P (u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [sel_cef (e := fun ω ↦ ρ * u ω + ε ω) ((hui.const_mul ρ).add hεi) hPA,
    sel_projection hum hε hui hεi hind hε0 ρ _, sel_mills hu hum]

/-- **Hansen, §27.9**, p. 863: (27.6) with `ρ = σ` and `γ = β/σ` is the truncated mean (27.3):
`x'β + σλ(x'(β/σ)) = m#(x)`. -/
theorem sel_eq_27_3 {k : ℕ} (x β : Fin k → ℝ) (σ : ℝ) :
    x ⬝ᵥ β + σ * millsLower (x ⬝ᵥ (σ⁻¹ • β)) = truncMean σ (x ⬝ᵥ β) := by
  rw [truncMean, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]

/-- **Hansen, §27.9**, p. 863: "sample selection bias arises if (and only if) selection is
correlated with the equation error": the selection term `ρλ(x'γ)` of (27.6) vanishes iff `ρ = 0`
(since `λ > 0`). -/
theorem sel_no_bias_iff (ρ v : ℝ) : ρ * millsLower v = 0 ↔ ρ = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (ncdf_millsLower_pos v).ne'
  · intro h
    rw [h, zero_mul]

/-- **Hansen, §27.9**, p. 863: if `X'γ = γ₀` is constant, (27.6) is `X'β + ρλ(γ₀)`: selection
only shifts the intercept, and the slope (marginal effect) of the selected-sample CEF in any
direction `h` is that of `X'β`. -/
theorem sel_intercept_shift {k : ℕ} (β : Fin k → ℝ) (ρ γ₀ : ℝ) (x h : Fin k → ℝ) (t : ℝ) :
    ((x + t • h) ⬝ᵥ β + ρ * millsLower γ₀) - (x ⬝ᵥ β + ρ * millsLower γ₀) = t * (h ⬝ᵥ β) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-! ### §27.11 Nonparametric selection -/

/-- **Hansen, §27.11**, p. 865: with `u ~ N(0, 1)` the propensity score is
`p(z) = P[S = 1 | Z = z] = P[u > −z'γ] = Φ(z'γ)`. -/
theorem sel_propensity {P : Measure Ω} {u : Ω → ℝ} (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (v : ℝ) : P.real (u ⁻¹' Set.Ioi (-v)) = normCDF v := by
  rw [← map_measureReal_apply hum measurableSet_Ioi, hu.map_eq, tn_prob_Ioi 0 one_ne_zero,
    sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, ncdf_neg, sub_sub_cancel]

/-- **Hansen, §27.11**, p. 865: the propensity score identifies `g(Z) = Z'γ`: since `Φ` is strictly
increasing, `Φ(g₁(z)) = Φ(g₂(z))` for all `z` forces `g₁ = g₂`, i.e. `g = Φ⁻¹ ∘ p`. -/
theorem sel_propensity_identifies {Z : Type*} {g₁ g₂ : Z → ℝ}
    (h : ∀ z, normCDF (g₁ z) = normCDF (g₂ z)) : g₁ = g₂ :=
  funext fun z ↦ ncdf_strictMono.injective (h z)

/-- Hansen, p. 865: `h₁(v) = E[e | u > −v]`, the selection correction of (27.8). -/
noncomputable def selH1 (P : Measure Ω) (e u : Ω → ℝ) (v : ℝ) : ℝ :=
  ∫ ω, e ω ∂(P[|u ⁻¹' Set.Ioi (-v)])

/-- **Hansen, (27.8)**, p. 865: with `(e, u)` independent of `(X, Z)` (held fixed at `(x, z)`),
`E[Y | X = x, Z = z, S = 1] = x'β + h₁(z'γ)`. -/
theorem eq_27_8 {P : Measure Ω} [IsProbabilityMeasure P] {k l : ℕ} {e u : Ω → ℝ}
    (hei : Integrable e P) (hPA : ∀ v, P (u ⁻¹' Set.Ioi (-v)) ≠ 0) (x β : Fin k → ℝ)
    (z γ : Fin l → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|u ⁻¹' Set.Ioi (-(z ⬝ᵥ γ))]) = x ⬝ᵥ β + selH1 P e u (z ⬝ᵥ γ) :=
  sel_cef hei (hPA _) _

/-- **Hansen, (27.9)**, p. 865: since `g(Z) = Φ⁻¹(p(Z))`, `h₁(z'γ) = h₂(p(z))` with
`h₂ = h₁ ∘ Φ⁻¹` (`Φ` is injective). -/
theorem eq_27_9 (h₁ : ℝ → ℝ) : ∃ h₂ : ℝ → ℝ, ∀ v, h₁ v = h₂ (normCDF v) :=
  ⟨h₁ ∘ Function.invFun normCDF, fun v ↦ by
    rw [Function.comp_apply, Function.leftInverse_invFun ncdf_strictMono.injective v]⟩

/-- **Hansen, (27.10)**, p. 866: because `λ` is invertible (strictly decreasing, F3
`mills_lower_strictAnti`), `h₁(z'γ) = h₃(λ(z'γ))` with `h₃ = h₁ ∘ λ⁻¹`. -/
theorem eq_27_10 (h₁ : ℝ → ℝ) : ∃ h₃ : ℝ → ℝ, ∀ v, h₁ v = h₃ (millsLower v) :=
  ⟨h₁ ∘ Function.invFun millsLower, fun v ↦ by
    rw [Function.comp_apply, Function.leftInverse_invFun mills_lower_strictAnti.injective v]⟩

/-- The jointly normal case of the selection correction: for `(e, u)` jointly normal with mean
zero, `var u = 1` and `cov(e, u) = σ₂₁`, `h₁(v) = E[e | u > −v] = σ₂₁λ(v)` (projection
`e = σ₂₁u + ε` with `ε` independent of `u`, F3 `gc_biv_indep`, then `sel_projection`,
`sel_mills`). -/
theorem sel_h1_normal {P : Measure Ω} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (v : ℝ) :
    selH1 P e u v = cov[e, u; P] * millsLower v := by
  have hP := hJ.isProbabilityMeasure
  have hvu : Var[u; P] = 1 := by rw [hu.variance_eq, variance_id_gaussianReal]; rfl
  have hind : IndepFun u (fun ω ↦ e ω - cov[e, u; P] / Var[u; P] * u ω) P :=
    gc_biv_indep hJ (by rw [hvu]; exact one_ne_zero)
  rw [hvu, div_one] at hind
  set ε : Ω → ℝ := fun ω ↦ e ω - cov[e, u; P] * u ω
  have hεm : Measurable ε := hem.sub (measurable_const.mul hum)
  have hei : Integrable e P := hJ.snd.integrable
  have hui : Integrable u P := hJ.fst.integrable
  have hεi : Integrable ε P := hei.sub (hui.const_mul _)
  have hu0 : ∫ ω, u ω ∂P = 0 := by rw [hu.integral_eq, integral_id_gaussianReal]
  have hε0 : ∫ ω, ε ω ∂P = 0 := by
    simp only [ε]
    rw [integral_sub hei (hui.const_mul _), integral_const_mul, he0, hu0, mul_zero, sub_zero]
  have e1 : e = fun ω ↦ cov[e, u; P] * u ω + ε ω := by
    funext ω
    simp only [ε]
    ring
  rw [selH1]
  conv_lhs => rw [e1]
  rw [sel_projection hum hεm hui hεi hind hε0, sel_mills hu hum]

/-- **Hansen, Exercise 27.7**, p. 868: with `S = 1{X'γ + u > 0}`, `Y = X'β + e` observed when
`S = 1`, and `(e, u)` jointly normal with mean zero, `var u = 1` and `cov(e, u) = σ₂₁`,
`E[Y | X = x, S = 1] = x'β + σ₂₁λ(x'γ)`. -/
theorem exercise_27_7 {P : Measure Ω} {k : ℕ} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) (x β γ : Fin k → ℝ) :
    ∫ ω, x ⬝ᵥ β + e ω ∂(P[|u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))]) =
      x ⬝ᵥ β + cov[e, u; P] * millsLower (x ⬝ᵥ γ) := by
  have hP := hJ.isProbabilityMeasure
  have hPA : P (u ⁻¹' Set.Ioi (-(x ⬝ᵥ γ))) ≠ 0 := by
    rw [← Measure.map_apply hum measurableSet_Ioi, hu.map_eq]
    exact tn_measure_Ioi_ne_zero 0 one_ne_zero _
  rw [sel_cef hJ.snd.integrable hPA, ← sel_h1_normal hJ hu hum hem he0]
  rfl

/-- **Hansen, §27.11**, pp. 865–866: in the jointly normal case `h₁ = σ₂₁λ`, so in (27.10) one can
take `h₃(t) = σ₂₁t`, linear ("first-order accurate in the leading case of the normal
distribution"). -/
theorem sel_h3_normal {P : Measure Ω} {e u : Ω → ℝ}
    (hJ : HasGaussianLaw (fun ω ↦ (u ω, e ω)) P) (hu : HasLaw u (gaussianReal 0 1) P)
    (hum : Measurable u) (hem : Measurable e) (he0 : ∫ ω, e ω ∂P = 0) :
    ∀ v, selH1 P e u v = (fun t ↦ cov[e, u; P] * t) (millsLower v) :=
  sel_h1_normal hJ hu hum hem he0

end Hansen.CensoringSelection
