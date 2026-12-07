/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANNonparametricRegression.KernelAverages
import HANNonparametricRegression.KernelTable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The nonparametric regression model and its assumptions

Hansen, *Econometrics* (2022), §19.1 (p. 671), Assumption 19.1 (p. 677), §19.26 (p. 699).

* `NPModel P Z f σ2`: an i.i.d. sample `Zᵢ = (Xᵢ, eᵢ)` (F4's `RandomSample`) with `X` having
  density `f`, `E[e²] < ∞`, and the conditional moments `E[e | X] = 0`, `E[e² | X] = σ²(X)`
  stated through bounded test functions (`E[φ(X)e] = 0`, `E[φ(X)e²] = E[φ(X)σ²(X)]`);
  `Yᵢ = m(Xᵢ) + eᵢ` for the regression function `m`.
* `IsBSKernel K a`: a kernel (Definition 19.1) that is measurable with `K(u) = 0` for `|u| > a`
  — the book's simplifying assumption for all its technical proofs (p. 699).
* `IsBandwidth hs`: Assumption 19.1.1–19.1.2, `hₙ > 0`, `hₙ → 0`, `nhₙ → ∞`.
* Non-vacuity: `npModel_instance` (`X ∼ U[0, 1]`, `e ∼ N(0, 1)` independent of `X`,
  `σ² ≡ 1`), `epanKernel_isBSKernel`, `bandwidth_instance` (`hₙ = (n + 1)^{−1/5}`, the
  AIMSE-optimal rate, with `nhₙ⁵ ≤ 1`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics

namespace Hansen.NonparametricRegression

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The nonparametric regression model of §19.1 for an i.i.d. sample `Zᵢ = (Xᵢ, eᵢ)`:
`X` has density `f`, `E e² < ∞`, `E[e | X] = 0` and `E[e² | X] = σ²(X)` (in the form
`E[φ(X)e] = 0`, `E[φ(X)e²] = E[φ(X)σ²(X)]` for bounded measurable `φ`). -/
structure NPModel (P : Measure Ω) (Z : ℕ → Ω → ℝ × ℝ) (f σ2 : ℝ → ℝ) : Prop where
  sample : RandomSample P Z
  f_meas : Measurable f
  f_nonneg : ∀ v, 0 ≤ f v
  density : P.map (fun ω => (Z 0 ω).1) = volume.withDensity (fun v => ENNReal.ofReal (f v))
  err_sq : MemLp (fun ω => (Z 0 ω).2) 2 P
  σ2_meas : Measurable σ2
  cond_mean : ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    ∫ ω, φ (Z 0 ω).1 * (Z 0 ω).2 ∂P = 0
  cond_var : ∀ φ : ℝ → ℝ, Measurable φ → (∃ C, ∀ v, |φ v| ≤ C) →
    ∫ ω, φ (Z 0 ω).1 * (Z 0 ω).2 ^ 2 ∂P = ∫ ω, φ (Z 0 ω).1 * σ2 (Z 0 ω).1 ∂P

/-- A kernel (Definition 19.1) that is measurable and vanishes outside `[−a, a]` (p. 699). -/
structure IsBSKernel (K : ℝ → ℝ) (a : ℝ) : Prop where
  isKernel : IsKernel K
  meas : Measurable K
  a_nonneg : 0 ≤ a
  supp : ∀ u, a < |u| → K u = 0

/-- Assumption 19.1.1–19.1.2 (p. 677): `hₙ > 0`, `hₙ → 0` and `nhₙ → ∞`. -/
structure IsBandwidth (hs : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < hs n
  to_zero : Tendsto hs atTop (𝓝 0)
  nh_top : Tendsto (fun n : ℕ => n * hs n) atTop atTop

/-- The regressors of the sample form a random sample with density `f`. -/
theorem NPModel.xSample {P : Measure Ω} {Z : ℕ → Ω → ℝ × ℝ} {f σ2 : ℝ → ℝ}
    (hM : NPModel P Z f σ2) : RandomSample P (fun i ω => (Z i ω).1) :=
  hM.sample.comp measurable_fst

/-- The Epanechnikov kernel vanishes outside `[−√5, √5]`. -/
theorem epanKernel_isBSKernel : IsBSKernel epanKernel (√5) where
  isKernel := epanKernel_isKernel
  meas := (by fun_prop : Measurable fun u : ℝ => 3 / (4 * √5) * (1 - u ^ 2 / 5)).indicator
    measurableSet_Ioo
  a_nonneg := Real.sqrt_nonneg _
  supp u hu := by
    refine Set.indicator_of_notMem (fun h => ?_) _
    exact absurd (abs_lt.2 h) (not_lt.2 hu.le)

/-- Non-vacuity of `IsBandwidth`: `hₙ = (n + 1)^{−1/5}` (the AIMSE-optimal rate of
Theorem 19.3), which also satisfies `nhₙ⁵ ≤ 1`, i.e. (19.15). -/
theorem bandwidth_instance :
    IsBandwidth (fun n => ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ∧
      ∀ n : ℕ, (n : ℝ) * (((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ^ 5 ≤ 1 := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h5 : ∀ n : ℕ, (((n : ℝ) + 1) ^ (-(1 / 5 : ℝ))) ^ 5 = ((n : ℝ) + 1)⁻¹ := fun n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  refine ⟨⟨fun n => Real.rpow_pos_of_pos (by positivity) _, ?_, ?_⟩, fun n => ?_⟩
  · exact (tendsto_rpow_neg_atTop (by norm_num)).comp hN
  · have hlow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (4 / 5 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp hN).const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hlow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : ((n : ℝ) + 1) ^ (4 / 5 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := by
      rw [show (4 / 5 : ℝ) = 1 + (-(1 / 5 : ℝ)) by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one]
    have hc : 0 < ((n : ℝ) + 1) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    rw [e]
    nlinarith
  · rw [h5, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith

/-- The uniform density on `[0, 1]`. -/
noncomputable def uniDens : ℝ → ℝ := Set.indicator (Set.Icc 0 1) fun _ => 1

/-- The uniform law on `[0, 1]` is a probability measure. -/
theorem uniDens_isProb :
    IsProbabilityMeasure (volume.withDensity fun v => ENNReal.ofReal (uniDens v)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have e : (fun v => ENNReal.ofReal (uniDens v)) = Set.indicator (Set.Icc 0 1) fun _ => 1 := by
    funext v; unfold uniDens
    by_cases hv : v ∈ Set.Icc (0 : ℝ) 1 <;> simp [hv]
  rw [e, lintegral_indicator measurableSet_Icc]
  simp

/-- `uniDens` is continuous at every interior point of `[0, 1]`, where it equals one. -/
theorem uniDens_continuousAt {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt uniDens x ∧ uniDens x = 1 := by
  have hev : uniDens =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with v hv
    simp [uniDens, Set.indicator_of_mem (Set.Ioo_subset_Icc_self hv)]
  exact ⟨(continuousAt_congr hev).2 continuousAt_const, hev.eq_of_nhds⟩

/-- The law of `(X, e)` in the instance: `U[0, 1] ⊗ N(0, 1)`. -/
noncomputable def npInstLaw : Measure (ℝ × ℝ) :=
  (volume.withDensity fun v => ENNReal.ofReal (uniDens v)).prod (gaussianReal 0 1)

/-- `npInstLaw` is a probability measure. -/
theorem npInstLaw_isProb : IsProbabilityMeasure npInstLaw := by
  have := uniDens_isProb
  unfold npInstLaw; infer_instance

/-- Hansen, (19.14), p. 688: a bound `E[|e|ʳ | X = v] ≤ σ̄` for `v` near `x`, some `r > 2`,
stated through nonnegative bounded test functions supported near `x` (with the integrability
that the conditional moment presumes). -/
structure CondMomentBound (P : Measure Ω) (Z : ℕ → Ω → ℝ × ℝ) (x r σb : ℝ) : Prop where
  r_gt : 2 < r
  bound : ∃ δ > 0, ∀ φ : ℝ → ℝ, Measurable φ → (∀ v, 0 ≤ φ v) → (∃ C, ∀ v, φ v ≤ C) →
    (∀ v, δ ≤ |v - x| → φ v = 0) →
    Integrable (fun ω => φ (Z 0 ω).1 * |(Z 0 ω).2| ^ r) P ∧
      ∫ ω, φ (Z 0 ω).1 * |(Z 0 ω).2| ^ r ∂P ≤ σb * ∫ ω, φ (Z 0 ω).1 ∂P

/-- Non-vacuity of `NPModel` and of (19.14): the coordinate process on
`∏ (U[0, 1] ⊗ N(0, 1))` — `X` uniform, `e` standard normal independent of `X` — is a model
with `f = uniDens` and `σ² ≡ 1`, and satisfies (19.14) at every `x` with `r = 3`,
`σ̄ = E|e|³`. -/
theorem npModel_instance : ∃ P : Measure (ℕ → ℝ × ℝ), IsProbabilityMeasure P ∧
    NPModel P (fun i ω => ω i) uniDens (fun _ => 1) ∧
    ∀ x, CondMomentBound P (fun i ω => ω i) x 3 (∫ e, |e| ^ (3 : ℝ) ∂(gaussianReal 0 1)) := by
  have := uniDens_isProb
  have := npInstLaw_isProb
  set ν := volume.withDensity fun v => ENNReal.ofReal (uniDens v) with hν
  obtain ⟨hR, -⟩ := randomSample_coord npInstLaw
  set P := Measure.infinitePi fun _ : ℕ => npInstLaw with hP
  have hmp : MeasurePreserving (fun ω : ℕ → ℝ × ℝ => ω 0) P npInstLaw :=
    measurePreserving_eval_infinitePi _ 0
  have hint : ∀ g : ℝ × ℝ → ℝ, Measurable g → ∫ ω, g (ω 0) ∂P = ∫ z, g z ∂npInstLaw :=
    fun g hg => by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  have hfst : ∀ φ : ℝ → ℝ, ∫ z, φ z.1 ∂npInstLaw = ∫ v, φ v ∂ν := fun φ => by
    have h1 := integral_prod_mul (μ := ν) (ν := gaussianReal 0 1) (fun v => φ v)
      (fun _ => (1 : ℝ))
    simp only [mul_one, integral_const, smul_eq_mul, probReal_univ] at h1
    rw [npInstLaw, ← hν, h1]
  have hsq : ∫ e, e ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h1 := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id) aemeasurable_id
      integral_id_gaussianReal
    rw [variance_id_gaussianReal] at h1
    simpa using h1.symm
  have hg : Integrable (fun e : ℝ => |e| ^ (3 : ℝ)) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 3).integrable_norm_rpow (by norm_num)
      (by norm_num)
    simpa [Real.norm_eq_abs] using this
  refine ⟨P, inferInstance, ⟨hR,
    (by fun_prop : Measurable fun _ : ℝ => (1 : ℝ)).indicator measurableSet_Icc,
    fun v => Set.indicator_nonneg (fun _ _ => zero_le_one) v, ?_, ?_, measurable_const, ?_, ?_⟩,
    fun x => ⟨by norm_num, ⟨1, one_pos, fun φ hφ hφ0 ⟨C, hC⟩ _ => ?_⟩⟩⟩
  · have : (fun ω : ℕ → ℝ × ℝ => (ω 0).1) = Prod.fst ∘ fun ω => ω 0 := rfl
    rw [this, ← Measure.map_map measurable_fst hmp.measurable, hmp.map_eq, npInstLaw,
      Measure.map_fst_prod, measure_univ, one_smul]
  · have h1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have h2 : MeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) npInstLaw (gaussianReal 0 1) :=
      measurePreserving_snd
    exact (h1.comp_measurePreserving h2).comp_measurePreserving hmp
  · intro φ hφ _
    rw [hint (fun z => φ z.1 * z.2) ((hφ.comp measurable_fst).mul measurable_snd),
      npInstLaw, integral_prod_mul (fun v => φ v) (fun e => e), integral_id_gaussianReal,
      mul_zero]
  · intro φ hφ _
    rw [hint (fun z => φ z.1 * z.2 ^ 2) ((hφ.comp measurable_fst).mul
      (measurable_snd.pow_const 2)),
      hint (fun z => φ z.1 * 1) ((hφ.comp measurable_fst).mul measurable_const), npInstLaw,
      integral_prod_mul (fun v => φ v) (fun e => e ^ 2), hsq,
      integral_prod_mul (fun v => φ v) (fun _ => (1 : ℝ))]
    simp
  · have hφi : Integrable φ ν :=
      (integrable_const C).mono' hφ.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 v)]; exact hC v)
    have hi : Integrable (fun z : ℝ × ℝ => φ z.1 * |z.2| ^ (3 : ℝ)) npInstLaw :=
      hφi.mul_prod hg
    have hi' := hi
    rw [← hmp.map_eq] at hi'
    refine ⟨hi'.comp_measurable hmp.measurable, le_of_eq ?_⟩
    rw [hint (fun z => φ z.1 * |z.2| ^ (3 : ℝ))
        ((hφ.comp measurable_fst).mul
          ((continuous_abs.measurable.comp measurable_snd).pow_const _)),
      hint (fun z => φ z.1) (hφ.comp measurable_fst), hfst, npInstLaw, ← hν,
      integral_prod_mul (fun v => φ v) (fun e => |e| ^ (3 : ℝ)), mul_comm]

end Hansen.NonparametricRegression
