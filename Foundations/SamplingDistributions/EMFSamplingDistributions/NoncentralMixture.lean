/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.Noncentral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The noncentral chi-squared law as a Poisson mixture

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §28.32, pp. 918–919
((28.37), Theorems 28.16–28.17, Theorem 28.10) and §29.15, pp. 940–941 (the bagging example).

Proved:
* the exponential tilt of `N(a, 1)` by `e^{tx²}`, `t < 1/2`: it is `M·N(a/s, 1/s)` with
  `s = 1 − 2t`, `M = e^{a²t/s}/√s` (`ncm_tilt_pdf`, `ncm_tilt`, `ncm_tilt_integral`), hence
  `E e^{tW²}`, `E[We^{tW²}]`, `E[W²e^{tW²}]` in closed form (`ncm_tilt_moments`);
* for independent `N(θᵢ, 1)` coordinates, `E e^{tS}` and `E[Xⱼe^{tS}]` with `S = Σxᵢ²`
  (`ncm_pi_mgf`, `ncm_pi_coord`) and the law `S ~ χ²_{|ι|}(Σθᵢ²)` (`ncm_map_sumSq`,
  `ncm_eq_map`);
* the moment generating function `E e^{tQ} = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}` of
  `Q ~ χ²ₖ(λ)` (`ncmMgf`, `ncm_mgf`);
* **Hansen (28.37)**: `χ²ₖ(λ)` is the Poisson mixture `Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · χ²_{k+2i}`
  (`ncmW`, `ncmMix`, `ncm_eq_mix`, by moment generating functions), so its distribution function
  is `F_k(x, λ) = Σᵢ wᵢF_{k+2i}(x)` (`ncm_hasSum_apply`, `ncm_cdf`) and its density is the series
  `f_k(x, λ) = Σᵢ wᵢ f_{k+2i}(x)` (`ncmDens`, `ncm_dens_summable`, `ncm_density`);
* Theorem 28.16 at the level of laws: `x·f_k(x, λ) = k f_{k+2}(x, λ) + λ f_{k+4}(x, λ)`
  (`ncm_withDensity_id`, from `x f_r(x) = r f_{r+2}(x)`, `ncm_chisq_withDensity_id`);
* `χ²ₖ(λ)` charges every interval `(0, c)` (`ncm_Ioo_pos`).

Throughout `k ≥ 1` and `λ ≥ 0`.
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The exponential tilt of a unit-variance normal density by `e^{tx²}`, `t < 1/2`:
`φ(x − a)e^{tx²} = M·φ_{m,v}(x)` with `s = 1 − 2t`, `m = a/s`, `v = 1/s` and
`M = e^{a²t/s}/√s`. -/
theorem ncm_tilt_pdf (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0} (hv : (v : ℝ) = (1 - 2 * t)⁻¹)
    (x : ℝ) :
    gaussianPDFReal a 1 x * Real.exp (t * x ^ 2) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        gaussianPDFReal (a / (1 - 2 * t)) v x := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hsq : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 hs
  have h2 : √(2 * Real.pi * (v : ℝ)) = √(2 * Real.pi) / √(1 - 2 * t) := by
    rw [hv, Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [h2, hv]
  have e : -(x - a) ^ 2 / 2 + t * x ^ 2 =
      a ^ 2 * t / (1 - 2 * t) + -(x - a / (1 - 2 * t)) ^ 2 / (2 * (1 - 2 * t)⁻¹) := by
    field_simp
    ring
  rw [mul_assoc, ← Real.exp_add, e, Real.exp_add]
  field_simp

/-- The exponential tilt at the level of laws: `N(a, 1)` reweighted by `e^{tx²}` (`t < 1/2`) is
`M·N(a/s, 1/s)`, `s = 1 − 2t`, `M = e^{a²t/s}/√s`. -/
theorem ncm_tilt (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0} (hv : (v : ℝ) = (1 - 2 * t)⁻¹) :
    (gaussianReal a 1).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (t * x ^ 2))) =
      ENNReal.ofReal (Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t)) •
        gaussianReal (a / (1 - 2 * t)) v := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hv0 : v ≠ 0 := by
    intro h; rw [h, NNReal.coe_zero] at hv; exact (inv_pos.2 hs).ne' hv.symm
  rw [gaussianReal_of_var_ne_zero a one_ne_zero, gaussianReal_of_var_ne_zero _ hv0,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  funext x
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity),
    ncm_tilt_pdf a ht hv x]

/-- Integrals against the tilted normal: for `t < 1/2` and any `g`,
`g·e^{tx²}` is `N(a, 1)`-integrable iff `g` is `N(a/s, 1/s)`-integrable, and
`E[e^{tW²}g(W)] = M·∫ g dN(a/s, 1/s)` for `W ~ N(a, 1)`. -/
theorem ncm_tilt_integral (a : ℝ) {t : ℝ} (ht : t < 1 / 2) {v : ℝ≥0}
    (hv : (v : ℝ) = (1 - 2 * t)⁻¹) (g : ℝ → ℝ) :
    (Integrable (fun x ↦ Real.exp (t * x ^ 2) * g x) (gaussianReal a 1) ↔
      Integrable g (gaussianReal (a / (1 - 2 * t)) v)) ∧
    ∫ x, Real.exp (t * x ^ 2) * g x ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        ∫ x, g x ∂(gaussianReal (a / (1 - 2 * t)) v) := by
  have hs : 0 < 1 - 2 * t := by linarith
  have hM : 0 < Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 hs)
  have hf : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t * x ^ 2)) := by fun_prop
  have hlt : ∀ᵐ x ∂(gaussianReal a 1), ENNReal.ofReal (Real.exp (t * x ^ 2)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have htilt := ncm_tilt a ht hv
  constructor
  · rw [← integrable_smul_measure (μ := gaussianReal (a / (1 - 2 * t)) v)
      (ENNReal.ofReal_pos.2 hM).ne' ENNReal.ofReal_ne_top, ← htilt,
      integrable_withDensity_iff_integrable_smul' hf hlt]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · have h1 := integral_withDensity_eq_integral_toReal_smul hf hlt g
    rw [htilt, integral_smul_measure, ENNReal.toReal_ofReal hM.le] at h1
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at h1
    rw [← h1]

/-- The tilted normal moments: for `W ~ N(a, 1)` and `t < 1/2`, with `s = 1 − 2t` and
`M = e^{a²t/s}/√s`: `E e^{tW²} = M`, `E[W e^{tW²}] = M·a/s`, `E[W² e^{tW²}] = M(1/s + a²/s²)`, and
`|W|e^{tW²}` is integrable. -/
theorem ncm_tilt_moments (a : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x ^ 2)) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * x) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) * x ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) * (a / (1 - 2 * t)) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * |x|) (gaussianReal a 1) ∧
    Integrable (fun x ↦ Real.exp (t * x ^ 2) * x ^ 2) (gaussianReal a 1) ∧
    ∫ x, Real.exp (t * x ^ 2) * x ^ 2 ∂(gaussianReal a 1) =
      Real.exp (a ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        ((1 - 2 * t)⁻¹ + (a / (1 - 2 * t)) ^ 2) := by
  have hs : 0 < 1 - 2 * t := by linarith
  set v : ℝ≥0 := ⟨(1 - 2 * t)⁻¹, (inv_pos.2 hs).le⟩
  have hv : (v : ℝ) = (1 - 2 * t)⁻¹ := rfl
  set m := a / (1 - 2 * t)
  have h0 := ncm_tilt_integral a ht hv (fun _ ↦ 1)
  have h1 := ncm_tilt_integral a ht hv (fun x ↦ x)
  have h2 := ncm_tilt_integral a ht hv (fun x ↦ |x|)
  have h3 := ncm_tilt_integral a ht hv (fun x ↦ x ^ 2)
  simp only [mul_one] at h0
  have hL2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) := hL2.integrable_sq
  have hsq' : ∫ x, x ^ 2 ∂(gaussianReal m v) = (1 - 2 * t)⁻¹ + m ^ 2 := by
    have hvar := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_sub hL2, integral_id_gaussianReal] at hvar
    simp only [Pi.pow_apply] at hvar
    rw [← hv]; linarith
  refine ⟨h0.1.2 (integrable_const _), by rw [h0.2]; simp, h1.1.2 ?_, by
    rw [h1.2, integral_id_gaussianReal], h2.1.2 ?_, h3.1.2 hsq, by rw [h3.2, hsq']⟩
  · exact (memLp_id_gaussianReal 1).integrable le_rfl
  · exact ((memLp_id_gaussianReal 1).integrable le_rfl).abs

/-- The moment generating function of `χ²ₖ(λ)` in closed form:
`(1 − 2t)^{−k/2} e^{λt/(1 − 2t)}`, written `(1/2 / (1/2 − t))^{k/2} e^{λt/(1 − 2t)}` as in
`chisq_mgf`. -/
noncomputable def ncmMgf (k : ℕ) (lam t : ℝ) : ℝ :=
  (1 / 2 / (1 / 2 - t)) ^ ((k : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t))

/-- `(1/2 / (1/2 − t))^{k/2} = (1/√(1 − 2t))ᵏ` for `t < 1/2`. -/
theorem ncm_rpow_half (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    (1 / 2 / (1 / 2 - t)) ^ ((k : ℝ) / 2) = ((√(1 - 2 * t))⁻¹) ^ k := by
  have hs : 0 < 1 - 2 * t := by linarith
  have e : (1 / 2 / (1 / 2 - t) : ℝ) = (1 - 2 * t)⁻¹ := by
    have : (1 / 2 - t : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e, show (k : ℝ) / 2 = (1 / 2) * k by ring, Real.rpow_mul (inv_nonneg.2 hs.le),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-- The product law of independent `N(θᵢ, 1)` coordinates: `e^{tS}` with `S = Σᵢxᵢ²` is integrable
for `t < 1/2` and `E e^{tS} = ncmMgf |ι| (Σθᵢ²) t`. -/
theorem ncm_pi_mgf {ι : Type*} [Fintype ι] (θ : ι → ℝ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    ∫ x, Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) =
      ncmMgf (Fintype.card ι) (∑ i, θ i ^ 2) t := by
  set f : ι → ℝ → ℝ := fun _ y ↦ Real.exp (t * y ^ 2)
  have hprod : (fun x : ι → ℝ ↦ Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, f i (x i) := by
    funext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  refine ⟨Integrable.fintype_prod fun i ↦ (ncm_tilt_moments (θ i) ht).1, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  have hfv : ∀ i, ∫ y, f i y ∂(gaussianReal (θ i) 1) =
      Real.exp (θ i ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) := fun i ↦
    (ncm_tilt_moments (θ i) ht).2.1
  simp only [hfv]
  rw [ncmMgf, ncm_rpow_half _ ht, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, div_eq_mul_inv, inv_pow, mul_comm]

/-- Coordinates against the tilt: for `X` with independent `N(θᵢ, 1)` coordinates and
`t < 1/2`, `Xⱼe^{tS}` and `|Xⱼ|e^{tS}` are integrable and
`E[Xⱼe^{tS}] = θⱼ/(1 − 2t) · ncmMgf |ι| (Σθᵢ²) t`. -/
theorem ncm_pi_coord {ι : Type*} [Fintype ι] (θ : ι → ℝ) {t : ℝ}
    (ht : t < 1 / 2) (j : ι) :
    Integrable (fun x : ι → ℝ ↦ x j * Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    Integrable (fun x : ι → ℝ ↦ |x j| * Real.exp (t * ∑ i, x i ^ 2))
      (Measure.pi fun i ↦ gaussianReal (θ i) 1) ∧
    ∫ x, x j * Real.exp (t * ∑ i, x i ^ 2) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) =
      θ j / (1 - 2 * t) * ncmMgf (Fintype.card ι) (∑ i, θ i ^ 2) t := by
  classical
  set f : ι → ℝ → ℝ := fun i y ↦ Real.exp (t * y ^ 2) * (if i = j then y else 1)
  set g : ι → ℝ → ℝ := fun i y ↦ Real.exp (t * y ^ 2) * (if i = j then |y| else 1)
  have hf : (fun x : ι → ℝ ↦ x j * Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, f i (x i) := by
    funext x
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Real.exp_sum, mul_comm]
  have hg : (fun x : ι → ℝ ↦ |x j| * Real.exp (t * ∑ i, x i ^ 2)) = fun x ↦ ∏ i, g i (x i) := by
    funext x
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Real.exp_sum, mul_comm]
  have hfi : ∀ i, Integrable (f i) (gaussianReal (θ i) 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [f, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.1
    · simp only [f, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).1
  have hgi : ∀ i, Integrable (g i) (gaussianReal (θ i) 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [g, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.2.2.1
    · simp only [g, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).1
  have hfv : ∀ i, ∫ y, f i y ∂(gaussianReal (θ i) 1) =
      Real.exp (θ i ^ 2 * t / (1 - 2 * t)) / √(1 - 2 * t) *
        (if i = j then θ i / (1 - 2 * t) else 1) := fun i ↦ by
    by_cases h : i = j
    · simp only [f, h, ↓reduceIte]; exact (ncm_tilt_moments (θ j) ht).2.2.2.1
    · simp only [f, h, ↓reduceIte, mul_one]; exact (ncm_tilt_moments (θ i) ht).2.1
  rw [hf, hg]
  refine ⟨Integrable.fintype_prod hfi, Integrable.fintype_prod hgi, ?_⟩
  rw [integral_fintype_prod_eq_prod]
  simp only [hfv, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [ncmMgf, ncm_rpow_half _ ht, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, inv_pow]
  ring

/-- Independent `N(θᵢ, 1)` coordinates: `Σᵢxᵢ² ~ χ²_{|ι|}(Σθᵢ²)` (F3 `nc_hasLaw` after writing
`N(θ, I)` as the shift of the standard Gaussian). -/
theorem ncm_map_sumSq {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (θ i) 1).map (fun x ↦ ∑ i, x i ^ 2) =
      ncChiSq (Fintype.card ι) (∑ i, θ i ^ 2) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨h1, -, -⟩ := gq_coord (HasLaw.id (μ := γ))
  have hm : Measurable fun z : EuclideanSpace ℝ ι ↦ WithLp.ofLp z := WithLp.measurable_ofLp 2 _
  have hpi : Measure.pi (fun i ↦ gaussianReal (θ i) 1) =
      γ.map (fun z ↦ θ + WithLp.ofLp z) := by
    have e : (fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z) =
        (fun x : ι → ℝ ↦ fun k ↦ x k + θ k) ∘ fun z ↦ WithLp.ofLp z := by
      funext z; ext k; simp [add_comm]
    rw [e, ← Measure.map_map (by fun_prop) hm]
    have h1' := h1.map_eq
    simp only [id_eq] at h1'
    rw [h1', Measure.pi_map_pi (fun k ↦ (measurable_add_const (θ k)).aemeasurable)]
    congr 1; funext k
    rw [gaussianReal_map_add_const, zero_add]
  have hm2 : Measurable fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z :=
    measurable_const.add hm
  rw [hpi, Measure.map_map (by fun_prop) hm2]
  have h := (nc_hasLaw (HasLaw.id (μ := γ)) (WithLp.toLp 2 θ)).map_eq
  simp only [id_eq] at h
  have e1 : (fun x : ι → ℝ ↦ ∑ i, x i ^ 2) ∘ (fun z : EuclideanSpace ℝ ι ↦ θ + WithLp.ofLp z) =
      fun z ↦ ‖z + WithLp.toLp 2 θ‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.add_apply,
      Pi.add_apply, add_comm]
  have e2 : ‖WithLp.toLp 2 θ‖ ^ 2 = ∑ i, θ i ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [e1, h, e2]

/-- `χ²ₖ(λ)` is the law of `Σᵢxᵢ²` for independent `N(θᵢ, 1)`, `i < k`, with `θ = √λ e₁`. -/
theorem ncm_eq_map {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = (Measure.pi fun i : Fin k ↦ gaussianReal (ncShift k lam i) 1).map
      (fun x ↦ ∑ i, x i ^ 2) := by
  have hsum : ∑ i : Fin k, ncShift k lam i ^ 2 = lam := by
    have h := nc_norm_ncShift hk hlam
    rwa [EuclideanSpace.real_norm_sq_eq] at h
  rw [ncm_map_sumSq, Fintype.card_fin, hsum]

/-- **The moment generating function of the noncentral chi-squared law**: for `k ≥ 1`, `λ ≥ 0`
and `t < 1/2`, `e^{tx}` is `χ²ₖ(λ)`-integrable and `E e^{tQ} = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}`. -/
theorem ncm_mgf {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x ↦ Real.exp (t * x)) (ncChiSq k lam) ∧
      mgf id (ncChiSq k lam) t = ncmMgf k lam t := by
  have hS : Measurable fun x : Fin k → ℝ ↦ ∑ i, x i ^ 2 := by fun_prop
  obtain ⟨hi, hv⟩ := ncm_pi_mgf (fun i : Fin k ↦ ncShift k lam i) ht
  have hsum : ∑ i : Fin k, ncShift k lam i ^ 2 = lam := by
    have h := nc_norm_ncShift hk hlam
    rwa [EuclideanSpace.real_norm_sq_eq] at h
  rw [hsum, Fintype.card_fin] at hv
  rw [ncm_eq_map hk hlam]
  refine ⟨(integrable_map_measure (by fun_prop) hS.aemeasurable).2 hi, ?_⟩
  rw [mgf, integral_map hS.aemeasurable (by fun_prop)]
  simpa using hv

/-- The Poisson weights `e^{−λ/2}(λ/2)ⁱ/i!` of (28.37) (Hansen, p. 918). -/
noncomputable def ncmW (lam : ℝ) (i : ℕ) : ℝ := Real.exp (-lam / 2) * (lam / 2) ^ i / i.factorial

theorem ncm_w_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (i : ℕ) : 0 ≤ ncmW lam i := by
  unfold ncmW; positivity

/-- The Poisson generating function: `Σᵢ wᵢ uⁱ = e^{−λ/2}e^{λu/2}`. -/
theorem ncm_hasSum_w_pow (lam u : ℝ) :
    HasSum (fun i ↦ ncmW lam i * u ^ i) (Real.exp (-lam / 2) * Real.exp (lam / 2 * u)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (lam / 2 * u : ℝ)).mul_left (Real.exp (-lam / 2))
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  funext i
  unfold ncmW
  rw [mul_pow]
  ring

/-- The Poisson weights sum to one. -/
theorem ncm_hasSum_w (lam : ℝ) : HasSum (ncmW lam) 1 := by
  have h := ncm_hasSum_w_pow lam 1
  simp only [one_pow, mul_one] at h
  rwa [← Real.exp_add, show -lam / 2 + lam / 2 = 0 by ring, Real.exp_zero] at h

/-- The Poisson recursion `2(i + 1)w_{i+1} = λwᵢ`. -/
theorem ncm_w_succ (lam : ℝ) (i : ℕ) : 2 * ((i : ℝ) + 1) * ncmW lam (i + 1) = lam * ncmW lam i := by
  unfold ncmW
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The Poisson mixture of central chi-squared laws `Σᵢ wᵢ χ²_{k+2i}`, `wᵢ = e^{−λ/2}(λ/2)ⁱ/i!`
(Hansen, (28.37), p. 918, at the level of laws). -/
noncomputable def ncmMix (k : ℕ) (lam : ℝ) : Measure ℝ :=
  Measure.sum fun i ↦ ENNReal.ofReal (ncmW lam i) • chiSq (k + 2 * i)

/-- The mixture is a probability measure. -/
theorem ncm_mix_isProbabilityMeasure {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (ncmMix k lam) := by
  constructor
  rw [ncmMix, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul]
  have h1 : ∀ i, chiSq (k + 2 * i) Set.univ = 1 := fun i ↦
    (chisq_isProbabilityMeasure (by omega)).measure_univ
  simp only [h1, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (ncm_w_nonneg hlam) (ncm_hasSum_w lam).summable,
    (ncm_hasSum_w lam).tsum_eq, ENNReal.ofReal_one]

/-- The moment generating function of the mixture: for `t < 1/2`,
`∫⁻ e^{tx} d(Σᵢwᵢχ²_{k+2i}) = (1 − 2t)^{−k/2}e^{λt/(1 − 2t)}`. -/
theorem ncm_mix_lintegral_exp {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ}
    (ht : t < 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(ncmMix k lam) = ENNReal.ofReal (ncmMgf k lam t) := by
  have hs : 0 < 1 - 2 * t := by linarith
  set c : ℝ := (√(1 - 2 * t))⁻¹
  have hc2 : c ^ 2 = (1 - 2 * t)⁻¹ := by rw [inv_pow, Real.sq_sqrt hs.le]
  have hterm : ∀ i, ENNReal.ofReal (ncmW lam i) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(chiSq (k + 2 * i)) =
      ENNReal.ofReal (c ^ k * (ncmW lam i * ((1 - 2 * t)⁻¹) ^ i)) := by
    intro i
    obtain ⟨hi, hv⟩ := chisq_mgf (k := k + 2 * i) (by omega) ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have e : ∫ x, Real.exp (t * x) ∂(chiSq (k + 2 * i)) = c ^ k * ((1 - 2 * t)⁻¹) ^ i := by
      rw [mgf] at hv
      simp only [id_eq] at hv
      rw [hv, ncm_rpow_half _ ht, ← hc2, ← pow_mul, ← pow_add]
    rw [e, ← ENNReal.ofReal_mul (ncm_w_nonneg hlam i)]
    congr 1; ring
  rw [ncmMix, lintegral_sum_measure]
  simp only [lintegral_smul_measure, smul_eq_mul, hterm]
  have hsum := (ncm_hasSum_w_pow lam (1 - 2 * t)⁻¹).mul_left (c ^ k)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by have := ncm_w_nonneg hlam i; positivity)
    hsum.summable, hsum.tsum_eq]
  congr 1
  rw [ncmMgf, ncm_rpow_half _ ht, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Hansen, (28.37)** at the level of laws: `χ²ₖ(λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · χ²_{k+2i}` for
`k ≥ 1`, `λ ≥ 0` (the two laws have the same moment generating function on `(−1/2, 1/2)`). -/
theorem ncm_eq_mix {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = ncmMix k lam := by
  have := nc_isProbabilityMeasure k lam
  have := ncm_mix_isProbabilityMeasure hk hlam
  have hmix : ∀ t ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2),
      Integrable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) ∧
        mgf id (ncmMix k lam) t = ncmMgf k lam t := by
    intro t ht
    have hl := ncm_mix_lintegral_exp hk hlam ht.2
    have hm : AEStronglyMeasurable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) := by fun_prop
    have hint : Integrable (fun x ↦ Real.exp (t * x)) (ncmMix k lam) :=
      (lintegral_ofReal_ne_top_iff_integrable hm
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).1 (by rw [hl]; exact ENNReal.ofReal_ne_top)
    refine ⟨hint, ?_⟩
    rw [mgf]
    simp only [id_eq]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hm, hl,
      ENNReal.toReal_ofReal]
    rw [ncmMgf]
    have : (0 : ℝ) < 1 / 2 - t := by linarith [ht.2]
    positivity
  refine chisq_ext_of_mgf (δ := 1 / 2) (by norm_num)
    (fun t ht ↦ (ncm_mgf hk hlam ht.2).1) (fun t ht ↦ (hmix t ht).1) (fun t ht ↦ ?_)
  rw [(ncm_mgf hk hlam ht.2).2, (hmix t ht).2]

/-- **Hansen, (28.37), the distribution function**: for every Borel set `B` (in particular
`B = (−∞, x]`, `F_k(x, λ) = Σᵢ wᵢ F_{k+2i}(x)`),
`P(χ²ₖ(λ) ∈ B) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · P(χ²_{k+2i} ∈ B)`. -/
theorem ncm_hasSum_apply {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {B : Set ℝ}
    (hB : MeasurableSet B) :
    HasSum (fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real B) ((ncChiSq k lam).real B) := by
  have hP : ∀ i, IsProbabilityMeasure (chiSq (k + 2 * i)) := fun i ↦
    chisq_isProbabilityMeasure (by omega)
  have hnn : ∀ i, 0 ≤ ncmW lam i * (chiSq (k + 2 * i)).real B := fun i ↦
    mul_nonneg (ncm_w_nonneg hlam i) measureReal_nonneg
  have hle : ∀ i, ncmW lam i * (chiSq (k + 2 * i)).real B ≤ ncmW lam i := fun i ↦
    mul_le_of_le_one_right (ncm_w_nonneg hlam i) measureReal_le_one
  have hsm : Summable fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real B :=
    Summable.of_nonneg_of_le hnn hle (ncm_hasSum_w lam).summable
  convert hsm.hasSum using 1
  rw [ncm_eq_mix hk hlam, measureReal_def, ncmMix, Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]
  have e : ∀ i, ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 * i) B =
      ENNReal.ofReal (ncmW lam i * (chiSq (k + 2 * i)).real B) := fun i ↦ by
    rw [ENNReal.ofReal_mul (ncm_w_nonneg hlam i), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsm, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- The noncentral distribution function as the Poisson mixture (Hansen, p. 918):
`F_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · F_{k+2i}(x)`. -/
theorem ncm_cdf {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    HasSum (fun i ↦ ncmW lam i * (chiSq (k + 2 * i)).real (Set.Iic x))
      ((ncChiSq k lam).real (Set.Iic x)) :=
  ncm_hasSum_apply hk hlam measurableSet_Iic

/-- The gamma density with rate `1/2` (the `χ²_{2a}` density): `x·g_a(x) = 2a·g_{a+1}(x)`. -/
theorem ncm_gammaPDF_mul_id {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gammaPDFReal a (1 / 2) x * x = 2 * a * gammaPDFReal (a + 1) (1 / 2) x := by
  unfold gammaPDFReal
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [not_le.2 hx]
  · simp [Real.zero_rpow ha.ne']
  · simp only [hx.le, ↓reduceIte]
    rw [show a + 1 - 1 = (a - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one,
      Real.rpow_add (by norm_num), Real.rpow_one, Real.Gamma_add_one ha.ne']
    have := Real.Gamma_pos_of_pos ha
    field_simp

/-- `χ²_r` weighted by `x` is `r·χ²_{r+2}`: `x f_r(x) = r f_{r+2}(x)`. -/
theorem ncm_chisq_withDensity_id {r : ℕ} (hr : 0 < r) :
    (chiSq r).withDensity (fun x ↦ ENNReal.ofReal x) = ENNReal.ofReal r • chiSq (r + 2) := by
  have hm : ∀ a, Measurable (gammaPDF a (1 / 2)) := fun a ↦
    (measurable_gammaPDFReal a _).ennreal_ofReal
  rw [chiSq, chiSq, gammaMeasure, gammaMeasure, ← withDensity_mul _ (hm _) (by fun_prop),
    ← withDensity_smul _ (hm _)]
  congr 1
  funext x
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha (by norm_num) x),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg r), ncm_gammaPDF_mul_id ha,
    show (((r + 2 : ℕ) : ℝ) / 2) = (r : ℝ) / 2 + 1 by push_cast; ring]
  congr 1; ring

/-- The terms of (28.37) are dominated by an exponential series:
`f_{k+2i}(x) ≤ f_k(x)xⁱ/i!` for `k ≥ 1`, `x > 0`. -/
theorem ncm_gammaPDF_le {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x ≤
      gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) / 2 := by
      have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
      positivity
    have h := ncm_gammaPDF_mul_id ha x
    have e : (((k + 2 * (i + 1) : ℕ) : ℝ) / 2) = ((k + 2 * i : ℕ) : ℝ) / 2 + 1 := by
      push_cast; ring
    rw [e]
    have h2 : gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2 + 1) (1 / 2) x =
        x / ((k + 2 * i : ℕ) : ℝ) * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x := by
      have hA : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k + 2 * i by omega)
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hA.ne',
        show x * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x =
          gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x * x from mul_comm _ _, h]
      ring
    rw [h2]
    have hK1 : ((i : ℝ) + 1) ≤ ((k + 2 * i : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      push_cast; linarith
    have hdiv : x / ((k + 2 * i : ℕ) : ℝ) ≤ x / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_left hx.le (by positivity) hK1
    have h0 := gammaPDFReal_nonneg ha (by norm_num : (0 : ℝ) < 1 / 2) x
    have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
    have h00 := gammaPDFReal_nonneg hk2 (by norm_num : (0 : ℝ) < 1 / 2) x
    calc x / ((k + 2 * i : ℕ) : ℝ) * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x
        ≤ x / ((i : ℝ) + 1) * (gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial) :=
          mul_le_mul hdiv ih h0 (by positivity)
      _ = gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ (i + 1) / (i + 1).factorial := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- Hansen, (28.37), p. 918: the noncentral chi-squared density
`f_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{k+2i}(x)`, with `f_r` the `χ²_r` density (Mathlib's gamma
density with shape `r/2` and rate `1/2`). -/
noncomputable def ncmDens (k : ℕ) (lam x : ℝ) : ℝ :=
  ∑' i, ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x

/-- The series (28.37) converges for `x > 0` (`k ≥ 1`, `λ ≥ 0`). -/
theorem ncm_dens_summable {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℝ} (hx : 0 < x) :
    Summable fun i ↦ ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x := by
  have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have hexp : Summable fun i : ℕ ↦ gammaPDFReal ((k : ℝ) / 2) (1 / 2) x * x ^ i / i.factorial := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial x).mul_left (gammaPDFReal ((k : ℝ) / 2) (1 / 2) x)
  have hpos : ∀ i : ℕ, (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) / 2 := fun i ↦ by
    have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
    positivity
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hexp
  · exact mul_nonneg (ncm_w_nonneg hlam i) (gammaPDFReal_nonneg (hpos i) (by norm_num) x)
  · have hw1 : ncmW lam i ≤ 1 := by
      have h := ncm_hasSum_w lam
      rw [← h.tsum_eq]
      exact h.summable.le_tsum i fun j _ ↦ ncm_w_nonneg hlam j
    calc ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x
        ≤ 1 * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x :=
          mul_le_mul_of_nonneg_right hw1 (gammaPDFReal_nonneg (hpos i) (by norm_num) x)
      _ ≤ _ := by rw [one_mul]; exact ncm_gammaPDF_le hk hx i

/-- **Hansen, (28.37)**, p. 918: the noncentral chi-squared law `χ²ₖ(λ)` of F3 (`ncChiSq`) has
the Poisson-mixture density `f_k(x, λ) = Σᵢ e^{−λ/2}(λ/2)ⁱ/i! · f_{k+2i}(x)` (`k ≥ 1`,
`λ ≥ 0`). -/
theorem ncm_density {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    ncChiSq k lam = volume.withDensity fun x ↦ ENNReal.ofReal (ncmDens k lam x) := by
  have hm : ∀ i, Measurable fun x ↦
      ENNReal.ofReal (ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x) :=
    fun i ↦ ((measurable_gammaPDFReal _ _).const_mul _).ennreal_ofReal
  have hterm : ∀ i, ENNReal.ofReal (ncmW lam i) • chiSq (k + 2 * i) = volume.withDensity
      fun x ↦ ENNReal.ofReal (ncmW lam i * gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x) := by
    intro i
    have hg : Measurable (gammaPDF (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2)) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [chiSq, gammaMeasure, ← withDensity_smul _ hg]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, gammaPDF]
    rw [ENNReal.ofReal_mul (ncm_w_nonneg hlam i)]
  rw [ncm_eq_mix hk hlam, ncmMix]
  simp_rw [hterm]
  rw [← withDensity_tsum hm]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  rw [ENNReal.tsum_apply]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h0 : ∀ i, gammaPDFReal (((k + 2 * i : ℕ) : ℝ) / 2) (1 / 2) x = 0 := fun i ↦ by
      simp [gammaPDFReal, not_le.2 hneg]
    rw [ncmDens]
    simp only [h0, mul_zero, ENNReal.ofReal_zero, tsum_zero]
  · rw [ncmDens, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ ?_) (ncm_dens_summable hk hlam hpos)]
    have : (0 : ℝ) < ((k + 2 * i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 2 * i by omega)
    exact mul_nonneg (ncm_w_nonneg hlam i) (gammaPDFReal_nonneg (by positivity) (by norm_num) x)

/-- **Hansen, Theorem 28.16** at the level of laws (the step used for (28.39), p. 919):
`x·f_k(x, λ) = k·f_{k+2}(x, λ) + λ·f_{k+4}(x, λ)`, i.e.
`(χ²ₖ(λ) weighted by x) = k·χ²_{k+2}(λ) + λ·χ²_{k+4}(λ)` for `k ≥ 1`, `λ ≥ 0`. -/
theorem ncm_withDensity_id {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) :
    (ncChiSq k lam).withDensity (fun x ↦ ENNReal.ofReal x) =
      ENNReal.ofReal k • ncChiSq (k + 2) lam + ENNReal.ofReal lam • ncChiSq (k + 4) lam := by
  rw [ncm_eq_mix hk hlam, ncm_eq_mix (by omega) hlam, ncm_eq_mix (by omega) hlam, ncmMix, ncmMix,
    ncmMix, withDensity_sum]
  have hc : ∀ i : ℕ, (chiSq (k + 2 * i)).withDensity (fun x ↦ ENNReal.ofReal x) =
      ENNReal.ofReal ((k + 2 * i : ℕ) : ℝ) • chiSq (k + 2 * i + 2) := fun i ↦
    ncm_chisq_withDensity_id (by omega)
  simp_rw [withDensity_smul_measure, hc]
  ext B hB
  simp only [Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ hB, smul_eq_mul]
  have hsplit : ∀ i : ℕ, ENNReal.ofReal (ncmW lam i) *
      (ENNReal.ofReal ((k + 2 * i : ℕ) : ℝ) * chiSq (k + 2 * i + 2) B) =
      ENNReal.ofReal k * (ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 + 2 * i) B) +
        ENNReal.ofReal (2 * (i : ℝ)) * ENNReal.ofReal (ncmW lam i) * chiSq (k + 2 * i + 2) B := by
    intro i
    have e1 : k + 2 * i + 2 = k + 2 + 2 * i := by ring
    rw [show (((k + 2 * i : ℕ) : ℝ)) = (k : ℝ) + 2 * (i : ℝ) by push_cast; ring,
      ENNReal.ofReal_add (Nat.cast_nonneg k) (by positivity), e1]
    ring
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  congr 1
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, zero_mul, zero_add]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hlam]
  have hw := ncm_w_succ lam i
  push_cast at hw ⊢
  rw [hw, show k + 2 * (i + 1) + 2 = k + 4 + 2 * i by ring]

/-- `χ²_r` charges every interval `(0, c)`, `c > 0` (its density is positive on `(0, ∞)`). -/
theorem ncm_chisq_Ioo_pos {r : ℕ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    0 < chiSq r (Set.Ioo 0 c) := by
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  have hg : Measurable (gammaPDF ((r : ℝ) / 2) (1 / 2)) :=
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [pos_iff_ne_zero, chiSq, gammaMeasure, ne_eq, withDensity_apply_eq_zero hg]
  have e : {x | gammaPDF ((r : ℝ) / 2) (1 / 2) x ≠ 0} ∩ Set.Ioo 0 c = Set.Ioo 0 c := by
    refine Set.inter_eq_right.2 fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact gammaPDFReal_pos ha (by norm_num) hx.1
  rw [e, Real.volume_Ioo, sub_zero]
  exact (ENNReal.ofReal_pos.2 hc).ne'

/-- The noncentral `χ²ₖ(λ)` charges every interval `(0, c)`, `c > 0` (it dominates
`e^{−λ/2}χ²ₖ`). -/
theorem ncm_Ioo_pos {k : ℕ} (hk : 0 < k) {lam : ℝ} (hlam : 0 ≤ lam) {c : ℝ} (hc : 0 < c) :
    0 < ncChiSq k lam (Set.Ioo 0 c) := by
  rw [ncm_eq_mix hk hlam, ncmMix, Measure.sum_apply _ measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  simp only [Measure.smul_apply, smul_eq_mul, mul_zero, add_zero]
  refine ENNReal.mul_pos ?_ (ncm_chisq_Ioo_pos hk hc).ne'
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, ncmW, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one]
  exact Real.exp_pos _

end Econometrics.SamplingDistributions
