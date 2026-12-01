/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFSamplingDistributions.NormalCdf
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stein's lemma

Shared infrastructure (Foundations F3) for Hansen, *Econometrics* (2022), §§28.19–28.20,
pp. 895–897 (shrinkage and the James–Stein estimator, Theorem 28.12, whose proof Hansen defers to
*Probability and Statistics for Economists*, Theorem 15.3; the proof there rests on Stein's
lemma, which this module provides).

Proved:
* the scalar Stein identity: if `Z ~ N(μ, σ²)` and `g` is differentiable with `g'(Z)`, `g(Z)` and
  `(Z − μ)g(Z)` integrable, then `E[(Z − μ)g(Z)] = σ² E[g'(Z)]` (`stein_scalar`); Gaussian
  integration by parts on the line;
* the multivariate (coordinate) Stein identity: if `Z` has independent coordinates
  `Zₖ ~ N(μₖ, σ²)` (the law `N(μ, σ²I)` as a product), then
  `E[(Zᵢ − μᵢ)g(Z)] = σ² E[∂ᵢg(Z)]`, where `g` need only be differentiable in the `i`-th
  coordinate for almost every value of the other coordinates (`stein_coord`) — the generality the
  James–Stein function `x/‖x‖²`, singular at the origin, needs; and the divergence form
  `E[(Z − μ)'g(Z)] = σ² E[∇·g(Z)]` (`stein_div`);
* instances showing the hypotheses are met: `E[(Z − μ)Z] = σ²` (`stein_scalar_id`,
  `stein_coord_id`).
-/

namespace Econometrics.SamplingDistributions

open MeasureTheory ProbabilityTheory NNReal

/-- The derivative of the normal density: `f'(x) = −((x − μ)/σ²) f(x)`. -/
theorem stein_hasDerivAt_pdf (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-((x - μ) / v) * gaussianPDFReal μ v x) x := by
  have hv' : (0 : ℝ) < v := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * v)) (-((x - μ) / v)) x := by
    have h := ((hasDerivAt_id' x).sub_const μ).pow 2 |>.neg.div_const (2 * (v : ℝ))
    convert h using 1
    norm_num
    field_simp
  have h2 := h1.exp.const_mul (√(2 * Real.pi * v))⁻¹
  convert h2 using 1
  · exact gaussianPDFReal_def μ v
  · change -((x - μ) / v) * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))) = _
    ring

/-- Integrability against `N(μ, σ²)` is Lebesgue integrability against its density. -/
theorem stein_integrable_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (f : ℝ → ℝ) :
    Integrable f (gaussianReal μ v) ↔ Integrable (fun x ↦ gaussianPDFReal μ v x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

/-- **Stein's lemma** (the tool behind Hansen, Theorem 28.12, p. 896, proved in *Probability and
Statistics for Economists*, Theorem 15.3): if `Z ~ N(μ, σ²)`, `σ² > 0`, and `g` is
differentiable with `g'(Z)`, `g(Z)` and `(Z − μ)g(Z)` integrable, then
`E[(Z − μ)g(Z)] = σ² E[g'(Z)]`. -/
theorem stein_scalar (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Integrable g' (gaussianReal μ v))
    (hxg : Integrable (fun x ↦ (x - μ) * g x) (gaussianReal μ v))
    (hgi : Integrable g (gaussianReal μ v)) :
    ∫ x, (x - μ) * g x ∂(gaussianReal μ v) = v * ∫ x, g' x ∂(gaussianReal μ v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [stein_integrable_iff μ hv] at hg' hxg hgi
  set p := gaussianPDFReal μ v
  have i1 : Integrable (g * fun x ↦ -((x - μ) / v) * p x) := by
    have := hxg.const_mul (-(1 / (v : ℝ)))
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply]
    field_simp
  have i2 : Integrable (g' * p) := hg'.congr (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, mul_comm])
  have i3 : Integrable (g * p) := hgi.congr (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, mul_comm])
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hg x)
    (fun x _ ↦ stein_hasDerivAt_pdf μ hv x) i1 i2 i3
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have e1 : ∫ x, p x * ((x - μ) * g x) = -(v * ∫ x, g x * (-((x - μ) / v) * p x)) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    field_simp
  rw [e1, hibp]
  have e2 : ∫ x, g' x * p x = ∫ x, p x * g' x := by simp_rw [mul_comm]
  rw [e2]
  ring

/-- Non-vacuity of `stein_scalar`: with `g(z) = z` it gives `E[(Z − μ)Z] = σ²`. -/
theorem stein_scalar_id (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (x - μ) * x ∂(gaussianReal μ v) = v := by
  have hm := memLp_id_gaussianReal (μ := μ) (v := v) 2
  have hi1 : Integrable (fun x : ℝ ↦ x) (gaussianReal μ v) := (memLp_id_gaussianReal 1).integrable
    le_rfl
  have hi2 : Integrable (fun x : ℝ ↦ (x - μ) * x) (gaussianReal μ v) := by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μ v) := hm.integrable_sq
    refine (h2.sub (hi1.const_mul μ)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  rw [stein_scalar μ hv (g := fun x ↦ x) (g' := fun _ ↦ 1) (fun x ↦ hasDerivAt_id' x)
    (integrable_const 1) hi2 hi1]
  simp

/-- **Stein's lemma, multivariate (coordinate) form** (for Hansen, Theorem 28.12): let `Z` have
independent coordinates `Zₖ ~ N(μₖ, σ²)` (the law `N(μ, σ²I)` on `ℝⁿ⁺¹`, as a product). If for
almost every value `y` of the other coordinates the section `s ↦ g(y with i-th coordinate s)` is
differentiable with derivative `∂ᵢg`, and `(Zᵢ − μᵢ)g(Z)`, `∂ᵢg(Z)` and `g(Z)` are integrable, then
`E[(Zᵢ − μᵢ)g(Z)] = σ² E[∂ᵢg(Z)]`. -/
theorem stein_coord {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin (n + 1))
    {g dg : (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ᵐ y ∂(Measure.pi fun j : Fin n ↦ gaussianReal (μ (i.succAbove j)) v), ∀ t,
      HasDerivAt (fun s ↦ g (i.insertNth s y)) (dg (i.insertNth t y)) t)
    (h1 : Integrable (fun x ↦ (x i - μ i) * g x) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h2 : Integrable dg (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h3 : Integrable g (Measure.pi fun k ↦ gaussianReal (μ k) v)) :
    ∫ x, (x i - μ i) * g x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) =
      v * ∫ x, dg x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) := by
  set γ : Fin (n + 1) → Measure ℝ := fun k ↦ gaussianReal (μ k) v
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e.symm ((γ i).prod (Measure.pi fun j ↦ γ (i.succAbove j)))
      (Measure.pi γ) := (measurePreserving_piFinSuccAbove γ i).symm
  have he : ∀ z : ℝ × (Fin n → ℝ), e.symm z = i.insertNth z.1 z.2 := fun z ↦ rfl
  have j1 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h1
  have j2 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h2
  have j3 := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 h3
  rw [← hmp.integral_comp' (fun x ↦ (x i - μ i) * g x), ← hmp.integral_comp' dg,
    integral_prod_symm (fun z ↦ (e.symm z i - μ i) * g (e.symm z)) j1,
    integral_prod_symm (fun z ↦ dg (e.symm z)) j2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hd, j1.prod_left_ae, j2.prod_left_ae, j3.prod_left_ae] with y hy a1 a2 a3
  simp only [Function.comp_apply, he, Fin.insertNth_apply_same] at a1 a2 a3 ⊢
  exact stein_scalar (μ i) hv hy a2 a1 a3

/-- **Stein's lemma, divergence form** (the identity behind Hansen, Theorem 28.12):
for `Z ~ N(μ, σ²I)` as in `stein_coord` and a vector field `g = (gᵢ)` with partial derivatives
`∂ᵢgᵢ`, `E[(Z − μ)'g(Z)] = σ² E[∇·g(Z)]`, `∇·g = ∑ᵢ ∂ᵢgᵢ`. -/
theorem stein_div {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {g dg : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ i, ∀ᵐ y ∂(Measure.pi fun j : Fin n ↦ gaussianReal (μ (i.succAbove j)) v), ∀ t,
      HasDerivAt (fun s ↦ g i (i.insertNth s y)) (dg i (i.insertNth t y)) t)
    (h1 : ∀ i, Integrable (fun x ↦ (x i - μ i) * g i x) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h2 : ∀ i, Integrable (dg i) (Measure.pi fun k ↦ gaussianReal (μ k) v))
    (h3 : ∀ i, Integrable (g i) (Measure.pi fun k ↦ gaussianReal (μ k) v)) :
    ∫ x, ∑ i, (x i - μ i) * g i x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) =
      v * ∫ x, ∑ i, dg i x ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) := by
  rw [integral_finsetSum _ fun i _ ↦ h1 i, integral_finsetSum _ fun i _ ↦ h2 i,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ stein_coord μ hv i (hd i) (h1 i) (h2 i) (h3 i)

/-- Non-vacuity of `stein_coord`: with `g(z) = zᵢ` it gives `E[(Zᵢ − μᵢ)Zᵢ] = σ²`. -/
theorem stein_coord_id {n : ℕ} (μ : Fin (n + 1) → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (i : Fin (n + 1)) :
    ∫ x, (x i - μ i) * x i ∂(Measure.pi fun k ↦ gaussianReal (μ k) v) = v := by
  have hev := measurePreserving_eval (fun k ↦ gaussianReal (μ k) v) i
  have hm := memLp_id_gaussianReal (μ := μ i) (v := v) 2
  have hi1 : Integrable (fun x : ℝ ↦ x) (gaussianReal (μ i) v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hi2 : Integrable (fun x : ℝ ↦ (x - μ i) * x) (gaussianReal (μ i) v) := by
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal (μ i) v) := hm.integrable_sq
    refine (h2.sub (hi1.const_mul (μ i))).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.sub_apply]; ring
  rw [stein_coord μ hv i (g := fun x ↦ x i) (dg := fun _ ↦ 1)
    (ae_of_all _ fun y t ↦ by simpa using hasDerivAt_id' t)
    (hev.integrable_comp_of_integrable hi2) (integrable_const 1)
    (hev.integrable_comp_of_integrable hi1)]
  simp

end Econometrics.SamplingDistributions
