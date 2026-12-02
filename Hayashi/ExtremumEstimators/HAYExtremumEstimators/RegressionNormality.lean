/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.NormalRegression
import EMFSamplingDistributions.NormalCdf
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import EMFAsymptotics.ContinuousMapping

/-!
# Asymptotic normality in the normal linear regression model (Hayashi, Example 7.10)

Score, Hessian and the information matrix equality for (7.3.16),
`log f(y | x; β, σ²) = −½log(2π) − ½log(σ²) − (y − x'β)²/(2σ²)` (`nrLogF`), with derivatives
taken with respect to `σ²` (Hayashi's footnote 14).

* `rnScoreB`, `rnScoreS`, `eq_7_3_17_score` ((7.3.17)): `s(w; θ) = ((1/σ²)x ε̂, −1/(2σ²) +
  ε̂²/(2σ⁴))`, `ε̂ = y − x'β`, as the derivative of `θ ↦ log f` along every direction
  `d = (h, k)`: `s'd = (1/σ²)ε̂ x'h + (−1/(2σ²) + ε̂²/(2σ⁴))k`.
* `rnHess`, `eq_7_3_17_hessian`: the Hessian as the bilinear form
  `d'Hd' = −(x'h)(x'h')/σ² − ε̂[(x'h)k' + k(x'h')]/σ⁴ + (1/(2σ⁴) − ε̂²/σ⁶)kk'`;
  `eq_7_3_17_outer`: the entries of `s s'`.
* `rn_gauss_moments`: `E ε = 0`, `E ε² = σ²`, `E ε³ = 0`, `E ε⁴ = 3σ⁴` for `ε ~ N(0, σ²)`
  (Hayashi, p. 477), by integration by parts against `φ`.
* `rn_cond_ime` (Review Question 7.3.2, the conditional information matrix equality): given
  `x`, with `y = x'β₀ + ε`, `ε ~ N(0, σ₀²)`: `E[s | x] = 0` and `−E[H | x] = E[ss' | x]`, both
  equal to `diag(xx'/σ₀², 1/(2σ₀⁴))`.
* `eq_7_3_18` ((7.3.18)): for `ε` independent of `x`,
  `−E[H(w; θ₀)] = E[s s'] = diag(E(xx')/σ₀², 1/(2σ₀⁴))`, as bilinear forms.
* `eq_7_3_19` ((7.3.19)): at consistent `(β̃, σ̃²)` the average Hessian, a continuous function
  of the sample moments (`rnHbarF`), converges to `−diag(E(xx')/σ₀², 1/(2σ₀⁴))`.
* `rn_hbar_ml`, `rn_first_avar` (Review Question 7.3.3): at the ML estimate the first estimator
  (7.3.14) of `Avar(θ̂)` is block diagonal with `β`-block `σ̂²((1/n)Σ x_t x_t')⁻¹`.
  **Printed error**: the printed answer is "No"; the correct answer is "yes". The second
  estimator (7.3.15) does differ (`rn_opg_ne`).
* Non-vacuity: `eq_7_3_18_instance`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Hayashi.FiniteSampleOLS Econometrics.Asymptotics
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, (7.3.17), p. 476: the `β`-part of the score, `(1/σ²)x ε̂`, `ε̂ = y − x'β`. -/
noncomputable def rnScoreB {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : Fin K → ℝ :=
  fun i => (w.1 - w.2 ⬝ᵥ θ.1) / θ.2 * w.2 i

/-- Hayashi, (7.3.17): the `σ²`-part of the score, `−1/(2σ²) + ε̂²/(2σ⁴)`. -/
noncomputable def rnScoreS {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  -1 / (2 * θ.2) + (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / (2 * θ.2 ^ 2)

/-- The score in direction `d = (h, k)`: `s(w; θ)'d`. -/
noncomputable def rnScore {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ d : (Fin K → ℝ) × ℝ) : ℝ :=
  rnScoreB w θ ⬝ᵥ d.1 + rnScoreS w θ * d.2

/-- Hayashi, (7.3.17), p. 476: the Hessian as a bilinear form in the directions
`d = (h, k)`, `d' = (h', k')`, with blocks `−xx'/σ²`, `−xε̂/σ⁴` and `1/(2σ⁴) − ε̂²/σ⁶`. -/
noncomputable def rnHess {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ d d' : (Fin K → ℝ) × ℝ) : ℝ :=
  -((w.2 ⬝ᵥ d.1) * (w.2 ⬝ᵥ d'.1)) / θ.2 -
    (w.1 - w.2 ⬝ᵥ θ.1) * ((w.2 ⬝ᵥ d.1) * d'.2 + d.2 * (w.2 ⬝ᵥ d'.1)) / θ.2 ^ 2 +
    (1 / (2 * θ.2 ^ 2) - (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / θ.2 ^ 3) * d.2 * d'.2

/-- The score in direction `d` in closed form. -/
theorem rn_score_eq {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ d : (Fin K → ℝ) × ℝ) :
    rnScore w θ d = (w.1 - w.2 ⬝ᵥ θ.1) / θ.2 * (w.2 ⬝ᵥ d.1) +
      (-1 / (2 * θ.2) + (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / (2 * θ.2 ^ 2)) * d.2 := by
  simp only [rnScore, rnScoreB, rnScoreS, dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Hayashi, (7.3.17)**, p. 476, the score: for `σ² > 0`, the derivative of
`θ ↦ log f(y | x; θ)` along `d = (h, k)` is `s(w; θ)'d`. -/
theorem eq_7_3_17_score {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2)
    (d : (Fin K → ℝ) × ℝ) :
    HasDerivAt (fun t : ℝ => nrLogF w (θ + t • d)) (rnScore w θ d) 0 := by
  have hv : HasDerivAt (fun t : ℝ => θ.2 + t * d.2) d.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add θ.2
  have he : HasDerivAt (fun t : ℝ => w.1 - w.2 ⬝ᵥ θ.1 - t * (w.2 ⬝ᵥ d.1)) (-(w.2 ⬝ᵥ d.1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.2 ⬝ᵥ d.1)).const_sub (w.1 - w.2 ⬝ᵥ θ.1)
  have hv0 : θ.2 + 0 * d.2 ≠ 0 := by simpa using hσ.ne'
  have h2v0 : 2 * (θ.2 + 0 * d.2) ≠ 0 := by simpa using hσ.ne'
  have hf := ((hv.log hv0).const_mul (1 / 2 : ℝ)).const_sub (-(1 / 2) * Real.log (2 * Real.pi))
    |>.sub ((he.pow 2).div (hv.const_mul 2) h2v0)
  convert hf using 1
  · funext t
    simp only [nrLogF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      dotProduct_add, dotProduct_smul, Pi.sub_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · rw [rn_score_eq]
    simp only [zero_mul, add_zero, sub_zero, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring

/-- **Hayashi, (7.3.17)**, the Hessian: for `σ² > 0`, the derivative along `d` of
`θ ↦ s(w; θ)'d'` is `d'H(w; θ)d'` (`rnHess`). -/
theorem eq_7_3_17_hessian {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2)
    (d d' : (Fin K → ℝ) × ℝ) :
    HasDerivAt (fun t : ℝ => rnScore w (θ + t • d) d') (rnHess w θ d d') 0 := by
  have hv : HasDerivAt (fun t : ℝ => θ.2 + t * d.2) d.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add θ.2
  have he : HasDerivAt (fun t : ℝ => w.1 - w.2 ⬝ᵥ θ.1 - t * (w.2 ⬝ᵥ d.1)) (-(w.2 ⬝ᵥ d.1)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.2 ⬝ᵥ d.1)).const_sub (w.1 - w.2 ⬝ᵥ θ.1)
  have hv0 : θ.2 + 0 * d.2 ≠ 0 := by simpa using hσ.ne'
  have h1 := (he.div hv hv0).mul_const (w.2 ⬝ᵥ d'.1)
  have h2 := ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div (hv.const_mul 2)
    (by simpa using hσ.ne')).add ((he.pow 2).div ((hv.pow 2).const_mul 2)
      (by simpa using hσ.ne'))
  have hf := h1.add (h2.mul_const d'.2)
  convert hf using 1
  · funext t
    rw [rn_score_eq]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      dotProduct_add, dotProduct_smul, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
    ring
  · simp only [rnHess, zero_mul, add_zero, sub_zero, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring

/-- **Hayashi, (7.3.17)**, the outer product `s(w; θ)s(w; θ)'`: its blocks are
`x x' ε̂²/σ⁴`, `−x ε̂/(2σ⁴) + x ε̂³/(2σ⁶)` and `1/(4σ⁴) − ε̂²/(2σ⁶) + ε̂⁴/(4σ⁸)`. -/
theorem eq_7_3_17_outer {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2)
    (i j : Fin K) :
    rnScoreB w θ i * rnScoreB w θ j = w.2 i * w.2 j * (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / θ.2 ^ 2 ∧
      rnScoreB w θ i * rnScoreS w θ = -(w.2 i * (w.1 - w.2 ⬝ᵥ θ.1)) / (2 * θ.2 ^ 2) +
        w.2 i * (w.1 - w.2 ⬝ᵥ θ.1) ^ 3 / (2 * θ.2 ^ 3) ∧
      rnScoreS w θ ^ 2 = 1 / (4 * θ.2 ^ 2) - (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / (2 * θ.2 ^ 3) +
        (w.1 - w.2 ⬝ᵥ θ.1) ^ 4 / (4 * θ.2 ^ 4) := by
  have := hσ.ne'
  simp only [rnScoreB, rnScoreS]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; try ring)

/-! ### Moments of the normal distribution -/

/-- Integration by parts against `φ`: `∫ x^(k+2) φ = (k + 1) ∫ x^k φ`. -/
theorem rn_pow_pdf (k : ℕ) :
    ∫ x, x ^ (k + 2) * normPDF x = (k + 1) * ∫ x, x ^ k * normPDF x := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x : ℝ => x ^ (k + 1))
    (v := fun x => -normPDF x) (u' := fun x => (k + 1 : ℝ) * x ^ k)
    (v' := fun x => x * normPDF x)
    (fun x _ => by convert hasDerivAt_pow (k + 1) x using 1; push_cast; ring)
    (fun x _ => by convert (ncdf_hasDerivAt_pdf x).neg using 1; ring)
    (by
      refine (ncdf_integrable_pow_mul_pdf (k + 2)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]
      ring)
    (by
      refine ((ncdf_integrable_pow_mul_pdf k).const_mul (-(k + 1 : ℝ))).congr
        (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]
      ring)
    (by
      refine (ncdf_integrable_pow_mul_pdf (k + 1)).neg.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring)
  have e1 : (fun x : ℝ => x ^ (k + 1) * (x * normPDF x)) = fun x => x ^ (k + 2) * normPDF x := by
    funext x
    ring
  have e2 : (fun x : ℝ => (k + 1 : ℝ) * x ^ k * -normPDF x) =
      fun x => -((k + 1 : ℝ) * (x ^ k * normPDF x)) := by
    funext x
    ring
  rw [e1, e2, integral_neg, integral_const_mul, neg_neg] at h
  exact h

/-- `∫ x φ(x) dx = 0` (integration by parts with `u = 1`). -/
theorem rn_pow_one_pdf : ∫ x, x ^ 1 * normPDF x = 0 := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun _ : ℝ => (1 : ℝ))
    (v := fun x => -normPDF x) (u' := fun _ => (0 : ℝ)) (v' := fun x => x * normPDF x)
    (fun x _ => hasDerivAt_const x 1)
    (fun x _ => by convert (ncdf_hasDerivAt_pdf x).neg using 1; ring)
    ((ncdf_integrable_pow_mul_pdf 1).congr (ae_of_all _ fun x => by simp))
    ((integrable_zero ℝ ℝ volume).congr (ae_of_all _ fun x => by simp))
    (ncdf_integrable_pdf.neg.congr (ae_of_all _ fun x => by simp))
  simpa using h

/-- The standard normal moments `∫ φ = 1`, `∫ xφ = 0`, `∫ x²φ = 1`, `∫ x³φ = 0`,
`∫ x⁴φ = 3`. -/
theorem rn_std_moments :
    ∫ x, x ^ 0 * normPDF x = 1 ∧ ∫ x, x ^ 1 * normPDF x = 0 ∧ ∫ x, x ^ 2 * normPDF x = 1 ∧
      ∫ x, x ^ 3 * normPDF x = 0 ∧ ∫ x, x ^ 4 * normPDF x = 3 := by
  have h0 : ∫ x, x ^ 0 * normPDF x = 1 := by
    simpa [normPDF] using integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have h2 : ∫ x, x ^ 2 * normPDF x = 1 := by
    have := rn_pow_pdf 0
    rw [h0] at this
    simpa using this
  have h3 : ∫ x, x ^ 3 * normPDF x = 0 := by
    have := rn_pow_pdf 1
    rw [rn_pow_one_pdf] at this
    simpa using this
  have h4 : ∫ x, x ^ 4 * normPDF x = 3 := by
    have := rn_pow_pdf 2
    rw [h2] at this
    norm_num at this
    exact this
  exact ⟨h0, rn_pow_one_pdf, h2, h3, h4⟩

/-- `N(0, σ²)` is the image of `N(0, 1)` under `z ↦ σz`, `σ = √σ²`. -/
theorem rn_gauss_map {s2 : ℝ} (hs : 0 < s2) :
    (gaussianReal 0 1).map (fun z => √s2 * z) = gaussianReal 0 (Real.toNNReal s2) := by
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [Real.sq_sqrt hs.le, max_eq_left hs.le]

/-- The moment `E ε^k = σ^k ∫ z^k φ(z) dz` of `ε ~ N(0, σ²)`. -/
theorem rn_gauss_pow {s2 : ℝ} (hs : 0 < s2) (k : ℕ) :
    ∫ e, e ^ k ∂gaussianReal 0 (Real.toNNReal s2) = √s2 ^ k * ∫ z, z ^ k * normPDF z := by
  rw [← rn_gauss_map hs, integral_map (by fun_prop) (by fun_prop)]
  have h := ncdf_setIntegral_eq MeasurableSet.univ (fun z => (√s2 * z) ^ k)
  simp only [Measure.restrict_univ] at h
  rw [h, ← integral_const_mul]
  congr 1
  funext z
  ring

/-- Hayashi, p. 477: for `ε ~ N(0, σ²)`, `E ε = 0`, `E ε² = σ²`, `E ε³ = 0`, `E ε⁴ = 3σ⁴`, and
the polynomial moment `E[a + bε + cε² + dε³ + fε⁴] = a + cσ² + 3fσ⁴`. -/
theorem rn_gauss_moments {s2 : ℝ} (hs : 0 < s2) (a b c d f : ℝ) :
    ∫ e, (a + b * e + c * e ^ 2 + d * e ^ 3 + f * e ^ 4) ∂gaussianReal 0 (Real.toNNReal s2) =
      a + c * s2 + 3 * f * s2 ^ 2 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := rn_std_moments
  have hi : ∀ k : ℕ, Integrable (fun e : ℝ => e ^ k) (gaussianReal 0 (Real.toNNReal s2)) :=
    fun k => (memLp_id_gaussianReal (k : ℝ≥0)).integrable_norm_pow' |>.mono' (by fun_prop)
      (ae_of_all _ fun e => by simp [Real.norm_eq_abs])
  set N := gaussianReal 0 (Real.toNNReal s2)
  have i0 : Integrable (fun _ : ℝ => a) N := integrable_const a
  have i1 : Integrable (fun e : ℝ => b * e) N := by simpa using (hi 1).const_mul b
  have i2 : Integrable (fun e : ℝ => c * e ^ 2) N := (hi 2).const_mul c
  have i3 : Integrable (fun e : ℝ => d * e ^ 3) N := (hi 3).const_mul d
  have i4 : Integrable (fun e : ℝ => f * e ^ 4) N := (hi 4).const_mul f
  have i01 : Integrable (fun e : ℝ => a + b * e) N := i0.add i1
  have i012 : Integrable (fun e : ℝ => a + b * e + c * e ^ 2) N := i01.add i2
  have i0123 : Integrable (fun e : ℝ => a + b * e + c * e ^ 2 + d * e ^ 3) N := i012.add i3
  rw [integral_add i0123 i4, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  have e1 := rn_gauss_pow hs 1
  have e2 := rn_gauss_pow hs 2
  have e3 := rn_gauss_pow hs 3
  have e4 := rn_gauss_pow hs 4
  simp only [pow_one] at e1 h1
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  rw [h4] at e4
  rw [e1, e2, e3, e4, Real.sq_sqrt hs.le]
  have : √s2 ^ 4 = s2 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hs.le]
  rw [this]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_zero, mul_one]
  ring

/-- The score at `θ₀` along `d` as a polynomial in the error `e = y − x'β₀`. -/
theorem rn_score_poly {K : ℕ} (x β₀ : Fin K → ℝ) {s2 : ℝ} (hs : 0 < s2)
    (d : (Fin K → ℝ) × ℝ) (e : ℝ) :
    rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d =
      -d.2 / (2 * s2) + (x ⬝ᵥ d.1) / s2 * e + d.2 / (2 * s2 ^ 2) * e ^ 2 := by
  have := hs.ne'
  rw [rn_score_eq]
  simp only [add_sub_cancel_left]
  field_simp
  ring

/-- The Hessian form at `θ₀` as a polynomial in the error `e = y − x'β₀`. -/
theorem rn_hess_poly {K : ℕ} (x β₀ : Fin K → ℝ) {s2 : ℝ} (hs : 0 < s2)
    (d d' : (Fin K → ℝ) × ℝ) (e : ℝ) :
    rnHess (x ⬝ᵥ β₀ + e, x) (β₀, s2) d d' =
      (-((x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1)) / s2 + d.2 * d'.2 / (2 * s2 ^ 2)) +
        (-((x ⬝ᵥ d.1) * d'.2 + d.2 * (x ⬝ᵥ d'.1)) / s2 ^ 2) * e +
        (-(d.2 * d'.2) / s2 ^ 3) * e ^ 2 := by
  have := hs.ne'
  simp only [rnHess, add_sub_cancel_left]
  field_simp
  ring

/-- **Hayashi, Review Question 7.3.2** (p. 486), the conditional information matrix equality
for the linear regression model: given `x`, with `y = x'β₀ + ε` and `ε ~ N(0, σ₀²)`,
`E[s(w; θ₀) | x] = 0` and `−E[H(w; θ₀) | x] = E[s(w; θ₀)s(w; θ₀)' | x]`, and both are
`diag(xx'/σ₀², 1/(2σ₀⁴))` (all as forms in the directions `d`, `d'`). -/
theorem rn_cond_ime {K : ℕ} (x β₀ : Fin K → ℝ) {s2 : ℝ} (hs : 0 < s2) :
    (∀ d, ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d ∂gaussianReal 0 (Real.toNNReal s2) = 0) ∧
      (∀ d d', -∫ e, rnHess (x ⬝ᵥ β₀ + e, x) (β₀, s2) d d' ∂gaussianReal 0 (Real.toNNReal s2) =
        ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2)) ∧
      ∀ d d', ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2) =
        (x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) := by
  have hne := hs.ne'
  have hsc : ∀ d, (fun e => rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d) = fun e =>
      -d.2 / (2 * s2) + (x ⬝ᵥ d.1) / s2 * e + d.2 / (2 * s2 ^ 2) * e ^ 2 + 0 * e ^ 3 +
        0 * e ^ 4 := fun d => by
    funext e
    rw [rn_score_poly x β₀ hs]
    ring
  have hpr : ∀ d d', (fun e => rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d *
      rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d') = fun e =>
      (-d.2 / (2 * s2)) * (-d'.2 / (2 * s2)) +
        ((-d.2 / (2 * s2)) * ((x ⬝ᵥ d'.1) / s2) + ((x ⬝ᵥ d.1) / s2) * (-d'.2 / (2 * s2))) * e +
        ((-d.2 / (2 * s2)) * (d'.2 / (2 * s2 ^ 2)) + ((x ⬝ᵥ d.1) / s2) * ((x ⬝ᵥ d'.1) / s2) +
          (d.2 / (2 * s2 ^ 2)) * (-d'.2 / (2 * s2))) * e ^ 2 +
        (((x ⬝ᵥ d.1) / s2) * (d'.2 / (2 * s2 ^ 2)) + (d.2 / (2 * s2 ^ 2)) * ((x ⬝ᵥ d'.1) / s2)) *
          e ^ 3 +
        ((d.2 / (2 * s2 ^ 2)) * (d'.2 / (2 * s2 ^ 2))) * e ^ 4 := fun d d' => by
    funext e
    rw [rn_score_poly x β₀ hs, rn_score_poly x β₀ hs]
    ring
  have hhe : ∀ d d', (fun e => rnHess (x ⬝ᵥ β₀ + e, x) (β₀, s2) d d') = fun e =>
      (-((x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1)) / s2 + d.2 * d'.2 / (2 * s2 ^ 2)) +
        (-((x ⬝ᵥ d.1) * d'.2 + d.2 * (x ⬝ᵥ d'.1)) / s2 ^ 2) * e +
        (-(d.2 * d'.2) / s2 ^ 3) * e ^ 2 + 0 * e ^ 3 + 0 * e ^ 4 := fun d d' => by
    funext e
    rw [rn_hess_poly x β₀ hs]
    ring
  have hval : ∀ d d', ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d *
      rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d' ∂gaussianReal 0 (Real.toNNReal s2) =
      (x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) := fun d d' => by
    rw [hpr, rn_gauss_moments hs]
    field_simp
    ring
  refine ⟨fun d => ?_, fun d d' => ?_, hval⟩
  · rw [hsc, rn_gauss_moments hs]
    field_simp
    ring
  · rw [hval, hhe, rn_gauss_moments hs]
    field_simp
    ring

/-- Independence turns the expectation of a polynomial in `ε` with coefficients depending on
`x` into `E F₀(x) + σ² E F₂(x) + 3σ⁴ E F₄(x)` when `ε ~ N(0, σ²)` is independent of `x`. -/
theorem rn_indep_poly {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Fin K → ℝ}
    {ε : Ω → ℝ} (hε : Measurable ε) (hind : IndepFun x ε P) {s2 : ℝ}
    (hs : 0 < s2) (hlaw : P.map ε = gaussianReal 0 (Real.toNNReal s2))
    {f0 f1 f2 f3 f4 : (Fin K → ℝ) → ℝ} (hm1 : Measurable f1)
    (hm2 : Measurable f2) (hm3 : Measurable f3) (hm4 : Measurable f4)
    (hi0 : Integrable (fun ω => f0 (x ω)) P) (hi1 : Integrable (fun ω => f1 (x ω)) P)
    (hi2 : Integrable (fun ω => f2 (x ω)) P) (hi3 : Integrable (fun ω => f3 (x ω)) P)
    (hi4 : Integrable (fun ω => f4 (x ω)) P) :
    ∫ ω, (f0 (x ω) + f1 (x ω) * ε ω + f2 (x ω) * ε ω ^ 2 + f3 (x ω) * ε ω ^ 3 +
        f4 (x ω) * ε ω ^ 4) ∂P =
      ∫ ω, f0 (x ω) ∂P + s2 * ∫ ω, f2 (x ω) ∂P + 3 * s2 ^ 2 * ∫ ω, f4 (x ω) ∂P := by
  have hpow : ∀ k : ℕ, ∫ ω, ε ω ^ k ∂P = ∫ e, e ^ k ∂gaussianReal 0 (Real.toNNReal s2) := by
    intro k
    rw [← hlaw, integral_map hε.aemeasurable
      (continuous_pow k).aestronglyMeasurable]
  have hεi : ∀ k : ℕ, Integrable (fun ω => ε ω ^ k) P := by
    intro k
    have hi : Integrable (fun e : ℝ => e ^ k) (gaussianReal 0 (Real.toNNReal s2)) :=
      (memLp_id_gaussianReal (k : ℝ≥0)).integrable_norm_pow' |>.mono' (by fun_prop)
        (ae_of_all _ fun e => by simp [Real.norm_eq_abs])
    rw [← hlaw] at hi
    exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
      hε.aemeasurable).1 hi
  have hterm : ∀ (f : (Fin K → ℝ) → ℝ), Measurable f → Integrable (fun ω => f (x ω)) P →
      ∀ k : ℕ, ∫ ω, f (x ω) * ε ω ^ k ∂P =
        (∫ ω, f (x ω) ∂P) * ∫ e, e ^ k ∂gaussianReal 0 (Real.toNNReal s2) := by
    intro f hf hfi k
    have hi := hind.comp hf (measurable_id.pow_const k)
    rw [← hpow]
    exact hi.integral_mul_eq_mul_integral hfi.aestronglyMeasurable (hεi k).aestronglyMeasurable
  have hint : ∀ (f : (Fin K → ℝ) → ℝ), Measurable f → Integrable (fun ω => f (x ω)) P →
      ∀ k : ℕ, Integrable (fun ω => f (x ω) * ε ω ^ k) P := by
    intro f hf hfi k
    exact (hind.comp hf (measurable_id.pow_const k)).integrable_mul hfi (hεi k)
  have j1 := hint f1 hm1 hi1 1
  have j2 := hint f2 hm2 hi2 2
  have j3 := hint f3 hm3 hi3 3
  have j4 := hint f4 hm4 hi4 4
  simp only [pow_one] at j1
  have j01 : Integrable (fun ω => f0 (x ω) + f1 (x ω) * ε ω) P := hi0.add j1
  have j012 : Integrable (fun ω => f0 (x ω) + f1 (x ω) * ε ω + f2 (x ω) * ε ω ^ 2) P :=
    j01.add j2
  have j0123 : Integrable (fun ω => f0 (x ω) + f1 (x ω) * ε ω + f2 (x ω) * ε ω ^ 2 +
      f3 (x ω) * ε ω ^ 3) P := j012.add j3
  have t1 := hterm f1 hm1 hi1 1
  simp only [pow_one] at t1
  rw [integral_add j0123 j4, integral_add j012 j3, integral_add j01 j2, integral_add hi0 j1,
    t1, hterm f2 hm2 hi2 2, hterm f3 hm3 hi3 3, hterm f4 hm4 hi4 4]
  obtain ⟨-, h1, h2, h3, h4⟩ := rn_std_moments
  have q : ∀ k : ℕ, ∫ e, e ^ k ∂gaussianReal 0 (Real.toNNReal s2) =
      √s2 ^ k * ∫ z, z ^ k * normPDF z := rn_gauss_pow hs
  have q1 := q 1
  simp only [pow_one] at q1 h1
  have q4 : √s2 ^ 4 = s2 ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hs.le]
  rw [q1, q, q, q, h1, h2, h3, h4, q4, Real.sq_sqrt hs.le]
  ring

/-- **Hayashi, (7.3.18)**, p. 477: in the normal linear regression model with `ε_t` independent
of `x_t`, `ε_t ~ N(0, σ₀²)` and `E‖x_t‖² < ∞`,
`−E[H(w_t; θ₀)] = E[s(w_t; θ₀)s(w_t; θ₀)'] = diag(E(x_t x_t')/σ₀², 1/(2σ₀⁴))`, as bilinear forms
in the directions `d = (h, k)`, `d' = (h', k')`. -/
theorem eq_7_3_18 {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → Fin K → ℝ}
    {ε : Ω → ℝ} (hε : Measurable ε) (hind : IndepFun x ε P) {s2 : ℝ} (hs : 0 < s2)
    (hlaw : P.map ε = gaussianReal 0 (Real.toNNReal s2)) (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (β₀ : Fin K → ℝ) (d d' : (Fin K → ℝ) × ℝ) :
    -∫ ω, rnHess (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d d' ∂P =
        ∫ ω, rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d *
          rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d' ∂P ∧
      ∫ ω, rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d *
          rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d' ∂P =
        d.1 ⬝ᵥ (ebasMxx P x *ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) := by
  have hne := hs.ne'
  set A : (Fin K → ℝ) → ℝ := fun z => z ⬝ᵥ d.1
  set A' : (Fin K → ℝ) → ℝ := fun z => z ⬝ᵥ d'.1
  have hAc : Continuous A := continuous_id.dotProduct continuous_const
  have hA'c : Continuous A' := continuous_id.dotProduct continuous_const
  have hAi : Integrable (fun ω => A (x ω)) P := (ebas_memLp_dot hx d.1).integrable one_le_two
  have hA'i : Integrable (fun ω => A' (x ω)) P := (ebas_memLp_dot hx d'.1).integrable one_le_two
  have hAAi : Integrable (fun ω => A (x ω) * A' (x ω)) P :=
    (ebas_memLp_dot hx d.1).integrable_mul (ebas_memLp_dot hx d'.1)
  have hAA : ∫ ω, A (x ω) * A' (x ω) ∂P = d.1 ⬝ᵥ (ebasMxx P x *ᵥ d'.1) :=
    (ebas_bilin hx d.1 d'.1).symm
  have hm : Measurable A := hAc.measurable
  have hm' : Measurable A' := hA'c.measurable
  have hS := rn_indep_poly hε hind hs hlaw (f0 := fun _ => (-d.2 / (2 * s2)) * (-d'.2 / (2 * s2)))
    (f1 := fun z => (-d.2 / (2 * s2)) * (A' z / s2) + (A z / s2) * (-d'.2 / (2 * s2)))
    (f2 := fun z => (-d.2 / (2 * s2)) * (d'.2 / (2 * s2 ^ 2)) + (A z / s2) * (A' z / s2) +
      (d.2 / (2 * s2 ^ 2)) * (-d'.2 / (2 * s2)))
    (f3 := fun z => (A z / s2) * (d'.2 / (2 * s2 ^ 2)) + (d.2 / (2 * s2 ^ 2)) * (A' z / s2))
    (f4 := fun _ => (d.2 / (2 * s2 ^ 2)) * (d'.2 / (2 * s2 ^ 2)))
    (by fun_prop) (by fun_prop) (by fun_prop) measurable_const
    (integrable_const _)
    (((hA'i.div_const s2).const_mul _).add ((hAi.div_const s2).mul_const _))
    (((integrable_const _).add ((hAAi.div_const (s2 * s2)).congr (ae_of_all _ fun ω => by
      simp only
      field_simp))).add (integrable_const _))
    (((hAi.div_const s2).mul_const _).add ((hA'i.div_const s2).const_mul _))
    (integrable_const _)
  have hH := rn_indep_poly hε hind hs hlaw
    (f0 := fun z => -(A z * A' z) / s2 + d.2 * d'.2 / (2 * s2 ^ 2))
    (f1 := fun z => -(A z * d'.2 + d.2 * A' z) / s2 ^ 2)
    (f2 := fun _ => -(d.2 * d'.2) / s2 ^ 3) (f3 := fun _ => 0) (f4 := fun _ => 0)
    (by fun_prop) measurable_const measurable_const measurable_const
    ((hAAi.neg.div_const s2).add (integrable_const _))
    (((hAi.mul_const _).add (hA'i.const_mul _)).neg.div_const _)
    (integrable_const _) (integrable_const _) (integrable_const _)
  have eS : (fun ω => rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d *
      rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d') = fun ω =>
      (-d.2 / (2 * s2)) * (-d'.2 / (2 * s2)) +
        ((-d.2 / (2 * s2)) * (A' (x ω) / s2) + (A (x ω) / s2) * (-d'.2 / (2 * s2))) * ε ω +
        ((-d.2 / (2 * s2)) * (d'.2 / (2 * s2 ^ 2)) + (A (x ω) / s2) * (A' (x ω) / s2) +
          (d.2 / (2 * s2 ^ 2)) * (-d'.2 / (2 * s2))) * ε ω ^ 2 +
        ((A (x ω) / s2) * (d'.2 / (2 * s2 ^ 2)) + (d.2 / (2 * s2 ^ 2)) * (A' (x ω) / s2)) *
          ε ω ^ 3 +
        ((d.2 / (2 * s2 ^ 2)) * (d'.2 / (2 * s2 ^ 2))) * ε ω ^ 4 := by
    funext ω
    rw [rn_score_poly _ _ hs, rn_score_poly _ _ hs]
    ring
  have eH : (fun ω => rnHess (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d d') = fun ω =>
      (-(A (x ω) * A' (x ω)) / s2 + d.2 * d'.2 / (2 * s2 ^ 2)) +
        (-(A (x ω) * d'.2 + d.2 * A' (x ω)) / s2 ^ 2) * ε ω +
        (-(d.2 * d'.2) / s2 ^ 3) * ε ω ^ 2 + 0 * ε ω ^ 3 + 0 * ε ω ^ 4 := by
    funext ω
    rw [rn_hess_poly _ _ hs]
    ring
  have hval : ∫ ω, rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d *
      rnScore (x ω ⬝ᵥ β₀ + ε ω, x ω) (β₀, s2) d' ∂P =
      d.1 ⬝ᵥ (ebasMxx P x *ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) := by
    beta_reduce at hS
    have e2 : (fun ω => (-d.2 / (2 * s2)) * (d'.2 / (2 * s2 ^ 2)) +
        (A (x ω) / s2) * (A' (x ω) / s2) + (d.2 / (2 * s2 ^ 2)) * (-d'.2 / (2 * s2))) =
        fun ω => A (x ω) * A' (x ω) * (1 / s2 ^ 2) + (-(d.2 * d'.2) / (2 * s2 ^ 3)) := by
      funext ω
      field_simp
      ring
    rw [eS, hS, e2, integral_add (hAAi.mul_const _) (integrable_const _),
      integral_mul_const (μ := P) (1 / s2 ^ 2) fun ω => A (x ω) * A' (x ω), hAA]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp
    ring
  refine ⟨?_, hval⟩
  rw [hval, eH]
  beta_reduce at hH
  rw [hH]
  have e0 : (fun ω => -(A (x ω) * A' (x ω)) / s2 + d.2 * d'.2 / (2 * s2 ^ 2)) =
      fun ω => A (x ω) * A' (x ω) * (-1 / s2) + d.2 * d'.2 / (2 * s2 ^ 2) := by
    funext ω
    ring
  rw [e0, integral_add (hAAi.mul_const _) (integrable_const _),
    integral_mul_const (μ := P) (-1 / s2) fun ω => A (x ω) * A' (x ω), hAA]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

/-- Non-vacuity of (7.3.18): `ε ~ N(0, 1)` with the constant regressor `x = 1` (`K = 1`,
independent of `ε`) satisfies all hypotheses of `eq_7_3_18`. -/
theorem eq_7_3_18_instance :
    ∃ (P : Measure ℝ) (x : ℝ → Fin 1 → ℝ) (ε : ℝ → ℝ), IsProbabilityMeasure P ∧ Measurable ε ∧
      IndepFun x ε P ∧ P.map ε = gaussianReal 0 (Real.toNNReal 1) ∧
      ∀ i, MemLp (fun ω => x ω i) 2 P :=
  ⟨gaussianReal 0 1, fun _ _ => 1, id, inferInstance, measurable_id,
    indepFun_const_left _ _, by simp, fun _ => memLp_const 1⟩

/-- A constant sequence converges in probability to its value. -/
theorem rn_plim_const {P : Measure Ω} (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop fun _ => c := by
  intro ε hε
  have : {ω : Ω | ε ≤ edist c c} = ∅ := by
    ext ω
    simp [hε.ne']
  simp only [this, measure_empty, tendsto_const_nhds]

/-- Finite sums of sequences converging in probability converge in probability. -/
theorem rn_plim_sum {ι : Type*} {P : Measure Ω} (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop fun _ => a i) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop fun _ => ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rn_plim_const (P := P) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact cmt_plim_add (hf j (Finset.mem_insert_self j s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Dot products of vectors converging in probability (componentwise) converge. -/
theorem rn_plim_dot {K : ℕ} {P : Measure Ω} {u v : ℕ → Ω → Fin K → ℝ} {u₀ v₀ : Fin K → ℝ}
    (hu : ∀ i, TendstoInMeasure P (fun n ω => u n ω i) atTop fun _ => u₀ i)
    (hv : ∀ i, TendstoInMeasure P (fun n ω => v n ω i) atTop fun _ => v₀ i) :
    TendstoInMeasure P (fun n ω => u n ω ⬝ᵥ v n ω) atTop fun _ => u₀ ⬝ᵥ v₀ :=
  rn_plim_sum Finset.univ fun i _ => cmt_plim_mul (hu i) (hv i)

/-- Matrix-vector products of sequences converging in probability converge. -/
theorem rn_plim_mulVec {K : ℕ} {P : Measure Ω} {M : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {M₀ : Matrix (Fin K) (Fin K) ℝ} {v : ℕ → Ω → Fin K → ℝ} {v₀ : Fin K → ℝ}
    (hM : PlimMat P M M₀)
    (hv : ∀ i, TendstoInMeasure P (fun n ω => v n ω i) atTop fun _ => v₀ i) (i : Fin K) :
    TendstoInMeasure P (fun n ω => (M n ω *ᵥ v n ω) i) atTop fun _ => (M₀ *ᵥ v₀) i :=
  rn_plim_dot (u := fun n ω j => M n ω i j) (fun j => hM i j) hv

/-- The average Hessian of Example 7.10 as a function of the sample moments:
`F(σ², δ, S_xx, s_xε, s_εε)` with `δ = β − β₀`, `S_xx = (1/n)Σ x_t x_t'`,
`s_xε = (1/n)Σ x_tε_t` and `s_εε = (1/n)Σ ε_t²` (so that
`(1/n)Σ ε̃_t x_t'h = s_xε'h − δ'S_xxh` and `(1/n)Σ ε̃_t² = s_εε − 2s_xε'δ + δ'S_xxδ` for
`ε̃_t = ε_t − x_t'δ`). -/
noncomputable def rnHbarF {K : ℕ} (d d' : (Fin K → ℝ) × ℝ) (v : ℝ) (δ : Fin K → ℝ)
    (M : Matrix (Fin K) (Fin K) ℝ) (u : Fin K → ℝ) (c : ℝ) : ℝ :=
  -(d.1 ⬝ᵥ (M *ᵥ d'.1)) / v -
    ((u ⬝ᵥ d.1 - δ ⬝ᵥ (M *ᵥ d.1)) * d'.2 + d.2 * (u ⬝ᵥ d'.1 - δ ⬝ᵥ (M *ᵥ d'.1))) / v ^ 2 +
    (1 / (2 * v ^ 2) - (c - 2 * (u ⬝ᵥ δ) + δ ⬝ᵥ (M *ᵥ δ)) / v ^ 3) * d.2 * d'.2

/-- **Hayashi, (7.3.19)**, p. 477: the average Hessian at consistent estimators. If
`(1/n)Σ x_t x_t' →p E(xx')`, `(1/n)Σ x_tε_t →p 0`, `(1/n)Σ ε_t² →p σ₀²`, `β̃ →p β₀` and
`σ̃² →p σ₀² > 0`, then the average Hessian at `(β̃, σ̃²)`, which depends on the data only through
these moments (`rnHbarF`), converges to `−diag(E(xx')/σ₀², 1/(2σ₀⁴))`, as a bilinear form in
`d = (h, k)`, `d' = (h', k')`. -/
theorem eq_7_3_19 {K : ℕ} {P : Measure Ω} (d d' : (Fin K → ℝ) × ℝ) {s2 : ℝ} (hs : 0 < s2)
    {β₀ : Fin K → ℝ} {Mxx : Matrix (Fin K) (Fin K) ℝ} {s2t : ℕ → Ω → ℝ}
    {βt : ℕ → Ω → Fin K → ℝ} {Sxx : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {Sxe : ℕ → Ω → Fin K → ℝ} {See : ℕ → Ω → ℝ}
    (hσ : TendstoInMeasure P s2t atTop fun _ => s2)
    (hβ : ∀ i, TendstoInMeasure P (fun n ω => βt n ω i) atTop fun _ => β₀ i)
    (hS : PlimMat P Sxx Mxx) (hxe : ∀ i, TendstoInMeasure P (fun n ω => Sxe n ω i) atTop fun _ => 0)
    (hee : TendstoInMeasure P See atTop fun _ => s2) :
    TendstoInMeasure P (fun n ω => rnHbarF d d' (s2t n ω) (βt n ω - β₀) (Sxx n ω) (Sxe n ω)
        (See n ω)) atTop
      fun _ => -(d.1 ⬝ᵥ (Mxx *ᵥ d'.1)) / s2 - d.2 * d'.2 / (2 * s2 ^ 2) := by
  have hne : s2 ≠ 0 := hs.ne'
  have hc : ∀ (w : Fin K → ℝ) i, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => w i) atTop
      fun _ => w i := fun w i => rn_plim_const (w i)
  have hδ : ∀ i, TendstoInMeasure P (fun n ω => (βt n ω - β₀) i) atTop
      fun _ => (0 : Fin K → ℝ) i := fun i => by
    have h := cmt_plim_add (hβ i) (rn_plim_const (P := P) (-β₀ i))
    simpa [sub_eq_add_neg] using h
  have hxe' : ∀ i, TendstoInMeasure P (fun n ω => Sxe n ω i) atTop
      fun _ => (0 : Fin K → ℝ) i := hxe
  have hA := rn_plim_dot (hc d.1) (rn_plim_mulVec hS (hc d'.1))
  have hB : ∀ h : Fin K → ℝ, TendstoInMeasure P (fun n ω =>
      Sxe n ω ⬝ᵥ h - (βt n ω - β₀) ⬝ᵥ (Sxx n ω *ᵥ h)) atTop
      fun _ => (0 : Fin K → ℝ) ⬝ᵥ h - (0 : Fin K → ℝ) ⬝ᵥ (Mxx *ᵥ h) := fun h => by
    have h1 := rn_plim_dot hxe' (hc h)
    have h2 := rn_plim_dot hδ (rn_plim_mulVec hS (hc h))
    have := cmt_plim_add h1 (cmt_plim_mul (rn_plim_const (P := P) (-1)) h2)
    simpa [sub_eq_add_neg] using this
  have hC : TendstoInMeasure P (fun n ω => See n ω - 2 * (Sxe n ω ⬝ᵥ (βt n ω - β₀)) +
      (βt n ω - β₀) ⬝ᵥ (Sxx n ω *ᵥ (βt n ω - β₀))) atTop
      fun _ => s2 - 2 * ((0 : Fin K → ℝ) ⬝ᵥ (0 : Fin K → ℝ)) +
        (0 : Fin K → ℝ) ⬝ᵥ (Mxx *ᵥ (0 : Fin K → ℝ)) := by
    have h1 := rn_plim_dot hxe' hδ
    have h2 := rn_plim_dot hδ (rn_plim_mulVec hS hδ)
    have := cmt_plim_add (cmt_plim_add hee (cmt_plim_mul (rn_plim_const (P := P) (-2)) h1)) h2
    simpa [sub_eq_add_neg, neg_mul] using this
  have hv2 := cmt_plim_mul hσ hσ
  have hv3 := cmt_plim_mul hv2 hσ
  have t1 := cmt_plim_div hA hσ hne
  have t2 := cmt_plim_div (cmt_plim_add (cmt_plim_mul (hB d.1) (rn_plim_const (P := P) d'.2))
    (cmt_plim_mul (rn_plim_const (P := P) d.2) (hB d'.1))) hv2 (mul_ne_zero hne hne)
  have t3 := cmt_plim_mul (cmt_plim_mul (cmt_plim_add (cmt_plim_div (rn_plim_const (P := P) 1)
    (cmt_plim_mul (rn_plim_const (P := P) 2) hv2) (by positivity))
    (cmt_plim_mul (rn_plim_const (P := P) (-1)) (cmt_plim_div hC hv3 (by positivity))))
    (rn_plim_const (P := P) d.2)) (rn_plim_const (P := P) d'.2)
  have hall := cmt_plim_add (cmt_plim_add (cmt_plim_mul (rn_plim_const (P := P) (-1)) t1)
    (cmt_plim_mul (rn_plim_const (P := P) (-1)) t2)) t3
  convert hall using 2
  · funext ω
    simp only [rnHbarF]
    ring
  · simp only [dotProduct_zero, zero_dotProduct, mulVec_zero, sub_zero, mul_zero, add_zero]
    field_simp
    ring

/-- The average Hessian `(1/n) Σ H(w_t; θ)` of a sample, as a bilinear form. -/
noncomputable def rnHbar {K n : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (y : Fin n → ℝ)
    (θ d d' : (Fin K → ℝ) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t, rnHess (y t, X t) θ d d'

/-- Hayashi, Review Question 7.3.3 (p. 486): at the ML estimate `θ̂ = (b, SSR/n)` the average
Hessian is block diagonal: the cross block `−(1/n)Σ x_t ε̂_t/σ̂⁴` vanishes by the normal
equations, and `(1/n)Σ (1/(2σ̂⁴) − ε̂_t²/σ̂⁶) = −1/(2σ̂⁴)`. As a bilinear form,
`H̄(d, d') = −(Xh)'(Xh')/(nσ̂²) − kk'/(2σ̂⁴)`. -/
theorem rn_hbar_ml {K n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (hS : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (d d' : (Fin K → ℝ) × ℝ) :
    rnHbar X y (olsCoef X y, olsResid X y ⬝ᵥ olsResid X y / n) d d' =
      -((X *ᵥ d.1) ⬝ᵥ (X *ᵥ d'.1)) / (n * (olsResid X y ⬝ᵥ olsResid X y / n)) -
        d.2 * d'.2 / (2 * (olsResid X y ⬝ᵥ olsResid X y / n) ^ 2) := by
  set e := olsResid X y
  set S := e ⬝ᵥ e
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 < S / n := div_pos hS hn'
  have hne : X *ᵥ olsCoef X y = y - e := by simp only [e, olsResid]; abel
  have he : ∀ t, y t - X t ⬝ᵥ olsCoef X y = e t := fun t => by
    simp only [e, olsResid, Pi.sub_apply, mulVec]
  have hnorm : ∀ h : Fin K → ℝ, ∑ t, e t * (X t ⬝ᵥ h) = 0 := by
    intro h
    have h0 := (eq_1_2_3 X hX y).2
    have : ∑ t, e t * (X t ⬝ᵥ h) = (Xᵀ *ᵥ e) ⬝ᵥ h := by
      rw [← Matrix.vecMul_transpose, transpose_transpose, ← dotProduct_mulVec]
      rfl
    rw [this, h0, zero_dotProduct]
  have hSS : ∑ t, e t ^ 2 = S := by simp only [S, dotProduct, sq]
  have hXX : ∑ t, (X t ⬝ᵥ d.1) * (X t ⬝ᵥ d'.1) = (X *ᵥ d.1) ⬝ᵥ (X *ᵥ d'.1) := rfl
  simp only [rnHbar, rnHess, he]
  have expand : ∀ t, -((X t ⬝ᵥ d.1) * (X t ⬝ᵥ d'.1)) / (S / n) -
      e t * ((X t ⬝ᵥ d.1) * d'.2 + d.2 * (X t ⬝ᵥ d'.1)) / (S / n) ^ 2 +
      (1 / (2 * (S / n) ^ 2) - e t ^ 2 / (S / n) ^ 3) * d.2 * d'.2 =
      -((X t ⬝ᵥ d.1) * (X t ⬝ᵥ d'.1)) / (S / n) -
        (d'.2 * (e t * (X t ⬝ᵥ d.1)) + d.2 * (e t * (X t ⬝ᵥ d'.1))) / (S / n) ^ 2 +
        d.2 * d'.2 / (2 * (S / n) ^ 2) - d.2 * d'.2 * e t ^ 2 / (S / n) ^ 3 := fun t => by ring
  simp only [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, Finset.sum_neg_distrib, hnorm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hSS, hXX]
  field_simp
  ring

/-- The coordinate directions of `θ = (β', σ²)'`, indexed by `Fin K ⊕ Fin 1`. -/
def rnBasis {K : ℕ} : Fin K ⊕ Fin 1 → (Fin K → ℝ) × ℝ
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr _ => (0, 1)

/-- The matrix `(1/n) Σ H(w_t; θ)` of the average Hessian in the coordinates `(β', σ²)'`. -/
noncomputable def rnHmat {K n : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (y : Fin n → ℝ)
    (θ : (Fin K → ℝ) × ℝ) : Matrix (Fin K ⊕ Fin 1) (Fin K ⊕ Fin 1) ℝ :=
  Matrix.of fun a b => rnHbar X y θ (rnBasis a) (rnBasis b)

/-- **Hayashi, Review Question 7.3.3** (p. 486), corrected: for the linear regression model, the
first estimator (7.3.14) of `Avar(θ̂)` at the ML estimate `θ̂ = (b, σ̂²)`, `σ̂² = SSR/n`, is
`−[(1/n)Σ H(w_t; θ̂)]⁻¹ = diag(σ̂²((1/n)Σ x_t x_t')⁻¹, 2σ̂⁴)`: its `β`-block **does** equal
`σ̂²((1/n)Σ x_t x_t')⁻¹`. The printed answer "No" is wrong for (7.3.14); it is right for the
second estimator (7.3.15) (`rn_opg_ne`). -/
theorem rn_first_avar {K n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    -rnHmat X y (olsCoef X y, olsResid X y ⬝ᵥ olsResid X y / n) =
        fromBlocks ((olsResid X y ⬝ᵥ olsResid X y / n)⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) 0 0
          ((2 * (olsResid X y ⬝ᵥ olsResid X y / n) ^ 2)⁻¹ • 1) ∧
      (-rnHmat X y (olsCoef X y, olsResid X y ⬝ᵥ olsResid X y / n))⁻¹ =
        fromBlocks ((olsResid X y ⬝ᵥ olsResid X y / n) • ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹) 0 0
          ((2 * (olsResid X y ⬝ᵥ olsResid X y / n) ^ 2) • 1) := by
  set σ2 := olsResid X y ⬝ᵥ olsResid X y / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 < σ2 := div_pos hS hn'
  have hM : -rnHmat X y (olsCoef X y, σ2) =
      fromBlocks (σ2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) 0 0 ((2 * σ2 ^ 2)⁻¹ • 1) := by
    have hb : ∀ d d', rnHbar X y (olsCoef X y, σ2) d d' =
        -((X *ᵥ d.1) ⬝ᵥ (X *ᵥ d'.1)) / (n * σ2) - d.2 * d'.2 / (2 * σ2 ^ 2) :=
      fun d d' => rn_hbar_ml hn X hX y hS d d'
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [rnHmat, Matrix.neg_apply, Matrix.of_apply, rnBasis, hb, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply,
        smul_eq_mul, mulVec_single_one, Matrix.zero_apply, mulVec_zero, dotProduct_zero,
        zero_dotProduct, zero_mul, mul_zero, zero_div, neg_zero, sub_zero, zero_sub]
    · rw [mul_apply]
      simp only [transpose_apply, dotProduct, col_apply]
      field_simp
    · rw [Subsingleton.elim i j, one_apply_eq]
      field_simp
  refine ⟨hM, ?_⟩
  rw [hM]
  have hdet : ((n : ℝ)⁻¹ • (Xᵀ * X)).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hn'.ne')) hX
  refine Matrix.inv_eq_right_inv ?_
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
  rw [inv_mul_cancel₀ hσ.ne', inv_mul_cancel₀ (by positivity), one_smul, one_smul, fromBlocks_one]

/-- Hayashi, (7.3.15), p. 476: the matrix `(1/n) Σ s(w_t; θ)s(w_t; θ)'` of the second estimator
of `Avar(θ̂)` (before inversion), in the coordinates `(β', σ²)'`. -/
noncomputable def rnOPG {K n : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (y : Fin n → ℝ)
    (θ : (Fin K → ℝ) × ℝ) : Matrix (Fin K ⊕ Fin 1) (Fin K ⊕ Fin 1) ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t, rnScore (y t, X t) θ (rnBasis a) *
    rnScore (y t, X t) θ (rnBasis b)

/-- Data for `rn_opg_ne`: three observations with an intercept only. -/
def rnX0 : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ => 1

/-- Data for `rn_opg_ne`: `y = (0, 1, 5)`. -/
def rnY0 : Fin 3 → ℝ := ![0, 1, 5]

/-- Hayashi, Review Question 7.3.3 and (7.3.15): the second estimator does **not** in general
give `σ̂²((1/n)Σ x_t x_t')⁻¹` for `β`. With an intercept only and `y = (0, 1, 5)`
(`b = 2`, `σ̂² = 14/3`), the `β`-entry of `{(1/n)Σ s s'}⁻¹` is `7203/450 ≠ 14/3` (the third
sample moment of the residuals makes the outer-product matrix non-block-diagonal). -/
theorem rn_opg_ne :
    (rnOPG rnX0 rnY0 (olsCoef rnX0 rnY0, olsResid rnX0 rnY0 ⬝ᵥ olsResid rnX0 rnY0 / 3))⁻¹
        (Sum.inl 0) (Sum.inl 0) ≠
      ((olsResid rnX0 rnY0 ⬝ᵥ olsResid rnX0 rnY0 / 3) • ((3 : ℝ)⁻¹ • (rnX0ᵀ * rnX0))⁻¹) 0 0 := by
  have hb : olsCoef rnX0 rnY0 = fun _ => 2 := by
    funext i
    fin_cases i
    simp [rnX0, rnY0, olsCoef, mulVec, dotProduct, Fin.sum_univ_three, diagonal_apply_eq,
      transpose_apply, of_apply, mul_apply]
    norm_num
  have he : olsResid rnX0 rnY0 = ![-2, -1, 3] := by
    rw [olsResid, hb]
    funext t
    fin_cases t <;> simp [rnX0, rnY0, mulVec, dotProduct] <;> norm_num
  have hS : olsResid rnX0 rnY0 ⬝ᵥ olsResid rnX0 rnY0 = 14 := by
    rw [he]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  rw [hb, hS]
  set M := rnOPG rnX0 rnY0 ((fun _ => (2 : ℝ)), (14 : ℝ) / 3)
  have hM : ∀ a b, M a b = Sum.elim (fun _ => Sum.elim (fun _ => (3 : ℝ) / 14)
      (fun _ => 81 / 2744) b) (fun _ => Sum.elim (fun _ => (81 : ℝ) / 2744)
      (fun _ => 9 / 1568) b) a := by
    intro a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [M, rnOPG, rnBasis, rn_score_eq, rnX0, rnY0, Fin.sum_univ_three, dotProduct,
        Fin.fin_one_eq_zero] <;> norm_num
  set N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.of fun a b =>
    Sum.elim (fun _ => Sum.elim (fun _ => (7203 : ℝ) / 450) (fun _ => -2058 / 25) b)
      (fun _ => Sum.elim (fun _ => (-2058 : ℝ) / 25) (fun _ => 134456 / 225) b) a
  have hMN : M * N = 1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [mul_apply, hM, N, Fintype.sum_sum_type, one_apply, Fin.fin_one_eq_zero] <;> norm_num
  rw [Matrix.inv_eq_right_inv hMN]
  have hR : (((14 : ℝ) / 3) • ((3 : ℝ)⁻¹ • (rnX0ᵀ * rnX0))⁻¹) 0 0 = 14 / 3 := by
    simp [rnX0, transpose_apply, of_apply, mul_apply]
  rw [hR]
  simp [N]
  norm_num

end Hayashi.ExtremumEstimators

