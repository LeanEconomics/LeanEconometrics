/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.Probit

/-!
# Asymptotic normality of probit ML (Hayashi, Example 7.11, pp. 477–478)

The score, the Hessian and the information matrix of the probit log likelihood (7.3.20).

* `probScoreFac`, `eq_7_3_21` ((7.3.21)): `s(w; θ) = (y − Φ(v))φ(v)/{[1 − Φ(v)]Φ(v)} · x`,
  `v = x'θ`, as the derivative of `θ ↦ log f(y | x; θ)` along every direction.
* `probHessFac`, `eq_7_3_22` ((7.3.22)): `H(w; θ) = {braces} · xx'` with
  `braces = −[(y − Φ)/(Φ(1 − Φ))]²φ² + [(y − Φ)/(Φ(1 − Φ))]φ'`, using `y² = y`.
* `example_7_11_braces`: the braces equal `−m(v)(v + m(v))` (`y = 1`, `m = φ/Φ`) or
  `−λ(v)(λ(v) − v)` (`y = 0`, `λ = φ/(1 − Φ)`, (7.3.25)) and lie in `(−1, 0)`.
  **Printed error** (p. 478): "the term in braces in (7.3.22) is between 0 and 2" is false, the
  term is always negative (`example_7_11_printed_false`); its absolute value is below 1, so
  `eq_7_3_26` proves (7.3.26) `‖H‖ ≤ 2‖xx'‖` and the sharper `‖H‖ ≤ ‖xx'‖` (Euclidean norms).
* `eq_7_3_23` ((7.3.23), conditional on `x`): `E[s | x] = 0` and
  `−E[H | x] = E[ss' | x] = λ(x'θ₀)λ(−x'θ₀) xx'`.
* `eq_7_3_24` ((7.3.24)): `−E[H(w; θ₀)] = E[s s'] = E[λ(x'θ₀)λ(−x'θ₀) xx']` for random
  `(y, x)` with `E(y | x) = Φ(x'θ₀)`, by the law of total expectations (`prob_integral_bool`).
* `example_7_11_nonsing`: condition (5), `E[H(w; θ₀)]` nonsingular, holds when `E(xx')` is
  nonsingular (Hayashi cites Newey–McFadden's footnote 29; proved here).
* Non-vacuity: `eq_7_3_24_instance` (the intercept model with a fair coin).
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, (7.3.21), p. 477: the scalar factor of the probit score,
`(y − Φ(v))φ(v)/{[1 − Φ(v)]Φ(v)}` at `v = x'θ`; the score is this factor times `x`. -/
noncomputable def probScoreFac (y : Bool) (v : ℝ) : ℝ :=
  ((y.toNat : ℝ) - normCDF v) * normPDF v / ((1 - normCDF v) * normCDF v)

/-- Hayashi, (7.3.22), p. 477: the term in braces of the probit Hessian,
`−[(y − Φ(v))/(Φ(v)(1 − Φ(v)))]² φ(v)² + [(y − Φ(v))/(Φ(v)(1 − Φ(v)))] φ'(v)`; the Hessian is
this factor times `xx'`. -/
noncomputable def probHessFac (y : Bool) (v : ℝ) : ℝ :=
  -(((y.toNat : ℝ) - normCDF v) / (normCDF v * (1 - normCDF v))) ^ 2 * normPDF v ^ 2 +
    ((y.toNat : ℝ) - normCDF v) / (normCDF v * (1 - normCDF v)) * deriv normPDF v

/-- `φ'(v) = −vφ(v)` (F3 `ncdf_hasDerivAt_pdf`). -/
theorem prob_deriv_pdf (v : ℝ) : deriv normPDF v = -v * normPDF v :=
  (ncdf_hasDerivAt_pdf v).deriv

/-- `1 − Φ(v) > 0`. -/
theorem prob_one_sub_pos (v : ℝ) : 0 < 1 - normCDF v := by linarith [ncdf_lt_one v]

/-- For `y = 1` the score factor is `m(v) = φ(v)/Φ(v)`. -/
theorem prob_scoreFac_true (v : ℝ) : probScoreFac true v = millsLower v := by
  have h1 := (ncdf_pos v).ne'
  have h2 := (prob_one_sub_pos v).ne'
  simp only [probScoreFac, Bool.toNat_true, Nat.cast_one, millsLower]
  field_simp

/-- For `y = 0` the score factor is `−λ(v)`, `λ(v) = φ(v)/(1 − Φ(v))` ((7.3.25)). -/
theorem prob_scoreFac_false (v : ℝ) : probScoreFac false v = -millsUpper v := by
  have h1 := (ncdf_pos v).ne'
  have h2 := (prob_one_sub_pos v).ne'
  simp only [probScoreFac, Bool.toNat_false, Nat.cast_zero, millsUpper]
  field_simp
  ring

/-- For `y = 1` the braces are `−m(v)(v + m(v))`. -/
theorem prob_hessFac_true (v : ℝ) :
    probHessFac true v = -(millsLower v * (v + millsLower v)) := by
  have h1 := (ncdf_pos v).ne'
  have h2 := (prob_one_sub_pos v).ne'
  simp only [probHessFac, Bool.toNat_true, Nat.cast_one, millsLower, prob_deriv_pdf]
  field_simp
  ring

/-- For `y = 0` the braces are `−λ(v)(λ(v) − v)`. -/
theorem prob_hessFac_false (v : ℝ) :
    probHessFac false v = -(millsUpper v * (millsUpper v - v)) := by
  have h1 := (ncdf_pos v).ne'
  have h2 := (prob_one_sub_pos v).ne'
  simp only [probHessFac, Bool.toNat_false, Nat.cast_zero, millsUpper, prob_deriv_pdf]
  field_simp
  ring

/-- A derivative along the line `θ + t h` of a function of the index `x'θ`. -/
theorem prob_line {p : ℕ} {g : ℝ → ℝ} {g' : ℝ} (x θ h : Fin p → ℝ)
    (hg : HasDerivAt g g' (x ⬝ᵥ θ)) :
    HasDerivAt (fun t : ℝ => g (x ⬝ᵥ (θ + t • h))) (g' * (x ⬝ᵥ h)) 0 := by
  have ha : HasDerivAt (fun t : ℝ => x ⬝ᵥ θ + t * (x ⬝ᵥ h)) (x ⬝ᵥ h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x ⬝ᵥ h)).const_add (x ⬝ᵥ θ)
  have hg' : HasDerivAt g g' (x ⬝ᵥ θ + 0 * (x ⬝ᵥ h)) := by simpa using hg
  convert hg'.comp 0 ha using 1
  funext t
  simp only [Function.comp_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The scalar log likelihood `v ↦ log f(y | v)` has derivative the score factor. -/
theorem prob_hasDerivAt_log (y : Bool) (v : ℝ) :
    HasDerivAt (fun s => if y then Real.log (normCDF s) else Real.log (1 - normCDF s))
      (probScoreFac y v) v := by
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte, prob_scoreFac_false]
    have h := (mills_hasDerivAt_logCdf (-v)).comp v (hasDerivAt_neg v)
    simp only [Function.comp_def, ncdf_neg] at h
    rw [ncdf_millsUpper_eq]
    convert h using 1
    ring
  · simp only [↓reduceIte, prob_scoreFac_true]
    exact mills_hasDerivAt_logCdf v

/-- **Hayashi, (7.3.21)**, p. 477: the probit score. Along every direction `h`, the derivative of
`θ ↦ log f(y | x; θ)` at `θ` is `s(w; θ)'h` with
`s(w; θ) = (y − Φ(x'θ))φ(x'θ)/{[1 − Φ(x'θ)]Φ(x'θ)} · x`. -/
theorem eq_7_3_21 {p : ℕ} (y : Bool) (x θ h : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (probDensity (y, x) (θ + t • h)))
      (probScoreFac y (x ⬝ᵥ θ) * (x ⬝ᵥ h)) 0 := by
  convert prob_line x θ h (prob_hasDerivAt_log y (x ⬝ᵥ θ)) using 1
  funext t
  cases y <;> simp [probDensity]

/-- The score factor has derivative the braces (using `y² = y` for `y ∈ {0, 1}`). -/
theorem prob_hasDerivAt_scoreFac (y : Bool) (v : ℝ) :
    HasDerivAt (probScoreFac y) (probHessFac y v) v := by
  cases y
  · have hf : probScoreFac false = fun s => -millsUpper s := funext prob_scoreFac_false
    rw [hf, prob_hessFac_false]
    exact (mills_hasDerivAt_upper v).neg
  · have hf : probScoreFac true = millsLower := funext prob_scoreFac_true
    rw [hf, prob_hessFac_true]
    have h := mills_hasDerivAt_lower v
    convert h using 2

/-- **Hayashi, (7.3.22)**, p. 477: the probit Hessian. The derivative along `h` of the score in
direction `k`, `θ ↦ s(w; θ)'k`, is `h'H(w; θ)k` with `H(w; θ) = {braces} · xx'`. -/
theorem eq_7_3_22 {p : ℕ} (y : Bool) (x θ h k : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => probScoreFac y (x ⬝ᵥ (θ + t • h)) * (x ⬝ᵥ k))
      (probHessFac y (x ⬝ᵥ θ) * (x ⬝ᵥ h) * (x ⬝ᵥ k)) 0 :=
  (prob_line x θ h (prob_hasDerivAt_scoreFac y (x ⬝ᵥ θ))).mul_const (x ⬝ᵥ k)

/-- Hayashi, (7.3.25) and p. 478 (corrected): the term in braces in (7.3.22) equals
`−m(v)(v + m(v))` for `y = 1` and `−λ(v)(λ(v) − v)` for `y = 0`, and lies in `(−1, 0)` (the
variances of the truncated standard normals are in `(0, 1)`, F3 `tn_millsLower_factor`,
`tn_var_factor`). -/
theorem example_7_11_braces (y : Bool) (v : ℝ) :
    -1 < probHessFac y v ∧ probHessFac y v < 0 := by
  cases y
  · rw [prob_hessFac_false]
    obtain ⟨h1, h2⟩ := tn_var_factor v
    constructor <;> linarith
  · rw [prob_hessFac_true]
    obtain ⟨h1, h2⟩ := tn_millsLower_factor v
    constructor <;> linarith

/-- **Printed error**, Hayashi, p. 478: "the term in braces in (7.3.22) is between 0 and 2" is
false: the term is negative for every `y` and `v`. -/
theorem example_7_11_printed_false (y : Bool) (v : ℝ) :
    ¬ (0 ≤ probHessFac y v ∧ probHessFac y v ≤ 2) :=
  fun h => absurd h.1 (not_le.2 (example_7_11_braces y v).2)

/-- **Hayashi, (7.3.26)**, p. 478, with the corrected constant: entry by entry
`|H_ij| ≤ |x_i x_j|`, hence `‖H(w; θ)‖ ≤ ‖xx'‖ ≤ 2‖xx'‖` for the Euclidean (Frobenius) norm
`‖A‖ = (Σ A_ij²)^{1/2}`. -/
theorem eq_7_3_26 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    (∀ i j, |probHessFac y (x ⬝ᵥ θ) * (x i * x j)| ≤ |x i * x j|) ∧
      √(∑ i, ∑ j, (probHessFac y (x ⬝ᵥ θ) * (x i * x j)) ^ 2) ≤
        √(∑ i, ∑ j, (x i * x j) ^ 2) ∧
      √(∑ i, ∑ j, (x i * x j) ^ 2) ≤ 2 * √(∑ i, ∑ j, (x i * x j) ^ 2) := by
  obtain ⟨h1, h2⟩ := example_7_11_braces y (x ⬝ᵥ θ)
  have hb : |probHessFac y (x ⬝ᵥ θ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hentry : ∀ i j, |probHessFac y (x ⬝ᵥ θ) * (x i * x j)| ≤ |x i * x j| := fun i j => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hb
  refine ⟨hentry, Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun j _ => ?_), by linarith [Real.sqrt_nonneg (∑ i, ∑ j, (x i * x j) ^ 2)]⟩
  rw [← sq_abs, ← sq_abs (x i * x j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2

/-- **Hayashi, (7.3.23)**, p. 478, conditional on `x` (with `v = x'θ₀`): under the probit
probabilities `f(y | x; θ₀)`, `E[s(w; θ₀) | x] = 0` and
`−E[H(w; θ₀) | x] = E[s s' | x] = λ(v)λ(−v) xx'` (entrywise: the factors times `x_i x_j`). -/
theorem eq_7_3_23 {p : ℕ} (x θ₀ : Fin p → ℝ) :
    ∑ y : Bool, probDensity (y, x) θ₀ * probScoreFac y (x ⬝ᵥ θ₀) = 0 ∧
      -∑ y : Bool, probDensity (y, x) θ₀ * probHessFac y (x ⬝ᵥ θ₀) =
        ∑ y : Bool, probDensity (y, x) θ₀ * probScoreFac y (x ⬝ᵥ θ₀) ^ 2 ∧
      ∑ y : Bool, probDensity (y, x) θ₀ * probScoreFac y (x ⬝ᵥ θ₀) ^ 2 =
        millsUpper (x ⬝ᵥ θ₀) * millsUpper (-(x ⬝ᵥ θ₀)) := by
  set v := x ⬝ᵥ θ₀
  have h1 := (ncdf_pos v).ne'
  have h2 := (prob_one_sub_pos v).ne'
  have hu : millsUpper (-v) = millsLower v := by rw [ncdf_millsUpper_eq, neg_neg]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, probDensity, ↓reduceIte, Bool.false_eq_true,
    prob_scoreFac_true, prob_scoreFac_false, prob_hessFac_true, prob_hessFac_false, hu]
  simp only [millsLower, millsUpper]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The law of total expectations for a binary `y`: if `E(y | x) = q(x)` then
`E F(y, x) = E[q(x) F(1, x) + (1 − q(x)) F(0, x)]` (write `F(y, x) = F(0, x) + y[F(1, x) −
F(0, x)]` and pull out the `x`-measurable factor). -/
theorem prob_integral_bool {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → Bool}
    (hy : Measurable y) {x : Ω → Fin p → ℝ} (hx : Measurable x) {q : (Fin p → ℝ) → ℝ}
    (hcm : P[fun ω => ((y ω).toNat : ℝ) | MeasurableSpace.comap x inferInstance] =ᵐ[P]
      fun ω => q (x ω))
    {F : Bool → (Fin p → ℝ) → ℝ} (hF : ∀ b, Measurable (F b))
    (hFi : ∀ b, Integrable (fun ω => F b (x ω)) P) :
    ∫ ω, F (y ω) (x ω) ∂P =
      ∫ ω, (q (x ω) * F true (x ω) + (1 - q (x ω)) * F false (x ω)) ∂P := by
  have hm : MeasurableSpace.comap x inferInstance ≤ mΩ := hx.comap_le
  set D : Ω → ℝ := fun ω => F true (x ω) - F false (x ω)
  have hDm : StronglyMeasurable[MeasurableSpace.comap x inferInstance] D :=
    (((hF true).sub (hF false)).comp (comap_measurable x)).stronglyMeasurable
  have hDi : Integrable D P := (hFi true).sub (hFi false)
  have hyb : ∀ ω, ‖((y ω).toNat : ℝ)‖ ≤ 1 := fun ω => by cases y ω <;> simp
  have hym : Measurable fun ω => ((y ω).toNat : ℝ) :=
    (measurable_of_countable fun b : Bool => (b.toNat : ℝ)).comp hy
  have hyi : Integrable (fun ω => ((y ω).toNat : ℝ)) P :=
    Integrable.of_bound hym.aestronglyMeasurable 1 (ae_of_all _ hyb)
  have hDy : Integrable (D * fun ω => ((y ω).toNat : ℝ)) P :=
    hDi.mul_bdd hym.aestronglyMeasurable (ae_of_all _ hyb)
  have key := ebas_integral_mul_condExp hm hDm hyi hDy hcm
  have e1 : (fun ω => F (y ω) (x ω)) =
      fun ω => F false (x ω) + D ω * ((y ω).toNat : ℝ) := by
    funext ω
    cases y ω <;> simp [D]
  have e2 : (fun ω => q (x ω) * F true (x ω) + (1 - q (x ω)) * F false (x ω)) =
      fun ω => F false (x ω) + D ω * q (x ω) := by
    funext ω
    simp only [D]
    ring
  have hae : P[D * (fun ω => ((y ω).toNat : ℝ)) | MeasurableSpace.comap x inferInstance] =ᵐ[P]
      fun ω => D ω * q (x ω) :=
    (condExp_mul_of_stronglyMeasurable_left hDm hDy hyi).trans
      (hcm.mono fun ω h => by simp only [Pi.mul_apply, h])
  have hDq : Integrable (fun ω => D ω * q (x ω)) P := integrable_condExp.congr hae
  have hDy' : Integrable (fun ω => D ω * ((y ω).toNat : ℝ)) P := hDy
  rw [e1, e2, integral_add (hFi false) hDy', integral_add (hFi false) hDq]
  rw [key]

/-- The conditional identities of (7.3.23) in the form `Φ·G(1) + (1 − Φ)·G(0)`. -/
theorem prob_cond_pointwise (v : ℝ) :
    -(normCDF v * probHessFac true v + (1 - normCDF v) * probHessFac false v) =
        normCDF v * probScoreFac true v ^ 2 + (1 - normCDF v) * probScoreFac false v ^ 2 ∧
      normCDF v * probScoreFac true v ^ 2 + (1 - normCDF v) * probScoreFac false v ^ 2 =
        millsUpper v * millsUpper (-v) := by
  have h := eq_7_3_23 (p := 1) (fun _ => 1) (fun _ => v)
  have hv : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => v) = v := by simp [dotProduct]
  simp only [hv, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, probDensity, ↓reduceIte, Bool.false_eq_true] at h
  exact ⟨by linarith [h.2.1], h.2.2⟩

/-- **Hayashi, (7.3.24)**, p. 478: for random `(y, x)` with `E(y | x) = Φ(x'θ₀)` (the probit
model), `−E[H(w; θ₀)] = E[s(w; θ₀)s(w; θ₀)'] = E[λ(x'θ₀)λ(−x'θ₀)xx']`, entry by entry, by the
law of total expectations from (7.3.23) (the expectations are assumed to exist). -/
theorem eq_7_3_24 {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → Bool} (hy : Measurable y)
    {x : Ω → Fin p → ℝ} (hx : Measurable x) {θ₀ : Fin p → ℝ}
    (hcm : P[fun ω => ((y ω).toNat : ℝ) | MeasurableSpace.comap x inferInstance] =ᵐ[P]
      fun ω => normCDF (x ω ⬝ᵥ θ₀))
    (hs : ∀ b i j, Integrable (fun ω => probScoreFac b (x ω ⬝ᵥ θ₀) ^ 2 * (x ω i * x ω j)) P)
    (hH : ∀ b i j, Integrable (fun ω => probHessFac b (x ω ⬝ᵥ θ₀) * (x ω i * x ω j)) P)
    (i j : Fin p) :
    -∫ ω, probHessFac (y ω) (x ω ⬝ᵥ θ₀) * (x ω i * x ω j) ∂P =
        ∫ ω, (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω i) *
          (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω j) ∂P ∧
      ∫ ω, (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω i) *
          (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω j) ∂P =
        ∫ ω, millsUpper (x ω ⬝ᵥ θ₀) * millsUpper (-(x ω ⬝ᵥ θ₀)) * (x ω i * x ω j) ∂P := by
  have hc : Continuous fun z : Fin p → ℝ => z ⬝ᵥ θ₀ := continuous_id.dotProduct continuous_const
  have hsm : ∀ b, Measurable fun z : Fin p → ℝ => probScoreFac b (z ⬝ᵥ θ₀) ^ 2 * (z i * z j) := by
    intro b
    have hf : Measurable (probScoreFac b) := by
      unfold probScoreFac
      exact ((measurable_const.sub ncdf_continuous.measurable).mul
        ncdf_continuous_pdf.measurable).div
        ((measurable_const.sub ncdf_continuous.measurable).mul ncdf_continuous.measurable)
    exact ((hf.comp hc.measurable).pow_const 2).mul
      ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have hHm : ∀ b, Measurable fun z : Fin p → ℝ => probHessFac b (z ⬝ᵥ θ₀) * (z i * z j) := by
    intro b
    have hf : Measurable (probHessFac b) := by
      cases b
      · have e : probHessFac false = fun v => -(millsUpper v * (millsUpper v - v)) :=
          funext prob_hessFac_false
        rw [e]
        have hm : Measurable millsUpper := by
          unfold millsUpper
          exact ncdf_continuous_pdf.measurable.div
            (measurable_const.sub ncdf_continuous.measurable)
        exact (hm.mul (hm.sub measurable_id)).neg
      · have e : probHessFac true = fun v => -(millsLower v * (v + millsLower v)) :=
          funext prob_hessFac_true
        rw [e]
        have hm : Measurable millsLower := by
          unfold millsLower
          exact ncdf_continuous_pdf.measurable.div ncdf_continuous.measurable
        exact (hm.mul (measurable_id.add hm)).neg
    exact (hf.comp hc.measurable).mul ((measurable_pi_apply i).mul (measurable_pi_apply j))
  have h1 := prob_integral_bool hy hx (q := fun z => normCDF (z ⬝ᵥ θ₀)) hcm
    (F := fun b z => probHessFac b (z ⬝ᵥ θ₀) * (z i * z j))
    hHm (fun b => hH b i j)
  have h2 := prob_integral_bool hy hx (q := fun z => normCDF (z ⬝ᵥ θ₀)) hcm
    (F := fun b z => probScoreFac b (z ⬝ᵥ θ₀) ^ 2 * (z i * z j)) hsm (fun b => hs b i j)
  have e2 : (fun ω => (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω i) *
      (probScoreFac (y ω) (x ω ⬝ᵥ θ₀) * x ω j)) =
      fun ω => probScoreFac (y ω) (x ω ⬝ᵥ θ₀) ^ 2 * (x ω i * x ω j) := by
    funext ω
    ring
  rw [e2, h1, h2, ← integral_neg]
  constructor
  · congr 1
    funext ω
    have := (prob_cond_pointwise (x ω ⬝ᵥ θ₀)).1
    linear_combination (x ω i * x ω j) * this
  · congr 1
    funext ω
    have := (prob_cond_pointwise (x ω ⬝ᵥ θ₀)).2
    linear_combination (x ω i * x ω j) * this

/-- Hayashi, p. 478 (Example 7.11, condition (5) of Proposition 7.9): if `E(xx')` is
nonsingular then so is `−E[H(w; θ₀)] = E[λ(x'θ₀)λ(−x'θ₀)xx']`, the weight being positive
(Hayashi cites Newey–McFadden, footnote 29). -/
theorem example_7_11_nonsing {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) (θ₀ : Fin p → ℝ)
    (hi : ∀ i j, Integrable (fun ω =>
      millsUpper (x ω ⬝ᵥ θ₀) * millsUpper (-(x ω ⬝ᵥ θ₀)) * (x ω i * x ω j)) P) :
    (Matrix.of fun i j => ∫ ω,
      millsUpper (x ω ⬝ᵥ θ₀) * millsUpper (-(x ω ⬝ᵥ θ₀)) * (x ω i * x ω j) ∂P).det ≠ 0 :=
  ebas_weighted_det hx hdet
    (fun _ => mul_pos (ncdf_millsUpper_pos _) (ncdf_millsUpper_pos _)) hi

/-- Non-vacuity of (7.3.24) and of `example_7_11_nonsing`: a fair coin `y` with the intercept
`x = 1` and `θ₀ = 0` satisfies `E(y | x) = Φ(0) = 1/2`, all integrability conditions hold, and
`−E[H] = E[ss'] = λ(0)² = 4φ(0)²` is nonsingular. -/
theorem eq_7_3_24_instance :
    ∃ (P : Measure Bool) (y : Bool → Bool) (x : Bool → Fin 1 → ℝ),
      IsProbabilityMeasure P ∧ Measurable y ∧ Measurable x ∧
      P[fun ω => ((y ω).toNat : ℝ) | MeasurableSpace.comap x inferInstance] =ᵐ[P]
        (fun ω => normCDF (x ω ⬝ᵥ 0)) ∧
      (∀ b i j, Integrable (fun ω => probScoreFac b (x ω ⬝ᵥ 0) ^ 2 * (x ω i * x ω j)) P) ∧
      (∀ b i j, Integrable (fun ω => probHessFac b (x ω ⬝ᵥ 0) * (x ω i * x ω j)) P) ∧
      (∀ i, MemLp (fun ω => x ω i) 2 P) ∧ (ebasMxx P x).det ≠ 0 ∧
      (Matrix.of fun i j => ∫ ω, millsUpper (x ω ⬝ᵥ 0) * millsUpper (-(x ω ⬝ᵥ 0)) *
        (x ω i * x ω j) ∂P).det ≠ 0 := by
  have := prob_coin_isProbabilityMeasure
  set x : Bool → Fin 1 → ℝ := fun _ _ => 1
  have hx : ∀ i, MemLp (fun ω => x ω i) 2 probCoin := fun i => memLp_const 1
  have hdet : (ebasMxx probCoin x).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, x, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  refine ⟨probCoin, id, x, inferInstance, measurable_id, measurable_const, ?_,
    fun b i j => by simp only [x]; exact integrable_const _,
    fun b i j => by simp only [x]; exact integrable_const _, hx, hdet,
    example_7_11_nonsing hx hdet 0 fun i j => by simp only [x]; exact integrable_const _⟩
  have hcomap : MeasurableSpace.comap x inferInstance = ⊥ := by
    simp only [x]
    exact MeasurableSpace.comap_const _
  rw [hcomap, condExp_bot]
  refine ae_of_all _ fun _ => ?_
  simp only [dotProduct_zero, ncdf_zero, probCoin]
  have i1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := ⟨by simp⟩
  have i2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [id, Bool.toNat_true, Nat.cast_one, Bool.toNat_false, Nat.cast_zero]
  norm_num

end Hayashi.ExtremumEstimators
