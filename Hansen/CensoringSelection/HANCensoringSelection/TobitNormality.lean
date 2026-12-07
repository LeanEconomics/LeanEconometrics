/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANCensoringSelection.TobitConsistency
import EMFExtremumEstimators.ConditionalML

/-!
# Asymptotic normality of the Tobit maximum likelihood estimator (Hansen, §27.5, p. 858)

Hansen (p. 858) cites Amemiya (1973) for the asymptotic normality of Tobit ML. Here it is a
corollary of F6's Proposition 7.9 (`prop_7_9`, conditional ML), in Olsen's/Hayashi's parameter
`λ = (δ', γ)'` (`δ = β/σ`, `γ = 1/σ`), for the model `y = max(x'β₀ + e, 0)`, `e ~ N(0, σ₀²)`
independent of `x`, with every condition of Proposition 7.9 verified:

* the score `tanScore` and Hessian `tanHess` of the log density (8.3.10)
  (`tan_hasFDerivAt_logFt`, `tan_hasFDerivAt_score`), Hessian entries continuous in `λ` and
  measurable in the data (`tan_hess_continuousOn`, `tan_hess_measurable`);
* local dominance of the Hessian (`tan_hess_abs_le`, `|λ'| ≤ 1`) with an integrable envelope;
* the score has mean zero and the information matrix equality `E[ss'] = −E[H]` holds
  (`tan_score_mean`, `tan_info_zero`): conditional on `x` both reduce to five identities for the
  partial moments `∫_{−a}^∞ tᵏφ(t) dt`, `k ≤ 4` (`tan_S1`, `tan_S2`, `tan_G1`–`tan_G3`, with the
  new third and fourth partial moments `tan_integral_Ioi_cube`, `tan_integral_Ioi_four`), and
  Fubini under the independence of `x` and `e` (`tan_integral_eq_zero`);
* square integrability of the score when `E‖x‖⁴ < ∞` (`tan_score_memLp`);
* nonsingularity of the information matrix when `E(xx')` is nonsingular (`tan_info_det_ne_zero`);
* consistency on the parameter set (F6 Proposition 7.6, as in `tobit_consistent`).

Main results:

* `tan_memLp_y`: `E y² < ∞` follows from the model and `E‖x‖² < ∞`; `tobit_consistent_model`:
  `tobit_consistent` with that hypothesis (and the conditional density) derived from the model.
* `tobit_asymptotic_normality`: for a measurable Tobit ML estimator over a convex `Θ ⊆ {γ > 0}`
  containing a ball around `λ₀`, `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)` with `𝓘 = E[ss'] = −E[H]`
  nonsingular.
* `tobit_asymptotic_normality_instance`: non-vacuity (intercept-only design, `Θ = B̄(λ₀, 1/2)`, a
  measurable estimator from F6 Lemma 7.1).

Departures: the estimator maximises over a convex `Θ ⊆ {γ > 0}` (in the instance a compact ball,
so that a maximiser exists for every sample, as Proposition 7.9 requires); `E‖x‖⁴ < ∞` is assumed
(for the square integrability of the score, as in Hansen's Theorem 25.4 for probit).
-/

namespace Hansen.CensoringSelection

open MeasureTheory ProbabilityTheory Filter Topology NNReal Matrix Metric
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary Hayashi.MaximumLikelihoodExamples
open Hayashi.ExtremumEstimators Miao.StructuralEstimation
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hansen, §27.5: the padded regressor `(x', 0)'`, so that `x'δ = (x', 0)λ` for `λ = (δ', γ)'`. -/
noncomputable def tanXv {k : ℕ} (x : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.snoc x 0

/-- Hansen, §27.5: the last unit vector, `e'λ = γ`. -/
noncomputable def tanEv (k : ℕ) : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1

/-- Hansen, §27.5: the vector `(−x', y)'`, so that `γy − x'δ = (−x', y)λ`. -/
noncomputable def tanUv {k : ℕ} (w : ℝ × (Fin k → ℝ)) : Fin (k + 1) → ℝ := Fin.snoc (-w.2) w.1

/-- `(x', 0)λ = x'δ`. -/
theorem tan_xv_dot {k : ℕ} (x : Fin k → ℝ) (l : Fin (k + 1) → ℝ) :
    tanXv x ⬝ᵥ l = x ⬝ᵥ Fin.init l := by
  simp [tanXv, dotProduct, Fin.sum_univ_castSucc, Fin.init]

/-- `e'λ = γ`. -/
theorem tan_ev_dot {k : ℕ} (l : Fin (k + 1) → ℝ) : tanEv k ⬝ᵥ l = l (Fin.last k) := by
  simp [tanEv]

/-- `(−x', y)λ = γy − x'δ`. -/
theorem tan_uv_dot {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    tanUv w ⬝ᵥ l = l (Fin.last k) * w.1 - w.2 ⬝ᵥ Fin.init l := by
  simp [tanUv, dotProduct, Fin.sum_univ_castSucc, Fin.init, Finset.sum_neg_distrib]
  ring

/-- The functional `v ↦ v'·` is linear in `v` (differences of multiples). -/
theorem tan_logitL_comb {p : ℕ} (c d : ℝ) (v u : Fin p → ℝ) :
    logitL (c • v - d • u) = c • logitL v - d • logitL u := by
  ext h
  simp [logitL_apply, sub_dotProduct, smul_dotProduct]

/-- The functional `v ↦ v'·` is linear in `v` (multiples). -/
theorem tan_logitL_smul {p : ℕ} (c : ℝ) (v : Fin p → ℝ) :
    logitL (c • v) = c • logitL v := by
  ext h
  simp [logitL_apply, smul_dotProduct]

/-- **Hansen, §27.5**, p. 858: the Tobit score `s(w; λ) = ∂ log f(y | x; λ)/∂λ` in Olsen's parameter
`λ = (δ', γ)'` (Hayashi (8.3.10)): `γ⁻¹e − (γy − x'δ)(−x', y)'` if `y > 0`, `−λ(−x'δ)(x', 0)'` if `y
= 0` (`λ = φ/Φ`). -/
noncomputable def tanScore {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  if 0 < w.1 then (l (Fin.last k))⁻¹ • tanEv k - (tanUv w ⬝ᵥ l) • tanUv w
  else (-millsLower (-(tanXv w.2 ⬝ᵥ l))) • tanXv w.2

/-- **Hansen, §27.5**, p. 858: row `i` of the Tobit Hessian `H(w; λ) = ∂²log f/∂λ∂λ'`: `−eᵢγ⁻²e −
uᵢu` with `u = (−x', y)'` if `y > 0`, `λ'(−x'δ)xᵢ(x', 0)'` if `y = 0` (the last block is Hansen's
`XX'λ'(−X'γ)`). -/
noncomputable def tanHess {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : Fin (k + 1) → ℝ :=
  if 0 < w.1 then (-(tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹)) • tanEv k - tanUv w i • tanUv w
  else (millsLowerDeriv (-(tanXv w.2 ⬝ᵥ l)) * tanXv w.2 i) • tanXv w.2

/-- The Tobit score as a continuous linear functional (the `Dm` of F6 Proposition 7.9). -/
noncomputable def tanDm {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) :
    (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  logitL (tanScore w l)

/-- The rows of the Tobit Hessian as continuous linear functionals (the `D2` of F6 Proposition 7.9).
-/
noncomputable def tanD2 {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  logitL (tanHess w l i)

/-- `λ ↦ v'λ` has derivative `v'·`. -/
theorem tan_hasFDerivAt_dot {p : ℕ} (v l : Fin p → ℝ) :
    HasFDerivAt (fun l ↦ v ⬝ᵥ l) (logitL v) l :=
  (logitL v).hasFDerivAt

/-- **Hansen, §27.5**, p. 858: on `γ > 0` the Tobit log density (8.3.10) has gradient `tanScore`
(condition (2) of Proposition 7.9). -/
theorem tan_hasFDerivAt_logFt {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) :
    HasFDerivAt (fun l ↦ tobitLogFt 0 w l) (tanDm w l) l := by
  by_cases hy : 0 < w.1
  · have e : (fun l ↦ tobitLogFt 0 w l) = fun l ↦ -(1 / 2) * Real.log (2 * Real.pi) +
        Real.log (tanEv k ⬝ᵥ l) - (1 / 2) * (tanUv w ⬝ᵥ l) ^ 2 := by
      funext l
      simp only [tobitLogFt, hy, ite_true, nrLogFt, tan_ev_dot, tan_uv_dot]
    rw [e]
    have h1 := (Real.hasDerivAt_log (by rw [tan_ev_dot]; exact hl.ne')).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanEv k) l)
    have h2 := ((hasDerivAt_pow 2 (tanUv w ⬝ᵥ l)).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanUv w) l)).const_mul (1 / 2)
    have h := ((hasFDerivAt_const (-(1 / 2) * Real.log (2 * Real.pi)) l).add h1).sub h2
    refine h.congr_fderiv ?_
    ext v
    simp [tanDm, tanScore, hy, logitL_apply, tan_ev_dot]
    ring
  · have e : (fun l ↦ tobitLogFt 0 w l) = fun l ↦ Real.log (normCDF (-(tanXv w.2 ⬝ᵥ l))) := by
      funext l
      simp only [tobitLogFt, hy, ite_false, mul_zero, zero_sub, tan_xv_dot]
    rw [e]
    have h := tobit_hasFDerivAt_logcdf (tanXv w.2) l
    convert h using 1
    simp only [tanDm, tanScore, hy, ite_false, tan_logitL_smul]

/-- **Hansen, §27.5**, p. 858: on `γ > 0` the Tobit score has derivative `tanHess` (condition (2) of
Proposition 7.9; the censored block is `tobit_hasFDerivAt_score`). -/
theorem tan_hasFDerivAt_score {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ}
    (hl : 0 < l (Fin.last k)) (i : Fin (k + 1)) :
    HasFDerivAt (fun l ↦ tanDm w l (Pi.single i 1)) (tanD2 w l i) l := by
  simp only [tanDm, logitL_single]
  by_cases hy : 0 < w.1
  · have e : (fun l ↦ tanScore w l i) = fun l ↦
        (tanEv k ⬝ᵥ l)⁻¹ * tanEv k i - (tanUv w ⬝ᵥ l) * tanUv w i := by
      funext l
      simp [tanScore, hy, tan_ev_dot]
    rw [e]
    have h1 := ((hasDerivAt_inv (by rw [tan_ev_dot]; exact hl.ne')).comp_hasFDerivAt l
      (tan_hasFDerivAt_dot (tanEv k) l)).mul_const (tanEv k i)
    have h2 := (tan_hasFDerivAt_dot (tanUv w) l).mul_const (tanUv w i)
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp [tanD2, tanHess, hy, logitL_apply, tan_ev_dot]
    ring
  · have e : (fun l ↦ tanScore w l i) = fun l ↦ -millsLower (-(tanXv w.2 ⬝ᵥ l)) * tanXv w.2 i := by
      funext l
      simp [tanScore, hy]
    rw [e]
    have h := tobit_hasFDerivAt_score (tanXv w.2) l i
    convert h using 1
    simp only [tanD2, tanHess, hy, ite_false, tan_logitL_smul]

/-- The Jacobian entries of `tanD2` are the Hessian entries. -/
theorem tan_jac {k : ℕ} (w : ℝ × (Fin k → ℝ)) (l : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    gm_jacobian (tanD2 w l) i j = tanHess w l i j := by
  simp [gm_jacobian, tanD2, logitL_single]

/-! ### Gaussian partial moments -/

/-- The third partial moment: `∫_c^∞ x³φ(x) dx = (c² + 2)φ(c)`. -/
theorem tan_integral_Ioi_cube (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 3 * normPDF x = (c ^ 2 + 2) * normPDF c := by
  have hd' : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ (y ^ 2 + 2) * normPDF y)
      (-(x ^ 3 * normPDF x)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 2 x).add_const 2).mul (ncdf_hasDerivAt_pdf x)).congr_deriv ?_
    push_cast
    ring
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -((y ^ 2 + 2) * normPDF y))
      (x ^ 3 * normPDF x) x := fun x hx ↦ by
    refine (hd' x hx).neg.congr_deriv ?_
    ring
  have hint : Integrable (fun x ↦ (x ^ 2 + 2) * normPDF x) := by
    have := (ncdf_integrable_pow_mul_pdf 2).add (ncdf_integrable_pdf.const_mul 2)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hl : Tendsto (fun y ↦ (y ^ 2 + 2) * normPDF y) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c) hd'
      (ncdf_integrable_pow_mul_pdf 3).neg.integrableOn hint.integrableOn
  have hc : Continuous fun y ↦ -((y ^ 2 + 2) * normPDF y) := by
    have := ncdf_continuous_pdf
    fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd
    (ncdf_integrable_pow_mul_pdf 3).integrableOn (by simpa using hl.neg)]
  ring

/-- The fourth partial moment: `∫_c^∞ x⁴φ(x) dx = (c³ + 3c)φ(c) + 3(1 − Φ(c))`. -/
theorem tan_integral_Ioi_four (c : ℝ) :
    ∫ x in Set.Ioi c, x ^ 4 * normPDF x =
      (c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c) := by
  have hd' : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ (y ^ 3 + 3 * y) * normPDF y)
      (-(x ^ 4 * normPDF x - 3 * normPDF x)) x := fun x _ ↦ by
    refine (((hasDerivAt_pow 3 x).add ((hasDerivAt_id' x).const_mul 3)).mul
      (ncdf_hasDerivAt_pdf x)).congr_deriv ?_
    simp only [Pi.add_apply]
    push_cast
    ring
  have hd : ∀ x ∈ Set.Ioi c, HasDerivAt (fun y ↦ -((y ^ 3 + 3 * y) * normPDF y))
      (x ^ 4 * normPDF x - 3 * normPDF x) x := fun x hx ↦ by
    refine (hd' x hx).neg.congr_deriv ?_
    ring
  have hint : Integrable (fun x ↦ (x ^ 3 + 3 * x) * normPDF x) := by
    have := (ncdf_integrable_pow_mul_pdf 3).add ((ncdf_integrable_pow_mul_pdf 1).const_mul 3)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hi4 : Integrable (fun x ↦ x ^ 4 * normPDF x - 3 * normPDF x) :=
    (ncdf_integrable_pow_mul_pdf 4).sub (ncdf_integrable_pdf.const_mul 3)
  have hl : Tendsto (fun y ↦ (y ^ 3 + 3 * y) * normPDF y) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := c) hd' hi4.neg.integrableOn
      hint.integrableOn
  have hc : Continuous fun y ↦ -((y ^ 3 + 3 * y) * normPDF y) := by
    have := ncdf_continuous_pdf
    fun_prop
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi4.integrableOn
    (by simpa using hl.neg)
  rw [integral_sub (ncdf_integrable_pow_mul_pdf 4).integrableOn
    (ncdf_integrable_pdf.const_mul 3).integrableOn, integral_const_mul,
    ← ncdf_one_sub_eq_integral] at h
  linarith

/-- Polynomials are integrable under `N(0, 1)`. -/
theorem tan_intN_pow (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) k).integrable_norm_pow hk.ne'
    refine h.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    simp [norm_pow]

/-- Splitting an integral against `N(0, 1)` at the censoring point `t = −a`. -/
theorem tan_split (a c : ℝ) {p : ℝ → ℝ} (hp : Integrable p (gaussianReal 0 1))
    (hpm : Measurable p) :
    ∫ t, (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      c * normCDF (-a) + ∫ t in Set.Ioi (-a), normPDF t * p t := by
  have hi : Integrable (fun t ↦ if 0 < a + t then p t else c) (gaussianReal 0 1) :=
    (hp.abs.add (integrable_const |c|)).mono' ((hpm.ite
      (measurableSet_lt measurable_const (by fun_prop)) measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        split_ifs
        · simp only [Real.norm_eq_abs, Pi.add_apply]
          linarith [abs_nonneg c]
        · simp only [Real.norm_eq_abs, Pi.add_apply]
          linarith [abs_nonneg (p t)])
  rw [← integral_add_compl (measurableSet_Ioi (a := -a)) hi, Set.compl_Ioi]
  have h1 : ∫ t in Set.Ioi (-a), (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      ∫ t in Set.Ioi (-a), p t ∂(gaussianReal 0 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [Set.mem_Ioi] at ht
      simp [show 0 < a + t by linarith]
  have h2 : ∫ t in Set.Iic (-a), (if 0 < a + t then p t else c) ∂(gaussianReal 0 1) =
      ∫ t in Set.Iic (-a), c ∂(gaussianReal 0 1) :=
    setIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
      simp only [Set.mem_Iic] at ht
      simp [show ¬ 0 < a + t by linarith]
  rw [h1, h2, ncdf_setIntegral_eq measurableSet_Ioi, setIntegral_const,
    ← cdf_eq_real, ← normCDF, smul_eq_mul]
  ring

/-- The `δ`-factor of the Tobit score at the true value in standard units: `t` if `a + t > 0`,
`−λ(−a)` otherwise (`a = x'δ₀`, `t = γ₀e`). -/
noncomputable def tanS1 (a t : ℝ) : ℝ := if 0 < a + t then t else -millsLower (-a)

/-- The `γ`-factor (times `γ₀`) of the Tobit score at the true value: `1 − t(a + t)` if `a + t > 0`,
`0` otherwise. -/
noncomputable def tanS2 (a t : ℝ) : ℝ := if 0 < a + t then 1 - t * (a + t) else 0

/-- The `(x', 0)'(x', 0)` coefficient of `ss' + H` at the true value. -/
noncomputable def tanG1 (a t : ℝ) : ℝ :=
  if 0 < a + t then t ^ 2 - 1 else millsLower (-a) ^ 2 + millsLowerDeriv (-a)

/-- The cross coefficient (times `γ₀`) of `ss' + H` at the true value. -/
noncomputable def tanG2 (a t : ℝ) : ℝ := if 0 < a + t then t - (t ^ 2 - 1) * (a + t) else 0

/-- The `ee'` coefficient (times `γ₀²`) of `ss' + H` at the true value. -/
noncomputable def tanG3 (a t : ℝ) : ℝ :=
  if 0 < a + t then -2 * t * (a + t) + (t ^ 2 - 1) * (a + t) ^ 2 else 0

/-- The partial moments `∫_c^∞ xᵏφ(x) dx`, `k ≤ 4`. -/
theorem tan_M (c : ℝ) :
    ∫ x in Set.Ioi c, normPDF x = 1 - normCDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x = normPDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 2 = c * normPDF c + (1 - normCDF c) ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 3 = (c ^ 2 + 2) * normPDF c ∧
    ∫ x in Set.Ioi c, normPDF x * x ^ 4 = (c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c) := by
  refine ⟨(ncdf_one_sub_eq_integral c).symm, ?_, ?_, ?_, ?_⟩
  · simpa [mul_comm] using ncdf_integral_Ioi_mul c
  · simpa [mul_comm] using ncdf_integral_Ioi_sq c
  · simpa [mul_comm] using tan_integral_Ioi_cube c
  · simpa [mul_comm] using tan_integral_Ioi_four c

/-- `xⁿφ(x)` is integrable on `(c, ∞)`. -/
theorem tan_iOn (n : ℕ) (c : ℝ) : IntegrableOn (fun x ↦ normPDF x * x ^ n) (Set.Ioi c) := by
  simpa [mul_comm] using (ncdf_integrable_pow_mul_pdf n).integrableOn

/-- Polynomials of degree at most four are integrable under `N(0, 1)`. -/
theorem tan_intN_poly (c0 c1 c2 c3 c4 : ℝ) : Integrable (fun t : ℝ ↦
    c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) (gaussianReal 0 1) := by
  have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by simpa using tan_intN_pow 1
  exact ((((integrable_const c0).add (h1.const_mul c1)).add ((tan_intN_pow 2).const_mul c2)).add
    ((tan_intN_pow 3).const_mul c3)).add ((tan_intN_pow 4).const_mul c4)

/-- `∫_c^∞ p(x)φ(x) dx` for a quartic `p`. -/
theorem tan_poly_Ioi (c c0 c1 c2 c3 c4 : ℝ) :
    ∫ t in Set.Ioi c, normPDF t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) =
      c0 * (1 - normCDF c) + c1 * normPDF c + c2 * (c * normPDF c + (1 - normCDF c)) +
        c3 * ((c ^ 2 + 2) * normPDF c) +
        c4 * ((c ^ 3 + 3 * c) * normPDF c + 3 * (1 - normCDF c)) := by
  obtain ⟨m0, m1, m2, m3, m4⟩ := tan_M c
  have e : (fun t ↦ normPDF t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)) =
      fun t ↦ c0 * normPDF t + c1 * (normPDF t * t) + c2 * (normPDF t * t ^ 2) +
        c3 * (normPDF t * t ^ 3) + c4 * (normPDF t * t ^ 4) := by
    funext t
    ring
  have i0 : IntegrableOn (fun t ↦ normPDF t) (Set.Ioi c) := ncdf_integrable_pdf.integrableOn
  have i1 : IntegrableOn (fun t ↦ normPDF t * t) (Set.Ioi c) := by simpa using tan_iOn 1 c
  rw [e, integral_add, integral_add, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2, m3,
    m4]
  · exact i0.const_mul _
  · exact i1.const_mul _
  · exact (i0.const_mul _).add (i1.const_mul _)
  · exact (tan_iOn 2 c).const_mul _
  · exact ((i0.const_mul _).add (i1.const_mul _)).add ((tan_iOn 2 c).const_mul _)
  · exact (tan_iOn 3 c).const_mul _
  · exact (((i0.const_mul _).add (i1.const_mul _)).add ((tan_iOn 2 c).const_mul _)).add
      ((tan_iOn 3 c).const_mul _)
  · exact (tan_iOn 4 c).const_mul _

/-- `E[1{a + t > 0}p(t) + 1{a + t ≤ 0}c]` for a quartic `p` and `t ~ N(0, 1)`. -/
theorem tan_split_poly (a c c0 c1 c2 c3 c4 : ℝ) :
    ∫ t, (if 0 < a + t then c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 else c)
      ∂(gaussianReal 0 1) =
    c * normCDF (-a) + (c0 * normCDF a + c1 * normPDF a + c2 * (-a * normPDF a + normCDF a) +
      c3 * ((a ^ 2 + 2) * normPDF a) + c4 * ((-a ^ 3 - 3 * a) * normPDF a + 3 * normCDF a)) := by
  rw [tan_split a c (tan_intN_poly c0 c1 c2 c3 c4) (by fun_prop), tan_poly_Ioi, ncdf_pdf_neg,
    ← ncdf_neg, neg_neg]
  ring

/-- The `δ`-score has conditional mean zero: `E[S₁(a, t)] = 0` (`λ(−a)Φ(−a) = φ(a)`). -/
theorem tan_S1 (a : ℝ) : ∫ t, tanS1 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a (-millsLower (-a)) 0 1 0 0 0
  simp only [zero_add, one_mul, zero_mul, add_zero] at h
  have e : (fun t ↦ tanS1 a t) = fun t ↦ if 0 < a + t then t else -millsLower (-a) := by
    funext t; simp only [tanS1]
  rw [e, h]
  have hp := ncdf_pos (-a)
  rw [millsLower, ncdf_pdf_neg]
  field_simp
  ring

/-- The `γ`-score has conditional mean zero: `E[S₂(a, t)] = 0`. -/
theorem tan_S2 (a : ℝ) : ∫ t, tanS2 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 1 (-a) (-1) 0 0
  have e : (fun t ↦ tanS2 a t) = fun t ↦ if 0 < a + t then
      1 + -a * t + -1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 else 0 := by
    funext t; simp only [tanS2]; split_ifs <;> ring
  rw [e, h]
  ring

/-- Information matrix equality, `δδ` block, conditional on `x`: `E[G₁(a, t)] = 0`. -/
theorem tan_G1 (a : ℝ) : ∫ t, tanG1 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a (millsLower (-a) ^ 2 + millsLowerDeriv (-a)) (-1) 0 1 0 0
  have e : (fun t ↦ tanG1 a t) = fun t ↦ if 0 < a + t then
      -1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 else
        millsLower (-a) ^ 2 + millsLowerDeriv (-a) := by
    funext t; simp only [tanG1]; split_ifs <;> ring
  rw [e, h, millsLowerDeriv]
  have hp := ncdf_pos (-a)
  rw [millsLower, ncdf_pdf_neg]
  field_simp
  ring

/-- Information matrix equality, `δγ` block, conditional on `x`: `E[G₂(a, t)] = 0`. -/
theorem tan_G2 (a : ℝ) : ∫ t, tanG2 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 a 2 (-a) (-1) 0
  have e : (fun t ↦ tanG2 a t) = fun t ↦ if 0 < a + t then
      a + 2 * t + -a * t ^ 2 + -1 * t ^ 3 + 0 * t ^ 4 else 0 := by
    funext t; simp only [tanG2]; split_ifs <;> ring
  rw [e, h]
  ring

/-- Information matrix equality, `γγ` block, conditional on `x`: `E[G₃(a, t)] = 0`. -/
theorem tan_G3 (a : ℝ) : ∫ t, tanG3 a t ∂(gaussianReal 0 1) = 0 := by
  have h := tan_split_poly a 0 (-a ^ 2) (-4 * a) (a ^ 2 - 3) (2 * a) 1
  have e : (fun t ↦ tanG3 a t) = fun t ↦ if 0 < a + t then
      -a ^ 2 + -4 * a * t + (a ^ 2 - 3) * t ^ 2 + 2 * a * t ^ 3 + 1 * t ^ 4 else 0 := by
    funext t; simp only [tanG3]; split_ifs <;> ring
  rw [e, h]
  ring

/-- A censored polynomial is integrable under `N(0, 1)`. -/
theorem tan_ite_integrable (a c : ℝ) {p : ℝ → ℝ} (hp : Integrable p (gaussianReal 0 1))
    (hpm : Measurable p) :
    Integrable (fun t ↦ if 0 < a + t then p t else c) (gaussianReal 0 1) :=
  (hp.abs.add (integrable_const |c|)).mono' ((hpm.ite
    (measurableSet_lt measurable_const (by fun_prop)) measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun t ↦ by
      split_ifs
      · simp only [Real.norm_eq_abs, Pi.add_apply]
        linarith [abs_nonneg c]
      · simp only [Real.norm_eq_abs, Pi.add_apply]
        linarith [abs_nonneg (p t)])

/-- `G₁`, `G₂`, `G₃` are integrable under `N(0, 1)`. -/
theorem tan_G_integrable (a : ℝ) :
    Integrable (tanG1 a) (gaussianReal 0 1) ∧ Integrable (tanG2 a) (gaussianReal 0 1) ∧
      Integrable (tanG3 a) (gaussianReal 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := tan_ite_integrable a (millsLower (-a) ^ 2 + millsLowerDeriv (-a))
      (tan_intN_poly (-1) 0 1 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG1]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly a 2 (-a) (-1) 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG2]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly (-a ^ 2) (-4 * a) (a ^ 2 - 3) (2 * a) 1)
      (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanG3]; split_ifs <;> ring

/-- `S₁`, `S₂` are integrable under `N(0, 1)`. -/
theorem tan_S_integrable (a : ℝ) :
    Integrable (tanS1 a) (gaussianReal 0 1) ∧ Integrable (tanS2 a) (gaussianReal 0 1) := by
  refine ⟨?_, ?_⟩
  · have h := tan_ite_integrable a (-millsLower (-a)) (tan_intN_poly 0 1 0 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanS1]; split_ifs <;> ring
  · have h := tan_ite_integrable a 0 (tan_intN_poly 1 (-a) (-1) 0 0) (by fun_prop)
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    simp only [tanS2]; split_ifs <;> ring

/-! ### The score and Hessian at the true value -/

/-- `(−x', y)' = ye − (x', 0)'`. -/
theorem tan_uv_eq {k : ℕ} (w : ℝ × (Fin k → ℝ)) : tanUv w = w.1 • tanEv k - tanXv w.2 := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [tanUv, tanEv, tanXv]
  | cast j => simp [tanUv, tanEv, tanXv]

/-- The observation generated by `γ₀y* = x'δ₀ + t`: `w = (max((x'δ₀ + t)/γ₀, 0), x)`. -/
noncomputable def tanObs {k : ℕ} (l : Fin (k + 1) → ℝ) (x : Fin k → ℝ) (t : ℝ) :
    ℝ × (Fin k → ℝ) :=
  (max ((tanXv x ⬝ᵥ l + t) / l (Fin.last k)) 0, x)

/-- The observation is uncensored iff `x'δ₀ + t > 0`. -/
theorem tan_obs_pos {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) : 0 < (tanObs l x t).1 ↔ 0 < tanXv x ⬝ᵥ l + t := by
  simp only [tanObs, lt_max_iff, lt_irrefl, or_false]
  exact div_pos_iff_of_pos_right hl

/-- At the true value the score is `(x', 0)'S₁(a, t) + e S₂(a, t)/γ₀`. -/
theorem tan_score_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) (i : Fin (k + 1)) :
    tanScore (tanObs l x t) l i = tanXv x i * tanS1 (tanXv x ⬝ᵥ l) t +
      tanEv k i * (tanS2 (tanXv x ⬝ᵥ l) t / l (Fin.last k)) := by
  set a := tanXv x ⬝ᵥ l
  set g := l (Fin.last k)
  have hg : g ≠ 0 := hl.ne'
  by_cases h : 0 < a + t
  · have hp : 0 < (tanObs l x t).1 := (tan_obs_pos hl x t).2 h
    have hy : (tanObs l x t).1 = (a + t) / g := by
      simp only [tanObs]
      exact max_eq_left (div_pos h hl).le
    have hr : tanUv (tanObs l x t) ⬝ᵥ l = t := by
      rw [tan_uv_eq, sub_dotProduct, smul_dotProduct, tan_ev_dot, hy]
      simp only [tanObs, smul_eq_mul]
      field_simp
      ring
    simp only [tanScore, hp, ite_true]
    rw [hr]
    simp only [tanS1, tanS2, h, ite_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tan_uv_eq,
      hy]
    have hg2 : l (Fin.last k) ≠ 0 := hg
    simp only [tanObs]
    field_simp
    ring
  · have hp : ¬ 0 < (tanObs l x t).1 := fun hp ↦ h ((tan_obs_pos hl x t).1 hp)
    simp only [tanScore, hp, ite_false, tanS1, tanS2, h, Pi.smul_apply, smul_eq_mul]
    simp only [tanObs]
    ring

/-- At the true value `sᵢsⱼ + Hᵢⱼ = x̃ᵢx̃ⱼG₁ + (x̃ᵢeⱼ + eᵢx̃ⱼ)G₂/γ₀ + eᵢeⱼG₃/γ₀²` (`x̃ = (x', 0)'`).
-/
theorem tan_info_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (x : Fin k → ℝ)
    (t : ℝ) (i j : Fin (k + 1)) :
    tanScore (tanObs l x t) l i * tanScore (tanObs l x t) l j + tanHess (tanObs l x t) l i j =
      tanXv x i * tanXv x j * tanG1 (tanXv x ⬝ᵥ l) t +
        (tanXv x i * tanEv k j + tanEv k i * tanXv x j) *
          (tanG2 (tanXv x ⬝ᵥ l) t / l (Fin.last k)) +
        tanEv k i * tanEv k j * (tanG3 (tanXv x ⬝ᵥ l) t / l (Fin.last k) ^ 2) := by
  rw [tan_score_obs hl, tan_score_obs hl]
  set a := tanXv x ⬝ᵥ l
  set g := l (Fin.last k)
  have hg : g ≠ 0 := hl.ne'
  by_cases h : 0 < a + t
  · have hp : 0 < (tanObs l x t).1 := (tan_obs_pos hl x t).2 h
    have hy : (tanObs l x t).1 = (a + t) / g := by
      simp only [tanObs]
      exact max_eq_left (div_pos h hl).le
    simp only [tanHess, hp, ite_true]
    simp only [tanS1, tanS2, tanG1, tanG2, tanG3, h, ite_true, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, tan_uv_eq, hy]
    have hg2 : l (Fin.last k) ≠ 0 := hg
    simp only [tanObs]
    field_simp
    ring
  · have hp : ¬ 0 < (tanObs l x t).1 := fun hp ↦ h ((tan_obs_pos hl x t).1 hp)
    simp only [tanHess, hp, ite_false, tanS1, tanS2, tanG1, tanG2, tanG3, h, Pi.smul_apply,
      smul_eq_mul]
    simp only [tanObs]
    ring

/-- Fubini under independence: if `x ⊥ t`, `t ~ N(0, 1)`, and `∫ F(v, t) dN(t) = 0` for every
`v`, then `E F(x, t) = 0`. -/
theorem tan_integral_eq_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hlaw : HasLaw z (gaussianReal 0 1) P) (hind : IndepFun x z P)
    {F : (Fin k → ℝ) → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F (x ω) (z ω)) P)
    (h0 : ∀ v, ∫ t, F v t ∂(gaussianReal 0 1) = 0) : ∫ ω, F (x ω) (z ω) ∂P = 0 := by
  have hmap : P.map (fun ω ↦ (x ω, z ω)) = (P.map x).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable).1 hind,
      hlaw.map_eq]
  have hint' : Integrable (Function.uncurry F) ((P.map x).prod (gaussianReal 0 1)) := by
    rw [← hmap]
    exact (integrable_map_measure hF.aestronglyMeasurable (hx.prodMk hz).aemeasurable).2 hint
  have e : ∫ ω, F (x ω) (z ω) ∂P =
      ∫ q, Function.uncurry F q ∂(P.map fun ω ↦ (x ω, z ω)) :=
    (integral_map (hx.prodMk hz).aemeasurable hF.aestronglyMeasurable).symm
  rw [e, hmap, integral_prod _ hint']
  simp [h0]

/-! ### Continuity, measurability, bounds -/

/-- `λ = φ/Φ` is continuous. -/
theorem tan_millsLower_continuous : Continuous millsLower :=
  continuous_iff_continuousAt.2 fun t ↦ (mills_hasDerivAt_lower t).continuousAt

/-- `λ'` is continuous. -/
theorem tan_millsLowerDeriv_continuous : Continuous millsLowerDeriv := by
  have := tan_millsLower_continuous
  unfold millsLowerDeriv
  fun_prop

/-- `|λ'(t)| ≤ 1` (F3 `mills_lower_factor`). -/
theorem tan_abs_millsLowerDeriv_le (t : ℝ) : |millsLowerDeriv t| ≤ 1 := by
  obtain ⟨h1, h2⟩ := mills_lower_factor t
  rw [millsLowerDeriv, abs_neg, abs_of_pos h1]
  exact h2.le

/-- `x ↦ (x', 0)'` is continuous. -/
theorem tan_xv_continuous {k : ℕ} : Continuous (tanXv : (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  refine continuous_pi fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp only [tanXv, Fin.snoc_last]; exact continuous_const
  | cast j => simp only [tanXv, Fin.snoc_castSucc]; exact continuous_apply j

/-- `w ↦ (−x', y)'` is continuous. -/
theorem tan_uv_continuous {k : ℕ} : Continuous (tanUv : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ) := by
  have h : (tanUv : ℝ × (Fin k → ℝ) → Fin (k + 1) → ℝ) =
      fun w ↦ w.1 • tanEv k - tanXv w.2 := funext tan_uv_eq
  rw [h]
  exact (continuous_fst.smul continuous_const).sub (tan_xv_continuous.comp continuous_snd)

/-- The score is measurable in the data. -/
theorem tan_score_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tanScore w l i := by
  have hu := tan_uv_continuous (k := k)
  have hx := tan_xv_continuous (k := k)
  have hm := tan_millsLower_continuous
  refine (measurable_pi_apply i).comp (f := fun w ↦ tanScore w l) ?_
  simp only [tanScore]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst :
    MeasurableSet {w : ℝ × (Fin k → ℝ) | (0 : ℝ) < w.1}) ?_ ?_
  · exact Continuous.measurable (by fun_prop)
  · exact Continuous.measurable (by fun_prop)

/-- The Hessian entries are measurable in the data (condition (2) of Proposition 7.9). -/
theorem tan_hess_measurable {k : ℕ} (l : Fin (k + 1) → ℝ) (i j : Fin (k + 1)) :
    Measurable fun w : ℝ × (Fin k → ℝ) ↦ tanHess w l i j := by
  have hu := tan_uv_continuous (k := k)
  have hx := tan_xv_continuous (k := k)
  have hm := tan_millsLowerDeriv_continuous
  refine (measurable_pi_apply j).comp (f := fun w ↦ tanHess w l i) ?_
  simp only [tanHess]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst :
    MeasurableSet {w : ℝ × (Fin k → ℝ) | (0 : ℝ) < w.1}) ?_ ?_
  · exact Continuous.measurable (by fun_prop)
  · exact Continuous.measurable (by fun_prop)

/-- The Hessian entries are continuous in `λ` where `γ > 0` (condition (2) of Proposition 7.9). -/
theorem tan_hess_continuousOn {k : ℕ} (w : ℝ × (Fin k → ℝ)) {s : Set (Fin (k + 1) → ℝ)}
    (hs : ∀ l ∈ s, 0 < l (Fin.last k)) (i j : Fin (k + 1)) :
    ContinuousOn (fun l ↦ tanHess w l i j) s := by
  have hm := tan_millsLowerDeriv_continuous
  simp only [tanHess]
  split_ifs
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ContinuousOn.sub (ContinuousOn.mul (ContinuousOn.neg (continuousOn_const.mul
      (ContinuousOn.inv₀ ((continuous_apply _).pow 2).continuousOn fun l hl ↦
        (pow_pos (hs l hl) 2).ne'))) continuousOn_const) continuousOn_const
  · exact Continuous.continuousOn (by fun_prop)

/-- The observation map `(x, t) ↦ w` is continuous. -/
theorem tan_obs_continuous {k : ℕ} (l : Fin (k + 1) → ℝ) :
    Continuous fun q : (Fin k → ℝ) × ℝ ↦ tanObs l q.1 q.2 := by
  have hx := tan_xv_continuous (k := k)
  simp only [tanObs]
  fun_prop

/-- The envelope `S(w) = Σⱼ|xⱼ| + |y|`. -/
noncomputable def tanEnv {k : ℕ} (w : ℝ × (Fin k → ℝ)) : ℝ := ∑ j, |w.2 j| + |w.1|

/-- `|(x', 0)ᵢ| ≤ Σⱼ|xⱼ|`. -/
theorem tan_xv_abs_le {k : ℕ} (x : Fin k → ℝ) (i : Fin (k + 1)) :
    |tanXv x i| ≤ ∑ j, |x j| := by
  induction i using Fin.lastCases with
  | last => simp only [tanXv, Fin.snoc_last, abs_zero]; positivity
  | cast j =>
    simp only [tanXv, Fin.snoc_castSucc]
    exact Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

/-- `|(−x', y)ᵢ| ≤ S(w)`. -/
theorem tan_uv_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) (i : Fin (k + 1)) :
    |tanUv w i| ≤ tanEnv w := by
  induction i using Fin.lastCases with
  | last =>
    simp only [tanUv, Fin.snoc_last, tanEnv]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (w.2 j)]
  | cast j =>
    simp only [tanUv, Fin.snoc_castSucc, Pi.neg_apply, abs_neg, tanEnv]
    have := Finset.single_le_sum (f := fun j ↦ |w.2 j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j)
    linarith [abs_nonneg w.1]

/-- `|eᵢ| ≤ 1`. -/
theorem tan_ev_abs_le {k : ℕ} (i : Fin (k + 1)) : |tanEv k i| ≤ 1 := by
  simp only [tanEv, Pi.single_apply]
  split_ifs <;> simp

/-- Local dominance of the Hessian on a set where `γ ≥ γ_min > 0`. -/
theorem tan_hess_abs_le {k : ℕ} (w : ℝ × (Fin k → ℝ)) {l : Fin (k + 1) → ℝ} {gm : ℝ}
    (hgm : 0 < gm) (hl : gm ≤ l (Fin.last k)) (i j : Fin (k + 1)) :
    |tanHess w l i j| ≤ (gm ^ 2)⁻¹ + tanEnv w ^ 2 := by
  have hS : 0 ≤ tanEnv w := (abs_nonneg _).trans (tan_uv_abs_le w 0)
  have hxS : ∑ j, |w.2 j| ≤ tanEnv w := by
    simp only [tanEnv]; linarith [abs_nonneg w.1]
  simp only [tanHess]
  split_ifs
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹ * tanEv k j| ≤ (gm ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (pow_pos (hgm.trans_le hl) 2)]
      have hi := tan_ev_abs_le (k := k) i
      have hj := tan_ev_abs_le (k := k) j
      have hinv : ((l (Fin.last k)) ^ 2)⁻¹ ≤ (gm ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hgm 2) (pow_le_pow_left₀ hgm.le hl 2)
      have hp : 0 ≤ ((l (Fin.last k)) ^ 2)⁻¹ := by positivity
      calc |tanEv k i| * ((l (Fin.last k)) ^ 2)⁻¹ * |tanEv k j| ≤ 1 * (gm ^ 2)⁻¹ * 1 := by
            gcongr
        _ = (gm ^ 2)⁻¹ := by ring
    have h2 : |tanUv w i * tanUv w j| ≤ tanEnv w ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (tan_uv_abs_le w i) (tan_uv_abs_le w j) (abs_nonneg _) hS
    calc |-(tanEv k i * (l (Fin.last k) ^ 2)⁻¹) * tanEv k j - tanUv w i * tanUv w j|
        ≤ |tanEv k i * ((l (Fin.last k)) ^ 2)⁻¹ * tanEv k j| + |tanUv w i * tanUv w j| := by
          rw [neg_mul]
          exact (abs_sub _ _).trans (by rw [abs_neg])
      _ ≤ _ := add_le_add h1 h2
  · simp only [Pi.smul_apply, smul_eq_mul]
    have h3 := tan_abs_millsLowerDeriv_le (-(tanXv w.2 ⬝ᵥ l))
    rw [abs_mul, abs_mul]
    have hi := (tan_xv_abs_le w.2 i).trans hxS
    have hj := (tan_xv_abs_le w.2 j).trans hxS
    have : |millsLowerDeriv (-(tanXv w.2 ⬝ᵥ l))| * |tanXv w.2 i| * |tanXv w.2 j| ≤
        1 * tanEnv w * tanEnv w := by gcongr
    nlinarith [inv_nonneg.2 (sq_nonneg gm)]

/-! ### Moment bounds under the Tobit model -/

/-- `|x'δ| ≤ (Σᵢ|λᵢ|)(1 + Σⱼ|xⱼ|)`. -/
theorem tan_a_abs_le {k : ℕ} (v : Fin k → ℝ) (l : Fin (k + 1) → ℝ) :
    |tanXv v ⬝ᵥ l| ≤ (∑ i, |l i|) * (1 + ∑ j, |v j|) := by
  have hv : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hL : 0 ≤ ∑ i, |l i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc |tanXv v ⬝ᵥ l| ≤ ∑ i, |tanXv v i * l i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (∑ j, |v j|) * |l i| := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (tan_xv_abs_le v i) (abs_nonneg _)
    _ = (∑ i, |l i|) * (∑ j, |v j|) := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hL

/-- `|S₁(a, t)| ≤ |t| + 1 + |a|` (F3 `mills_lower_le`). -/
theorem tan_S1_abs_le (a t : ℝ) : |tanS1 a t| ≤ |t| + 1 + |a| := by
  simp only [tanS1]
  split_ifs
  · linarith [abs_nonneg a]
  · have h := mills_lower_le (-a)
    have hp := ncdf_millsLower_pos (-a)
    simp only [abs_neg] at h ⊢
    rw [abs_of_pos hp]
    linarith [abs_nonneg t]

/-- `|S₂(a, t)| ≤ 1 + |t||a| + t²`. -/
theorem tan_S2_abs_le (a t : ℝ) : |tanS2 a t| ≤ 1 + |t| * |a| + t ^ 2 := by
  simp only [tanS2]
  split_ifs
  · have h1 : |1 - t * (a + t)| ≤ 1 + |t * a| + |t ^ 2| := by
      have e : 1 - t * (a + t) = 1 - t * a - t ^ 2 := by ring
      rw [e]
      calc |1 - t * a - t ^ 2| ≤ |1 - t * a| + |t ^ 2| := abs_sub _ _
        _ ≤ |(1 : ℝ)| + |t * a| + |t ^ 2| := by gcongr; exact abs_sub _ _
        _ = 1 + |t * a| + |t ^ 2| := by rw [abs_one]
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at h1
    exact h1
  · simp only [abs_zero]; positivity

/-- The score at the true value is bounded by `C(1 + Σ|xⱼ|)²(1 + |t|)²`. -/
theorem tan_score_obs_abs_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) (i : Fin (k + 1)) :
    |tanScore (tanObs l v t) l i| ≤
      (2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) * (1 + ∑ j, |v j|) ^ 2 *
        (1 + |t|) ^ 2 := by
  rw [tan_score_obs hl]
  set L := ∑ i, |l i|
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  set g := l (Fin.last k)
  set a := tanXv v ⬝ᵥ l
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 1 ≤ X := by simp only [X]; linarith [Finset.sum_nonneg fun j (_ : j ∈
    Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ T := by simp only [T]; linarith [abs_nonneg t]
  have ha : |a| ≤ L * X := tan_a_abs_le v l
  have hxi : |tanXv v i| ≤ X := (tan_xv_abs_le v i).trans (by simp only [X]; linarith)
  have hei := tan_ev_abs_le (k := k) i
  have h1 := tan_S1_abs_le a t
  have h2 := tan_S2_abs_le a t
  have ht : |t| ≤ T := by simp only [T]; linarith
  have ht2 : t ^ 2 ≤ T ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hXT : 1 ≤ X * T := one_le_mul_of_one_le_of_one_le hX hT
  have hX2T2 : X * T ≤ X ^ 2 * T ^ 2 := by nlinarith
  -- the two pieces
  have hA : |tanXv v i * tanS1 a t| ≤ (2 + L) * X ^ 2 * T ^ 2 := by
    rw [abs_mul]
    have hS1 : |tanS1 a t| ≤ (2 + L) * X * T := by nlinarith [abs_nonneg a]
    calc |tanXv v i| * |tanS1 a t| ≤ X * ((2 + L) * X * T) :=
          mul_le_mul hxi hS1 (abs_nonneg _) (by linarith)
      _ = (2 + L) * X * (X * T) := by ring
      _ ≤ (2 + L) * X * (X * T * T) := by
          apply mul_le_mul_of_nonneg_left _ (by nlinarith)
          nlinarith
      _ = (2 + L) * X ^ 2 * T ^ 2 := by ring
  have hB : |tanEv k i * (tanS2 a t / g)| ≤ (2 + L) / g * X ^ 2 * T ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hl]
    have hS2 : |tanS2 a t| ≤ (2 + L) * X ^ 2 * T ^ 2 := by
      have e1 : |t| * |a| ≤ L * X ^ 2 * T ^ 2 := by
        calc |t| * |a| ≤ T * (L * X) := mul_le_mul ht ha (abs_nonneg _) (by linarith)
          _ = L * (X * T) := by ring
          _ ≤ L * (X ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hX2T2 hL
          _ = L * X ^ 2 * T ^ 2 := by ring
      have e2 : t ^ 2 ≤ X ^ 2 * T ^ 2 :=
        ht2.trans (le_mul_of_one_le_left (sq_nonneg T) (one_le_pow₀ hX))
      have e3 : (1 : ℝ) ≤ X ^ 2 * T ^ 2 := hXT.trans hX2T2
      nlinarith
    calc |tanEv k i| * (|tanS2 a t| / g) ≤ 1 * ((2 + L) * X ^ 2 * T ^ 2 / g) := by
          gcongr
      _ = (2 + L) / g * X ^ 2 * T ^ 2 := by ring
  calc |tanXv v i * tanS1 a t + tanEv k i * (tanS2 a t / g)|
      ≤ |tanXv v i * tanS1 a t| + |tanEv k i * (tanS2 a t / g)| := abs_add_le _ _
    _ ≤ (2 + L) * X ^ 2 * T ^ 2 + (2 + L) / g * X ^ 2 * T ^ 2 := add_le_add hA hB
    _ = (2 + L + (2 + L) / g) * X ^ 2 * T ^ 2 := by ring

/-- The envelope of an observation is bounded by `c(1 + Σ|xⱼ|)(1 + |t|)`. -/
theorem tan_obs_env_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) :
    tanEnv (tanObs l v t) ≤ (1 + (∑ i, |l i| + 1) / l (Fin.last k)) *
      ((1 + ∑ j, |v j|) * (1 + |t|)) := by
  set L := ∑ i, |l i|
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  set g := l (Fin.last k)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hX : 1 ≤ X := by simp only [X]; linarith [Finset.sum_nonneg fun j (_ : j ∈
    Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ T := by simp only [T]; linarith [abs_nonneg t]
  have ha : |tanXv v ⬝ᵥ l| ≤ L * X := tan_a_abs_le v l
  have hy : |(tanObs l v t).1| ≤ (L + 1) / g * (X * T) := by
    simp only [tanObs]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rw [div_le_iff₀ hl]
    have : tanXv v ⬝ᵥ l + t ≤ L * X + T := by
      linarith [le_abs_self (tanXv v ⬝ᵥ l), le_abs_self t]
    have e : (L + 1) / g * (X * T) * g = (L + 1) * (X * T) := by field_simp
    rw [e]
    have h1 : L * X ≤ L * X * T := le_mul_of_one_le_right (by positivity) hT
    have h2 : T ≤ X * T := le_mul_of_one_le_left (by linarith) hX
    linarith [show (L + 1) * (X * T) = L * X * T + X * T by ring]
  have e : tanEnv (tanObs l v t) = ∑ j, |v j| + |(tanObs l v t).1| := rfl
  rw [e]
  have hx : ∑ j, |v j| ≤ X * T :=
    (by simp only [X]; linarith : ∑ j, |v j| ≤ X).trans (le_mul_of_one_le_right (by linarith) hT)
  linarith [show (1 + (L + 1) / g) * (X * T) = X * T + (L + 1) / g * (X * T) by ring]

/-- With `E‖x‖⁴ < ∞` and `x ⊥ t ~ N(0, 1)`, `E[(1 + Σ|xⱼ|)⁴(1 + |t|)⁴] < ∞`. -/
theorem tan_prod_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) :
    Integrable (fun ω ↦ (1 + ∑ j, |x ω j|) ^ 4 * (1 + |z ω|) ^ 4) P := by
  have hS : MemLp (fun ω ↦ ∑ j, |x ω j|) 4 P :=
    memLp_finsetSum (Finset.univ : Finset (Fin k)) fun j _ ↦ (hx4 j).abs
  have hX : MemLp (fun ω ↦ 1 + ∑ j, |x ω j|) 4 P := (memLp_const (1 : ℝ)).add hS
  have hzL : MemLp z 4 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 4
    rw [← hlaw.map_eq] at h
    exact (memLp_map_measure_iff (by rw [hlaw.map_eq]; exact aestronglyMeasurable_id)
      hz.aemeasurable).1 h
  have hZ : MemLp (fun ω ↦ 1 + |z ω|) 4 P := (memLp_const (1 : ℝ)).add hzL.abs
  have hX4 : Integrable (fun ω ↦ (1 + ∑ j, |x ω j|) ^ 4) P := by
    refine (hX.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hZ4 : Integrable (fun ω ↦ (1 + |z ω|) ^ 4) P := by
    refine (hZ.integrable_norm_pow (p := 4) (by norm_num)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have hi := (hind.comp (φ := fun v : Fin k → ℝ ↦ (1 + ∑ j, |v j|) ^ 4)
    (ψ := fun t : ℝ ↦ (1 + |t|) ^ 4) (by fun_prop) (by fun_prop)).integrable_mul hX4 hZ4
  exact hi

/-- Anything bounded by `K(1 + Σ|xⱼ|)⁴(1 + |z|)⁴` is integrable. -/
theorem tan_dom_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (K : ℝ)
    (hb : ∀ ω, |f ω| ≤ K * ((1 + ∑ j, |x ω j|) ^ 4 * (1 + |z ω|) ^ 4)) : Integrable f P :=
  ((tan_prod_integrable hz hx4 hlaw hind).const_mul K).mono' hf
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

/-- `|sᵢsⱼ| ≤ C²(1 + Σ|xⱼ|)⁴(1 + |t|)⁴` at the true value. -/
theorem tan_score_sq_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) (i j : Fin (k + 1)) :
    |tanScore (tanObs l v t) l i * tanScore (tanObs l v t) l j| ≤
      (2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2 *
        ((1 + ∑ j, |v j|) ^ 4 * (1 + |t|) ^ 4) := by
  rw [abs_mul]
  have hi := tan_score_obs_abs_le hl v t i
  have hj := tan_score_obs_abs_le hl v t j
  calc |tanScore (tanObs l v t) l i| * |tanScore (tanObs l v t) l j| ≤
      ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) * (1 + ∑ j, |v j|) ^ 2 *
        (1 + |t|) ^ 2) * ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) *
          (1 + ∑ j, |v j|) ^ 2 * (1 + |t|) ^ 2) :=
        mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)
    _ = _ := by ring

/-- The dominating function at an observation is bounded by `K(1 + Σ|xⱼ|)⁴(1 + |t|)⁴`. -/
theorem tan_hess_obs_le {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (v : Fin k → ℝ) (t : ℝ) {gm : ℝ} (hgm : 0 < gm) :
    (gm ^ 2)⁻¹ + tanEnv (tanObs l v t) ^ 2 ≤
      ((gm ^ 2)⁻¹ + (1 + (∑ i, |l i| + 1) / l (Fin.last k)) ^ 2) *
        ((1 + ∑ j, |v j|) ^ 4 * (1 + |t|) ^ 4) := by
  have hX : 1 ≤ 1 + ∑ j, |v j| := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (v j)]
  have hT : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  set c := 1 + (∑ i, |l i| + 1) / l (Fin.last k)
  set X := 1 + ∑ j, |v j|
  set T := 1 + |t|
  have hc : 0 ≤ c := by
    have : 0 ≤ (∑ i, |l i| + 1) / l (Fin.last k) := div_nonneg (by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (l i)]) hl.le
    linarith
  have he := tan_obs_env_le hl v t
  have hS : 0 ≤ tanEnv (tanObs l v t) := (abs_nonneg _).trans (tan_uv_abs_le _ 0)
  have h1 : 1 ≤ X ^ 4 * T ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX)
    (one_le_pow₀ hT)
  have h2 : tanEnv (tanObs l v t) ^ 2 ≤ c ^ 2 * (X ^ 4 * T ^ 4) := by
    have : tanEnv (tanObs l v t) ^ 2 ≤ (c * (X * T)) ^ 2 := pow_le_pow_left₀ hS he 2
    have h3 : (X * T) ^ 2 ≤ X ^ 4 * T ^ 4 := by
      have : (X * T) ^ 2 ≤ ((X * T) ^ 2) ^ 2 :=
        le_self_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hX hT)) (by norm_num)
      calc (X * T) ^ 2 ≤ ((X * T) ^ 2) ^ 2 := this
        _ = X ^ 4 * T ^ 4 := by ring
    calc tanEnv (tanObs l v t) ^ 2 ≤ (c * (X * T)) ^ 2 := this
      _ = c ^ 2 * (X * T) ^ 2 := by ring
      _ ≤ c ^ 2 * (X ^ 4 * T ^ 4) := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
  have h4 : (gm ^ 2)⁻¹ ≤ (gm ^ 2)⁻¹ * (X ^ 4 * T ^ 4) :=
    le_mul_of_one_le_right (by positivity) h1
  nlinarith

/-! ### Score, information matrix equality under the Tobit model -/

/-- The observation is a measurable function of `(x, t)`. -/
theorem tan_obs_measurable {k : ℕ} {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x)
    (hz : Measurable z) (l : Fin (k + 1) → ℝ) :
    Measurable fun ω ↦ tanObs l (x ω) (z ω) :=
  Measurable.comp (g := fun q : (Fin k → ℝ) × ℝ ↦ tanObs l q.1 q.2)
    (f := fun ω ↦ (x ω, z ω)) (tan_obs_continuous l).measurable (hx.prodMk hz)

/-- The score at the true value is square integrable when `E‖x‖⁴ < ∞` (condition (3) of Proposition
7.9). -/
theorem tan_score_memLp {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i : Fin (k + 1)) :
    MemLp (fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i) 2 P := by
  have hm : Measurable fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i :=
    (tan_score_measurable l i).comp (tan_obs_measurable hx hz l)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine tan_dom_integrable hz hx4 hlaw hind (hm.pow_const 2).aestronglyMeasurable
    ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2) fun ω ↦ ?_
  have h := tan_score_sq_le hl (x ω) (z ω) i i
  rw [← sq] at h
  exact h

/-- The Hessian at the true value is integrable. -/
theorem tan_hess_integrable {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i j : Fin (k + 1)) :
    Integrable (fun ω ↦ tanHess (tanObs l (x ω) (z ω)) l i j) P := by
  have hm : Measurable fun ω ↦ tanHess (tanObs l (x ω) (z ω)) l i j :=
    (tan_hess_measurable l i j).comp (tan_obs_measurable hx hz l)
  refine tan_dom_integrable hz hx4 hlaw hind hm.aestronglyMeasurable
    (((l (Fin.last k)) ^ 2)⁻¹ + (1 + (∑ i, |l i| + 1) / l (Fin.last k)) ^ 2) fun ω ↦ ?_
  exact (tan_hess_abs_le _ hl le_rfl i j).trans (tan_hess_obs_le hl (x ω) (z ω) hl)

/-- **The score has mean zero** at the true value: `E s(w; λ₀) = 0` (condition (3) of Proposition
7.9). -/
theorem tan_score_mean {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i : Fin (k + 1)) :
    ∫ ω, tanScore (tanObs l (x ω) (z ω)) l i ∂P = 0 := by
  refine tan_integral_eq_zero hx hz hlaw hind (F := fun v t ↦ tanScore (tanObs l v t) l i)
    ((tan_score_measurable l i).comp (tan_obs_continuous l).measurable)
    ((tan_score_memLp hx hz hx4 hlaw hind hl i).integrable one_le_two) fun v ↦ ?_
  simp only [tan_score_obs hl]
  obtain ⟨h1, h2⟩ := tan_S_integrable (tanXv v ⬝ᵥ l)
  rw [integral_add (h1.const_mul _) ((h2.div_const _).const_mul _), integral_const_mul,
    integral_const_mul, integral_div, tan_S1, tan_S2]
  simp

/-- **The information matrix equality** for Tobit: `E[sᵢsⱼ] + E[Hᵢⱼ] = 0` at the true value
(condition (3) of Proposition 7.9), from `tan_G1`–`tan_G3` and Fubini. -/
theorem tan_info_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (i j : Fin (k + 1)) :
    ∫ ω, tanScore (tanObs l (x ω) (z ω)) l i * tanScore (tanObs l (x ω) (z ω)) l j ∂P +
      ∫ ω, tanHess (tanObs l (x ω) (z ω)) l i j ∂P = 0 := by
  have hss : Integrable (fun ω ↦ tanScore (tanObs l (x ω) (z ω)) l i *
      tanScore (tanObs l (x ω) (z ω)) l j) P :=
    tan_dom_integrable hz hx4 hlaw hind (((tan_score_measurable l i).comp
      (tan_obs_measurable hx hz l)).mul ((tan_score_measurable l j).comp
        (tan_obs_measurable hx hz l))).aestronglyMeasurable
      ((2 + ∑ i, |l i| + (2 + ∑ i, |l i|) / l (Fin.last k)) ^ 2)
      fun ω ↦ tan_score_sq_le hl (x ω) (z ω) i j
  have hH := tan_hess_integrable hx hz hx4 hlaw hind hl i j
  rw [← integral_add hss hH]
  refine tan_integral_eq_zero hx hz hlaw hind (F := fun v t ↦
    tanScore (tanObs l v t) l i * tanScore (tanObs l v t) l j + tanHess (tanObs l v t) l i j)
    ((((tan_score_measurable l i).mul (tan_score_measurable l j)).add
      (tan_hess_measurable l i j)).comp (tan_obs_continuous l).measurable) (hss.add hH)
    fun v ↦ ?_
  simp only [tan_info_obs hl]
  obtain ⟨g1, g2, g3⟩ := tan_G_integrable (tanXv v ⬝ᵥ l)
  set a := tanXv v ⬝ᵥ l
  set g := l (Fin.last k)
  set A := tanXv v i * tanXv v j
  set B := tanXv v i * tanEv k j + tanEv k i * tanXv v j
  set C := tanEv k i * tanEv k j
  rw [integral_add (f := fun t ↦ A * tanG1 a t + B * (tanG2 a t / g))
    (g := fun t ↦ C * (tanG3 a t / g ^ 2)) ((g1.const_mul A).add ((g2.div_const g).const_mul B))
    ((g3.div_const _).const_mul C), integral_add (f := fun t ↦ A * tanG1 a t)
    (g := fun t ↦ B * (tanG2 a t / g)) (g1.const_mul A) ((g2.div_const g).const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_div, integral_div,
    tan_G1, tan_G2, tan_G3]
  simp

/-- `t's = (t'(x', 0)')S₁ + t_γS₂/γ₀` at the true value. -/
theorem tan_score_comb {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (t : Fin (k + 1) → ℝ) (v : Fin k → ℝ) (τ : ℝ) :
    ∑ i, t i * tanScore (tanObs l v τ) l i = (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ +
      t (Fin.last k) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) := by
  simp only [tan_score_obs hl, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ i, t i * (tanXv v i * tanS1 (tanXv v ⬝ᵥ l) τ) =
      (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have e2 : ∑ i, t i * (tanEv k i * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k))) =
      (tanEv k ⬝ᵥ t) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e1, e2, tan_ev_dot]

/-- **Nonsingularity of the Tobit information matrix**: if `E(xx')` is nonsingular then
`E[s s']` (the information matrix at the true value) is nonsingular. -/
theorem tan_info_det_ne_zero {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {x : Ω → Fin k → ℝ} {z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z)
    (hx4 : ∀ j, MemLp (fun ω ↦ x ω j) 4 P) (hlaw : HasLaw z (gaussianReal 0 1) P)
    (hind : IndepFun x z P) {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (hdet : (ebasMxx P x).det ≠ 0) {W : ℕ → Ω → ℝ × (Fin k → ℝ)}
    (hW0 : W 0 = fun ω ↦ tanObs l (x ω) (z ω)) :
    (gm_covMat P W fun w i ↦ tanScore w l i).det ≠ 0 := by
  intro hdet0
  obtain ⟨t, ht0, hMt⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hL2 : ∀ i, MemLp (fun ω ↦ tanScore (W 0 ω) l i) 2 P := fun i ↦ by
    rw [hW0]; exact tan_score_memLp hx hz hx4 hlaw hind hl i
  have hq := gm_covMat_quad (X := W) (u := fun w i ↦ tanScore w l i) hL2 t
  rw [hMt, dotProduct_zero, hW0] at hq
  simp only [tan_score_comb hl] at hq
  set Q : (Fin k → ℝ) → ℝ → ℝ := fun v τ ↦ (t ⬝ᵥ tanXv v) * tanS1 (tanXv v ⬝ᵥ l) τ +
    t (Fin.last k) * (tanS2 (tanXv v ⬝ᵥ l) τ / l (Fin.last k)) with hQ
  have hQm : Measurable (Function.uncurry Q) := by
    have h : Function.uncurry Q = fun q : (Fin k → ℝ) × ℝ ↦
        ∑ i, t i * tanScore (tanObs l q.1 q.2) l i := by
      funext q
      simp only [Function.uncurry, hQ, tan_score_comb hl]
    rw [h]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      ((tan_score_measurable l i).comp (tan_obs_continuous l).measurable)
  have hQ2 : Integrable (fun ω ↦ Q (x ω) (z ω) ^ 2) P := by
    have h := fun i ↦ tan_score_memLp hx hz hx4 hlaw hind hl i
    have hs : MemLp (fun ω ↦ ∑ i, t i * tanScore (tanObs l (x ω) (z ω)) l i) 2 P :=
      memLp_finsetSum _ fun i _ ↦ (h i).const_mul (t i)
    refine (hs.integrable_sq).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [hQ, tan_score_comb hl]
  have hae : ∀ᵐ ω ∂P, Q (x ω) (z ω) = 0 := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hQ2).1 hq.symm
    filter_upwards [h0] with ω hω
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hω
  set B : Set ((Fin k → ℝ) × ℝ) := {q | Q q.1 q.2 ≠ 0} with hBdef
  have hB : MeasurableSet B := (measurableSet_eq_fun hQm measurable_const).compl
  have hPB : (P.map fun ω ↦ (x ω, z ω)) B = 0 := by
    rw [Measure.map_apply (hx.prodMk hz) hB]
    exact (ae_iff.1 hae)
  have hmap : P.map (fun ω ↦ (x ω, z ω)) = (P.map x).prod (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hz.aemeasurable).1 hind,
      hlaw.map_eq]
  rw [hmap, Measure.measure_prod_null hB] at hPB
  -- for almost every `v`, the polynomial in `τ` on `(−a, ∞)` vanishes
  have hpt : ∀ᵐ v ∂(P.map x), t (Fin.last k) = 0 ∧ t ⬝ᵥ tanXv v = 0 := by
    filter_upwards [hPB] with v hv
    set a := tanXv v ⬝ᵥ l
    set c1 := t ⬝ᵥ tanXv v
    set c2 := t (Fin.last k) / l (Fin.last k)
    set U : Set ℝ := {τ | -a < τ ∧ c1 * τ + c2 * (1 - τ * (a + τ)) ≠ 0} with hUdef
    have hUo : IsOpen U := isOpen_Ioi.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))
    have hUsub : U ⊆ Prod.mk v ⁻¹' B := fun τ hτ ↦ by
      obtain ⟨h1, h2⟩ := hτ
      have hp : 0 < tanXv v ⬝ᵥ l + τ := by simp only [a] at h1; linarith
      simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq]
      have e : Q v τ = c1 * τ + c2 * (1 - τ * (a + τ)) := by
        simp only [hQ, tanS1, tanS2, hp, ite_true, c1, c2, a]
        ring
      rw [e]
      exact h2
    have hNU : gaussianReal 0 1 U = 0 := measure_mono_null hUsub hv
    have hVU : volume U = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero hNU
    have hUe : U = ∅ := (hUo.measure_eq_zero_iff volume).1 hVU
    have hzero : ∀ τ, -a < τ → c1 * τ + c2 * (1 - τ * (a + τ)) = 0 := fun τ hτ ↦ by
      by_contra hne
      have : τ ∈ U := ⟨hτ, hne⟩
      rw [hUe] at this
      exact this
    have hm : ∀ m : ℝ, 0 < m → -a < |a| + m := fun m hm ↦ by
      linarith [neg_abs_le a]
    have f1 := hzero _ (hm 1 one_pos)
    have f2 := hzero _ (hm 2 two_pos)
    have f3 := hzero _ (hm 3 (by norm_num))
    have hc2 : c2 = 0 := by linear_combination (-(1 : ℝ) / 2) * (f1 - 2 * f2 + f3)
    have hc1 : c1 = 0 := by
      rw [hc2] at f1
      have : c1 * (|a| + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exfalso; linarith [abs_nonneg a]
    refine ⟨?_, hc1⟩
    have : t (Fin.last k) / l (Fin.last k) = 0 := hc2
    rwa [div_eq_zero_iff, or_iff_left hl.ne'] at this
  obtain ⟨v₀, hlast, -⟩ := hpt.exists
  have hx2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ (hx4 i).mono_exponent (by norm_num)
  have hxa : ∀ᵐ ω ∂P, x ω ⬝ᵥ Fin.init t = x ω ⬝ᵥ 0 := by
    filter_upwards [ae_of_ae_map hx.aemeasurable hpt] with ω hω
    rw [dotProduct_zero, ← tan_xv_dot, dotProduct_comm]
    exact hω.2
  by_cases hinit : Fin.init t = 0
  · apply ht0
    rw [← Fin.snoc_init_self t, hinit, hlast]
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  · exact (eq_8_1_10 (x := x) (y := fun _ ↦ true) hx2 hdet hinit).1 (ae_iff.1 hxa)

/-! ### The Tobit model -/

/-- The model `y = max(x'β₀ + e, 0)` at `(β₀, σ₀²) = τ⁻¹(λ₀)` in standard units `t = γ₀e`. -/
theorem tan_model_obs {k : ℕ} {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k)) (v : Fin k → ℝ)
    (e : ℝ) : (max (v ⬝ᵥ (nrTauInv l).1 + e) 0, v) = tanObs l v (l (Fin.last k) * e) := by
  simp only [tanObs, tan_xv_dot, nrTauInv]
  congr 2
  have hd : v ⬝ᵥ (fun i ↦ l (Fin.castSucc i) / l (Fin.last k)) =
      (v ⬝ᵥ Fin.init l) / l (Fin.last k) := by
    simp only [dotProduct, Fin.init, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hd]
  field_simp

/-- If `e ~ N(0, σ₀²)` with `σ₀² = 1/γ₀²`, then `γ₀e ~ N(0, 1)`. -/
theorem tan_z_law {k : ℕ} {P : Measure Ω} {e : Ω → ℝ} (hem : Measurable e)
    {l : Fin (k + 1) → ℝ} (hl : 0 < l (Fin.last k))
    (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l).2.toNNReal) P) :
    HasLaw (fun ω ↦ l (Fin.last k) * e ω) (gaussianReal 0 1) P := by
  refine ⟨(measurable_const.mul hem).aemeasurable, ?_⟩
  have hc : (fun ω ↦ l (Fin.last k) * e ω) = (fun s ↦ l (Fin.last k) * s) ∘ e := rfl
  rw [hc, ← Measure.map_map (measurable_const_mul _) hem, hlaw.map_eq,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [nrTauInv, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp

/-- **Hansen, §27.5** (the hypothesis `E y² < ∞` of `tobit_consistent` holds in the model): if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` and `E‖x‖² < ∞`, then `E y² < ∞`. -/
theorem tan_memLp_y {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    {x : Ω → Fin k → ℝ} (hem : Measurable e) (hxm : Measurable x) {β : Fin k → ℝ} {v : ℝ≥0}
    (hlaw : HasLaw e (gaussianReal 0 v) P) (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) :
    MemLp (fun ω ↦ max (x ω ⬝ᵥ β + e ω) 0) 2 P := by
  have he : MemLp e 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := v) 2
    rw [← hlaw.map_eq] at h
    exact (memLp_map_measure_iff (by rw [hlaw.map_eq]; exact aestronglyMeasurable_id)
      hem.aemeasurable).1 h
  have hd := ebas_memLp_dot (x := x) hx β
  have hs : MemLp (fun ω ↦ |x ω ⬝ᵥ β| + |e ω|) 2 P := hd.abs.add he.abs
  refine hs.mono (((((continuous_id.dotProduct continuous_const).measurable.comp hxm)).add
    hem).max
    measurable_const).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ |x ω ⬝ᵥ β| + |e ω|), abs_le]
  constructor
  · linarith [le_max_right (x ω ⬝ᵥ β + e ω) 0, abs_nonneg (x ω ⬝ᵥ β), abs_nonneg (e ω)]
  · exact max_le (add_le_add (le_abs_self _) (le_abs_self _)) (by positivity)

/-- **Hansen, §27.5**, p. 858 (consistency of Tobit ML) stated for the model: if
`y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`, `(β₀, σ₀²) = τ⁻¹(λ₀)`,
`E‖x‖² < ∞` and `E(xx')` nonsingular, then the conclusions of `tobit_consistent` hold
(`E y² < ∞` is derived, `tan_memLp_y`, and the conditional density comes from
`tobit_isCondDensity`). -/
theorem tobit_consistent_model {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {e : Ω → ℝ} {x : Ω → Fin k → ℝ}
    (hem : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P)
    (hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω))
    (hx : ∀ i, MemLp (fun ω ↦ x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) :
    Tendsto (fun n ↦ P {ω | ¬ ∃ l ∈ tobitParams k,
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l}) atTop
        (𝓝 0) ∧
    (∀ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n ω, (∃ l ∈ tobitParams k,
        IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) l) →
        lh n ω ∈ tobitParams k ∧
          IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) (tobitParams k) (lh n ω)) →
      TendstoInMeasure P lh atTop (fun _ ↦ l₀)) ∧
    ∃ lh : ℕ → Ω → (Fin (k + 1) → ℝ), (∀ n, Measurable (lh n)) ∧
      (∀ n ω, lh n ω ∈ tobitParams k) ∧
      Tendsto (fun n ↦ P {ω | ¬ IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω)
        (tobitParams k) (lh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
  have hcond := tobit_isCondDensity hem hxm hl₀ hlaw hind
  rw [← hW0] at hcond
  have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
    rw [hW0]; exact tan_memLp_y hem hxm hlaw hx
  have hx' : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun i ↦ by rw [hW0]; exact hx i
  have hdet' : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by rw [hW0]; exact hdet
  exact tobit_consistent hW hl₀ hcond hy hx' hdet'

/-- **Hansen, §27.5**, p. 858 (asymptotic normality of Tobit ML, Amemiya 1973), via F6's
Proposition 7.9. Let `y = max(x'β₀ + e, 0)` with `e ~ N(0, σ₀²)` independent of `x`,
`(β₀, σ₀²) = τ⁻¹(λ₀)` (Olsen's `λ₀ = (δ₀', γ₀)'`, `γ₀ > 0`), `E‖x‖⁴ < ∞`, `E(xx')` nonsingular,
and let `λ̂` be a measurable maximiser of Hansen's (27.5)`/n` over a convex set `Θ ⊆ {γ > 0}`
containing a ball around `λ₀`. Then `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)`, where `𝓘 = E[s s']` is the
information matrix (`s` the Tobit score `tanScore`), the information matrix equality
`𝓘 = −E[H]` holds (`H` the Hessian `tanHess`), and `𝓘` is nonsingular. -/
theorem tobit_asymptotic_normality {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin k → ℝ)} (hW : RandomSample P W) {e : Ω → ℝ} {x : Ω → Fin k → ℝ}
    (hem : Measurable e) (hxm : Measurable x) {l₀ : Fin (k + 1) → ℝ}
    (hl₀ : 0 < l₀ (Fin.last k)) (hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P)
    (hind : IndepFun e x P)
    (hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω))
    (hx4 : ∀ i, MemLp (fun ω ↦ x ω i) 4 P) (hdet : (ebasMxx P x).det ≠ 0)
    {Θ : Set (Fin (k + 1) → ℝ)} (hΘv : Convex ℝ Θ) (hΘ : Θ ⊆ tobitParams k) {r : ℝ}
    (hr : 0 < r) (hball : ball l₀ r ⊆ Θ) {lh : ℕ → Ω → (Fin (k + 1) → ℝ)}
    (hlh : IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh)
    (hlm : ∀ n, Measurable (lh n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Real.sqrt n • (lh n ω - l₀))) atTop
      id (fun _ ↦ P) (multivariateGaussian 0 (gm_covMat P W fun w i ↦ tanScore w l₀ i)⁻¹) ∧
    -gm_popJac P W tanD2 l₀ = gm_covMat P W (fun w i ↦ tanScore w l₀ i) ∧
    (gm_covMat P W fun w i ↦ tanScore w l₀ i).det ≠ 0 := by
  set g := l₀ (Fin.last k) with hgdef
  set z : Ω → ℝ := fun ω ↦ g * e ω with hzdef
  have hz : Measurable z := measurable_const.mul hem
  have hzl : HasLaw z (gaussianReal 0 1) P := tan_z_law hem hl₀ hlaw
  have hxz : IndepFun x z P := hind.symm.comp measurable_id (measurable_const_mul g)
  have hW0' : W 0 = fun ω ↦ tanObs l₀ (x ω) (z ω) := by
    rw [hW0]
    funext ω
    exact tan_model_obs hl₀ (x ω) (e ω)
  have hx2 : ∀ i, MemLp (fun ω ↦ x ω i) 2 P := fun i ↦ (hx4 i).mono_exponent (by norm_num)
  -- consistency (F6 Proposition 7.6 on `Θ`)
  have hcons : TendstoInMeasure P lh atTop (fun _ ↦ l₀) := by
    obtain ⟨hst, herg⟩ := erg_randomSample hW
    have hcond := tobit_isCondDensity hem hxm hl₀ hlaw hind
    rw [← hW0] at hcond
    have hcond' : IsCondDensity P (W 0) (P.map x) (volume.restrict (Set.Ioi 0) + Measure.dirac 0)
        fun w ↦ Real.exp (tobitLogFt 0 w l₀) := by
      have e : (fun w ↦ tobitDens 0 w (nrTauInv l₀)) = fun w ↦ Real.exp (tobitLogFt 0 w l₀) :=
        funext fun w ↦ tcons_dens_eq_exp w hl₀
      rwa [e] at hcond
    have hy : MemLp (fun ω ↦ (W 0 ω).1) 2 P := by
      rw [hW0]; exact tan_memLp_y hem hxm hlaw hx2
    have hx' : ∀ i, MemLp (fun ω ↦ (W 0 ω).2 i) 2 P := fun i ↦ by rw [hW0]; exact hx2 i
    have hdet' : (ebasMxx P fun ω ↦ (W 0 ω).2).det ≠ 0 := by rw [hW0]; exact hdet
    have hθ₀ : l₀ ∈ interior Θ := by
      refine interior_mono hball ?_
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self hr
    have h := prop_7_6 (f := fun w l ↦ Real.exp (tobitLogFt 0 w l)) (Θ := Θ)
      hW.measurable hst herg hcond' (fun _ _ _ ↦ Real.exp_pos _)
      (fun _ hl x ↦ tcons_density (hΘ hl) x) hΘv hθ₀
      (fun w ↦ by simp only [Real.log_exp]; exact (tobit_concave 0 w).subset hΘ hΘv)
      (fun l _ ↦ Real.measurable_exp.comp (tcons_logFt_measurable l))
      (fun _ hl hne ↦ tcons_ident (hW.measurable 0) hl₀ hcond' hx' hdet' (hΘ hl) hne)
      (fun l _ ↦ by simpa only [Real.log_exp] using
        tcons_integrable (hW.measurable 0) hy hx' l)
    simp only [Real.log_exp] at h
    exact h.2.1 lh fun n ω _ ↦ hlh n ω
  -- the ingredients of Proposition 7.9
  set ρ := min r g / 2 with hρdef
  have hρ : 0 < ρ := half_pos (lt_min hr hl₀)
  have hρr : ρ < r := by
    have := min_le_left r g
    linarith
  have hρg : ρ < g := by
    have := min_le_right r g
    linarith
  have hgm : 0 < g - ρ := by linarith
  have hlast : ∀ l ∈ closedBall l₀ ρ, g - ρ ≤ l (Fin.last k) := fun l hl ↦ by
    have h1 := (dist_le_pi_dist l l₀ (Fin.last k)).trans (mem_closedBall.1 hl)
    rw [Real.dist_eq] at h1
    linarith [neg_abs_le (l (Fin.last k) - l₀ (Fin.last k))]
  have hsc : ∀ w, ∀ i, tanDm w l₀ (Pi.single i 1) = tanScore w l₀ i := fun w i ↦ by
    simp only [tanDm, logitL_single]
  have hcov : (gm_covMat P W fun w i ↦ tanDm w l₀ (Pi.single i 1)) =
      gm_covMat P W fun w i ↦ tanScore w l₀ i := by
    simp only [hsc]
  have hime : -gm_popJac P W tanD2 l₀ = gm_covMat P W fun w i ↦ tanScore w l₀ i := by
    ext i j
    have h := tan_info_zero hxm hz hx4 hzl hxz hl₀ i j
    simp only [gm_popJac, gm_covMat, Matrix.neg_apply, Matrix.of_apply, tan_jac, hW0']
    linarith
  have hdetI : (gm_covMat P W fun w i ↦ tanScore w l₀ i).det ≠ 0 :=
    tan_info_det_ne_zero hxm hz hx4 hzl hxz hl₀ hdet hW0'
  have hΨ : (gm_popJac P W tanD2 l₀).det ≠ 0 := by
    have e : gm_popJac P W tanD2 l₀ = -gm_covMat P W fun w i ↦ tanScore w l₀ i := by
      rw [← hime, neg_neg]
    rw [e, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetI
  have hdi : Integrable (fun ω ↦ ((g - ρ) ^ 2)⁻¹ + tanEnv (W 0 ω) ^ 2) P := by
    rw [hW0']
    have hm : Measurable fun w : ℝ × (Fin k → ℝ) ↦ ((g - ρ) ^ 2)⁻¹ + tanEnv w ^ 2 :=
      Continuous.measurable (by unfold tanEnv; fun_prop)
    refine tan_dom_integrable hz hx4 hzl hxz
      ((hm.comp (tan_obs_measurable hxm hz l₀)).aestronglyMeasurable)
      (((g - ρ) ^ 2)⁻¹ + (1 + (∑ i, |l₀ i| + 1) / g) ^ 2) fun ω ↦ ?_
    rw [abs_of_nonneg (by positivity)]
    exact tan_hess_obs_le hl₀ (x ω) (z ω) hgm
  have h := prop_7_9 hW hlh hlm hcons hball (Dm := tanDm) (D2 := tanD2)
    (fun w l hl ↦ tan_hasFDerivAt_logFt w (hΘ (hball hl)))
    (fun w l hl i ↦ tan_hasFDerivAt_score w (hΘ (hball hl)) i) hρ hρr
    (fun w i j ↦ by
      simp only [tan_jac]
      exact tan_hess_continuousOn w (fun l hl ↦ hgm.trans_le (hlast l hl)) i j)
    (fun l _ i j ↦ by simp only [tan_jac]; exact tan_hess_measurable l i j)
    (measurable_pi_iff.2 fun i ↦ by simp only [hsc]; exact tan_score_measurable l₀ i)
    (fun i ↦ by simp only [hsc, hW0']; exact tan_score_memLp hxm hz hx4 hzl hxz hl₀ i)
    (fun i ↦ by simp only [hsc, hW0']; exact tan_score_mean hxm hz hx4 hzl hxz hl₀ i)
    (by rw [hcov]; exact hime) hdi
    (fun w l hl i j ↦ by rw [tan_jac]; exact tan_hess_abs_le w hgm (hlast l hl) i j) hΨ
  rw [hcov] at h
  obtain ⟨h1, h2⟩ := h
  rw [h2] at h1
  exact ⟨h1, hime, hdetI⟩

/-- The Tobit log density is continuous in `λ` on `γ > 0`. -/
theorem tan_logFt_continuousOn {k : ℕ} (w : ℝ × (Fin k → ℝ)) :
    ContinuousOn (fun l ↦ tobitLogFt 0 w l) (tobitParams k) := fun _ hl ↦
  (tan_hasFDerivAt_logFt w hl).continuousAt.continuousWithinAt

/-- **Hansen, §27.5**, p. 858 (non-vacuity of `tobit_asymptotic_normality`): the intercept-only
design `y = max(1 + ε, 0)`, `ε ~ N(0, 1)` i.i.d. (`λ₀ = (1, 1)`), with `Θ = B̄(λ₀, 1/2)` and a
measurable Tobit ML estimator on `Θ` (F6 Lemma 7.1), satisfies every hypothesis of
`tobit_asymptotic_normality`, so `√n(λ̂ − λ₀) →d N(0, 𝓘⁻¹)` there. -/
theorem tobit_asymptotic_normality_instance :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ))
      (e : (ℕ → ℝ) → ℝ) (x : (ℕ → ℝ) → Fin 1 → ℝ) (l₀ : Fin (1 + 1) → ℝ)
      (Θ : Set (Fin (1 + 1) → ℝ)) (lh : ℕ → (ℕ → ℝ) → (Fin (1 + 1) → ℝ)),
      RandomSample P W ∧ Measurable e ∧ Measurable x ∧
      0 < l₀ (Fin.last 1) ∧ HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P ∧
      IndepFun e x P ∧ W 0 = (fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω)) ∧
      (∀ i, MemLp (fun ω ↦ x ω i) 4 P) ∧ (ebasMxx P x).det ≠ 0 ∧ Convex ℝ Θ ∧
      Θ ⊆ tobitParams 1 ∧ ball l₀ (1 / 2) ⊆ Θ ∧
      IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh ∧
      (∀ n, Measurable (lh n)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ WithLp.toLp 2 (Real.sqrt n • (lh n ω - l₀))) atTop
        id (fun _ ↦ P) (multivariateGaussian 0 (gm_covMat P W fun w i ↦ tanScore w l₀ i)⁻¹) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  set l₀ : Fin (1 + 1) → ℝ := fun _ ↦ 1
  have hl₀ : 0 < l₀ (Fin.last 1) := one_pos
  have hg : Measurable fun b : ℝ ↦ (max (1 + b) 0, (fun _ ↦ 1 : Fin 1 → ℝ)) :=
    ((measurable_const_add 1).max measurable_const).prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω ↦ (max (1 + ω t) 0, fun _ ↦ 1)
  have hW : RandomSample P W := hrs.comp hg
  have hβ : (fun _ ↦ 1 : Fin 1 → ℝ) ⬝ᵥ (nrTauInv l₀).1 = 1 := by
    simp [nrTauInv, l₀, dotProduct]
  have hv : (nrTauInv l₀).2.toNNReal = 1 := by
    simp [nrTauInv, l₀]
  set e : (ℕ → ℝ) → ℝ := fun ω ↦ ω 0
  set x : (ℕ → ℝ) → Fin 1 → ℝ := fun _ ↦ fun _ ↦ 1
  have hem : Measurable e := measurable_pi_apply 0
  have hxm : Measurable x := measurable_const
  have hlaw : HasLaw e (gaussianReal 0 (nrTauInv l₀).2.toNNReal) P := by
    rw [hv]; exact hsf 0
  have hind : IndepFun e x P := indepFun_const_right _ _
  have hW0 : W 0 = fun ω ↦ (max (x ω ⬝ᵥ (nrTauInv l₀).1 + e ω) 0, x ω) := by
    funext ω
    simp only [W, x, e, hβ]
  have hx4 : ∀ i, MemLp (fun ω ↦ x ω i) 4 P := fun _ ↦ memLp_const 1
  have hdet : (ebasMxx P x).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, x, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  set Θ : Set (Fin (1 + 1) → ℝ) := closedBall l₀ (1 / 2)
  have hΘc : IsCompact Θ := isCompact_closedBall _ _
  have hΘv : Convex ℝ Θ := convex_closedBall _ _
  have hΘ : Θ ⊆ tobitParams 1 := fun l hl ↦ by
    have h1 := (dist_le_pi_dist l l₀ (Fin.last 1)).trans (mem_closedBall.1 hl)
    rw [Real.dist_eq] at h1
    simp only [tobitParams, Set.mem_ofPred_eq]
    have : l₀ (Fin.last 1) = 1 := rfl
    linarith [neg_abs_le (l (Fin.last 1) - l₀ (Fin.last 1))]
  have hball : ball l₀ (1 / 2) ⊆ Θ := ball_subset_closedBall
  have hex : ∀ n, ∃ θh : (ℕ → ℝ) → (Fin (1 + 1) → ℝ), Measurable θh ∧ ∀ ω, θh ω ∈ Θ ∧
      IsMaxOn (mObjective (fun w l ↦ tobitLogFt 0 w l) W n ω) Θ (θh ω) := fun n ↦
    lemma_7_1 hΘc ⟨l₀, mem_closedBall_self (by norm_num)⟩
      (fun ω ↦ continuousOn_const.mul (continuousOn_finsetSum _ fun t _ ↦
        (tan_logFt_continuousOn (W t ω)).mono hΘ))
      (fun l _ ↦ measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
        (tcons_logFt_measurable l).comp (hW.measurable t)))
  choose lh hlm hlh using hex
  have hlh' : IsExtremumEstimator (mObjective (fun w l ↦ tobitLogFt 0 w l) W) Θ lh :=
    fun n ω ↦ hlh n ω
  refine ⟨P, inferInstance, W, e, x, l₀, Θ, lh, hW, hem, hxm, hl₀, hlaw, hind, hW0, hx4, hdet,
    hΘv, hΘ, hball, hlh', hlm, ?_⟩
  exact (tobit_asymptotic_normality hW hem hxm hl₀ hlaw hind hW0 hx4 hdet hΘv hΘ
    (by norm_num) hball hlh' hlm).1

end Hansen.CensoringSelection
