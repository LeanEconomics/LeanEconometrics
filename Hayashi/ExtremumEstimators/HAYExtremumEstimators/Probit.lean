/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYExtremumEstimators.Basic
import EMFSamplingDistributions.MillsRatio
import EMFExtremumEstimators.MaximumLikelihood
import EMFErgodicStationary.Ergodic

/-!
# The probit model (Hayashi, Examples 7.3, 7.6 and 7.9, pp. 451–467)

The probit conditional likelihood and the consistency of probit ML.

* `probDensity` and `eq_7_1_14` (Example 7.3, (7.1.14), p. 452): `f(y | x; θ) = Φ(x'θ)` for
  `y = 1` and `1 − Φ(x'θ)` for `y = 0`, i.e. `Φ(x'θ)^y [1 − Φ(x'θ)]^(1−y)`; `prob_density`: it is
  a conditional density with respect to counting measure; `prob_condMean`: `E(y | x) = Φ(x'θ)`.
* `eq_7_1_15`, `eq_7_2_4`: the `m` function `y log Φ(x'θ) + (1 − y) log[1 − Φ(x'θ)]
  = y log Φ(x'θ) + (1 − y) log Φ(−x'θ)`.
* `eq_7_2_5` and `example_7_6` (Example 7.6, pp. 460–461): `(log Φ)' = φ/Φ`, `φ/Φ` is strictly
  decreasing, `log Φ` is strictly concave, and the probit `m(w; θ)` is concave in `θ`
  (corollaries of F3's Mills-ratio results).
* `eq_7_2_14` (p. 466): `|log Φ(v)| ≤ |log Φ(0)| + |v| + v²`, by the mean value theorem and the
  bound `φ/Φ ≤ 1 + |v|` (F3 `mills_lower_le`); `footnote_9` (p. 467):
  `|log f(y | x; θ)| ≤ 2[|log Φ(0)| + ‖x‖‖θ‖ + ‖x‖²‖θ‖²]` with Euclidean norms.
* `example_7_9_ident`, `example_7_9_integrable` (Example 7.9, pp. 466–467): nonsingularity of
  `E(xx')` gives conditional density identification and `E|log f(y | x; θ)| < ∞`;
  `example_7_9`: the probit ML estimator is consistent for ergodic stationary `{y_t, x_t}` with
  `E(xx')` nonsingular (F6's Proposition 7.6 with Example 7.6).
* Non-vacuity: `example_7_9_instance` (i.i.d. fair coin tosses with an intercept, `θ₀ = 0`).

Departure: `y ∈ {0, 1}` is a `Bool` (`y.toNat` in the formulas); vectors are `Fin p → ℝ`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators Econometrics.Asymptotics
open Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hayashi, (7.1.14), p. 452: the probit conditional probability of `y ∈ {0, 1}` given `x`,
`f(y = 1 | x; θ) = Φ(x'θ)`, `f(y = 0 | x; θ) = 1 − Φ(x'θ)`. -/
noncomputable def probDensity {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) : ℝ :=
  if w.1 then normCDF (w.2 ⬝ᵥ θ) else 1 - normCDF (w.2 ⬝ᵥ θ)

/-- The linear functional `θ ↦ x'θ`. -/
def probLin {p : ℕ} (x : Fin p → ℝ) : (Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun θ := x ⬝ᵥ θ
  map_add' := dotProduct_add x
  map_smul' c θ := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply]

/-- **Hayashi, (7.1.14)**, p. 452: the two cases and the compact form
`f(y | x; θ) = Φ(x'θ)^y [1 − Φ(x'θ)]^(1−y)`. -/
theorem eq_7_1_14 {p : ℕ} (x θ : Fin p → ℝ) :
    probDensity (true, x) θ = normCDF (x ⬝ᵥ θ) ∧
      probDensity (false, x) θ = 1 - normCDF (x ⬝ᵥ θ) ∧
      ∀ y : Bool, probDensity (y, x) θ =
        normCDF (x ⬝ᵥ θ) ^ y.toNat * (1 - normCDF (x ⬝ᵥ θ)) ^ (1 - y.toNat) := by
  refine ⟨rfl, rfl, fun y => ?_⟩
  cases y <;> simp [probDensity]

/-- The probit probabilities are positive. -/
theorem prob_pos {p : ℕ} (w : Bool × (Fin p → ℝ)) (θ : Fin p → ℝ) : 0 < probDensity w θ := by
  unfold probDensity
  split_ifs
  · exact ncdf_pos _
  · linarith [ncdf_lt_one (w.2 ⬝ᵥ θ)]

/-- The probit `f(· | x; θ)` is a conditional density with respect to counting measure on
`{0, 1}`: `f(1 | x; θ) + f(0 | x; θ) = 1`. -/
theorem prob_density {p : ℕ} (θ : Fin p → ℝ) (x : Fin p → ℝ) :
    ∫⁻ y, ENNReal.ofReal (probDensity (y, x) θ) ∂Measure.count = 1 := by
  rw [lintegral_fintype]
  simp only [probDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
    Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_add (ncdf_pos _).le (by linarith [ncdf_lt_one (x ⬝ᵥ θ)])]
  simp

/-- Hayashi, Review Question 7.1.1, p. 455 (the computation): under the probit probabilities the
conditional mean of `y` is `E(y | x) = 1·Φ(x'θ) + 0·[1 − Φ(x'θ)] = Φ(x'θ)`. -/
theorem prob_condMean {p : ℕ} (x θ : Fin p → ℝ) :
    ∑ y : Bool, (y.toNat : ℝ) * probDensity (y, x) θ = normCDF (x ⬝ᵥ θ) := by
  simp [probDensity]

/-- The probit density is measurable in the data. -/
theorem prob_measurable {p : ℕ} (θ : Fin p → ℝ) :
    Measurable fun w : Bool × (Fin p → ℝ) => probDensity w θ := by
  have hc : Continuous fun x : Fin p → ℝ => normCDF (x ⬝ᵥ θ) :=
    ncdf_continuous.comp (continuous_id.dotProduct continuous_const)
  have hs : MeasurableSet {w : Bool × (Fin p → ℝ) | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  exact Measurable.ite hs (hc.measurable.comp measurable_snd)
    ((measurable_const.sub hc.measurable).comp measurable_snd)

/-- **Hayashi, (7.1.15)**, p. 452: the probit `m` function,
`log f(y | x; θ) = y log Φ(x'θ) + (1 − y) log[1 − Φ(x'θ)]`. -/
theorem eq_7_1_15 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    Real.log (probDensity (y, x) θ) = (y.toNat : ℝ) * Real.log (normCDF (x ⬝ᵥ θ)) +
      (1 - (y.toNat : ℝ)) * Real.log (1 - normCDF (x ⬝ᵥ θ)) := by
  cases y <;> simp [probDensity]

/-- **Hayashi, (7.2.4)**, p. 460: since `Φ(−v) = 1 − Φ(v)`,
`m(w; θ) = y log Φ(x'θ) + (1 − y) log Φ(−x'θ)`. -/
theorem eq_7_2_4 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    Real.log (probDensity (y, x) θ) = (y.toNat : ℝ) * Real.log (normCDF (x ⬝ᵥ θ)) +
      (1 - (y.toNat : ℝ)) * Real.log (normCDF (-(x ⬝ᵥ θ))) := by
  rw [eq_7_1_15, ncdf_neg]

/-- **Hayashi, (7.2.5)**, p. 460: `d log Φ(v)/dv = φ(v)/Φ(v)` (F3 `mills_hasDerivAt_logCdf`). -/
theorem eq_7_2_5 (v : ℝ) :
    HasDerivAt (fun s => Real.log (normCDF s)) (normPDF v / normCDF v) v :=
  mills_hasDerivAt_logCdf v

/-- **Hayashi, Example 7.6** (pp. 460–461): `φ(v)/Φ(v)` is strictly decreasing, so `log Φ` is
strictly concave, and the probit `m(w; θ)` is concave in `θ` for every `w` (F3
`mills_lower_strictAnti`, `mills_logCdf_strictConcaveOn`; concavity is preserved by the linear
map `θ ↦ x'θ` and by the nonnegative weights `y`, `1 − y`). -/
theorem example_7_6 {p : ℕ} :
    StrictAnti (fun v => normPDF v / normCDF v) ∧
      StrictConcaveOn ℝ Set.univ (fun v => Real.log (normCDF v)) ∧
      ∀ w : Bool × (Fin p → ℝ), ConcaveOn ℝ Set.univ fun θ => Real.log (probDensity w θ) := by
  refine ⟨mills_lower_strictAnti, mills_logCdf_strictConcaveOn, fun w => ?_⟩
  have hc := mills_logCdf_strictConcaveOn.concaveOn
  obtain ⟨y, x⟩ := w
  cases y
  · have h := hc.comp_linearMap (probLin (-x))
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have := h.2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
    simp only [Function.comp_apply, probLin, LinearMap.coe_mk, AddHom.coe_mk,
      neg_dotProduct, smul_eq_mul] at this
    simp only [probDensity, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, ← ncdf_neg]
    exact this
  · have h := hc.comp_linearMap (probLin x)
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have := h.2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
    simp only [Function.comp_apply, probLin, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul] at this
    simp only [probDensity, ↓reduceIte, smul_eq_mul]
    exact this

/-- **Hayashi, (7.2.14)**, p. 466: `|log Φ(v)| ≤ |log Φ(0)| + |v| + |v|²` for all `v`. For
`v ≥ 0`, `Φ(v) ≥ Φ(0)`; for `v < 0`, the mean value theorem gives
`log Φ(0) − log Φ(v) = (φ/Φ)(c)·|v|` with `v < c < 0`, and `φ/Φ ≤ 1 + |c| ≤ 1 + |v|`. -/
theorem eq_7_2_14 (v : ℝ) :
    |Real.log (normCDF v)| ≤ |Real.log (normCDF 0)| + |v| + |v| ^ 2 := by
  have habs : ∀ s, |Real.log (normCDF s)| = -Real.log (normCDF s) := fun s =>
    (mills_neg_log_cdf_le s).1
  rw [habs, habs]
  rcases le_or_gt 0 v with hv | hv
  · have h1 : Real.log (normCDF 0) ≤ Real.log (normCDF v) :=
      Real.log_le_log (ncdf_pos 0) (ncdf_strictMono.monotone hv)
    nlinarith [abs_nonneg v, sq_nonneg |v|]
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun s => Real.log (normCDF s))
      millsLower hv ((Continuous.log ncdf_continuous fun s => (ncdf_pos s).ne').continuousOn)
      (fun s _ => mills_hasDerivAt_logCdf s)
    have hm := mills_lower_le c
    have hmpos := ncdf_millsLower_pos c
    have hcv : |c| ≤ |v| := by
      rw [abs_of_neg hc.2, abs_of_neg hv]
      linarith [hc.1]
    have hdiff : Real.log (normCDF 0) - Real.log (normCDF v) = millsLower c * (-v) := by
      rw [hcd, zero_sub, div_mul_cancel₀ _ (neg_ne_zero.2 hv.ne)]
    have hva : -v = |v| := (abs_of_neg hv).symm
    rw [hva] at hdiff
    have : millsLower c * |v| ≤ (1 + |v|) * |v| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg v)
    nlinarith

/-- Cauchy–Schwarz for the dot product: `|x'θ| ≤ ‖x‖‖θ‖`, Euclidean norms `‖x‖ = √(x'x)`. -/
theorem prob_abs_dot_le {p : ℕ} (x θ : Fin p → ℝ) :
    |x ⬝ᵥ θ| ≤ √(x ⬝ᵥ x) * √(θ ⬝ᵥ θ) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rw [← Real.sqrt_mul hxx]
  refine Real.abs_le_sqrt ?_
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x θ

/-- **Hayashi, footnote 9**, p. 467: `|log f(y | x; θ)| ≤ |log Φ(x'θ)| + |log Φ(−x'θ)|
≤ 2[|log Φ(0)| + |x'θ| + |x'θ|²] ≤ 2[|log Φ(0)| + ‖x‖‖θ‖ + ‖x‖²‖θ‖²]` (Euclidean norms). -/
theorem footnote_9 {p : ℕ} (y : Bool) (x θ : Fin p → ℝ) :
    |Real.log (probDensity (y, x) θ)| ≤
        |Real.log (normCDF (x ⬝ᵥ θ))| + |Real.log (normCDF (-(x ⬝ᵥ θ)))| ∧
      |Real.log (normCDF (x ⬝ᵥ θ))| + |Real.log (normCDF (-(x ⬝ᵥ θ)))| ≤
        2 * (|Real.log (normCDF 0)| + |x ⬝ᵥ θ| + |x ⬝ᵥ θ| ^ 2) ∧
      2 * (|Real.log (normCDF 0)| + |x ⬝ᵥ θ| + |x ⬝ᵥ θ| ^ 2) ≤
        2 * (|Real.log (normCDF 0)| + √(x ⬝ᵥ x) * √(θ ⬝ᵥ θ) +
          (x ⬝ᵥ x) * (θ ⬝ᵥ θ)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases y
    · simp only [probDensity, Bool.false_eq_true, ↓reduceIte, ← ncdf_neg]
      linarith [abs_nonneg (Real.log (normCDF (x ⬝ᵥ θ)))]
    · simp only [probDensity, ↓reduceIte]
      linarith [abs_nonneg (Real.log (normCDF (-(x ⬝ᵥ θ))))]
  · have h1 := eq_7_2_14 (x ⬝ᵥ θ)
    have h2 := eq_7_2_14 (-(x ⬝ᵥ θ))
    rw [abs_neg] at h2
    linarith
  · have hcs := prob_abs_dot_le x θ
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hθθ : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg (θ i)
    have hsq : |x ⬝ᵥ θ| ^ 2 ≤ (x ⬝ᵥ x) * (θ ⬝ᵥ θ) := by
      have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [mul_pow, Real.sq_sqrt hxx, Real.sq_sqrt hθθ] at this
    linarith

/-- Hayashi, Example 7.9, p. 466 (identification): if `E(x_t x_t')` is nonsingular and
`θ ≠ θ₀`, then `x_t'θ ≠ x_t'θ₀` with positive probability, hence (`Φ` strictly monotone)
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with positive probability: conditional density
identification. -/
theorem example_7_9_ident {p : ℕ} {P : Measure Ω} {y : Ω → Bool} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {θ θ₀ : Fin p → ℝ} (hne : θ ≠ θ₀) :
    P {ω | probDensity (y ω, x ω) θ ≠ probDensity (y ω, x ω) θ₀} ≠ 0 := by
  have h := ebas_measure_ne hx hdet (sub_ne_zero.2 hne)
  refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
  simp only [Set.mem_ofPred_eq, dotProduct_sub, ne_eq, sub_eq_zero] at hω ⊢
  intro he
  apply hω
  have hΦ : normCDF (x ω ⬝ᵥ θ) = normCDF (x ω ⬝ᵥ θ₀) := by
    unfold probDensity at he
    split_ifs at he
    · exact he
    · linarith
  exact ncdf_strictMono.injective hΦ

/-- Hayashi, Example 7.9 and footnote 9, pp. 466–467 (dominance): if the regressors have
finite second moments, `E|log f(y_t | x_t; θ)| < ∞` for every `θ`. -/
theorem example_7_9_integrable {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → Bool}
    (hy : Measurable y) {x : Ω → Fin p → ℝ} (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (θ : Fin p → ℝ) :
    Integrable (fun ω => Real.log (probDensity (y ω, x ω) θ)) P := by
  have hd := ebas_memLp_dot hx θ
  have hdom : Integrable (fun ω => |Real.log (normCDF 0)| + |x ω ⬝ᵥ θ| + |x ω ⬝ᵥ θ| ^ 2) P := by
    refine ((integrable_const _).add (hd.integrable one_le_two).abs).add ?_
    simpa only [sq_abs] using hd.integrable_sq
  have hxm : AEMeasurable x P := by
    exact AEMeasurable.of_eval fun i => (hx i).aestronglyMeasurable.aemeasurable
  have hm : AEStronglyMeasurable (fun ω => Real.log (probDensity (y ω, x ω) θ)) P :=
    ((prob_measurable θ).log.comp_aemeasurable (hy.aemeasurable.prodMk hxm)).aestronglyMeasurable
  refine hdom.mono' hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  cases y ω
  · simp only [probDensity, Bool.false_eq_true, ↓reduceIte, ← ncdf_neg]
    have := eq_7_2_14 (-(x ω ⬝ᵥ θ))
    rwa [abs_neg] at this
  · simp only [probDensity, ↓reduceIte]
    exact eq_7_2_14 _

/-- **Hayashi, Example 7.9** (pp. 466–467): the probit ML estimator (whose log likelihood is
derived under the i.i.d. assumption) is consistent if `{y_t, x_t}` is ergodic stationary,
`x_t` has finite second moments and `E(x_t x_t')` is nonsingular: with `Θ = ℝ^p`, a maximiser
exists with probability approaching one, every estimator that maximises when a maximiser exists
is consistent, and a measurable such estimator exists (F6's Proposition 7.6, with Example 7.6
for concavity and the two steps above for identification and dominance). -/
theorem example_7_9 {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → Bool × (Fin p → ℝ)} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure (Fin p → ℝ)}
    {θ₀ : Fin p → ℝ}
    (hcond : IsCondDensity P (W 0) μx Measure.count fun w => probDensity w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0) :
    Tendsto (fun n => P {ω | ¬ ∃ θ ∈ Set.univ,
      IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ)) W n ω) Set.univ θ})
        atTop (𝓝 0) ∧
    (∀ θh : ℕ → Ω → (Fin p → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
        IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ)) W n ω) Set.univ θ) →
        θh n ω ∈ Set.univ ∧
          IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ)) W n ω) Set.univ
            (θh n ω)) →
      TendstoInMeasure P θh atTop (fun _ => θ₀)) ∧
    ∃ θh : ℕ → Ω → (Fin p → ℝ), (∀ n, Measurable (θh n)) ∧ (∀ n ω, θh n ω ∈ Set.univ) ∧
      Tendsto (fun n => P {ω | ¬ IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ))
        W n ω) Set.univ (θh n ω)}) atTop (𝓝 0) ∧
      TendstoInMeasure P θh atTop (fun _ => θ₀) := by
  refine prop_7_6 hW hst herg hcond (fun w θ _ => prob_pos w θ) (fun θ _ x => prob_density θ x)
    convex_univ (by simp) (fun w => (example_7_6 (p := p)).2.2 w)
    (fun θ _ => prob_measurable θ) (fun θ _ hne => ?_) (fun θ _ => ?_)
  · exact example_7_9_ident (y := fun ω => (W 0 ω).1) hx hdet hne
  · exact example_7_9_integrable (y := fun ω => (W 0 ω).1) (measurable_fst.comp (hW 0)) hx θ

/-- The law of a fair coin toss on `{0, 1}`. -/
noncomputable def probCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- The fair coin is a probability measure. -/
theorem prob_coin_isProbabilityMeasure : IsProbabilityMeasure probCoin := by
  constructor
  simp only [probCoin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.add_halves]

/-- Non-vacuity of Example 7.9: i.i.d. fair coin tosses `y_t` with the intercept `x_t = 1`
(`p = 1`) follow the probit model with `θ₀ = 0` (`Φ(0) = 1/2`), `E(x_t x_t') = 1` is
nonsingular, and all hypotheses of `example_7_9` hold, so the probit ML estimator is
consistent. -/
theorem example_7_9_instance :
    ∃ (P : Measure (ℕ → Bool)) (W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      IsCondDensity P (W 0) (Measure.dirac fun _ => 1) Measure.count
        (fun w => probDensity w 0) ∧
      (∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) ∧ (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 ∧
      ∀ θh : ℕ → (ℕ → Bool) → (Fin 1 → ℝ), (∀ n ω, (∃ θ ∈ Set.univ,
          IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ)) W n ω) Set.univ θ) →
          θh n ω ∈ Set.univ ∧
            IsMaxOn (mObjective (fun w θ => Real.log (probDensity w θ)) W n ω) Set.univ
              (θh n ω)) →
        TendstoInMeasure P θh atTop (fun _ => 0) := by
  have := prob_coin_isProbabilityMeasure
  obtain ⟨hrs, hsf⟩ := randomSample_coord probCoin
  set P := Measure.infinitePi fun _ : ℕ => probCoin
  have hg : Measurable fun b : Bool => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  set W : ℕ → (ℕ → Bool) → Bool × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)
  have hW : RandomSample P W := hrs.comp hg
  have hcond : IsCondDensity P (W 0) (Measure.dirac fun _ => 1) Measure.count
      (fun w => probDensity w 0) := by
    intro g hgm
    have h1 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    have h2 : ENNReal.ofReal (1 - 1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h1]
    have hmap : P.map (fun ω : ℕ → Bool => ω 0) = probCoin := (hsf 0).map_eq
    have hc : Measurable fun b : Bool => g (b, fun _ => 1) := hgm.comp hg
    rw [show (∫⁻ ω, g (W 0 ω) ∂P) = ∫⁻ b, g (b, fun _ => 1) ∂(P.map fun ω => ω 0) from
      (lintegral_map hc (measurable_pi_apply 0)).symm, hmap, lintegral_dirac,
      probCoin, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, lintegral_fintype]
    simp only [probDensity, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, ↓reduceIte, Bool.false_eq_true,
      Measure.count_singleton, mul_one, smul_eq_mul, dotProduct_zero, ncdf_zero, h1, h2]
  have hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i => memLp_const 1
  have hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp [ebasMxx, W]
  refine ⟨P, W, inferInstance, hW, hcond, hx, hdet, fun θh hθh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (example_7_9 hW.measurable hst herg hcond hx hdet).2.1 θh hθh

end Hayashi.ExtremumEstimators
