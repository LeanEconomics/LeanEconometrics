import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import EMFSamplingDistributions.MillsRatio
import EMFExtremumEstimators.MaximumLikelihood
import EMFErgodicStationary.Ergodic
import HAYFiniteSampleOLS.MaximumLikelihood
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Algebra.Polynomial.Roots
import EMFSamplingDistributions.NormalCdf
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration
import EMFAsymptotics.ContinuousMapping
import EMFExtremumEstimators.Basic
import HAYFiniteSampleOLS.Algebra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import HAYSingleEquationGMM.Identification
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import HAYSingleEquationGMM.Efficiency
import HAYSingleEquationGMM.JTest
import EMFMatrixAlgebra.Loewner
import EMFExtremumEstimators.AsymptoticNormality
import EMFExtremumEstimators.Trinity
import EMFSamplingDistributions.ChiSquared
import HAYFiniteSampleOLS.Exercises
import EMFExtremumEstimators.Exercises
import HAYSingleEquationGMM.Asymptotics
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Second moments of regressors (Hayashi Ch 7, pp. 465–469)

The identification arguments of Examples 7.8 and 7.9 and Review Questions 7.2.3–7.2.4 all rest on
one step: "`E(x_t x_t')` is nonsingular, so `x_t'β ≠ x_t'β₀` with positive probability if
`β ≠ β₀`" (Hayashi, pp. 465–466). This module proves it once.

* `ebasMxx P x` is the second-moment matrix `E(xx')` of a random vector `x` with square-integrable
  entries; `ebas_quad` is `h'E(xx')h = E[(x'h)²]` (Hayashi, p. 465).
* `ebas_measure_ne` (Hayashi, p. 466): if `E(xx')` is nonsingular and `h ≠ 0`, then
  `P{x'h ≠ 0} > 0`. Nonsingularity alone suffices (positive definiteness is not used).
* `ebas_integrable_dot`, `ebas_memLp_dot`: integrability of `x'h` and `(x'h)²`.
* `ebas_weighted_det` (Hayashi, p. 478, condition (5) of Example 7.11): with a positive weight
  `c`, `E[c xx']` is nonsingular when `E(xx')` is (`ebas_weighted_quad`:
  `h'E[c xx']h = E[c (x'h)²]`).
* `ebas_integral_mul_condExp`: if `E(g | 𝓜) = q` then `E[f g] = E[f q]` for `𝓜`-measurable `f`
  (the pull-out property and the law of total expectations, used for `E(y | x)` arguments).

Departure: vectors are `Fin p → ℝ` with the dot product, as in F6.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, p. 465: the second-moment matrix `E(x_t x_t')` of a random vector `x`. -/
noncomputable def ebasMxx {p : ℕ} (P : Measure Ω) (x : Ω → Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, x ω i * x ω j ∂P

/-- A linear combination `x'h` of square-integrable regressors is square integrable. -/
theorem ebas_memLp_dot {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    MemLp (fun ω => x ω ⬝ᵥ h) 2 P := by
  have : (fun ω => x ω ⬝ᵥ h) = fun ω => ∑ i, x ω i * h i := by
    funext ω
    simp only [dotProduct]
  rw [this]
  exact memLp_finsetSum _ fun i _ => (hx i).mul_const (h i)

/-- `x_i x_j` is integrable for square-integrable regressors. -/
theorem ebas_integrable_mul {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (i j : Fin p) :
    Integrable (fun ω => x ω i * x ω j) P :=
  (hx i).integrable_mul (hx j)

/-- `(x'h)²` is integrable for square-integrable regressors. -/
theorem ebas_integrable_dot {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    Integrable (fun ω => (x ω ⬝ᵥ h) ^ 2) P :=
  (ebas_memLp_dot hx h).integrable_sq

/-- `E(xx')h = E[x (x'h)]`, entry by entry. -/
theorem ebas_mulVec {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) (i : Fin p) :
    (ebasMxx P x *ᵥ h) i = ∫ ω, x ω i * (x ω ⬝ᵥ h) ∂P := by
  have hj : ∀ j, Integrable (fun ω => x ω i * (x ω j * h j)) P := fun j =>
    ((ebas_integrable_mul hx i j).mul_const (h j)).congr (ae_of_all _ fun ω => by ring)
  simp only [ebasMxx, mulVec, dotProduct, of_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hj j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_mul_const]
  congr 1
  funext ω
  ring

/-- The bilinear form of the second-moment matrix: `h'E(xx')h' = E[(x'h)(x'h')]`. -/
theorem ebas_bilin {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h h' : Fin p → ℝ) :
    h ⬝ᵥ (ebasMxx P x *ᵥ h') = ∫ ω, (x ω ⬝ᵥ h) * (x ω ⬝ᵥ h') ∂P := by
  have hi : ∀ i, Integrable (fun ω => x ω i * (x ω ⬝ᵥ h')) P := fun i =>
    (hx i).integrable_mul (ebas_memLp_dot hx h')
  calc h ⬝ᵥ (ebasMxx P x *ᵥ h') = ∑ i, ∫ ω, h i * (x ω i * (x ω ⬝ᵥ h')) ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ebas_mulVec hx h' i, integral_const_mul]
    _ = ∫ ω, ∑ i, h i * (x ω i * (x ω ⬝ᵥ h')) ∂P :=
        (integral_finsetSum _ fun i _ => (hi i).const_mul (h i)).symm
    _ = ∫ ω, (x ω ⬝ᵥ h) * (x ω ⬝ᵥ h') ∂P := by
        congr 1
        funext ω
        simp only [← mul_assoc, ← Finset.sum_mul]
        congr 1
        simp only [dotProduct, mul_comm]

/-- Hayashi, p. 465: `h'E(xx')h = E[(x'h)²]`. -/
theorem ebas_quad {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (h : Fin p → ℝ) :
    h ⬝ᵥ (ebasMxx P x *ᵥ h) = ∫ ω, (x ω ⬝ᵥ h) ^ 2 ∂P := by
  have hi : ∀ i, Integrable (fun ω => x ω i * (x ω ⬝ᵥ h)) P := fun i =>
    (hx i).integrable_mul (ebas_memLp_dot hx h)
  calc h ⬝ᵥ (ebasMxx P x *ᵥ h) = ∑ i, ∫ ω, h i * (x ω i * (x ω ⬝ᵥ h)) ∂P := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ebas_mulVec hx h i, integral_const_mul]
    _ = ∫ ω, ∑ i, h i * (x ω i * (x ω ⬝ᵥ h)) ∂P :=
        (integral_finsetSum _ fun i _ => (hi i).const_mul (h i)).symm
    _ = ∫ ω, (x ω ⬝ᵥ h) ^ 2 ∂P := by
        congr 1
        funext ω
        rw [sq]
        simp only [← mul_assoc, ← Finset.sum_mul]
        congr 1
        simp only [dotProduct, mul_comm]

/-- Hayashi, pp. 465–466: if `E(x_t x_t')` is nonsingular and `h ≠ 0`, then `x_t'h ≠ 0` with
positive probability (if `x_t'h = 0` almost surely, then `E(x_t x_t')h = E[x_t(x_t'h)] = 0`). -/
theorem ebas_measure_ne {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    {h : Fin p → ℝ} (hh : h ≠ 0) : P {ω | x ω ⬝ᵥ h ≠ 0} ≠ 0 := by
  intro H
  have hae : ∀ᵐ ω ∂P, x ω ⬝ᵥ h = 0 := by
    rw [ae_iff]
    simpa only [ne_eq] using H
  apply hdet
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨h, hh, funext fun i => ?_⟩
  rw [ebas_mulVec hx h i, Pi.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with ω hω
  simp only [hω, mul_zero, Pi.zero_apply]

/-- The law of total expectations with the pull-out property: if `E(g | 𝓜) = q` and `f` is
`𝓜`-measurable, then `E[f g] = E[f q]`. -/
theorem ebas_integral_mul_condExp {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g q : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hg : Integrable g P)
    (hfg : Integrable (f * g) P) (hq : P[g | m] =ᵐ[P] q) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * q ω ∂P := by
  calc ∫ ω, f ω * g ω ∂P = ∫ ω, P[f * g | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (f * P[g | m]) ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hf hfg hg)
    _ = ∫ ω, f ω * q ω ∂P := integral_congr_ae (hq.mono fun ω h => by simp only [Pi.mul_apply, h])

/-- `h'E[c xx']h = E[c (x'h)²]` for a weight `c` with `c x_i x_j` integrable. -/
theorem ebas_weighted_quad {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ} {c : Ω → ℝ}
    (hci : ∀ i j, Integrable (fun ω => c ω * (x ω i * x ω j)) P) (h : Fin p → ℝ) :
    h ⬝ᵥ ((Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P) *ᵥ h) =
      ∫ ω, c ω * (x ω ⬝ᵥ h) ^ 2 ∂P := by
  have hij : ∀ i j, Integrable (fun ω => h i * (c ω * (x ω i * x ω j) * h j)) P :=
    fun i j => ((hci i j).mul_const (h j)).const_mul (h i)
  have hi : ∀ i, Integrable (fun ω => ∑ j, h i * (c ω * (x ω i * x ω j) * h j)) P :=
    fun i => integrable_finsetSum _ fun j _ => hij i j
  calc h ⬝ᵥ ((Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P) *ᵥ h)
        = ∑ i, ∑ j, ∫ ω, h i * (c ω * (x ω i * x ω j) * h j) ∂P := by
        simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_mul_const]
    _ = ∫ ω, ∑ i, ∑ j, h i * (c ω * (x ω i * x ω j) * h j) ∂P := by
        rw [integral_finsetSum _ fun i _ => hi i]
        exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hij i j).symm
    _ = ∫ ω, c ω * (x ω ⬝ᵥ h) ^ 2 ∂P := by
        congr 1
        funext ω
        simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring

/-- Hayashi, p. 478 (condition (5) in Example 7.11, cited by Hayashi to Newey–McFadden's
footnote 29): if `c > 0`, `E(xx')` is nonsingular and `c x_i x_j` is integrable, then `E[c xx']`
is nonsingular (`h'E[c xx']h = E[c (x'h)²] > 0` for `h ≠ 0`). -/
theorem ebas_weighted_det {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ} {c : Ω → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0)
    (hc : ∀ ω, 0 < c ω) (hci : ∀ i j, Integrable (fun ω => c ω * (x ω i * x ω j)) P) :
    (Matrix.of fun i j => ∫ ω, c ω * (x ω i * x ω j) ∂P).det ≠ 0 := by
  intro H
  obtain ⟨h, hh, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 H
  have hq := ebas_weighted_quad hci h
  rw [hM, dotProduct_zero] at hq
  have hint : Integrable (fun ω => c ω * (x ω ⬝ᵥ h) ^ 2) P := by
    have e : (fun ω => c ω * (x ω ⬝ᵥ h) ^ 2) =
        fun ω => ∑ i, ∑ j, h i * (c ω * (x ω i * x ω j) * h j) := by
      funext ω
      simp only [dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hci i j).mul_const (h j)).const_mul (h i)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => mul_nonneg (hc ω).le (sq_nonneg _))
    hint).1 hq.symm
  apply ebas_measure_ne hx hdet hh
  have h0 : ∀ᵐ ω ∂P, x ω ⬝ᵥ h = 0 := hae.mono fun ω hω => by
    have := (mul_eq_zero.1 hω).resolve_left (hc ω).ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact ae_iff.1 h0

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear regression model with normal errors (Hayashi, Examples 7.2, 7.7 and 7.8)

The conditional ML estimator of the normal linear regression model
`y_t = x_t'β₀ + ε_t`, `ε_t | x_t ~ N(0, σ₀²)` ((7.1.12)), `θ = (β, σ²)`, `Θ = ℝ^K × ℝ₊₊`.

* `nrLogF`, `eq_7_1_13` ((7.1.13), p. 451): `m(w; θ) = −½log(2π) − log σ − ½((y − x'β)/σ)²`;
  `nrDens` is the normal density `f(y | x; θ)` and `nr_log_dens` its logarithm.
* `example_7_2` (Example 7.2, p. 451): the ML estimator is `β̂ = OLS` and `σ̂² = SSR/n`, the
  unique maximiser of `Qₙ` (a corollary of Hayashi Ch 1's Proposition 1.5).
* `example_7_7_not_concave` (p. 461, footnote 7): `m(w; θ)` is not concave in `θ`.
* `nrTau`, `nrTauInv`, `eq_7_2_7`, `example_7_7` (Example 7.7, pp. 461–462): the
  reparameterisation `γ = 1/σ`, `δ = β/σ` maps `Θ` one-to-one onto the open convex
  `Λ = ℝ^K × ℝ₊₊` with continuous inverse, and
  `m̃(w; δ, γ) = −½log(2π) + log γ − ½(γy − x'δ)²` is concave on `Λ`. The parameter
  `λ = (δ', γ)'` is a vector in `ℝ^(K+1)` (`Fin.snoc`).
* `example_7_8_ident` (Example 7.8, pp. 465–466): nonsingularity of `E(xx')` gives conditional
  density identification; `example_7_8_moment`: `E(y − x'β)² = E(ε²) + (β₀ − β)'E(xx')(β₀ − β)`;
  `example_7_8_integrable`: condition (b).
* `example_7_8` (p. 466): the conditional ML estimator is consistent for ergodic stationary
  `{y_t, x_t}` with `E(xx')` nonsingular (F6's `prop_7_4_reparam` with Example 7.7 and the KL
  inequality `eq_7_2_12`); non-vacuity `example_7_8_instance` (i.i.d. `N(0, 1)` draws with an
  intercept).

Departures: `E(y_t²) < ∞` is assumed in Example 7.8 (Hayashi takes `E(ε_t²) = σ₀²` finite as
given); the regressors have finite second moments.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.ExtremumEstimators Hayashi.FiniteSampleOLS Econometrics.Asymptotics
open Econometrics.ErgodicStationary
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Hayashi, (7.1.13), p. 451, and (7.3.16), p. 476: the log conditional density of the normal
linear regression model, `−½log(2π) − ½log(σ²) − (y − x'β)²/(2σ²)`, `θ = (β, σ²)`. -/
noncomputable def nrLogF {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 - (w.1 - w.2 ⬝ᵥ θ.1) ^ 2 / (2 * θ.2)

/-- Hayashi, (7.1.12), p. 451: the conditional density of `y_t` given `x_t`, `N(x_t'β, σ²)`. -/
noncomputable def nrDens {K : ℕ} (w : ℝ × (Fin K → ℝ)) (θ : (Fin K → ℝ) × ℝ) : ℝ :=
  gaussianPDFReal (w.2 ⬝ᵥ θ.1) (Real.toNNReal θ.2) w.1

/-- The normal density is positive for `σ² > 0`. -/
theorem nr_dens_pos {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    0 < nrDens w θ :=
  gaussianPDFReal_pos _ _ _ (by simpa using hσ)

/-- Hayashi, (7.1.13): `log f(y | x; θ)` is `nrLogF` for `σ² > 0`. -/
theorem nr_log_dens {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    Real.log (nrDens w θ) = nrLogF w θ := by
  have hv : ((Real.toNNReal θ.2 : ℝ≥0) : ℝ) = θ.2 := Real.coe_toNNReal _ hσ.le
  have h2 : (0 : ℝ) < 2 * Real.pi * θ.2 := by positivity
  rw [nrDens, gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt h2.le,
    Real.log_mul (by positivity) hσ.ne', nrLogF]
  ring

/-- The normal `f(· | x; θ)` integrates to one (`σ² > 0`). -/
theorem nr_dens_lintegral {K : ℕ} (x : Fin K → ℝ) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    ∫⁻ y, ENNReal.ofReal (nrDens (y, x) θ) = 1 := by
  have hv : Real.toNNReal θ.2 ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact hσ
  exact lintegral_gaussianPDFReal_eq_one (x ⬝ᵥ θ.1) hv

/-- The normal density is measurable in the data. -/
theorem nr_dens_measurable {K : ℕ} (θ : (Fin K → ℝ) × ℝ) :
    Measurable fun w : ℝ × (Fin K → ℝ) => nrDens w θ := by
  have h := measurable_uncurry_gaussianPDFReal
  have hm : Measurable fun w : ℝ × (Fin K → ℝ) => (w.2 ⬝ᵥ θ.1, Real.toNNReal θ.2, w.1) :=
    ((continuous_snd.dotProduct continuous_const).measurable).prodMk
      (measurable_const.prodMk measurable_fst)
  exact h.comp hm

/-- **Hayashi, (7.1.13)**, p. 451: `m(w; θ) = −½log(2π) − log(σ) − ½((y − x'β)/σ)²`,
`σ = √σ²`. -/
theorem eq_7_1_13 {K : ℕ} (w : ℝ × (Fin K → ℝ)) {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) :
    nrLogF w θ = -(1 / 2) * Real.log (2 * Real.pi) - Real.log √θ.2 -
      (1 / 2) * ((w.1 - w.2 ⬝ᵥ θ.1) / √θ.2) ^ 2 := by
  rw [div_pow, Real.sq_sqrt hσ.le, Real.log_sqrt hσ.le, nrLogF]
  field_simp

/-! ### Example 7.2: ML = OLS -/

/-- The data matrix `X` (`n × K`, rows `x_t'`) of the first `n` observations. -/
noncomputable def nrX {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun t k => (W t ω).2 k

/-- The data vector `y` of the first `n` observations. -/
noncomputable def nrY {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun t => (W t ω).1

omit mΩ in
/-- The average log likelihood `Qₙ(θ) = (1/n) Σ log f(y_t | x_t; θ)` is `1/n` times Hayashi
Ch 1's log likelihood `log L(β, σ²)` ((1.5.5)). -/
theorem nr_mObjective {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) (n : ℕ) (ω : Ω)
    (θ : (Fin K → ℝ) × ℝ) :
    mObjective nrLogF W n ω θ = (n : ℝ)⁻¹ * logLik (nrX W n ω) (nrY W n ω) θ.1 θ.2 := by
  simp only [mObjective, logLik, ssr, Fintype.card_fin]
  congr 1
  rw [Finset.sum_range (fun t => nrLogF (W t ω) θ)]
  simp only [nrLogF, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dotProduct, Pi.sub_apply, nrY, nrX, mulVec, of_apply]
  rw [← Finset.sum_div]
  simp only [sq]
  ring

omit mΩ in
/-- **Hayashi, Example 7.2** (p. 451, "as was verified in Chapter 1"): with `n ≥ 1`
observations, `X'X` nonsingular and `SSR > 0`, the conditional ML estimator of `(β₀, σ₀²)`
over `Θ = ℝ^K × ℝ₊₊` is `(OLS, SSR/n)`, and it is the unique maximiser of `Qₙ` (Hayashi Ch 1,
Proposition 1.5). -/
theorem example_7_2 {K : ℕ} (W : ℕ → Ω → ℝ × (Fin K → ℝ)) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hX : ((nrX W n ω)ᵀ * nrX W n ω).det ≠ 0)
    (hS : 0 < olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω)) :
    IsMaxOn (mObjective nrLogF W n ω) {θ | 0 < θ.2}
        (olsCoef (nrX W n ω) (nrY W n ω),
          olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) ∧
      ∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 →
        mObjective nrLogF W n ω θ = mObjective nrLogF W n ω
          (olsCoef (nrX W n ω) (nrY W n ω),
            olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) →
        θ = (olsCoef (nrX W n ω) (nrY W n ω),
          olsResid (nrX W n ω) (nrY W n ω) ⬝ᵥ olsResid (nrX W n ω) (nrY W n ω) / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨h1, h2⟩ := prop_1_5 (nrX W n ω) hX (nrY W n ω) hS
  simp only [Fintype.card_fin] at h1 h2
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  refine ⟨fun θ hθ => ?_, fun θ hθ he => ?_⟩
  · simp only [Set.mem_ofPred_eq, nr_mObjective]
    exact mul_le_mul_of_nonneg_left (h1 θ.1 θ.2 hθ) hn'.le
  · rw [nr_mObjective, nr_mObjective] at he
    obtain ⟨hb, hg⟩ := h2 θ.1 θ.2 hθ (mul_left_cancel₀ hn'.ne' he)
    exact Prod.ext hb hg

/-! ### Example 7.7: concavity after reparameterisation -/

/-- The reparameterisation of Example 7.7: `τ(β, σ²) = (δ', γ)'` with `δ = β/σ`, `γ = 1/σ`,
`σ = √σ²`, as a vector in `ℝ^(K+1)`. -/
noncomputable def nrTau {K : ℕ} (θ : (Fin K → ℝ) × ℝ) : Fin (K + 1) → ℝ :=
  Fin.snoc (fun i => θ.1 i / √θ.2) (1 / √θ.2)

/-- The inverse reparameterisation: `β = δ/γ`, `σ² = 1/γ²`. -/
noncomputable def nrTauInv {K : ℕ} (l : Fin (K + 1) → ℝ) : (Fin K → ℝ) × ℝ :=
  (fun i => l (Fin.castSucc i) / l (Fin.last K), 1 / l (Fin.last K) ^ 2)

/-- Hayashi, (7.2.7), p. 462: the reparameterised log likelihood
`m̃(w; λ) = −½log(2π) + log(γ) − ½(γy − x'δ)²`, `λ = (δ', γ)'`. -/
noncomputable def nrLogFt {K : ℕ} (w : ℝ × (Fin K → ℝ)) (l : Fin (K + 1) → ℝ) : ℝ :=
  -(1 / 2) * Real.log (2 * Real.pi) + Real.log (l (Fin.last K)) -
    (1 / 2) * (l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l) ^ 2

/-- The linear map `λ ↦ γy − x'δ`. -/
def nrLin {K : ℕ} (w : ℝ × (Fin K → ℝ)) : (Fin (K + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun l := l (Fin.last K) * w.1 - w.2 ⬝ᵥ Fin.init l
  map_add' u v := by
    rw [show Fin.init (u + v) = Fin.init u + Fin.init v from rfl, dotProduct_add, Pi.add_apply]
    ring
  map_smul' c u := by
    rw [show Fin.init (c • u) = c • Fin.init u from rfl, dotProduct_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- **Hayashi, (7.2.7)**, p. 462: on `γ > 0`, `m(w; τ⁻¹(λ)) = m̃(w; λ)`. -/
theorem eq_7_2_7 {K : ℕ} (w : ℝ × (Fin K → ℝ)) {l : Fin (K + 1) → ℝ}
    (hl : 0 < l (Fin.last K)) : nrLogF w (nrTauInv l) = nrLogFt w l := by
  have hg := hl.ne'
  have hlog : Real.log (1 / l (Fin.last K) ^ 2) = -(2 * Real.log (l (Fin.last K))) := by
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  simp only [nrLogF, nrTauInv, nrLogFt, dotProduct, Fin.init]
  rw [hlog]
  have e : w.1 - ∑ i, w.2 i * (l (Fin.castSucc i) / l (Fin.last K)) =
      (l (Fin.last K) * w.1 - ∑ i, w.2 i * l (Fin.castSucc i)) / l (Fin.last K) := by
    rw [eq_div_iff hg, sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [e]
  field_simp
  ring

/-- `nrLogF` is measurable in the data. -/
theorem nr_logF_measurable {K : ℕ} (θ : (Fin K → ℝ) × ℝ) :
    Measurable fun w : ℝ × (Fin K → ℝ) => nrLogF w θ := by
  unfold nrLogF
  exact measurable_const.sub (((measurable_fst.sub
    (continuous_snd.dotProduct continuous_const).measurable).pow_const 2).div_const _)

/-- The concavity of `m̃(w; ·)` on `Λ = {γ > 0}`: `log γ`, and `−½(γy − x'δ)²` (a concave function
of the linear function `γy − x'δ`), plus a constant. -/
theorem nr_logFt_concave {K : ℕ} (w : ℝ × (Fin K → ℝ)) :
    ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} (nrLogFt w) := by
  have hΛ : Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} :=
    (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear
  have hlog : ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)}
      fun l => Real.log (l (Fin.last K)) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (K + 1) => ℝ) (Fin.last K))
    exact h
  have hq0 := (((Even.convexOn_pow (𝕜 := ℝ) even_two).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).neg).comp_linearMap (nrLin w)
  have hq : ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)}
      fun l => -(1 / 2 * (nrLin w l) ^ 2) :=
    (hq0.subset (Set.subset_univ _) hΛ).congr fun l _ => by
      simp only [Function.comp_apply, smul_eq_mul, Pi.neg_apply]
  refine (((concaveOn_const (-(1 / 2) * Real.log (2 * Real.pi)) hΛ).add hlog).add hq).congr
    fun l _ => ?_
  simp only [nrLogFt, nrLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
  ring

/-- **Hayashi, Example 7.7** (pp. 461–462): `τ(β, σ²) = (β/σ, 1/σ)` is one-to-one on
`Θ = ℝ^K × ℝ₊₊` with inverse `τ⁻¹(δ, γ) = (δ/γ, 1/γ²)`, maps `Θ` onto `Λ = ℝ^K × ℝ₊₊`, which is
convex and open, `τ⁻¹` is continuous on `Λ`, and `m(w; τ⁻¹(λ))` is concave on `Λ` for every
`w` ((7.2.7)). -/
theorem example_7_7 {K : ℕ} :
    (∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 → nrTauInv (nrTau θ) = θ) ∧
      nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} = {l | 0 < l (Fin.last K)} ∧
      Convex ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} ∧
      IsOpen {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} ∧
      (∀ l : Fin (K + 1) → ℝ, 0 < l (Fin.last K) → ContinuousAt nrTauInv l) ∧
      ∀ w : ℝ × (Fin K → ℝ),
        ConcaveOn ℝ {l : Fin (K + 1) → ℝ | 0 < l (Fin.last K)} fun l => nrLogF w (nrTauInv l) := by
  have hinv : ∀ θ : (Fin K → ℝ) × ℝ, 0 < θ.2 → nrTauInv (nrTau θ) = θ := by
    intro θ hθ
    have hs := (Real.sqrt_pos.2 hθ).ne'
    refine Prod.ext (funext fun i => ?_) ?_
    · simp only [nrTauInv, nrTau, Fin.snoc_castSucc, Fin.snoc_last]
      field_simp
    · simp only [nrTauInv, nrTau, Fin.snoc_last]
      rw [div_pow, Real.sq_sqrt hθ.le]
      field_simp
  refine ⟨hinv, ?_, (convex_Ioi (0 : ℝ)).is_linear_preimage (LinearMap.proj (Fin.last K)).isLinear,
    isOpen_lt continuous_const (continuous_apply _), fun l hl => ?_, fun w => ?_⟩
  · ext l
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      simp only [Set.mem_ofPred_eq, nrTau, Fin.snoc_last]
      exact one_div_pos.2 (Real.sqrt_pos.2 hθ)
    · intro hl
      have hl' : 0 < l (Fin.last K) := hl
      refine ⟨nrTauInv l, by simp only [Set.mem_ofPred_eq, nrTauInv]; positivity, ?_⟩
      have hsq : √(1 / l (Fin.last K) ^ 2) = 1 / l (Fin.last K) := by
        rw [one_div, Real.sqrt_inv, Real.sqrt_sq hl'.le, one_div]
      conv_rhs => rw [← Fin.snoc_init_self l]
      simp only [nrTau, nrTauInv, hsq]
      congr 1
      · funext i
        simp only [Fin.init]
        field_simp
      · field_simp
  · have hne := hl.ne'
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) ?_
    · exact (continuous_apply _).continuousAt.div (continuous_apply _).continuousAt hne
    · exact continuousAt_const.div ((continuous_apply _).continuousAt.pow 2) (pow_ne_zero 2 hne)
  · exact (nr_logFt_concave w).congr fun l hl => (eq_7_2_7 w hl).symm

/-- Hayashi, p. 461 and footnote 7: the normal regression `m(w; θ)` is "not necessarily
concave" in `θ = (β', σ²)'`. At `y = 0`, `x = 0` it is `−½log(2π) − ½log σ²`, convex in `σ²`:
midpoint concavity fails between `σ² = 1` and `σ² = 3` (`log 4 > log 3`). -/
theorem example_7_7_not_concave {K : ℕ} :
    ¬ ConcaveOn ℝ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} (nrLogF ((0 : ℝ), (0 : Fin K → ℝ))) := by
  intro h
  have h1 : ((0 : Fin K → ℝ), (1 : ℝ)) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have h3 : ((0 : Fin K → ℝ), (3 : ℝ)) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := by
    simp only [Set.mem_ofPred_eq]; norm_num
  have hc := h.2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [nrLogF, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, dotProduct_zero, sub_zero,
    Real.log_one] at hc
  norm_num at hc
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-! ### Example 7.8: identification and consistency -/

omit mΩ in
/-- The set of `y` at which two normal densities with different parameters agree is finite
unless `σ² = σ₀²` and `x'β = x'β₀` (a nonzero quadratic in `y` vanishes there). -/
theorem nr_section_null {K : ℕ} {θ θ₀ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) (hσ₀ : 0 < θ₀.2)
    (x : Fin K → ℝ) (hxB : ¬ (θ.2 = θ₀.2 ∧ x ⬝ᵥ θ.1 = x ⬝ᵥ θ₀.1)) :
    volume {y : ℝ | nrDens (y, x) θ = nrDens (y, x) θ₀} = 0 := by
  set v := θ.2
  set v₀ := θ₀.2
  set μ := x ⬝ᵥ θ.1
  set μ₀ := x ⬝ᵥ θ₀.1
  set a := -(1 / (2 * v)) + 1 / (2 * v₀)
  set b := μ / v - μ₀ / v₀
  set c := -(1 / 2) * Real.log v + (1 / 2) * Real.log v₀ - μ ^ 2 / (2 * v) + μ₀ ^ 2 / (2 * v₀)
  set q : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c
  have hq0 : q ≠ 0 := by
    by_cases ha : a = 0
    · have hv : v = v₀ := by
        have : 1 / (2 * v₀) = 1 / (2 * v) := by linarith
        field_simp at this
        linarith
      have hμ : μ ≠ μ₀ := fun h => hxB ⟨hv, h⟩
      have hb : b ≠ 0 := by
        simp only [b, hv]
        rw [← sub_div]
        exact div_ne_zero (sub_ne_zero.2 hμ) hσ₀.ne'
      intro hq
      apply hb
      have := congrArg (fun r : Polynomial ℝ => r.coeff 1) hq
      simpa [q] using this
    · intro hq
      apply ha
      have := congrArg (fun r : Polynomial ℝ => r.coeff 2) hq
      simpa [q] using this
  refine measure_mono_null (fun y hy => ?_)
    ((Polynomial.finite_setOfPred_isRoot hq0).measure_zero volume)
  have hl := congrArg Real.log (show nrDens (y, x) θ = nrDens (y, x) θ₀ from hy)
  rw [nr_log_dens _ hσ, nr_log_dens _ hσ₀] at hl
  have e : q.eval y = nrLogF (y, x) θ - nrLogF (y, x) θ₀ := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, nrLogF, a, b, c, μ, μ₀, v, v₀]
    ring
  change q.IsRoot y
  rw [Polynomial.IsRoot.def, e, hl, sub_self]

/-- **Hayashi, Example 7.8** (pp. 465–466), identification: if `E(x_t x_t')` is nonsingular,
the normal regression model satisfies conditional density identification: for `θ ≠ θ₀` in `Θ`,
`f(y_t | x_t; θ) ≠ f(y_t | x_t; θ₀)` with positive probability (if `σ² ≠ σ₀²`, or `β ≠ β₀`
and `x_t'β ≠ x_t'β₀`, the two densities agree only at finitely many `y`). -/
theorem example_7_8_ident {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ × (Fin K → ℝ)} (hW : Measurable W) {μx : Measure (Fin K → ℝ)}
    {θ₀ : (Fin K → ℝ) × ℝ} (hσ₀ : 0 < θ₀.2)
    (hcond : IsCondDensity P W μx volume fun w => nrDens w θ₀)
    (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P) (hdet : (ebasMxx P fun ω => (W ω).2).det ≠ 0)
    {θ : (Fin K → ℝ) × ℝ} (hσ : 0 < θ.2) (hne : θ ≠ θ₀) :
    P {ω | nrDens (W ω) θ ≠ nrDens (W ω) θ₀} ≠ 0 := by
  set E : Set (ℝ × (Fin K → ℝ)) := {w | nrDens w θ = nrDens w θ₀}
  have hE : MeasurableSet E := measurableSet_eq_fun (nr_dens_measurable θ) (nr_dens_measurable θ₀)
  set B : Set (Fin K → ℝ) := {_x | θ.2 = θ₀.2} ∩ {x | x ⬝ᵥ θ.1 = x ⬝ᵥ θ₀.1}
  have hc1 : Continuous fun x : Fin K → ℝ => x ⬝ᵥ θ.1 := continuous_id.dotProduct continuous_const
  have hc0 : Continuous fun x : Fin K → ℝ => x ⬝ᵥ θ₀.1 :=
    continuous_id.dotProduct continuous_const
  have hB : MeasurableSet B :=
    (MeasurableSet.const _).inter (measurableSet_eq_fun hc1.measurable hc0.measurable)
  have hfm : Measurable fun w : ℝ × (Fin K → ℝ) => ENNReal.ofReal (nrDens w θ₀) :=
    ENNReal.measurable_ofReal.comp (nr_dens_measurable θ₀)
  -- `P(W ∈ E) ≤ P(x ∈ B)`
  have hle : P (W ⁻¹' E) ≤ P (W ⁻¹' (Prod.snd ⁻¹' B)) := by
    have h1 := hcond (E.indicator 1) (measurable_one.indicator hE)
    have h2 := hcond ((Prod.snd ⁻¹' B).indicator 1) (measurable_one.indicator (measurable_snd hB))
    rw [← lintegral_indicator_one (hW hE), ← lintegral_indicator_one (hW (measurable_snd hB))]
    have e1 : ∀ S : Set (ℝ × (Fin K → ℝ)), (W ⁻¹' S).indicator (1 : Ω → ℝ≥0∞) =
        fun ω => S.indicator 1 (W ω) := fun S => by
      funext ω
      by_cases h : W ω ∈ S <;> simp [Set.indicator, h]
    rw [e1, e1, h1, h2]
    refine lintegral_mono fun x => ?_
    by_cases hxB : x ∈ B
    · refine lintegral_mono fun y => ?_
      have : (y, x) ∈ Prod.snd ⁻¹' B := hxB
      by_cases hE' : (y, x) ∈ E <;> simp [Set.indicator_of_mem this, hE']
    · have hnull := nr_section_null hσ hσ₀ x (fun h => hxB ⟨h.1, h.2⟩)
      have hae : ∀ᵐ y ∂volume, y ∉ {y : ℝ | nrDens (y, x) θ = nrDens (y, x) θ₀} :=
        measure_eq_zero_iff_ae_notMem.1 hnull
      have h0 : ∫⁻ y, ENNReal.ofReal (nrDens (y, x) θ₀) * E.indicator 1 (y, x) = 0 := by
        rw [← lintegral_zero]
        refine lintegral_congr_ae (hae.mono fun y hy => ?_)
        change ENNReal.ofReal _ * E.indicator 1 (y, x) = 0
        rw [Set.indicator_of_notMem (show (y, x) ∉ E from hy), mul_zero]
      simp only at h0 ⊢
      rw [h0]
      exact zero_le
  intro hP
  have hcompl : {ω | nrDens (W ω) θ ≠ nrDens (W ω) θ₀} = (W ⁻¹' E)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, E]
  rw [hcompl] at hP
  have hPE : P (W ⁻¹' E) = 1 := (prob_compl_eq_zero_iff (hW hE)).1 hP
  have hPB : P (W ⁻¹' (Prod.snd ⁻¹' B)) = 1 :=
    le_antisymm prob_le_one (hPE ▸ hle)
  have hPBc : P (W ⁻¹' (Prod.snd ⁻¹' B))ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hW (measurable_snd hB))).2 hPB
  by_cases hβ : θ.1 = θ₀.1
  · have hv : θ.2 ≠ θ₀.2 := fun hv => hne (Prod.ext hβ hv)
    have hB0 : B = ∅ := by
      ext x
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hv h.1
    rw [hB0, Set.preimage_empty, Set.preimage_empty, measure_empty] at hPB
    exact zero_ne_one hPB
  · refine ebas_measure_ne hx hdet (sub_ne_zero.2 hβ) (measure_mono_null (fun ω hω => ?_) hPBc)
    simp only [Set.mem_ofPred_eq, dotProduct_sub, ne_eq, sub_eq_zero] at hω
    simp only [Set.mem_compl_iff, Set.mem_preimage, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact fun h => hω h.2

/-- **Hayashi, Example 7.8** (p. 466), the moment identity behind condition (b): with
`ε_t = y_t − x_t'β₀` and `E(ε_t x_t) = 0`,
`E[(y_t − x_t'β)²] = E(ε_t²) + (β₀ − β)'E(x_t x_t')(β₀ − β)`. -/
theorem example_7_8_moment {K : ℕ} {P : Measure Ω} {y : Ω → ℝ} {x : Ω → Fin K → ℝ}
    {β₀ : Fin K → ℝ} (hε : MemLp (fun ω => y ω - x ω ⬝ᵥ β₀) 2 P)
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P)
    (horth : ∀ i, ∫ ω, (y ω - x ω ⬝ᵥ β₀) * x ω i ∂P = 0) (β : Fin K → ℝ) :
    ∫ ω, (y ω - x ω ⬝ᵥ β) ^ 2 ∂P =
      ∫ ω, (y ω - x ω ⬝ᵥ β₀) ^ 2 ∂P + (β₀ - β) ⬝ᵥ (ebasMxx P x *ᵥ (β₀ - β)) := by
  set d := β₀ - β
  have hd := ebas_memLp_dot hx d
  have hcross : ∫ ω, (y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d) ∂P = 0 := by
    have hi : ∀ i, Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) * x ω i * d i) P := fun i =>
      (hε.integrable_mul (hx i)).mul_const (d i)
    have e : (fun ω => (y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d)) =
        fun ω => ∑ i, (y ω - x ω ⬝ᵥ β₀) * x ω i * d i := by
      funext ω
      simp only [dotProduct, Finset.mul_sum, mul_assoc]
    rw [e, integral_finsetSum _ fun i _ => hi i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, horth i, zero_mul]
  have e : (fun ω => (y ω - x ω ⬝ᵥ β) ^ 2) = fun ω =>
      (y ω - x ω ⬝ᵥ β₀) ^ 2 + 2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d)) + (x ω ⬝ᵥ d) ^ 2 := by
    funext ω
    simp only [d, dotProduct_sub]
    ring
  have i1 : Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) ^ 2) P := hε.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d))) P :=
    (hε.integrable_mul hd).const_mul 2
  have i3 : Integrable (fun ω => (x ω ⬝ᵥ d) ^ 2) P := hd.integrable_sq
  have i12 : Integrable (fun ω => (y ω - x ω ⬝ᵥ β₀) ^ 2 +
      2 * ((y ω - x ω ⬝ᵥ β₀) * (x ω ⬝ᵥ d))) P := i1.add i2
  rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross,
    ebas_quad hx d]
  ring

/-- Hayashi, Example 7.8, condition (b) of Proposition 7.6 (p. 466): if `y_t` and `x_t` have
finite second moments, `E|log f(y_t | x_t; θ)| < ∞` for every `θ`. -/
theorem example_7_8_integrable {K : ℕ} {P : Measure Ω} {W : Ω → ℝ × (Fin K → ℝ)}
    (hy : MemLp (fun ω => (W ω).1) 2 P) (hx : ∀ i, MemLp (fun ω => (W ω).2 i) 2 P)
    [IsFiniteMeasure P] (θ : (Fin K → ℝ) × ℝ) :
    Integrable (fun ω => nrLogF (W ω) θ) P := by
  have hr : MemLp (fun ω => (W ω).1 - (W ω).2 ⬝ᵥ θ.1) 2 P :=
    hy.sub (ebas_memLp_dot hx θ.1)
  exact (integrable_const _).sub (hr.integrable_sq.div_const _)

/-- **Hayashi, Example 7.8** (p. 466): "the conditional ML estimator of the linear regression
model with normal errors (derived under the i.i.d. assumption for `{y_t, x_t}`) is consistent
if `{y_t, x_t}` is ergodic stationary and `E(x_t x_t')` is nonsingular" (with `E(y_t²)`,
`E‖x_t‖² < ∞`). The estimator is computed in Example 7.7's parameters `λ = (δ', γ)'`: every
maximiser `λ̂` of the concave reparameterised objective gives `θ̂ = τ⁻¹(λ̂)`, which maximises the
original objective, and `θ̂ →p θ₀` (F6's `prop_7_4_reparam`, with `example_7_7`, the KL
inequality `eq_7_2_12` and `example_7_8_ident`). -/
theorem example_7_8 {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → ℝ × (Fin K → ℝ)} (hW : ∀ t, Measurable (W t))
    (hst : IsStrictlyStationary P W) (herg : IsErgodicProc P W) {μx : Measure (Fin K → ℝ)}
    {θ₀ : (Fin K → ℝ) × ℝ} (hσ₀ : 0 < θ₀.2)
    (hcond : IsCondDensity P (W 0) μx volume fun w => nrDens w θ₀)
    (hy : MemLp (fun ω => (W 0 ω).1) 2 P) (hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P)
    (hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0) {lh : ℕ → Ω → (Fin (K + 1) → ℝ)}
    (hlh : ∀ n ω, (∃ l ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2},
        IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
          (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) l) →
      lh n ω ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} ∧
        IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
          (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) (lh n ω)) :
    (∀ n ω, lh n ω ∈ nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} →
      IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
        (nrTau '' {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) (lh n ω) →
      nrTauInv (lh n ω) ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} ∧
        IsMaxOn (mObjective nrLogF W n ω) {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} (nrTauInv (lh n ω))) ∧
    TendstoInMeasure P (fun n ω => nrTauInv (lh n ω)) atTop (fun _ => θ₀) := by
  obtain ⟨hinv, himg, hΛc, hΛo, hcont, hcv⟩ := example_7_7 (K := K)
  have hθ₀ : θ₀ ∈ {θ : (Fin K → ℝ) × ℝ | 0 < θ.2} := hσ₀
  refine prop_7_4_reparam (Θ := {θ : (Fin K → ℝ) × ℝ | 0 < θ.2}) hW hst herg nrTau nrTauInv
    hinv hθ₀ ?_ (himg ▸ hΛc) ?_
    (himg ▸ hcv) (fun l _ => (nr_logF_measurable _)) ?_
    (fun l _ => example_7_8_integrable hy hx _) hlh
  · have : 0 < nrTau θ₀ (Fin.last K) := by
      have h := himg ▸ Set.mem_image_of_mem nrTau hθ₀
      exact h
    exact hcont _ this
  · rw [himg, hΛo.interior_eq]
    exact himg ▸ Set.mem_image_of_mem nrTau hθ₀
  · rintro l ⟨θ, hθ, rfl⟩ hne
    have hθ' : 0 < θ.2 := hθ
    have hne' : θ ≠ θ₀ := fun h => hne (h ▸ rfl)
    rw [hinv θ hθ', hinv θ₀ hσ₀]
    have hpos : ∀ θ' : (Fin K → ℝ) × ℝ, 0 < θ'.2 →
        ∀ w : ℝ × (Fin K → ℝ), 0 < (fun θ w => nrDens w θ) θ' w :=
      fun θ' h w => nr_dens_pos w h
    have hint : ∀ θ' : (Fin K → ℝ) × ℝ, 0 < θ'.2 →
        Integrable (fun ω => Real.log (nrDens (W 0 ω) θ')) P := fun θ' h =>
      (example_7_8_integrable hy hx θ').congr (ae_of_all _ fun ω => (nr_log_dens _ h).symm)
    have key := (eq_7_2_12 (f := fun θ w => nrDens w θ) (hW 0) hcond
      (nr_dens_measurable θ₀) (nr_dens_measurable θ) (hpos θ₀ hσ₀) (hpos θ hθ')
      (fun x => nr_dens_lintegral x hσ₀) (fun x => nr_dens_lintegral x hθ')
      (hint θ₀ hσ₀) (hint θ hθ')).1
      (example_7_8_ident (hW 0) hσ₀ hcond hx hdet hθ' hne')
    simp only [nr_log_dens _ hθ', nr_log_dens _ hσ₀] at key
    exact key

/-- Non-vacuity of Example 7.8: i.i.d. `y_t ~ N(0, 1)` with the intercept `x_t = 1` (`K = 1`)
follow the normal regression model with `θ₀ = (β₀, σ₀²) = (0, 1)`, and all hypotheses of
`example_7_8` hold, so the conditional ML estimator is consistent. -/
theorem example_7_8_instance :
    ∃ (P : Measure (ℕ → ℝ)) (W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧ RandomSample P W ∧
      IsCondDensity P (W 0) (Measure.dirac fun _ => 1) volume
        (fun w => nrDens w ((0 : Fin 1 → ℝ), (1 : ℝ))) ∧
      MemLp (fun ω => (W 0 ω).1) 2 P ∧ (∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P) ∧
      (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 ∧
      ∀ lh : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ),
        (∀ n ω, (∃ l ∈ nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2},
            IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
              (nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2}) l) →
          lh n ω ∈ nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2} ∧
            IsMaxOn (mObjective (fun w l => nrLogF w (nrTauInv l)) W n ω)
              (nrTau '' {θ : (Fin 1 → ℝ) × ℝ | 0 < θ.2}) (lh n ω)) →
        TendstoInMeasure P (fun n ω => nrTauInv (lh n ω)) atTop
          (fun _ => ((0 : Fin 1 → ℝ), (1 : ℝ))) := by
  obtain ⟨hrs, hsf⟩ := randomSample_coord (gaussianReal 0 1)
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  have hg : Measurable fun b : ℝ => (b, (fun _ => 1 : Fin 1 → ℝ)) :=
    measurable_id.prodMk measurable_const
  set W : ℕ → (ℕ → ℝ) → ℝ × (Fin 1 → ℝ) := fun t ω => (ω t, fun _ => 1)
  have hW : RandomSample P W := hrs.comp hg
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = gaussianReal 0 1 := (hsf 0).map_eq
  have hcond : IsCondDensity P (W 0) (Measure.dirac fun _ => 1) volume
      (fun w => nrDens w ((0 : Fin 1 → ℝ), (1 : ℝ))) := by
    intro g hgm
    have hc : Measurable fun b : ℝ => g (b, fun _ => 1) := hgm.comp hg
    rw [show (∫⁻ ω, g (W 0 ω) ∂P) = ∫⁻ b, g (b, fun _ => 1) ∂(P.map fun ω => ω 0) from
      (lintegral_map hc (measurable_pi_apply 0)).symm, hmap,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hc, lintegral_dirac]
    simp only [nrDens, dotProduct_zero, Real.toNNReal_one, gaussianPDF, Pi.mul_apply]
  have hx : ∀ i, MemLp (fun ω => (W 0 ω).2 i) 2 P := fun i => memLp_const 1
  have hy : MemLp (fun ω => (W 0 ω).1) 2 P := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap] at h
    exact (memLp_map_measure_iff (by rw [hmap]; exact aestronglyMeasurable_id)
      (measurable_pi_apply 0).aemeasurable).1 h
  have hdet : (ebasMxx P fun ω => (W 0 ω).2).det ≠ 0 := by
    rw [Matrix.det_unique]
    simp only [ebasMxx, W, of_apply, mul_one, integral_const, probReal_univ, smul_eq_mul]
    norm_num
  refine ⟨P, W, inferInstance, hW, hcond, hy, hx, hdet, fun lh hlh => ?_⟩
  obtain ⟨hst, herg⟩ := erg_randomSample hW
  exact (example_7_8 hW.measurable hst herg (by norm_num) hcond hy hx hdet hlh).2

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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


/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating the mean of a normal distribution (Hayashi, Example 7.1, pp. 449–450)

The data `w_1, …, w_n` are i.i.d. `N(μ, σ²)`, `θ = (μ, σ²)`, `Θ = ℝ × ℝ₊₊`.

* `eq_7_1_8` ((7.1.8)): `(1/n) Σ log f(w_t; μ, σ²) = −½log(2π) − ½log(σ²) − (1/n)Σ(w_t − μ)²/(2σ²)`,
  with `f` Mathlib's `gaussianPDFReal`.
* `example_7_1_ml`: the ML estimator of `(μ₀, σ₀²)` is `(w̄, (1/n)Σ(w_t − w̄)²)`, the unique
  maximiser of the average log likelihood (when the data are not all equal).
* `example_7_1_gmm`: the GMM estimator from `E(w_t − μ₀) = 0` ((7.1.7) with `μ(θ) = μ`, any
  weight `Ŵ > 0`) is the sample mean `w̄`, the unique maximiser of F6's `gmmObjective`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory ProbabilityTheory Finset Econometrics.ExtremumEstimators
open Hayashi.FiniteSampleOLS
open scoped NNReal

variable {Ω : Type*}

/-- The sample mean `w̄ = (1/n) Σ_{t<n} w_t`. -/
noncomputable def nmMean (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, W t ω

/-- The sum of squared deviations `Σ_{t<n} (w_t − w̄)²`. -/
noncomputable def nmSS (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, (W t ω - nmMean W n ω) ^ 2

/-- The normal log density `log f(w; μ, σ²)`, `θ = (μ, σ²)`. -/
noncomputable def nmLogF (w : ℝ) (θ : ℝ × ℝ) : ℝ :=
  Real.log (gaussianPDFReal θ.1 (Real.toNNReal θ.2) w)

/-- The log density of `N(μ, σ²)`: `−½log(2π) − ½log σ² − (w − μ)²/(2σ²)`. -/
theorem nm_logF_eq (w : ℝ) {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    nmLogF w θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (w - θ.1) ^ 2 / (2 * θ.2) := by
  have hv : ((Real.toNNReal θ.2 : ℝ≥0) : ℝ) = θ.2 := Real.coe_toNNReal _ hσ.le
  have h2 : (0 : ℝ) < 2 * Real.pi * θ.2 := by positivity
  rw [nmLogF, gaussianPDFReal, hv, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2).ne')
    (Real.exp_pos _).ne', Real.log_inv, Real.log_exp, Real.log_sqrt h2.le,
    Real.log_mul (by positivity) hσ.ne']
  ring

/-- **Hayashi, (7.1.8)**, p. 449: the average log likelihood of `(w_1, …, w_n)` is
`−½log(2π) − ½log(σ²) − (1/n) Σ (w_t − μ)²/(2σ²)`. -/
theorem eq_7_1_8 (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) {θ : ℝ × ℝ} (hσ : 0 < θ.2) :
    mObjective nmLogF W n ω θ = -(1 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log θ.2 -
      (n : ℝ)⁻¹ * ∑ t ∈ range n, (W t ω - θ.1) ^ 2 / (2 * θ.2) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mObjective, nm_logF_eq _ hσ, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- The variance decomposition `Σ(w_t − μ)² = Σ(w_t − w̄)² + n(w̄ − μ)²`. -/
theorem nm_ss_decomp (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) (μ : ℝ) :
    ∑ t ∈ range n, (W t ω - μ) ^ 2 = nmSS W n ω + n * (nmMean W n ω - μ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum : ∑ t ∈ range n, W t ω = n * nmMean W n ω := by
    simp only [nmMean]
    field_simp
  simp only [nmSS, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const,
    card_range, nsmul_eq_mul]
  simp only [mul_assoc, ← mul_sum, hsum]
  ring

/-- **Hayashi, Example 7.1** (p. 450), ML: "the ML estimator of `μ₀` is the sample mean"; with
`Θ = ℝ × ℝ₊₊`, `n ≥ 1` and `S = Σ(w_t − w̄)² > 0`, `(w̄, S/n)` is the unique maximiser of the
average log likelihood (7.1.8) (Hayashi Ch 1's `ml_conc_max` for the variance). -/
theorem example_7_1_ml (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) (hS : 0 < nmSS W n ω) :
    IsMaxOn (mObjective nmLogF W n ω) {θ : ℝ × ℝ | 0 < θ.2}
        (nmMean W n ω, nmSS W n ω / n) ∧
      ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ =
        mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) →
        θ = (nmMean W n ω, nmSS W n ω / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ =
      (n : ℝ)⁻¹ * concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 := by
    intro θ hθ
    rw [eq_7_1_8 W hn ω hθ, ← sum_div, nm_ss_decomp W hn ω θ.1, concLogLik]
    field_simp
  have hv : 0 < nmSS W n ω / n := div_pos hS hn'
  have hQ0 : mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) =
      (n : ℝ)⁻¹ * concLogLik n (nmSS W n ω) (nmSS W n ω / n) := by
    rw [hQ _ hv]
    simp
  have hmax : ∀ θ : ℝ × ℝ, 0 < θ.2 → mObjective nmLogF W n ω θ ≤
      mObjective nmLogF W n ω (nmMean W n ω, nmSS W n ω / n) := by
    intro θ hθ
    rw [hQ θ hθ, hQ0]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hn'.le)
    calc concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2
        ≤ concLogLik n (nmSS W n ω) θ.2 := by
          simp only [concLogLik]
          have : 0 ≤ n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) := by positivity
          rw [add_div]
          linarith
      _ ≤ concLogLik n (nmSS W n ω) (nmSS W n ω / n) := (ml_conc_max hn' hS hθ).1
  refine ⟨fun θ hθ => hmax θ hθ, fun θ hθ he => ?_⟩
  rw [hQ θ hθ, hQ0] at he
  have he' := mul_left_cancel₀ (inv_ne_zero hn'.ne') he
  have h1 : concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 ≤
      concLogLik n (nmSS W n ω) θ.2 := by
    simp only [concLogLik]
    have : 0 ≤ n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) := by positivity
    rw [add_div]
    linarith
  have h2 := (ml_conc_max hn' hS hθ).1
  have hc : concLogLik n (nmSS W n ω) θ.2 = concLogLik n (nmSS W n ω) (nmSS W n ω / n) := by
    linarith
  have hσ := (ml_conc_max hn' hS hθ).2 hc
  have hμ : (nmMean W n ω - θ.1) ^ 2 = 0 := by
    have : concLogLik n (nmSS W n ω + n * (nmMean W n ω - θ.1) ^ 2) θ.2 =
        concLogLik n (nmSS W n ω) θ.2 := by linarith
    simp only [concLogLik, add_div] at this
    have h3 : n * (nmMean W n ω - θ.1) ^ 2 / (2 * θ.2) = 0 := by linarith
    rcases div_eq_zero_iff.1 h3 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hn'.ne'
    · exact absurd h (by positivity)
  exact Prod.ext (by nlinarith [sq_nonneg (nmMean W n ω - θ.1)]) hσ

/-- Hayashi, (7.1.7), p. 449: the moment function `g(w; μ) = w − μ` for the mean. -/
def nmG (w : ℝ) (μ : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => w - μ 0

/-- **Hayashi, Example 7.1** (p. 450), GMM: with the moment function `g(w; μ) = w − μ`
(`E(w_t − μ₀) = 0`, (7.1.7)) and any weight `Ŵ > 0`, the GMM objective `−½ Ŵ (w̄ − μ)²` is
uniquely maximised at the sample mean `w̄`. -/
theorem example_7_1_gmm (W : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (Wh : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ) (hW : 0 < Wh n ω 0 0) :
    IsMaxOn (gmmObjective W nmG Wh n ω) Set.univ
        (fun _ => nmMean W n ω) ∧
      ∀ μ : Fin 1 → ℝ, gmmObjective W nmG Wh n ω μ =
        gmmObjective W nmG Wh n ω (fun _ => nmMean W n ω) →
        μ = fun _ => nmMean W n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hQ : ∀ μ : Fin 1 → ℝ, gmmObjective W nmG Wh n ω μ =
      -(1 / 2) * Wh n ω 0 0 * (nmMean W n ω - μ 0) ^ 2 := by
    intro μ
    simp only [gmmObjective, nmG, Miao.StructuralEstimation.gm_quadForm,
      Miao.StructuralEstimation.gm_sampleMoment, Fin.sum_univ_one, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, nmMean]
    field_simp
  refine ⟨fun μ _ => ?_, fun μ he => ?_⟩
  · simp only [Set.mem_ofPred_eq, hQ, sub_self]
    nlinarith [sq_nonneg (nmMean W n ω - μ 0)]
  · rw [hQ, hQ, sub_self] at he
    have h : (nmMean W n ω - μ 0) ^ 2 = 0 := by
      have : Wh n ω 0 0 * (nmMean W n ω - μ 0) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hW.ne'
    funext i
    rw [Subsingleton.elim i 0]
    nlinarith [sq_nonneg (nmMean W n ω - μ 0)]

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Numerical optimization (Hayashi §7.5, pp. 497–500)

Newton–Raphson for M-estimators and Gauss–Newton for GMM, as algebraic facts about the quadratic
approximations the algorithms maximise, plus a local convergence theorem for Newton–Raphson.

* `noptQuad`, `noptNR`, `eq_7_5_3` ((7.5.1)–(7.5.3)): for a symmetric nonsingular `H`, the
  quadratic `Qₙ(θ̂_j) + s'(θ − θ̂_j) + ½(θ − θ̂_j)'H(θ − θ̂_j)` equals its value at
  `θ̂_{j+1} = θ̂_j − H⁻¹s` plus `½(θ − θ̂_{j+1})'H(θ − θ̂_{j+1})`; so `θ̂_{j+1}` maximises it when
  `H` is negative semidefinite (`eq_7_5_3_max`), uniquely when negative definite.
* `nopt_nr_gain` (Review Question 7.5.1): the predicted increase is `−½Δ'HΔ`,
  `Δ = θ̂_{j+1} − θ̂_j`; `nopt_concave_nsd`: a concave `Qₙ` has `v'Hv ≤ 0`.
* `eq_7_5_4` ((7.5.4)–(7.5.5)): `gₙ(θ̂_j) + Gₙ(θ̂_j)(θ − θ̂_j) = v_j − G_jθ`.
* `eq_7_5_6`: `(G_j'ŴG_j)⁻¹G_j'Ŵv_j` maximises `−½(v_j − G_jθ)'Ŵ(v_j − G_jθ)` (symmetric positive
  semidefinite `Ŵ`, `G_j'ŴG_j` nonsingular), by completing the square.
* `eq_7_5_7`: the Gauss–Newton step is `θ̂_j − [−G'ŴG]⁻¹[−G'Ŵgₙ(θ̂_j)]`.
* `nopt_gn_eq_nr` (p. 499): if `gₙ(θ) = a + Bθ` is linear, the gradient of
  `−½gₙ'Ŵgₙ` is `−B'Ŵgₙ(θ)`, its Hessian is `−B'ŴB` (`nopt_gmm_grad`, `nopt_gmm_hess`), and the
  Gauss–Newton step coincides with the Newton–Raphson step.
* `eq_7_5_9`, `eq_7_5_10` ((7.5.8)–(7.5.10)): equations nonlinear in parameters only.
* `nopt_gn_nls` (Review Question 7.5.2, (7.5.11)–(7.5.12)): Gauss–Newton for NLS is OLS on the
  linearised model (Hayashi Ch 1's `eq_1_2_1`).
* `nopt_newton_step`, `nopt_newton_converges`: local quadratic convergence of Newton's method
  for the first-order conditions `sₙ(θ) = 0` (Lipschitz Hessian, bounded inverse), in any real
  Banach space; non-vacuity `nopt_newton_instance`.

Departure: Hayashi states no convergence result ("the algorithm often converges quickly"); the
convergence theorem is an addition, for a root of the score.
-/

namespace Hayashi.ExtremumEstimators

open Matrix Filter Topology Hayashi.FiniteSampleOLS

variable {p K : ℕ}

/-! ### Newton–Raphson -/

/-- Hayashi, (7.5.1), p. 497: the second-order approximation of `Qₙ` around `θ̂_j`,
`Qₙ(θ̂_j) + sₙ(θ̂_j)'(θ − θ̂_j) + ½(θ − θ̂_j)'Hₙ(θ̂_j)(θ − θ̂_j)`. -/
noncomputable def noptQuad (Q : ℝ) (s : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ)
    (θj θ : Fin p → ℝ) : ℝ :=
  Q + s ⬝ᵥ (θ - θj) + (1 / 2) * ((θ - θj) ⬝ᵥ (H *ᵥ (θ - θj)))

/-- Hayashi, (7.5.3), p. 498: the Newton–Raphson step `θ̂_{j+1} = θ̂_j − [Hₙ(θ̂_j)]⁻¹sₙ(θ̂_j)`. -/
noncomputable def noptNR (s : Fin p → ℝ) (H : Matrix (Fin p) (Fin p) ℝ) (θj : Fin p → ℝ) :
    Fin p → ℝ :=
  θj - H⁻¹ *ᵥ s

/-- For symmetric `H`, `u'Hv = v'Hu`. -/
theorem nopt_symm {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : Hᵀ = H) (u v : m → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]

/-- Expanding a quadratic form: `(u − D)'H(u − D) = u'Hu − 2D'Hu + D'HD` for symmetric `H`. -/
theorem nopt_expand {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : Hᵀ = H) (u D : m → ℝ) :
    (u - D) ⬝ᵥ (H *ᵥ (u - D)) = u ⬝ᵥ (H *ᵥ u) - 2 * (D ⬝ᵥ (H *ᵥ u)) + D ⬝ᵥ (H *ᵥ D) := by
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, nopt_symm hH u D]
  ring

/-- **Hayashi, (7.5.1)–(7.5.3)**, pp. 497–498: completing the square. For symmetric nonsingular
`H`, the quadratic approximation (7.5.1) equals its value at the Newton–Raphson point
`θ̂_{j+1}` plus `½(θ − θ̂_{j+1})'H(θ − θ̂_{j+1})`. -/
theorem eq_7_5_3 (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : Hᵀ = H)
    (hdet : H.det ≠ 0) (θj θ : Fin p → ℝ) :
    noptQuad Q s H θj θ = noptQuad Q s H θj (noptNR s H θj) +
      (1 / 2) * ((θ - noptNR s H θj) ⬝ᵥ (H *ᵥ (θ - noptNR s H θj))) := by
  set D := noptNR s H θj - θj with hD
  set u := θ - θj with hu
  have hs : s = -(H *ᵥ D) := by
    simp only [D, noptNR, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, neg_neg]
  have h1 : θ - noptNR s H θj = u - D := by simp only [u, D]; abel
  have e1 := nopt_expand hH u D
  have e2 : s ⬝ᵥ u = -(D ⬝ᵥ (H *ᵥ u)) := by
    rw [hs, neg_dotProduct, dotProduct_comm, nopt_symm hH]
  have e3 : s ⬝ᵥ D = -(D ⬝ᵥ (H *ᵥ D)) := by
    rw [hs, neg_dotProduct, dotProduct_comm]
  simp only [noptQuad]
  rw [← hu, h1, ← hD, e1, e2, e3]
  ring

/-- Hayashi, p. 498: if `H` is negative semidefinite, the Newton–Raphson point maximises the
quadratic approximation (7.5.1); if `H` is negative definite, it is the unique maximiser. -/
theorem eq_7_5_3_max (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hH : Hᵀ = H)
    (hdet : H.det ≠ 0) (θj : Fin p → ℝ) (hnsd : ∀ v, v ⬝ᵥ (H *ᵥ v) ≤ 0) :
    IsMaxOn (noptQuad Q s H θj) Set.univ (noptNR s H θj) ∧
      ((∀ v, v ≠ 0 → v ⬝ᵥ (H *ᵥ v) < 0) →
        ∀ θ, noptQuad Q s H θj θ = noptQuad Q s H θj (noptNR s H θj) → θ = noptNR s H θj) := by
  refine ⟨fun θ _ => ?_, fun hnd θ he => ?_⟩
  · rw [Set.mem_ofPred_eq, eq_7_5_3 Q s hH hdet θj θ]
    linarith [hnsd (θ - noptNR s H θj)]
  · rw [eq_7_5_3 Q s hH hdet θj θ] at he
    by_contra hne
    have := hnd _ (sub_ne_zero.2 hne)
    linarith

/-- Hayashi, Review Question 7.5.1 (p. 500), the hint: with the Newton–Raphson step
`Δ = θ̂_{j+1} − θ̂_j`, the predicted change `s'Δ + ½Δ'HΔ` equals `−½Δ'HΔ`, which is `≥ 0` when
`H` is negative semidefinite. -/
theorem nopt_nr_gain (Q : ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ}
    (hdet : H.det ≠ 0) (θj : Fin p → ℝ) :
    noptQuad Q s H θj (noptNR s H θj) - Q =
      -(1 / 2) * ((noptNR s H θj - θj) ⬝ᵥ (H *ᵥ (noptNR s H θj - θj))) := by
  set D := noptNR s H θj - θj with hD
  have hs : s = -(H *ᵥ D) := by
    simp only [D, noptNR, sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, neg_neg]
  have e3 : s ⬝ᵥ D = -(D ⬝ᵥ (H *ᵥ D)) := by
    rw [hs, neg_dotProduct, dotProduct_comm]
  simp only [noptQuad]
  rw [← hD, e3]
  ring

/-- Hayashi, Review Question 7.5.1: if `Qₙ` is concave, its Hessian is negative semidefinite: for
every direction `v`, if the second derivative of `t ↦ Qₙ(θ + tv)` at `0` is `v'Hv`, then
`v'Hv ≤ 0` (a concave function of one variable has an antitone derivative). -/
theorem nopt_concave_nsd {Qn : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ Qn)
    (θ v : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ}
    (hd : Differentiable ℝ fun t : ℝ => Qn (θ + t • v))
    (h2 : HasDerivAt (deriv fun t : ℝ => Qn (θ + t • v)) (v ⬝ᵥ (H *ᵥ v)) 0) :
    v ⬝ᵥ (H *ᵥ v) ≤ 0 := by
  have hg : ConcaveOn ℝ Set.univ fun t : ℝ => Qn (θ + t • v) := by
    refine ⟨convex_univ, fun u _ w _ a b ha hb hab => ?_⟩
    have h1 := hc.2 (Set.mem_univ (θ + u • v)) (Set.mem_univ (θ + w • v)) ha hb hab
    have e : a • (θ + u • v) + b • (θ + w • v) = θ + (a • u + b • w) • v := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, smul_smul, smul_smul,
        ← add_smul]
      rfl
    rw [e] at h1
    exact h1
  have ha : Antitone (deriv fun t : ℝ => Qn (θ + t • v)) := by
    have := hg.antitoneOn_deriv fun t _ => hd t
    exact fun a b hab => this (Set.mem_univ a) (Set.mem_univ b) hab
  rw [← h2.deriv]
  exact ha.deriv_nonpos

/-! ### Gauss–Newton -/

/-- **Hayashi, (7.5.4)–(7.5.5)**, p. 498: the linearisation of `gₙ` around `θ̂_j` is
`gₙ(θ̂_j) + Gₙ(θ̂_j)(θ − θ̂_j) = v_j − G_jθ` with `v_j = gₙ(θ̂_j) − Gₙ(θ̂_j)θ̂_j`,
`G_j = −Gₙ(θ̂_j)`. -/
theorem eq_7_5_4 (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ) (θj θ : Fin p → ℝ) :
    g + G *ᵥ (θ - θj) = (g - G *ᵥ θj) - (-G) *ᵥ θ := by
  rw [mulVec_sub, neg_mulVec]
  abel

/-- **Hayashi, (7.5.6)**, p. 498: for symmetric positive semidefinite `Ŵ` with `G_j'ŴG_j`
nonsingular, completing the square:
`(v − G_jθ)'Ŵ(v − G_jθ) = (v − G_jθ*)'Ŵ(v − G_jθ*) + (θ − θ*)'G_j'ŴG_j(θ − θ*)`,
`θ* = (G_j'ŴG_j)⁻¹G_j'Ŵv`; hence `θ*` (the linear GMM estimator) maximises
`−½(v − G_jθ)'Ŵ(v − G_jθ)`. -/
theorem eq_7_5_6 (v : Fin K → ℝ) (Gj : Matrix (Fin K) (Fin p) ℝ) {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : Wᵀ = W) (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) (hdet : (Gjᵀ * W * Gj).det ≠ 0)
    (θ : Fin p → ℝ) :
    (v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)) =
        (v - Gj *ᵥ ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v)))) ⬝ᵥ
          (W *ᵥ (v - Gj *ᵥ ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))))) +
        (θ - (Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))) ⬝ᵥ
          ((Gjᵀ * W * Gj) *ᵥ (θ - (Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v)))) ∧
      IsMaxOn (fun θ => -(1 / 2) * ((v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)))) Set.univ
        ((Gjᵀ * W * Gj)⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))) := by
  set A := Gjᵀ * W * Gj
  set θs := A⁻¹ *ᵥ (Gjᵀ *ᵥ (W *ᵥ v))
  have hfoc : A *ᵥ θs = Gjᵀ *ᵥ (W *ᵥ v) := by
    simp only [θs, mulVec_mulVec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul]
  have hA : ∀ d : Fin p → ℝ, d ⬝ᵥ (A *ᵥ d) = (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (Gj *ᵥ d)) := fun d => by
    simp only [A, ← mulVec_mulVec, dotProduct_mulVec _ Gjᵀ, vecMul_transpose]
  have hcross : ∀ d : Fin p → ℝ,
      (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) = 0 := fun d => by
    have e1 : (Gj *ᵥ d) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) = d ⬝ᵥ (Gjᵀ *ᵥ (W *ᵥ (v - Gj *ᵥ θs))) := by
      rw [dotProduct_mulVec d Gjᵀ, vecMul_transpose]
    rw [e1, mulVec_sub, mulVec_sub, ← hfoc]
    simp only [A, mulVec_mulVec, Matrix.mul_assoc, sub_self, dotProduct_zero]
  have hsq : ∀ θ, (v - Gj *ᵥ θ) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θ)) =
      (v - Gj *ᵥ θs) ⬝ᵥ (W *ᵥ (v - Gj *ᵥ θs)) + (θ - θs) ⬝ᵥ (A *ᵥ (θ - θs)) := by
    intro θ
    have e : v - Gj *ᵥ θ = (v - Gj *ᵥ θs) - Gj *ᵥ (θ - θs) := by
      rw [mulVec_sub]
      abel
    rw [e, nopt_expand hW, hcross, hA]
    ring
  refine ⟨hsq θ, fun θ _ => ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [hsq θ]
  have := hpsd (Gj *ᵥ (θ - θs))
  rw [← hA] at this
  nlinarith

/-- **Hayashi, (7.5.7)**, p. 499: substituting (7.5.5) into (7.5.6), the Gauss–Newton step is
`θ̂_{j+1} = θ̂_j − [−G'ŴG]⁻¹[−G'Ŵgₙ(θ̂_j)]` with `G = Gₙ(θ̂_j)`. -/
theorem eq_7_5_7 (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (hdet : (Gᵀ * W * G).det ≠ 0) (θj : Fin p → ℝ) :
    ((-G)ᵀ * W * (-G))⁻¹ *ᵥ ((-G)ᵀ *ᵥ (W *ᵥ (g - G *ᵥ θj))) =
      θj - (-(Gᵀ * W * G))⁻¹ *ᵥ (-(Gᵀ *ᵥ (W *ᵥ g))) := by
  have hu : IsUnit (Gᵀ * W * G).det := isUnit_iff_ne_zero.2 hdet
  have e1 : (-G)ᵀ * W * (-G) = Gᵀ * W * G := by
    simp [transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  have e2 : (-(Gᵀ * W * G))⁻¹ = -(Gᵀ * W * G)⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hu])
  have hθ : (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ θj))) = θj := by
    calc (Gᵀ * W * G)⁻¹ *ᵥ (Gᵀ *ᵥ (W *ᵥ (G *ᵥ θj)))
        = ((Gᵀ * W * G)⁻¹ * (Gᵀ * W * G)) *ᵥ θj := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = θj := by rw [nonsing_inv_mul _ hu, one_mulVec]
  rw [e1, e2, transpose_neg, neg_mulVec, mulVec_neg, neg_mulVec, mulVec_neg, mulVec_sub,
    mulVec_sub, mulVec_sub, hθ]
  abel

/-- `(B'z)'h = (Bh)'z`. -/
theorem nopt_transpose {m : Type*} [Fintype m] (B : Matrix m (Fin p) ℝ) (z : m → ℝ)
    (h : Fin p → ℝ) : (Bᵀ *ᵥ z) ⬝ᵥ h = (B *ᵥ h) ⬝ᵥ z := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose]

/-- The gradient of the GMM objective with linear moments: along `h`, the derivative of
`θ ↦ −½(a + Bθ)'Ŵ(a + Bθ)` (symmetric `Ŵ`) is `(−B'Ŵ(a + Bθ))'h`. -/
theorem nopt_gmm_grad (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / 2) * ((a + B *ᵥ (θ + t • h)) ⬝ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h)))))
      ((-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ h) 0 := by
  set u := a + B *ᵥ θ
  set c := B *ᵥ h
  have e : (fun t : ℝ => -(1 / 2) * ((a + B *ᵥ (θ + t • h)) ⬝ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) =
      fun t => -(1 / 2) * (u ⬝ᵥ (W *ᵥ u)) - t * (c ⬝ᵥ (W *ᵥ u)) -
        (1 / 2) * t ^ 2 * (c ⬝ᵥ (W *ᵥ c)) := by
    funext t
    have : a + B *ᵥ (θ + t • h) = u + t • c := by
      simp only [u, c, mulVec_add, mulVec_smul]
      abel
    rw [this]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, nopt_symm hW u c]
    ring
  rw [e]
  have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * (u ⬝ᵥ (W *ᵥ u)) - t * (c ⬝ᵥ (W *ᵥ u)) -
      (1 / 2) * t ^ 2 * (c ⬝ᵥ (W *ᵥ c))) (-(c ⬝ᵥ (W *ᵥ u))) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (c ⬝ᵥ (W *ᵥ u))).const_sub
      (-(1 / 2) * (u ⬝ᵥ (W *ᵥ u)))
    have h2 := (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).mul_const
      (c ⬝ᵥ (W *ᵥ c))
    convert h1.sub h2 using 1
    · funext t
      simp
    · simp
  convert hd using 1
  rw [neg_dotProduct, nopt_transpose]

/-- The Hessian of the GMM objective with linear moments: along `h`, the derivative of the
directional gradient `θ ↦ (−B'Ŵ(a + Bθ))'k` is `h'(−B'ŴB)k`. -/
theorem nopt_gmm_hess (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h k : Fin p → ℝ) :
    HasDerivAt (fun t : ℝ => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) ⬝ᵥ k)
      (h ⬝ᵥ ((-(Bᵀ * W * B)) *ᵥ k)) 0 := by
  have e : (fun t : ℝ => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ (θ + t • h))))) ⬝ᵥ k) =
      fun t => (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ k + t * ((-(Bᵀ *ᵥ (W *ᵥ (B *ᵥ h)))) ⬝ᵥ k) := by
    funext t
    simp only [mulVec_add, mulVec_smul, neg_add, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← smul_neg]
    ring
  rw [e]
  have hd := ((hasDerivAt_id (0 : ℝ)).mul_const ((-(Bᵀ *ᵥ (W *ᵥ (B *ᵥ h)))) ⬝ᵥ k)).const_add
    ((-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θ)))) ⬝ᵥ k)
  convert hd using 1
  · simp
  · simp only [one_mul, neg_mulVec, neg_dotProduct, dotProduct_neg]
    rw [nopt_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm h, nopt_transpose,
      nopt_symm hW]

/-- **Hayashi, p. 499**: "if `gₙ` is linear, … the Gauss–Newton algorithm coincides with the
Newton–Raphson algorithm". For `gₙ(θ) = a + Bθ` and symmetric `Ŵ`, the gradient and Hessian of
`−½gₙ'Ŵgₙ` are `−B'Ŵgₙ(θ)` and `−B'ŴB` (`nopt_gmm_grad`, `nopt_gmm_hess`), and the
Newton–Raphson step (7.5.3) equals the Gauss–Newton step (7.5.6) with `v_j = gₙ(θ̂_j) − Bθ̂_j`,
`G_j = −B`. -/
theorem nopt_gn_eq_nr (a : Fin K → ℝ) (B : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (hdet : (Bᵀ * W * B).det ≠ 0) (θj : Fin p → ℝ) :
    noptNR (-(Bᵀ *ᵥ (W *ᵥ (a + B *ᵥ θj)))) (-(Bᵀ * W * B)) θj =
      ((-B)ᵀ * W * (-B))⁻¹ *ᵥ ((-B)ᵀ *ᵥ (W *ᵥ ((a + B *ᵥ θj) - B *ᵥ θj))) := by
  rw [eq_7_5_7 (a + B *ᵥ θj) B W hdet θj]
  rfl

/-- **Hayashi, (7.5.9)**, p. 499: for equations nonlinear in parameters only,
`a(y_t, z_t; θ) = a₀(y_t, z_t) + a₁(y_t, z_t)'α(θ)` ((7.5.8)),
`gₙ(θ) = (1/n)Σ a(y_t, z_t; θ)x_t = (1/n)Σ a₀x_t + [(1/n)Σ x_t a₁']α(θ)`. -/
theorem eq_7_5_9 {n q : ℕ} (x : Fin n → Fin K → ℝ) (a0 : Fin n → ℝ) (a1 : Fin n → Fin q → ℝ)
    (α : Fin q → ℝ) :
    (n : ℝ)⁻¹ • ∑ t, (a0 t + a1 t ⬝ᵥ α) • x t =
      (n : ℝ)⁻¹ • ∑ t, a0 t • x t + ((n : ℝ)⁻¹ • ∑ t, vecMulVec (x t) (a1 t)) *ᵥ α := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mulVec, dotProduct,
    vecMulVec, of_apply, Matrix.smul_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul,
    add_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Hayashi, (7.5.10)**, p. 499: `Gₙ(θ) = [(1/n)Σ x_t a₁']∂α(θ)/∂θ'`: if `α` has derivative
`A` at `θ`, then `θ ↦ c + Mα(θ)` has derivative `M ∘ A` (with `c = (1/n)Σ a₀x_t`,
`M = (1/n)Σ x_t a₁'`). -/
theorem eq_7_5_10 {q : ℕ} (c : Fin K → ℝ) (M : Matrix (Fin K) (Fin q) ℝ)
    {α : (Fin p → ℝ) → Fin q → ℝ} {A : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)} {θ : Fin p → ℝ}
    (hα : HasFDerivAt α A θ) :
    HasFDerivAt (fun θ => c + M *ᵥ α θ)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp A) θ := by
  have hM := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).hasFDerivAt.comp θ hα
  have := hM.const_add c
  simpa using this

/-- **Hayashi, (7.5.11)**, p. 500: the linear approximation of `φ(x_t; θ)` around `θ̂_j`,
`φ(x_t; θ̂_j) + ∇φ'(θ − θ̂_j) = [φ(x_t; θ̂_j) − ∇φ'θ̂_j] + ∇φ'θ`. -/
theorem eq_7_5_11 (φj : ℝ) (dφ θj θ : Fin p → ℝ) :
    φj + dφ ⬝ᵥ (θ - θj) = (φj - dφ ⬝ᵥ θj) + dφ ⬝ᵥ θ := by
  rw [dotProduct_sub]
  ring

/-- **Hayashi, Review Question 7.5.2** ((7.5.12), p. 500): Gauss–Newton for NLS. With `D` the
`n × p` matrix with rows `∂φ(x_t; θ̂_j)/∂θ'` (`D'D` nonsingular) and `r_t = y_t − φ(x_t; θ̂_j)`,
the maximiser of the linearised objective `−(1/n)Σ[r_t − ∇φ_t'(θ − θ̂_j)]²` is
`θ̂_{j+1} = θ̂_j + [(1/n)Σ∇φ_t∇φ_t']⁻¹(1/n)Σ∇φ_t r_t` (OLS of `r` on `D`, Hayashi Ch 1). -/
theorem nopt_gn_nls {n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin p) ℝ) (hD : (Dᵀ * D).det ≠ 0)
    (r : Fin n → ℝ) (θj : Fin p → ℝ) :
    IsMaxOn (fun θ => -(n : ℝ)⁻¹ * ((r - D *ᵥ (θ - θj)) ⬝ᵥ (r - D *ᵥ (θ - θj)))) Set.univ
        (θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r))) ∧
      θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = θj + olsCoef D r := by
  have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ = (n : ℝ) • (Dᵀ * D)⁻¹ :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hn0,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hD), one_smul])
  have heq : ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = olsCoef D r := by
    rw [hinv, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul, olsCoef]
  refine ⟨fun θ _ => ?_, by rw [heq]⟩
  simp only [Set.mem_ofPred_eq]
  rw [heq, add_sub_cancel_left]
  have := (eq_1_2_1 D hD r (θ - θj)).2
  simp only [ssr] at this
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  nlinarith

/-! ### Local convergence of Newton's method -/

/-- One Newton step for the first-order conditions `s(θ) = 0` (`s = sₙ`, the score of `Qₙ`,
`H = Hₙ` its derivative): if `s(r) = 0`, `s` has derivative `H(z)` on the segment `[r, x]`
with `‖H(z) − H(x)‖ ≤ L‖z − x‖` there, and `H⁻¹` is a bounded inverse of `H(x)`, then
`‖x − H(x)⁻¹s(x) − r‖ ≤ ‖H(x)⁻¹‖ L ‖x − r‖²`. -/
theorem nopt_newton_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → E}
    {H : E → E →L[ℝ] E} {r x : E} {L M : ℝ} (hL0 : 0 ≤ L) {Hinv : E →L[ℝ] E}
    (hs : ∀ z ∈ segment ℝ r x, HasFDerivAt s (H z) z)
    (hL : ∀ z ∈ segment ℝ r x, ‖H z - H x‖ ≤ L * ‖z - x‖) (hr : s r = 0)
    (hinv : ∀ v, Hinv (H x v) = v) (hM : ‖Hinv‖ ≤ M) :
    ‖(x - Hinv (s x)) - r‖ ≤ M * L * ‖x - r‖ ^ 2 := by
  set φ : E → E := fun z => s z - H x z
  have hφ : ∀ z ∈ segment ℝ r x, HasFDerivWithinAt φ (H z - H x) (segment ℝ r x) z :=
    fun z hz => ((hs z hz).sub (H x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ r x, ‖H z - H x‖ ≤ L * ‖x - r‖ := by
    intro z hz
    have h1 : ‖z - x‖ ≤ ‖r - x‖ := by
      rw [segment_symm] at hz
      exact norm_sub_le_of_mem_segment hz
    calc ‖H z - H x‖ ≤ L * ‖z - x‖ := hL z hz
      _ ≤ L * ‖x - r‖ := by rw [norm_sub_rev r x] at h1; exact mul_le_mul_of_nonneg_left h1 hL0
  have hmvt := (convex_segment r x).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hbound
    (left_mem_segment ℝ r x) (right_mem_segment ℝ r x)
  have e : x - Hinv (s x) - r = Hinv (H x (x - r) - (s x - s r)) := by
    rw [map_sub, hinv, hr, sub_zero]
    abel
  have e2 : H x (x - r) - (s x - s r) = -(φ x - φ r) := by
    simp only [φ, map_sub]
    abel
  rw [e, e2, map_neg, norm_neg]
  calc ‖Hinv (φ x - φ r)‖ ≤ ‖Hinv‖ * ‖φ x - φ r‖ := Hinv.le_opNorm _
    _ ≤ M * (L * ‖x - r‖ * ‖x - r‖) :=
        mul_le_mul hM hmvt (norm_nonneg _) ((norm_nonneg _).trans hM)
    _ = M * L * ‖x - r‖ ^ 2 := by ring

/-- **Local convergence of Newton–Raphson** (Hayashi, p. 498: "the algorithm often converges
quickly"; proved here for a root `r` of the score). Let `s(r) = 0`, let `s` have derivative
`H(z)` on the closed ball `B(r, δ)` with `H` `L`-Lipschitz there, and let the iterates
`x_{k+1} = x_k − H(x_k)⁻¹s(x_k)` use inverses bounded by `M` with `MLδ ≤ ½`. If `x₀ ∈ B(r, δ)`,
then `‖x_k − r‖ ≤ (½)^k δ`, the convergence is quadratic,
`‖x_{k+1} − r‖ ≤ ML‖x_k − r‖²`, and `x_k → r`. -/
theorem nopt_newton_converges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → E} {H : E → E →L[ℝ] E} {r : E} {δ L M : ℝ} (hL0 : 0 ≤ L) (hM0 : 0 ≤ M)
    (hs : ∀ z ∈ Metric.closedBall r δ, HasFDerivAt s (H z) z)
    (hL : ∀ z ∈ Metric.closedBall r δ, ∀ w ∈ Metric.closedBall r δ,
      ‖H z - H w‖ ≤ L * ‖z - w‖)
    (hr : s r = 0) (hq : M * L * δ ≤ 1 / 2) {x : ℕ → E} {Hinv : ℕ → E →L[ℝ] E}
    (hx0 : x 0 ∈ Metric.closedBall r δ) (hstep : ∀ k, x (k + 1) = x k - Hinv k (s (x k)))
    (hinv : ∀ k v, Hinv k (H (x k) v) = v) (hM : ∀ k, ‖Hinv k‖ ≤ M) :
    (∀ k, ‖x k - r‖ ≤ (1 / 2) ^ k * δ) ∧
      (∀ k, ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2) ∧ Tendsto x atTop (𝓝 r) := by
  have hδ : 0 ≤ δ := by
    have := Metric.mem_closedBall.1 hx0
    exact dist_nonneg.trans this
  have hstep' : ∀ k, x k ∈ Metric.closedBall r δ →
      ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2 := by
    intro k hk
    have hseg : segment ℝ r (x k) ⊆ Metric.closedBall r δ :=
      (convex_closedBall r δ).segment_subset (Metric.mem_closedBall_self hδ) hk
    rw [hstep k]
    exact nopt_newton_step hL0 (fun z hz => hs z (hseg hz))
      (fun z hz => hL z (hseg hz) (x k) hk) hr (hinv k) (hM k)
  have hgeo : ∀ k, ‖x k - r‖ ≤ (1 / 2) ^ k * δ := by
    intro k
    induction k with
    | zero =>
      simpa [dist_eq_norm] using Metric.mem_closedBall.1 hx0
    | succ k ih =>
      have hk : x k ∈ Metric.closedBall r δ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact ih.trans (mul_le_of_le_one_left hδ (pow_le_one₀ (by norm_num) (by norm_num)))
      have h1 := hstep' k hk
      have hn : ‖x k - r‖ ≤ δ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hk
        exact hk
      calc ‖x (k + 1) - r‖ ≤ M * L * ‖x k - r‖ ^ 2 := h1
        _ ≤ M * L * δ * ‖x k - r‖ := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn (mul_nonneg hM0 hL0)) (norm_nonneg _)
        _ ≤ 1 / 2 * ((1 / 2) ^ k * δ) :=
          mul_le_mul hq ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2) ^ (k + 1) * δ := by ring
  refine ⟨hgeo, fun k => hstep' k ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hgeo k).trans (mul_le_of_le_one_left hδ (pow_le_one₀ (by norm_num) (by norm_num)))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) hgeo ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const δ
    simpa using this

/-- Non-vacuity of `nopt_newton_converges`: for `Qₙ(θ) = −θ²/2` on `ℝ` (score `s(θ) = −θ`,
Hessian `−1`, root `0`), Newton–Raphson from `θ₀ = 1` reaches `0` in one step, and all
hypotheses hold with `δ = 1`, `L = 0`, `M = 1`. -/
theorem nopt_newton_instance :
    ∃ (s : ℝ → ℝ) (H : ℝ → ℝ →L[ℝ] ℝ) (x : ℕ → ℝ) (Hinv : ℕ → ℝ →L[ℝ] ℝ),
      (∀ z ∈ Metric.closedBall (0 : ℝ) 1, HasFDerivAt s (H z) z) ∧
      (∀ z ∈ Metric.closedBall (0 : ℝ) 1, ∀ w ∈ Metric.closedBall (0 : ℝ) 1,
        ‖H z - H w‖ ≤ 0 * ‖z - w‖) ∧ s 0 = 0 ∧ x 0 ∈ Metric.closedBall (0 : ℝ) 1 ∧
      (∀ k, x (k + 1) = x k - Hinv k (s (x k))) ∧ (∀ k v, Hinv k (H (x k) v) = v) ∧
      (∀ k, ‖Hinv k‖ ≤ 1) ∧ Tendsto x atTop (𝓝 0) := by
  refine ⟨fun z => -z, fun _ => -ContinuousLinearMap.id ℝ ℝ, fun k => if k = 0 then 1 else 0,
    fun _ => -ContinuousLinearMap.id ℝ ℝ, fun z _ => (hasFDerivAt_id z).neg,
    fun z _ w _ => by simp, by simp, by simp, fun k => ?_, fun k v => by simp, fun k => ?_, ?_⟩
  · simp
  · rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
    simp [Nat.one_le_iff_ne_zero.1 hk]

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonlinear least squares and GMM examples (Hayashi §7.1, pp. 453–456, and §7.2)

* `eq_7_1_19` ((7.1.18)–(7.1.19), p. 453): NLS maximises `Qₙ = −(1/n)Σ(y_t − φ(x_t; θ))²`,
  i.e. minimises the sum of squared residuals.
* `ngmmCES`, `example_7_4` (Example 7.4, (7.1.20)): the CES production function
  `A[δK^(−ρ) + (1 − δ)L^(−ρ)]^(−1/ρ)` is increasing in `K` and in `L` for `A > 0`,
  `0 < δ < 1`, `ρ ≠ 0` (Hayashi's "usual properties"; concavity is not formalised).
* `eq_7_1_23` ((7.1.21)–(7.1.23), p. 454): the linear GMM moment
  `x_t(y_t − z_t'θ) = x_t y_t − x_t z_t'θ`.
* Example 7.5 (pp. 454–455): `ngmm_uprime` (`u(c) = c^(1−α)/(1−α)`, `u'(c) = c^(−α)`),
  `eq_7_1_26` ((7.1.25) ⇔ (7.1.26)), `eq_7_1_27` (`E[x·a | I] = 0` for `I`-measurable `x`) and
  `eq_7_1_28` (the unconditional orthogonality `E g(w; θ₀) = 0`), with conditional expectations.
* `ngmm_orth_of_condMean`, `ngmm_rq714` (Review Question 7.1.4): `E(ε | x) = 0` implies
  `E[ε h(x)] = 0`; with `x` uniform on `{−1, 0, 1}` and `ε = x² − 2/3`, `E(εx) = 0` but
  `E(εx²) = 2/9`, so `E(ε | x) ≠ 0`, and for the quadratic model the true `θ₀ = 0` does not
  minimise `E[y − φ(x; θ)]²` (`θ* = (−2/3, 0, 1)` does): NLS is not consistent
  (`ngmm_not_consistent`, by uniqueness of limits in probability).
* `ngmm_not_invariant` (Review Question 7.1.5): GMM is not invariant: for the linear model with
  `λ = 1/θ`, `Qₙ(θ) ≠ Q̃ₙ(1/θ)` in general.
* `ngmm_rank` (Review Question 7.2.6): the identification condition of Proposition 7.7 for linear
  GMM, `E g(w; θ) = Σ_xz(θ₀ − θ) ≠ 0` for `θ ≠ θ₀`, is the rank condition (Hayashi Ch 3's
  `ident_unique_iff`).
* `ngmm_concave` (Review Question 7.2.7): the linear GMM objective `−½(s − Sθ)'Ŵ(s − Sθ)` is
  concave for positive semidefinite `Ŵ`, with Hessian `−S'ŴS` (`ngmm_hessian`).
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.ExtremumEstimators Hayashi.SingleEquationGMM
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### NLS and the CES example -/

omit mΩ in
/-- **Hayashi, (7.1.19)**, p. 453: for `n ≥ 1`, the NLS estimator maximises
`Qₙ(θ) = −(1/n) Σ (y_t − φ(x_t; θ))²` if and only if it minimises the sum of squared
residuals. -/
theorem eq_7_1_19 {X T : Type*} (φ : X → T → ℝ) (W : ℕ → Ω → ℝ × X) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (Θ : Set T) (θ : T) :
    IsMaxOn (mObjective (fun w θ => -(w.1 - φ w.2 θ) ^ 2) W n ω) Θ θ ↔
      IsMinOn (fun θ => ∑ t ∈ Finset.range n, ((W t ω).1 - φ (W t ω).2 θ) ^ 2) Θ θ := by
  have hn' : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  simp only [isMaxOn_iff, isMinOn_iff, mObjective, Finset.sum_neg_distrib, mul_neg,
    neg_le_neg_iff]
  exact forall₂_congr fun x _ => mul_le_mul_iff_of_pos_left hn'

/-- Hayashi, (7.1.20), p. 453: the CES production function
`φ(K, L; A, δ, ρ) = A[δK^(−ρ) + (1 − δ)L^(−ρ)]^(−1/ρ)`. -/
noncomputable def ngmmCES (A δ ρ K L : ℝ) : ℝ :=
  A * (δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ)) ^ (-1 / ρ)

/-- **Hayashi, Example 7.4** (p. 453): for `A > 0`, `0 < δ < 1` and `ρ ≠ 0` (Hayashi:
`−1 < ρ`), the CES function is strictly increasing in capital `K > 0` (and, by symmetry, in
labour). -/
theorem example_7_4 {A δ ρ : ℝ} (hA : 0 < A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : ρ ≠ 0)
    {L K K' : ℝ} (hL : 0 < L) (hK : 0 < K) (hKK : K < K') :
    ngmmCES A δ ρ K L < ngmmCES A δ ρ K' L := by
  have hK' : 0 < K' := hK.trans hKK
  unfold ngmmCES
  refine mul_lt_mul_of_pos_left ?_ hA
  have hb : 0 < δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
    have := Real.rpow_pos_of_pos hK (-ρ)
    have := Real.rpow_pos_of_pos hL (-ρ)
    nlinarith
  have hb' : 0 < δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
    have := Real.rpow_pos_of_pos hK' (-ρ)
    have := Real.rpow_pos_of_pos hL (-ρ)
    nlinarith
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · -- `ρ < 0`: `K^(−ρ)` increases and the outer exponent `−1/ρ > 0`
    have h1 : K ^ (-ρ) < K' ^ (-ρ) := Real.rpow_lt_rpow hK.le hKK (by linarith)
    have h2 : δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) < δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
      nlinarith
    exact Real.rpow_lt_rpow hb.le h2
      (by rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg one_pos hneg)
  · -- `ρ > 0`: `K^(−ρ)` decreases and the outer exponent `−1/ρ < 0`
    have h1 : K' ^ (-ρ) < K ^ (-ρ) := Real.rpow_lt_rpow_of_neg hK hKK (by linarith)
    have h2 : δ * K' ^ (-ρ) + (1 - δ) * L ^ (-ρ) < δ * K ^ (-ρ) + (1 - δ) * L ^ (-ρ) := by
      nlinarith
    exact Real.rpow_lt_rpow_of_neg hb' h2 (by rw [neg_div, neg_lt_zero]; positivity)

/-! ### Linear and nonlinear GMM -/

/-- **Hayashi, (7.1.23)**, p. 454: the linear GMM moment function
`g(w_t; θ) = x_t·(y_t − z_t'θ) = x_t·y_t − x_t z_t'θ`. -/
theorem eq_7_1_23 {K L : ℕ} (x : Fin K → ℝ) (y : ℝ) (z θ : Fin L → ℝ) :
    (y - z ⬝ᵥ θ) • x = y • x - vecMulVec x z *ᵥ θ := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, sub_smul]

/-- Hayashi, Example 7.5, p. 455: for `u(c) = c^(1−α)/(1 − α)` (`α ≠ 1`), `u'(c) = c^(−α)` at
every `c > 0`. -/
theorem ngmm_uprime {α c : ℝ} (hα : α ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c : ℝ => c ^ (1 - α) / (1 - α)) (c ^ (-α)) c := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hc.ne')).div_const (1 - α)
  convert h using 1
  have : 1 - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  field_simp
  ring_nf

/-- **Hayashi, (7.1.25)–(7.1.26)**, p. 455: with `u'(c) = c^(−α₀)`, the Euler equation
`E[R_{t+1}β₀u'(c_{t+1})/u'(c_t) | I_t] = 1` holds if and only if `E[a | I_t] = 0` with
`a = R_{t+1}β₀(c_{t+1}/c_t)^(−α₀) − 1`. -/
theorem eq_7_1_26 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {R c c' : Ω → ℝ} (hc : ∀ ω, 0 < c ω) (hc' : ∀ ω, 0 < c' ω) {α β : ℝ}
    (hi : Integrable (fun ω => R ω * β * (c' ω / c ω) ^ (-α)) P) :
    (P[fun ω => R ω * β * c' ω ^ (-α) / c ω ^ (-α) | m] =ᵐ[P] fun _ => 1) ↔
      (P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) - 1 | m] =ᵐ[P] fun _ => 0) := by
  have he : (fun ω => R ω * β * c' ω ^ (-α) / c ω ^ (-α)) =
      fun ω => R ω * β * (c' ω / c ω) ^ (-α) := by
    funext ω
    rw [Real.div_rpow (hc' ω).le (hc ω).le, mul_div_assoc]
  rw [he]
  have hsub : P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) - 1 | m] =ᵐ[P]
      fun ω => P[fun ω => R ω * β * (c' ω / c ω) ^ (-α) | m] ω - 1 := by
    have h := condExp_sub (m := m) hi (integrable_const (1 : ℝ))
    rw [condExp_const hm] at h
    exact h
  constructor
  · intro h
    filter_upwards [h, hsub] with ω hω h2
    rw [h2, hω, sub_self]
  · intro h
    filter_upwards [h, hsub] with ω hω h2
    rw [h2] at hω
    linarith

/-- **Hayashi, (7.1.27)**, p. 455: if `x_t` is known at date `t` (`I_t`-measurable) and
`E[a | I_t] = 0`, then `E[x_t·a | I_t] = x_t E[a | I_t] = 0`. -/
theorem eq_7_1_27 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    {x a : Ω → ℝ} (hx : StronglyMeasurable[m] x) (ha : Integrable a P)
    (hxa : Integrable (fun ω => x ω * a ω) P) (h0 : P[a | m] =ᵐ[P] fun _ => 0) :
    P[fun ω => x ω * a ω | m] =ᵐ[P] fun _ => 0 := by
  have h := condExp_mul_of_stronglyMeasurable_left (μ := P) hx hxa ha
  filter_upwards [h, h0] with ω h1 h2
  simp only [Pi.mul_apply] at h1
  rw [show (fun ω => x ω * a ω) = x * a from rfl, h1, h2, mul_zero]

/-- **Hayashi, (7.1.28)**, p. 455: taking unconditional expectations (the law of total
expectations), `E[g(w_t; θ₀)] = E[x_t·a] = 0`. -/
theorem eq_7_1_28 {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {x a : Ω → ℝ} (hx : StronglyMeasurable[m] x) (ha : Integrable a P)
    (hxa : Integrable (fun ω => x ω * a ω) P) (h0 : P[a | m] =ᵐ[P] fun _ => 0) :
    ∫ ω, x ω * a ω ∂P = 0 := by
  rw [ebas_integral_mul_condExp (mΩ := mΩ) hm hx ha hxa h0]
  simp

/-! ### Review Questions 7.1.4 and 7.1.5 -/

/-- Hayashi, Review Question 7.1.4 (pp. 455–456), first part: if `E(ε | x) = 0` then
`E(ε h(x)) = 0` for every measurable `h` (with `εh(x)` integrable). -/
theorem ngmm_orth_of_condMean {X : Type*} [mX : MeasurableSpace X] {P : Measure Ω}
    [IsFiniteMeasure P] {x : Ω → X} (hx : Measurable x) {ε : Ω → ℝ} (hε : Integrable ε P)
    (h0 : P[ε | MeasurableSpace.comap x mX] =ᵐ[P] fun _ => 0) {h : X → ℝ} (hh : Measurable h)
    (hi : Integrable (fun ω => h (x ω) * ε ω) P) :
    ∫ ω, h (x ω) * ε ω ∂P = 0 :=
  eq_7_1_28 hx.comap_le (hh.comp (comap_measurable x)).stronglyMeasurable hε hi h0

/-- The uniform law on `{0, 1, 2}` used in `ngmm_rq714`. -/
noncomputable def ngmmUnif : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

/-- The uniform law on `Fin 3` is a probability measure. -/
theorem ngmm_unif_isProbabilityMeasure : IsProbabilityMeasure ngmmUnif := by
  constructor
  simp only [ngmmUnif, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Integrals against the uniform law on `Fin 3` are averages. -/
theorem ngmm_unif_integral (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂ngmmUnif = (f 0 + f 1 + f 2) / 3 := by
  have := ngmm_unif_isProbabilityMeasure
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Fin.sum_univ_three, ngmmUnif, measureReal_def, Measure.smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one, ENNReal.toReal_inv]
  norm_num
  ring

/-- Hayashi, Review Question 7.1.4, the quadratic NLS model `φ(x; θ) = θ₀ + θ₁x + θ₂x²`. -/
def ngmmQuad (x : ℝ) (θ : Fin 3 → ℝ) : ℝ := θ 0 + θ 1 * x + θ 2 * x ^ 2

/-- **Hayashi, Review Question 7.1.4** (pp. 455–456): `E(εx) = 0` does not imply `E(ε | x) = 0`.
With `x` uniform on `{−1, 0, 1}` and `ε = x² − 2/3`: `E(εx) = 0`, `E(εx²) = 2/9 ≠ 0`, hence
`E(ε | x) ≠ 0`; in the quadratic model `y = φ(x; θ₀) + ε` with `θ₀ = 0`, `θ₀` does not
minimise `E[y − φ(x; θ)]²`: `θ* = (−2/3, 0, 1)` gives `0 < 2/9`. -/
theorem ngmm_rq714 :
    let x : Fin 3 → ℝ := fun ω => (ω : ℝ) - 1
    let ε : Fin 3 → ℝ := fun ω => x ω ^ 2 - 2 / 3
    (∫ ω, ε ω * x ω ∂ngmmUnif = 0) ∧ (∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9) ∧
      ¬ (ngmmUnif[ε | MeasurableSpace.comap x inferInstance] =ᵐ[ngmmUnif] fun _ => 0) ∧
      ∫ ω, (ε ω - ngmmQuad (x ω) ![-2 / 3, 0, 1]) ^ 2 ∂ngmmUnif <
        ∫ ω, (ε ω - ngmmQuad (x ω) 0) ^ 2 ∂ngmmUnif := by
  intro x ε
  have := ngmm_unif_isProbabilityMeasure
  have h1 : ∫ ω, ε ω * x ω ∂ngmmUnif = 0 := by
    rw [ngmm_unif_integral]
    simp only [ε, x, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have h2 : ∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9 := by
    rw [ngmm_unif_integral]
    simp only [ε, x, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨h1, h2, fun hcm => ?_, ?_⟩
  · have hx : Measurable x := measurable_of_countable _
    have h0 := ngmm_orth_of_condMean hx (Integrable.of_finite) hcm (h := fun r => r ^ 2)
      (by fun_prop) (Integrable.of_finite)
    have e : ∫ ω, x ω ^ 2 * ε ω ∂ngmmUnif = ∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif := by
      congr 1
      funext ω
      ring
    rw [e, h2] at h0
    norm_num at h0
  · rw [ngmm_unif_integral, ngmm_unif_integral]
    simp only [ε, x, ngmmQuad, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- Hayashi, Review Question 7.1.4 ("would the NLS estimator be consistent? No"): an estimator
that converges in probability to `θ* ≠ θ₀` (as NLS does, to the unique minimiser of
`E[y − φ(x; θ)]²`, F6's Proposition 7.4) does not converge in probability to `θ₀`. -/
theorem ngmm_not_consistent {T : Type*} [MetricSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {θh : ℕ → Ω → T} {θs θ₀ : T} (hne : θs ≠ θ₀)
    (hs : TendstoInMeasure P θh atTop fun _ => θs) :
    ¬ TendstoInMeasure P θh atTop fun _ => θ₀ := by
  intro h0
  have hae := tendstoInMeasure_ae_unique hs h0
  obtain ⟨ω, hω⟩ := hae.exists
  exact hne hω

omit mΩ in
/-- **Hayashi, Review Question 7.1.5** (p. 456): GMM is not invariant. For the linear model
`y = θ₀z + ε` with instrument `x`, `Qₙ(θ) = −½Ŵ(s_xy − θs_xz)²`; after `λ = 1/θ` the
orthogonality conditions are `E[x(z − λy)] = 0` and `Q̃ₙ(λ) = −½Ŵ(s_xz − λs_xy)²`. With
`s_xy = 2`, `s_xz = 1`, `Ŵ = 1`: `Qₙ(4) = −2 ≠ −1/8 = Q̃ₙ(1/4)` and
`Q̃ₙ(4) = −49/2 ≠ −49/32 = Qₙ(1/4)`, so neither `Qₙ(θ) = Q̃ₙ(1/θ)` nor `Q̃ₙ(λ) = Qₙ(1/λ)`
holds for all parameter values ((7.1.17) fails). -/
theorem ngmm_not_invariant :
    let Qn : ℝ → ℝ := fun θ => -(1 / 2) * 1 * (2 - θ * 1) ^ 2
    let Qt : ℝ → ℝ := fun lam => -(1 / 2) * 1 * (1 - lam * 2) ^ 2
    (¬ ∀ θ > 0, Qn θ = Qt (1 / θ)) ∧ ¬ ∀ lam > 0, Qt lam = Qn (1 / lam) := by
  intro Qn Qt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 4 (by norm_num)
    simp only [Qn, Qt] at this
    norm_num at this
  · have := h 4 (by norm_num)
    simp only [Qn, Qt] at this
    norm_num at this

/-! ### Review Questions 7.2.6 and 7.2.7 -/

omit mΩ in
/-- **Hayashi, Review Question 7.2.6** (p. 469): for linear GMM, `E g(w; θ) = σ_xy − Σ_xzθ
= Σ_xz(θ₀ − θ)` (with `σ_xy = Σ_xzθ₀`), so the identification condition (a) of Proposition 7.7,
`E g(w; θ) ≠ 0` for `θ ≠ θ₀`, holds if and only if `Σ_xz` has full column rank (the rank
condition of Chapter 3; Hayashi Ch 3's `ident_unique_iff`). -/
theorem ngmm_rank {K L : ℕ} (Sxz : Matrix (Fin K) (Fin L) ℝ) (θ₀ : Fin L → ℝ) :
    (∀ θ, θ ≠ θ₀ → Sxz *ᵥ θ₀ - Sxz *ᵥ θ ≠ 0) ↔ Sxz.rank = L := by
  have h := ident_unique_iff Sxz (δ := θ₀) (b := Sxz *ᵥ θ₀) rfl
  rw [Fintype.card_fin] at h
  rw [← h]
  constructor
  · intro hid d hd
    by_contra hne
    exact hid d hne (by rw [hd, sub_self])
  · intro hu θ hne h0
    exact hne (hu θ (sub_eq_zero.1 h0).symm)

omit mΩ in
/-- **Hayashi, Review Question 7.2.7** (p. 469): the linear GMM objective
`Qₙ(θ) = −½(s_xy − S_xzθ)'Ŵ(s_xy − S_xzθ)` is concave in `θ` when `Ŵ` is positive
semidefinite: for `a + b = 1`, `aQₙ(θ) + bQₙ(θ') − Qₙ(aθ + bθ') = −½ab(u − u')'Ŵ(u − u') ≤ 0`. -/
theorem ngmm_concave {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) :
    ConcaveOn ℝ Set.univ fun θ => -(1 / 2) * ((s - S *ᵥ θ) ⬝ᵥ (W *ᵥ (s - S *ᵥ θ))) := by
  refine ⟨convex_univ, fun θ _ θ' _ a b ha hb hab => ?_⟩
  set u := s - S *ᵥ θ
  set u' := s - S *ᵥ θ'
  have hcomb : s - S *ᵥ (a • θ + b • θ') = a • u + b • u' := by
    ext i
    simp only [u, u', mulVec_add, mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (-s i) * hab
  have key : a * (u ⬝ᵥ (W *ᵥ u)) + b * (u' ⬝ᵥ (W *ᵥ u')) -
      (a • u + b • u') ⬝ᵥ (W *ᵥ (a • u + b • u')) =
      a * b * ((u - u') ⬝ᵥ (W *ᵥ (u - u'))) := by
    have hb' : b = 1 - a := by linarith
    simp only [mulVec_add, mulVec_smul, mulVec_sub, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_sub, sub_dotProduct, smul_eq_mul, hb']
    ring
  simp only [smul_eq_mul]
  rw [hcomb]
  have := hpsd (u - u')
  nlinarith [mul_nonneg ha hb]

omit mΩ in
/-- Hayashi, Review Question 7.2.7, the hint: the Hessian of the linear GMM objective is
`−S_xz'ŴS_xz` (symmetric `Ŵ`): along `h`, the derivative of the directional gradient in
direction `k` is `h'(−S'ŴS)k` (`nopt_gmm_hess` with `gₙ(θ) = s − Sθ`). -/
theorem ngmm_hessian {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (θ h k : Fin L → ℝ) :
    HasDerivAt (fun t : ℝ => (-((-S)ᵀ *ᵥ (W *ᵥ (s + (-S) *ᵥ (θ + t • h))))) ⬝ᵥ k)
      (h ⬝ᵥ ((-(Sᵀ * W * S)) *ᵥ k)) 0 := by
  have e : (-S)ᵀ * W * (-S) = Sᵀ * W * S := by
    simp [transpose_neg, Matrix.neg_mul, Matrix.mul_neg]
  have := nopt_gmm_hess s (-S) hW θ h k
  rwa [e] at this

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# GMM versus ML: the information bound (7.3.37) (Hayashi, pp. 481–482)

"It is not hard to show that `Avar(θ̂) ≥ E[s(w_t; θ₀)s(w_t; θ₀)']⁻¹`" for every GMM estimator
(Hayashi cites Newey–McFadden, Theorem 5.1, for the conditions). The matrix core is proved here:
with `I = E[ss']`, `S = E[gg']` and `C = E[gs']`, the interchange of differentiation and
integration gives `G = E[∂g/∂θ'] = −C` (differentiate `∫ g(w; θ)f(w; θ)dw = 0`), and the joint
second moments of `(s, g)` form a positive semidefinite matrix
(`E[(a's + b'g)²] = a'Ia + 2b'Ca + b'Sb ≥ 0`).

* `eff_info_quad`: `a'C'S⁻¹Ca ≤ a'Ia` (a Schur-complement / Cauchy–Schwarz inequality, taking
  `b = −S⁻¹Ca`).
* `eq_7_3_37`: with symmetric `I`, `S > 0`, `W` symmetric, `G = −C` of full column rank:
  `(G'WG)⁻¹G'WSWG(G'WG)⁻¹ ≥ (G'S⁻¹G)⁻¹ ≥ I⁻¹` in the Loewner order (the first inequality is
  (7.3.36), Hayashi Ch 3's `eq_3_5_11`; the second inverts `G'S⁻¹G ≤ I`, F1's
  `loewner_inv_antitone`).
* `eq_7_3_37_instance`: non-vacuity (the score itself as the moment, `K = p = 1`).
* `eff_J` (p. 481, cited by Hayashi to Newey–McFadden §9.5; proved here): with efficient
  weighting `Ŵ = Ŝ⁻¹`, Hansen's `J = n·gₙ(θ̂)'Ŝ⁻¹gₙ(θ̂) →d χ²(K − p)` for nonlinear GMM, from the
  first-order condition `Ĝ'Ŝ⁻¹gₙ(θ̂) = 0`, the (row-wise) mean value expansion
  `gₙ(θ̂) = gₙ(θ₀) + Ḡ(θ̂ − θ₀)`, `Ĝ, Ḡ →p G` (full column rank `p < K`), `Ŝ →p S > 0` and the
  CLT `√ngₙ(θ₀) →d N(0, S)`: `√ngₙ(θ̂) = B̂√ngₙ(θ₀)` with `B̂ →p I − G(G'S⁻¹G)⁻¹G'S⁻¹` whenever
  `Ĝ'Ŝ⁻¹Ḡ` is nonsingular (an event of probability approaching one), and Hayashi Ch 3's
  `jtest_law`. Non-vacuity: `eff_J_instance`.

Departure: the interchange `G = −E[gs']` and the joint positive semidefiniteness are hypotheses
(they are the "technical condition on `f(w_t; θ)`" Hayashi does not state).
-/

namespace Hayashi.ExtremumEstimators

open Matrix Econometrics.MatrixAlgebra Hayashi.SingleEquationGMM
open MeasureTheory ProbabilityTheory Filter Topology Econometrics.Asymptotics
open Econometrics.SamplingDistributions Econometrics.ExtremumEstimators

/-- (7.3.37), the quadratic-form step: if `a'Ia + 2b'Ca + b'Sb ≥ 0` for all `a`, `b` (the joint
second moments of `(s, g)` are positive semidefinite) and `S` is nonsingular, then
`a'C'S⁻¹Ca ≤ a'Ia` (take `b = −S⁻¹Ca`). -/
theorem eff_info_quad {p K : ℕ} {I : Matrix (Fin p) (Fin p) ℝ} {S : Matrix (Fin K) (Fin K) ℝ}
    {C : Matrix (Fin K) (Fin p) ℝ} (hS : S.det ≠ 0)
    (hjoint : ∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b))
    (a : Fin p → ℝ) : a ⬝ᵥ ((Cᵀ * S⁻¹ * C) *ᵥ a) ≤ a ⬝ᵥ (I *ᵥ a) := by
  have hSu := isUnit_iff_ne_zero.2 hS
  have key : ∀ u : Fin K → ℝ, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (-(S⁻¹ *ᵥ u) ⬝ᵥ u) +
      -(S⁻¹ *ᵥ u) ⬝ᵥ (S *ᵥ -(S⁻¹ *ᵥ u)) → u ⬝ᵥ (S⁻¹ *ᵥ u) ≤ a ⬝ᵥ (I *ᵥ a) := by
    intro u h
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec, neg_dotProduct,
      neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm (S⁻¹ *ᵥ u) u] at h
    linarith
  have h := hjoint a (-(S⁻¹ *ᵥ (C *ᵥ a)))
  have e3 : a ⬝ᵥ ((Cᵀ * S⁻¹ * C) *ᵥ a) = (C *ᵥ a) ⬝ᵥ (S⁻¹ *ᵥ (C *ᵥ a)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [e3]
  exact key _ h

/-- **Hayashi, (7.3.37)**, pp. 481–482: GMM is no more efficient than ML. With `I = E[ss']`
symmetric, `S = E[gg']` positive definite, the joint second moments of `(s, g)` positive
semidefinite, the interchange `G = −E[gs']`, `G` of full column rank and `W` symmetric with
`G'WG` nonsingular: `Avar(θ̂) = (G'WG)⁻¹G'WSWG(G'WG)⁻¹ ≥ (G'S⁻¹G)⁻¹ ≥ I⁻¹`. -/
theorem eq_7_3_37 {p K : ℕ} {I : Matrix (Fin p) (Fin p) ℝ} (hI : Iᵀ = I)
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef) {C G : Matrix (Fin K) (Fin p) ℝ}
    (hGC : G = -C)
    (hjoint : ∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b))
    (hrank : Function.Injective G.mulVec) {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W)
    (hQ : (Gᵀ * W * G).det ≠ 0) :
    (sandwich G W S - (Gᵀ * S⁻¹ * G)⁻¹).PosSemidef ∧
      ((Gᵀ * S⁻¹ * G)⁻¹ - I⁻¹).PosSemidef := by
  have hSd := hS.det_pos.ne'
  have hGSG : (Gᵀ * S⁻¹ * G).PosDef := by
    have h := hS.inv.conjTranspose_mul_mul_same hrank
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hGC' : Gᵀ * S⁻¹ * G = Cᵀ * S⁻¹ * C := by
    rw [hGC, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hle : (I - Gᵀ * S⁻¹ * G).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun a => ?_⟩
    · rw [loewner_isHermitian_iff, transpose_sub, hI, (loewner_isHermitian_iff _).1
        hGSG.isHermitian]
    · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
      rw [hGC']
      exact eff_info_quad hSd hjoint a
  have hIpd : I.PosDef := by
    have := loewner_posDef_add hGSG hle
    simpa using this
  exact ⟨eq_3_5_11 G hW hQ hS (hGSG.det_pos.ne'), loewner_inv_antitone hIpd hGSG hle⟩

/-- Non-vacuity of (7.3.37): with the score as the moment (`g = s`, `K = p = 1`, `I = S = 1`,
`C = 1`, `G = −1`, `W = 1`) all hypotheses hold (`E[(as + bs)²] = (a + b)² ≥ 0`) and the bound
is attained: `Avar = I⁻¹ = 1`. -/
theorem eq_7_3_37_instance :
    let I : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    Iᵀ = I ∧ S.PosDef ∧ (∀ a b, 0 ≤ a ⬝ᵥ (I *ᵥ a) + 2 * (b ⬝ᵥ (C *ᵥ a)) + b ⬝ᵥ (S *ᵥ b)) ∧
      Function.Injective (-C).mulVec ∧ ((-C)ᵀ * 1 * (-C)).det ≠ 0 := by
  intro I S C
  refine ⟨transpose_one, PosDef.one, fun a b => ?_, ?_, ?_⟩
  · simp only [I, S, C, one_mulVec, dotProduct, Fin.sum_univ_one]
    nlinarith [sq_nonneg (a 0 + b 0)]
  · intro u v h
    have h' : -u = -v := by simpa [C, neg_mulVec] using h
    exact neg_inj.1 h'
  · simp [C]

/-- **Hayashi, p. 481** (the `J` statistic for nonlinear GMM; Hayashi cites Newey–McFadden,
§9.5): let `√ngₙ(θ₀) →d N(0, S)` with `S` positive definite, `Ŝ →p S`, and let the efficient GMM
estimator satisfy the first-order condition `Ĝ'Ŝ⁻¹√ngₙ(θ̂) = 0` and the mean value expansion
`√ngₙ(θ̂) = √ngₙ(θ₀) + Ḡ√n(θ̂ − θ₀)`, with `Ĝ, Ḡ →p G` of full column rank `p < K`. Then
`J = (√ngₙ(θ̂))'Ŝ⁻¹(√ngₙ(θ̂)) →d χ²(K − p)`. -/
theorem eff_J {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {K p : ℕ} (hpK : p < K)
    [IsProbabilityMeasure (chiSq (K - p))] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosDef)
    {G : Matrix (Fin K) (Fin p) ℝ} (hG : G.rank = p)
    {g0 : ℕ → Ω → EuclideanSpace ℝ (Fin K)} {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hclt : TendstoInDistribution g0 atTop Z (fun _ => P) P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    {Gh Gb : ℕ → Ω → Matrix (Fin K) (Fin p) ℝ} (hGh : PlimMat P Gh G) (hGb : PlimMat P Gb G)
    {Sh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ} (hSh : PlimMat P Sh S)
    {gh : ℕ → Ω → EuclideanSpace ℝ (Fin K)} {d : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hmvt : ∀ n ω, gh n ω = g0 n ω + mulVecE (Gb n ω) (d n ω))
    (hfoc : ∀ n ω, mulVecE ((Gh n ω)ᵀ * (Sh n ω)⁻¹) (gh n ω) = 0)
    (hJm : ∀ n, AEMeasurable (fun ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω))) P)
    (hqm : ∀ n, AEMeasurable (fun ω => inner ℝ (g0 n ω) (mulVecE
      ((1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ * (Sh n ω)⁻¹)ᵀ *
        (Sh n ω)⁻¹ * (1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ *
          (Sh n ω)⁻¹)) (g0 n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω))) atTop id
      (fun _ => P) (chiSq (K - p)) := by
  set Bh : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ := fun n ω =>
    1 - Gb n ω * ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω)⁻¹ * (Gh n ω)ᵀ * (Sh n ω)⁻¹
  have hSd : S.det ≠ 0 := hS.det_pos.ne'
  have hrank : G.rank = Fintype.card (Fin p) := by rw [Fintype.card_fin]; exact hG
  have hQ := (gasy_QW_posDef hS.inv hrank).det_pos.ne'
  have hSi := cmt_plimMat_inv hSh hSd
  have hD : PlimMat P (fun n ω => (Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω) (Gᵀ * S⁻¹ * G) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hGh) hSi) hGb
  have hB : PlimMat P Bh (bMat G S⁻¹) := by
    have h1 := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hGb (cmt_plimMat_inv hD hQ))
      (gasy_plimMat_transpose hGh)) hSi
    intro i j
    exact gasy_plim_sub ((gasy_plimMat_const (P := P) (1 : Matrix (Fin K) (Fin K) ℝ)) i j)
      (h1 i j)
  have hN : PlimMat P (fun n ω => (Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω)
      ((bMat G S⁻¹)ᵀ * S⁻¹ * bMat G S⁻¹) :=
    cmt_plimMat_mul (cmt_plimMat_mul (gasy_plimMat_transpose hB) hSi) hB
  -- on `det(Ĝ'Ŝ⁻¹Ḡ) ≠ 0`, `√ngₙ(θ̂) = B̂√ngₙ(θ₀)` and `J` is the quadratic form in `√ngₙ(θ₀)`
  have hexact : ∀ n ω, ((Gh n ω)ᵀ * (Sh n ω)⁻¹ * Gb n ω).det ≠ 0 →
      inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω)) =
        inner ℝ (g0 n ω) (mulVecE ((Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω) (g0 n ω)) := by
    intro n ω hdet
    set A := (Gh n ω)ᵀ * (Sh n ω)⁻¹
    set D := A * Gb n ω
    have hDu := isUnit_iff_ne_zero.2 hdet
    have hfoc' := hfoc n ω
    rw [hmvt, trin_mulVecE_add, an_mulVecE_mulVecE] at hfoc'
    have hd : d n ω = -mulVecE (D⁻¹ * A) (g0 n ω) := by
      have h1 : mulVecE D (d n ω) = -mulVecE A (g0 n ω) := eq_neg_of_add_eq_zero_right hfoc'
      calc d n ω = mulVecE (D⁻¹ * D) (d n ω) := by
            rw [nonsing_inv_mul _ hDu]
            simp [mulVecE]
        _ = mulVecE D⁻¹ (mulVecE D (d n ω)) := (an_mulVecE_mulVecE _ _ _).symm
        _ = mulVecE D⁻¹ (-mulVecE A (g0 n ω)) := by rw [h1]
        _ = -mulVecE (D⁻¹ * A) (g0 n ω) := by
            simp [mulVecE, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hgh : gh n ω = mulVecE (Bh n ω) (g0 n ω) := by
      rw [hmvt, hd, an_mulVecE_neg, an_mulVecE_mulVecE]
      have e : mulVecE (Bh n ω) (g0 n ω) =
          g0 n ω - mulVecE (Gb n ω * (D⁻¹ * A)) (g0 n ω) := by
        simp only [Bh, A, D, mulVecE, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
          WithLp.toLp_sub, WithLp.toLp_ofLp]
      rw [e, sub_eq_add_neg]
    rw [hgh, slutsky_inner_mulVecE, an_mulVecE_mulVecE, an_mulVecE_mulVecE]
  have happ : TendstoInMeasure P (fun n ω => inner ℝ (gh n ω) (mulVecE (Sh n ω)⁻¹ (gh n ω)) -
      inner ℝ (g0 n ω) (mulVecE ((Bh n ω)ᵀ * (Sh n ω)⁻¹ * Bh n ω) (g0 n ω))) atTop 0 := by
    refine an_tendstoInMeasure_of_eq (Y := fun _ _ => (0 : ℝ)) ?_ ?_
    · intro ε hε
      simp [hε.ne']
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (an_det_eq_zero hD hQ) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
      by_contra hne
      exact hω (by rw [hexact n ω hne, sub_self])
  have h1 := slutsky_quadForm hclt hN hqm
  have hl := (jtest_law hS hrank (by simpa using hpK)).comp hZ
  simp only [Fintype.card_fin] at hl
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 happ hJm

/-- The design matrix of `eff_J_instance`: `G = (1, 0)'` (`K = 2`, `p = 1`). -/
def effG : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0

/-- `G'G = 1`. -/
theorem eff_G_gram : effGᵀ * effG = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [effG, Matrix.mul_apply]

/-- Non-vacuity of `eff_J`: with `S = I₂`, the constant `Ĝ = Ḡ = G = (1, 0)'`, `Ŝ = I₂`, the
data `√ngₙ(θ₀) = u ~ N(0, I₂)` and the estimator solving the first-order condition exactly,
all hypotheses hold and `J →d χ²(1)` (`χ²(1)` is a probability measure:
F3's `chisq_isProbabilityMeasure`). -/
theorem eff_J_instance [IsProbabilityMeasure (chiSq (2 - 1))] :
    TendstoInDistribution (fun (_ : ℕ) (u : EuclideanSpace ℝ (Fin 2)) =>
      inner ℝ (u - mulVecE (effG * effGᵀ) u)
        (mulVecE (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (u - mulVecE (effG * effGᵀ) u))) atTop id
      (fun _ => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (chiSq (2 - 1)) := by
  have hrank : effG.rank = 1 := by
    have h := (loewner_rank_eq_card_iff_injective effG).2 ?_
    · simpa using h
    · intro v w hvw
      have := congrFun hvw 0
      funext i
      rw [Subsingleton.elim i 0]
      simpa [effG, Matrix.mulVec, dotProduct] using this
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u - mulVecE (effG * effGᵀ) u :=
    continuous_id.sub (slutsky_continuous_mulVecE _)
  refine eff_J (K := 2) (p := 1) (by norm_num) PosDef.one hrank
    (g0 := fun _ u => u) (Z := id) (tendstoInDistribution_const aemeasurable_id) HasLaw.id
    (Gh := fun _ _ => effG) (Gb := fun _ _ => effG) (gasy_plimMat_const _) (gasy_plimMat_const _)
    (Sh := fun _ _ => 1) (gasy_plimMat_const _)
    (d := fun _ u => -mulVecE effGᵀ u) (fun n u => ?_) (fun n u => ?_)
    (fun n => (hcont.inner ((slutsky_continuous_mulVecE _).comp hcont)).aemeasurable)
    (fun n => (continuous_id.inner (slutsky_continuous_mulVecE _)).aemeasurable)
  · simp [mulVecE, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
  · simp [mulVecE, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, eff_G_gram]

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercise 3: the trinity for the linear regression model (Hayashi, pp. 503–505)

The normal linear regression model with the restriction `Rβ = c` (`R` an `r × K` matrix); the
data are `y` (`n × 1`) and `X` (`n × K`), `SSR_U = e'e` and `SSR_R = ẽ'ẽ` are the unrestricted
and restricted sums of squared residuals, `σ̂² = SSR_U/n`, `σ̃² = SSR_R/n`, and
`Σ̂ = diag((1/σ̂²)(1/n)X'X, 1/(2σ̂⁴))` (`Σ̃` likewise). Analytical Exercises 1, 2 and 3(b), (e)
(the LR form), (f) are proved in F6 (`Econometrics.ExtremumEstimators.exercise_7_1_*`,
`exercise_7_2_*`, `exercise_7_3_b`, `exercise_7_3_e_LR`, `exercise_7_3_f`).

* `exercise_7_3_a`: `β̂` is OLS and `β̃` restricted least squares (Hayashi Ch 1).
* `exercise_7_3_b`: `Qₙ(θ̂) = −½log(2π) − ½ − ½log(SSR_U/n)` and the same for `θ̃`.
* `exercise_7_3_c`: if `(1/n)X'X →p E(xx')` and `σ̂² →p σ₀² > 0`, then `Σ̂ →p
  diag(E(xx')/σ₀², 1/(2σ₀⁴))`, which is `−E[H(w; θ₀)]` (`eq_7_3_18`).
* `exercise_7_3_d_wald`: `W = n·a(θ̂)'[A Σ̂⁻¹ A']⁻¹a(θ̂) = n(Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c)/SSR_U`
  with `A = (R ⋮ 0)`.
* `exercise_7_3_d_score`, `exercise_7_3_d_lm`: the score at `θ̃` is
  `((1/n)X'ẽ/σ̃², 0)` and `LM = n·s̃'Σ̃⁻¹s̃ = n·ẽ'Pẽ/SSR_R`, `P = X(X'X)⁻¹X'`.
* `exercise_7_3_d_lr`: `LR = 2n[Qₙ(θ̂) − Qₙ(θ̃)] = n[log(SSR_R/n) − log(SSR_U/n)]`.
* `exercise_7_3_e`: `W = n(SSR_R − SSR_U)/SSR_U`, `LM = n(SSR_R − SSR_U)/SSR_R`,
  `LR = n log(SSR_R/SSR_U)` (with Hayashi Ch 1's Analytical Exercise 5 identities), and
  `exercise_7_3_f'`: `W ≥ LR ≥ LM` (F6's `exercise_7_3_f`).
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology
open Hayashi.FiniteSampleOLS Econometrics.Asymptotics Econometrics.MatrixAlgebra

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(a)** (p. 503): the unrestricted ML estimator `β̂` is OLS
(it maximises the log likelihood over all `(β, σ²)`, with `σ̂² = SSR_U/n`), and the restricted ML
estimator `β̃` is restricted least squares: it satisfies `Rβ̃ = c`, minimises `SSR` subject to
`Rβ = c`, and `(β̃, SSR_R/n)` maximises the log likelihood subject to `Rβ = c` (Hayashi Ch 1,
Proposition 1.5, (1.4.10) and (1.5.17)). -/
theorem exercise_7_3_a {n K r : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hR : 0 < ssr X y (rlsCoef X y R c)) :
    (∀ β γ, 0 < γ → logLik X y β γ ≤
      logLik X y (olsCoef X y) (olsResid X y ⬝ᵥ olsResid X y / n)) ∧
    R *ᵥ rlsCoef X y R c = c ∧ (∀ β, R *ᵥ β = c → ssr X y (rlsCoef X y R c) ≤ ssr X y β) ∧
    ∀ β γ, R *ᵥ β = c → 0 < γ → logLik X y β γ ≤
      logLik X y (rlsCoef X y R c) (ssr X y (rlsCoef X y R c) / n) := by
  have h1 := (prop_1_5 X hX y hU).1
  have h2 := rls_min X hX R hW y c
  have h3 := (eq_1_5_17 X hX R hW y c hR).1
  simp only [Fintype.card_fin] at h1 h3
  exact ⟨h1, h2.1, h2.2, h3⟩

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(b)** (p. 503): `Qₙ(θ̂) = −½log(2π) − ½ − ½log(SSR_U/n)`,
`Qₙ(θ̃) = −½log(2π) − ½ − ½log(SSR_R/n)`, with `Qₙ = (1/n) log L` and `σ̂² = SSR_U/n`,
`σ̃² = SSR_R/n` (the hint). -/
theorem exercise_7_3_b {n K : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) :
    (n : ℝ)⁻¹ * logLik X y β (ssr X y β / n) =
      -(1 / 2) * Real.log (2 * Real.pi) - 1 / 2 - (1 / 2) * Real.log (ssr X y β / n) := by
  have h := (review_1_5_3 X y β hS).2
  simp only [Fintype.card_fin] at h
  rw [h]
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
    exact_mod_cast this.ne'
  field_simp
  ring

/-- A constant sequence converges in probability to its value. -/
theorem exer_const {P : Measure Ω} (c : ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => c) atTop fun _ => c := by
  intro ε hε
  have : {ω : Ω | ε ≤ edist c c} = ∅ := by
    ext ω
    simp [hε.ne']
  simp only [this, measure_empty, tendsto_const_nhds]

/-- **Hayashi, Analytical Exercise 3(c)** (p. 504): `Σ̂ = diag((1/σ̂²)(1/n)X'X, 1/(2σ̂⁴))` is
consistent for `diag(E(xx')/σ₀², 1/(2σ₀⁴))` (which is `−E[H(w_t; θ₀)]`, `eq_7_3_18`) when
`(1/n)X'X →p E(xx')` and `σ̂² →p σ₀² > 0` (the consistency of `θ̂`, Example 7.8); the same
holds for `Σ̃` with `σ̃²`. -/
theorem exercise_7_3_c {K : ℕ} {P : Measure Ω} {Sxx : ℕ → Ω → Matrix (Fin K) (Fin K) ℝ}
    {Mxx : Matrix (Fin K) (Fin K) ℝ} {s2h : ℕ → Ω → ℝ} {s2 : ℝ} (hs : 0 < s2)
    (hS : PlimMat P Sxx Mxx) (hσ : TendstoInMeasure P s2h atTop fun _ => s2) :
    PlimMat P (fun n ω => fromBlocks ((s2h n ω)⁻¹ • Sxx n ω) 0 0
        ((2 * s2h n ω ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fromBlocks (s2⁻¹ • Mxx) 0 0 ((2 * s2 ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hsq : TendstoInMeasure P (fun n ω => 2 * s2h n ω ^ 2) atTop fun _ => 2 * s2 ^ 2 := by
    have h := cmt_plim_mul (cmt_plim_mul (exer_const (P := P) (2 : ℝ)) hσ) hσ
    simpa [sq, mul_assoc] using h
  intro a b
  rcases a with i | i <;> rcases b with j | j
  · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
    have h := cmt_plim_div (hS i j) hσ hs.ne'
    simpa [div_eq_inv_mul] using h
  · simpa using exer_const (P := P) (0 : ℝ)
  · simpa using exer_const (P := P) (0 : ℝ)
  · simp only [fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    have h := cmt_plim_div (exer_const (P := P) ((1 : Matrix (Fin 1) (Fin 1) ℝ) i j)) hsq
      (by positivity)
    simpa [div_eq_inv_mul, mul_comm] using h

/-- Hayashi, Analytical Exercise 3, p. 503: `Σ̂ = diag((1/σ²)(1/n)X'X, 1/(2σ⁴))` evaluated at a
variance `σ²` (`σ̂²` or `σ̃²`). -/
noncomputable def exerSig {n K : ℕ} (X : Matrix (Fin n) (Fin K) ℝ) (s2 : ℝ) :
    Matrix (Fin K ⊕ Fin 1) (Fin K ⊕ Fin 1) ℝ :=
  fromBlocks (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) 0 0 ((2 * s2 ^ 2)⁻¹ • 1)

omit mΩ in
/-- `Σ̂⁻¹ = diag(σ²·n(X'X)⁻¹, 2σ⁴)`. -/
theorem exer_sig_inv {n K : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin K) ℝ}
    (hX : (Xᵀ * X).det ≠ 0) {s2 : ℝ} (hs : 0 < s2) :
    (exerSig X s2)⁻¹ = fromBlocks ((s2 * n) • (Xᵀ * X)⁻¹) 0 0 ((2 * s2 ^ 2) • 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu := isUnit_iff_ne_zero.2 hX
  have hA : (s2⁻¹ • ((n : ℝ)⁻¹ • (Xᵀ * X))) * ((s2 * n) • (Xᵀ * X)⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, mul_nonsing_inv _ hu, smul_smul,
      smul_smul]
    convert one_smul ℝ (1 : Matrix (Fin K) (Fin K) ℝ) using 2
    field_simp
  have hD : ((2 * s2 ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((2 * s2 ^ 2) • 1) = 1 := by
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (by positivity), one_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [exerSig, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hA, hD, fromBlocks_one]

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)** (p. 504), the Wald statistic: with `A = (R ⋮ 0)` and
`Σ̂` at `σ̂² = SSR_U/n`, `W = n·a'[AΣ̂⁻¹A']⁻¹a = n·(Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c)/SSR_U`,
`a = Rβ̂ − c`. -/
theorem exercise_7_3_d_wald {n K r : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (n : ℝ) * ((R *ᵥ olsCoef X y - c) ⬝ᵥ
        ((fromCols R 0 * (exerSig X (olsResid X y ⬝ᵥ olsResid X y / n))⁻¹ *
          (fromCols R (0 : Matrix (Fin r) (Fin 1) ℝ))ᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) =
      n * ((R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) /
        (olsResid X y ⬝ᵥ olsResid X y) := by
  set SU := olsResid X y ⬝ᵥ olsResid X y
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : 0 < SU / n := div_pos hU (by exact_mod_cast hn)
  have hASA : fromCols R 0 * (exerSig X (SU / n))⁻¹ * (fromCols R (0 : Matrix (Fin r) (Fin 1) ℝ))ᵀ
      = SU • (R * (Xᵀ * X)⁻¹ * Rᵀ) := by
    rw [exer_sig_inv hn hX hs, fromCols_mul_fromBlocks, transpose_fromCols,
      fromCols_mul_fromRows]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, transpose_zero, Matrix.mul_smul,
      Matrix.smul_mul]
    rw [div_mul_cancel₀ _ hn', Matrix.mul_assoc]
  rw [hASA]
  have hinv : (SU • (R * (Xᵀ * X)⁻¹ * Rᵀ))⁻¹ = SU⁻¹ • (R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hU.ne', mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hW),
        one_smul])
  rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)**, the score at the restricted estimate
`θ̃ = (β̃, σ̃²)`, `σ̃² = SSR_R/n`, `ẽ = y − Xβ̃`: along every direction `d = (h, k)`,
`∂Qₙ(θ̃)/∂θ'd = (1/n)Σ s(w_t; θ̃)'d = ((1/(nσ̃²))X'ẽ)'h` (the `σ²`-component vanishes). -/
theorem exercise_7_3_d_score {n K : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) (d : (Fin K → ℝ) × ℝ) :
    (n : ℝ)⁻¹ * ∑ t, rnScore (y t, X t) (β, ssr X y β / n) d =
      ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) ⬝ᵥ d.1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ssr X y β
  have he : ∀ t, y t - X t ⬝ᵥ β = (y - X *ᵥ β) t := fun t => rfl
  have hcross : ∑ t, (y - X *ᵥ β) t * (X t ⬝ᵥ d.1) = (Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ d.1 := by
    rw [nopt_transpose]
    simp only [dotProduct, mulVec]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hSS : ∑ t, (y - X *ᵥ β) t ^ 2 = S := by simp only [S, ssr, dotProduct, sq]
  simp only [rn_score_eq, he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ t, (y - X *ᵥ β) t / (S / n) * (X t ⬝ᵥ d.1) =
      (∑ t, (y - X *ᵥ β) t * (X t ⬝ᵥ d.1)) / (S / n) by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => by ring, hcross, hSS, smul_dotProduct, smul_eq_mul]
  field_simp
  ring

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)** (p. 504), the LM statistic: with the score
`s̃ = ((1/(nσ̃²))X'ẽ, 0)` at `θ̃` (`exercise_7_3_d_score`) and `Σ̃` at `σ̃² = SSR_R/n`,
`LM = n·s̃'Σ̃⁻¹s̃ = n·ẽ'Pẽ/SSR_R`, `P = X(X'X)⁻¹X'`. -/
theorem exercise_7_3_d_lm {n K : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (β : Fin K → ℝ) (hS : 0 < ssr X y β) :
    (n : ℝ) * (Sum.elim ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ) ⬝ᵥ
        ((exerSig X (ssr X y β / n))⁻¹ *ᵥ
          Sum.elim ((n * (ssr X y β / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ))) =
      n * ((y - X *ᵥ β) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ β))) / ssr X y β := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set S := ssr X y β
  have hs : 0 < S / n := div_pos hS (by exact_mod_cast hn)
  rw [exer_sig_inv hn hX hs, fromBlocks_mulVec]
  have h1 : (fun i => Sum.elim ((n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ)
      (Sum.inl i)) = (n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β)) := rfl
  have h2 : (fun i => Sum.elim ((n * (S / n))⁻¹ • (Xᵀ *ᵥ (y - X *ᵥ β))) (0 : Fin 1 → ℝ)
      (Sum.inr i)) = 0 := rfl
  simp only [Function.comp_def, h1, h2, mulVec_zero, add_zero, sumElim_dotProduct_sumElim,
    zero_dotProduct]
  have hP : (Xᵀ *ᵥ (y - X *ᵥ β)) ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (y - X *ᵥ β))) =
      (y - X *ᵥ β) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ β)) := by
    rw [nopt_transpose, dotProduct_comm, projMat, ← mulVec_mulVec, ← mulVec_mulVec]
  simp only [smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hP]
  field_simp

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(d)**, the LR statistic: with
`Qₙ(θ) = (1/n) log L(β, σ²)`, `LR = 2n[Qₙ(θ̂) − Qₙ(θ̃)] = n[log(SSR_R/n) − log(SSR_U/n)]`
(`exercise_7_3_b`). -/
theorem exercise_7_3_d_lr {n K : ℕ} [Nonempty (Fin n)] (X : Matrix (Fin n) (Fin K) ℝ)
    (y : Fin n → ℝ) (b bt : Fin K → ℝ) (hU : 0 < ssr X y b) (hR : 0 < ssr X y bt) :
    2 * n * ((n : ℝ)⁻¹ * logLik X y b (ssr X y b / n) -
        (n : ℝ)⁻¹ * logLik X y bt (ssr X y bt / n)) =
      n * (Real.log (ssr X y bt / n) - Real.log (ssr X y b / n)) := by
  rw [exercise_7_3_b X y b hU, exercise_7_3_b X y bt hR]
  ring

omit mΩ in
/-- **Hayashi, Analytical Exercise 3(e)** (p. 504): by Hayashi Ch 1's Analytical Exercise 5
(`SSR_R − SSR_U = (Rβ̂ − c)'[R(X'X)⁻¹R']⁻¹(Rβ̂ − c) = ẽ'Pẽ`),
`W = n(SSR_R − SSR_U)/SSR_U`, `LM = n(SSR_R − SSR_U)/SSR_R` and `LR = n log(SSR_R/SSR_U)`. -/
theorem exercise_7_3_e {n K r : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (hW : (R * (Xᵀ * X)⁻¹ * Rᵀ).det ≠ 0)
    (y : Fin n → ℝ) (c : Fin r → ℝ) (hU : 0 < olsResid X y ⬝ᵥ olsResid X y)
    (hR : 0 < ssr X y (rlsCoef X y R c)) :
    n * ((R *ᵥ olsCoef X y - c) ⬝ᵥ ((R * (Xᵀ * X)⁻¹ * Rᵀ)⁻¹ *ᵥ (R *ᵥ olsCoef X y - c))) /
        (olsResid X y ⬝ᵥ olsResid X y) =
      n * (ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (olsCoef X y) ∧
    n * ((y - X *ᵥ rlsCoef X y R c) ⬝ᵥ (projMat X *ᵥ (y - X *ᵥ rlsCoef X y R c))) /
        ssr X y (rlsCoef X y R c) =
      n * (ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (rlsCoef X y R c) ∧
    (n : ℝ) * (Real.log (ssr X y (rlsCoef X y R c) / n) - Real.log (ssr X y (olsCoef X y) / n)) =
      n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) := by
  obtain ⟨e1, e2, e3, e4⟩ := exercise_1_5_b X hX R hW y c
  have hSU : ssr X y (olsCoef X y) = olsResid X y ⬝ᵥ olsResid X y := rfl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← e2, ← e1, hSU]
  · rw [← e4, ← e3, ← e2, ← e1]
  · rw [← Real.log_div (div_pos hR hn').ne' (div_pos (hSU ▸ hU) hn').ne', div_div_div_cancel_right₀
      hn'.ne']

omit mΩ in
/-- Hayashi, Analytical Exercise 3(f) (p. 505), for the statistics of the linear regression
model: `W ≥ LR ≥ LM` (F6's `exercise_7_3_f`, since `SSR_U ≤ SSR_R`). -/
theorem exercise_7_3_f' {n K r : ℕ} (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (R : Matrix (Fin r) (Fin K) ℝ) (y : Fin n → ℝ) (c : Fin r → ℝ)
    (hU : 0 < ssr X y (olsCoef X y)) :
    n * ((ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) / ssr X y (olsCoef X y)) ≥
        n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) ∧
      n * Real.log (ssr X y (rlsCoef X y R c) / ssr X y (olsCoef X y)) ≥
        n * ((ssr X y (rlsCoef X y R c) - ssr X y (olsCoef X y)) /
          ssr X y (rlsCoef X y R c)) :=
  Econometrics.ExtremumEstimators.exercise_7_3_f (Nat.cast_nonneg n) hU
    (eq_1_2_1 X hX y (rlsCoef X y R c)).2

end Hayashi.ExtremumEstimators

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions of Hayashi Chapter 7

The Review Questions with provable claims that F6 does not cover (F6 has 7.2.1, 7.2.2, 7.2.5,
7.2.8, 7.3.4–7.3.6, 7.4.6). Several are corollaries of the example modules.

* §7.1: `review_7_1_1` (probit `E(y | x) = Φ(x'θ₀)`, NLS `m`), `review_7_1_2` (probit
  orthogonality `E[x(y − Φ(x'θ₀))] = 0`), `review_7_1_4`, `review_7_1_5`.
* §7.2: `review_7_2_3` (linear NLS identification), `review_7_2_4` (probit NLS identification),
  `review_7_2_6`, `review_7_2_7`.
* §7.3: `review_7_3_1` (`E sₙ(θ₀) = 0`, `−(1/n)E Hₙ(θ₀) = E[sₙsₙ']` for i.i.d. scores),
  `review_7_3_2`, `review_7_3_3` (printed answer corrected).
* §7.4: `review_7_4_2` (the GMM part of (7.4.18), algebra), `review_7_4_3` and `review_7_4_4`
  (without `Σ = −Ψ` the limit is a scaled `χ²`, not `χ²(1)`), `review_7_4_5` (the robust LM
  statistic (7.4.31) is asymptotically `χ²(r)`), `review_7_4_7` (the algebra of (7.4.27) for
  GMM).
* §7.5: `review_7_5_1`, `review_7_5_2`.
-/

namespace Hayashi.ExtremumEstimators

open MeasureTheory Matrix Filter Topology ProbabilityTheory
open Econometrics.SamplingDistributions Econometrics.Asymptotics Hayashi.FiniteSampleOLS
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### §7.1 -/

omit mΩ in
/-- **Hayashi, Review Question 7.1.1** (p. 455): for the probit model `E(y | x) = Φ(x'θ₀)`, so
probit can be estimated by NLS with `m(w; θ) = −(y − Φ(x'θ))²`. -/
theorem review_7_1_1 {p : ℕ} (x θ₀ : Fin p → ℝ) :
    ∑ y : Bool, (y.toNat : ℝ) * probDensity (y, x) θ₀ = normCDF (x ⬝ᵥ θ₀) :=
  prob_condMean x θ₀

/-- **Hayashi, Review Question 7.1.2** (p. 455): in the probit model (`E(y | x) = Φ(x'θ₀)`) the
orthogonality conditions `E[x·(y − Φ(x'θ₀))] = 0` hold (the law of total expectations), so
probit can be estimated by GMM with `g(w; θ) = x·(y − Φ(x'θ))`. -/
theorem review_7_1_2 {p : ℕ} {P : Measure Ω} [IsFiniteMeasure P] {y : Ω → ℝ}
    {x : Ω → Fin p → ℝ} (hx : Measurable x) {θ₀ : Fin p → ℝ} (hy : Integrable y P)
    (hcm : P[y | MeasurableSpace.comap x inferInstance] =ᵐ[P] fun ω => normCDF (x ω ⬝ᵥ θ₀))
    (hxy : ∀ i, Integrable (fun ω => x ω i * y ω) P)
    (hxΦ : ∀ i, Integrable (fun ω => x ω i * normCDF (x ω ⬝ᵥ θ₀)) P) (i : Fin p) :
    ∫ ω, x ω i * (y ω - normCDF (x ω ⬝ᵥ θ₀)) ∂P = 0 := by
  have hm : MeasurableSpace.comap x inferInstance ≤ mΩ := hx.comap_le
  have hxi : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => x ω i :=
    ((measurable_pi_apply i).comp (comap_measurable x)).stronglyMeasurable
  have h := ebas_integral_mul_condExp (mΩ := mΩ) hm hxi hy (hxy i) hcm
  simp only [mul_sub]
  rw [integral_sub (hxy i) (hxΦ i), h, sub_self]

/-- **Hayashi, Review Question 7.1.4** (pp. 455–456): `E(ε | x) = 0` gives `E[εh(x)] = 0`
(`ngmm_orth_of_condMean`), but `E(εx) = 0` does not give `E(ε | x) = 0`; with `E(εx²) ≠ 0` the
quadratic NLS model is misspecified, `θ₀` does not minimise `E[y − φ(x; θ)]²`, and NLS is not
consistent (`ngmm_rq714`, `ngmm_not_consistent`). -/
theorem review_7_1_4 :
    let x : Fin 3 → ℝ := fun ω => (ω : ℝ) - 1
    let ε : Fin 3 → ℝ := fun ω => x ω ^ 2 - 2 / 3
    (∫ ω, ε ω * x ω ∂ngmmUnif = 0) ∧ (∫ ω, ε ω * x ω ^ 2 ∂ngmmUnif = 2 / 9) ∧
      ¬ (ngmmUnif[ε | MeasurableSpace.comap x inferInstance] =ᵐ[ngmmUnif] fun _ => 0) ∧
      ∫ ω, (ε ω - ngmmQuad (x ω) ![-2 / 3, 0, 1]) ^ 2 ∂ngmmUnif <
        ∫ ω, (ε ω - ngmmQuad (x ω) 0) ^ 2 ∂ngmmUnif :=
  ngmm_rq714

/-- **Hayashi, Review Question 7.1.5** (p. 456): GMM is not invariant to reparameterisation
(`ngmm_not_invariant`). -/
theorem review_7_1_5 :
    let Qn : ℝ → ℝ := fun θ => -(1 / 2) * 1 * (2 - θ * 1) ^ 2
    let Qt : ℝ → ℝ := fun lam => -(1 / 2) * 1 * (1 - lam * 2) ^ 2
    (¬ ∀ θ > 0, Qn θ = Qt (1 / θ)) ∧ ¬ ∀ lam > 0, Qt lam = Qn (1 / lam) :=
  ngmm_not_invariant

/-! ### §7.2 -/

/-- **Hayashi, Review Question 7.2.3** (p. 468): for linear NLS, `φ(x; θ) = x'θ`, conditional
mean identification holds if `E(xx')` is nonsingular: `P{x'θ ≠ x'θ₀} > 0` for `θ ≠ θ₀` (so NLS
identification holds by (7.2.10), F6's `eq_7_2_10`). -/
theorem review_7_2_3 {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) {θ θ₀ : Fin p → ℝ}
    (hne : θ ≠ θ₀) : P {ω | x ω ⬝ᵥ θ ≠ x ω ⬝ᵥ θ₀} ≠ 0 := by
  have h := ebas_measure_ne hx hdet (sub_ne_zero.2 hne)
  simpa only [dotProduct_sub, ne_eq, sub_eq_zero] using h

/-- **Hayashi, Review Question 7.2.4** (p. 469): for probit estimated by NLS
(`φ(x; θ) = Φ(x'θ)`), conditional mean identification holds if `E(xx')` is nonsingular:
`P{Φ(x'θ) ≠ Φ(x'θ₀)} > 0` for `θ ≠ θ₀` (`Φ` strictly increasing). -/
theorem review_7_2_4 {p : ℕ} {P : Measure Ω} {x : Ω → Fin p → ℝ}
    (hx : ∀ i, MemLp (fun ω => x ω i) 2 P) (hdet : (ebasMxx P x).det ≠ 0) {θ θ₀ : Fin p → ℝ}
    (hne : θ ≠ θ₀) : P {ω | normCDF (x ω ⬝ᵥ θ) ≠ normCDF (x ω ⬝ᵥ θ₀)} ≠ 0 := by
  have h := review_7_2_3 hx hdet hne
  refine fun H => h (measure_mono_null (fun ω hω => ?_) H)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact fun he => hω (ncdf_strictMono.injective he)

omit mΩ in
/-- **Hayashi, Review Question 7.2.6** (p. 469): the rank condition is the identification
condition of Proposition 7.7 for linear GMM (`ngmm_rank`). -/
theorem review_7_2_6 {K L : ℕ} (Sxz : Matrix (Fin K) (Fin L) ℝ) (θ₀ : Fin L → ℝ) :
    (∀ θ, θ ≠ θ₀ → Sxz *ᵥ θ₀ - Sxz *ᵥ θ ≠ 0) ↔ Sxz.rank = L :=
  ngmm_rank Sxz θ₀

omit mΩ in
/-- **Hayashi, Review Question 7.2.7** (p. 469): the linear GMM objective is concave for
positive semidefinite `Ŵ`, with Hessian `−S_xz'ŴS_xz` (`ngmm_concave`, `ngmm_hessian`). -/
theorem review_7_2_7 {K L : ℕ} (s : Fin K → ℝ) (S : Matrix (Fin K) (Fin L) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (hpsd : ∀ u, 0 ≤ u ⬝ᵥ (W *ᵥ u)) :
    ConcaveOn ℝ Set.univ (fun θ => -(1 / 2) * ((s - S *ᵥ θ) ⬝ᵥ (W *ᵥ (s - S *ᵥ θ)))) ∧
      ∀ θ h k : Fin L → ℝ,
        HasDerivAt (fun t : ℝ => (-((-S)ᵀ *ᵥ (W *ᵥ (s + (-S) *ᵥ (θ + t • h))))) ⬝ᵥ k)
          (h ⬝ᵥ ((-(Sᵀ * W * S)) *ᵥ k)) 0 :=
  ⟨ngmm_concave s S hpsd, ngmm_hessian s S hW⟩

/-! ### §7.3 -/

/-- **Hayashi, Review Question 7.3.1** (p. 486): with `sₙ = (1/n)Σ s(w_t; θ₀)` and
`Hₙ = (1/n)Σ H(w_t; θ₀)` for i.i.d. observations (pairwise independent, identically
distributed scores with mean zero and finite second moments) and the information matrix
equality `−E[H(w_t; θ₀)] = E[s s']`: `E[sₙ] = 0` and `−(1/n)E[Hₙ] = E[sₙsₙ']`. -/
theorem review_7_3_1 {p : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → Ω → Fin p → ℝ} {H : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hs2 : ∀ t i, MemLp (fun ω => s t ω i) 2 P) (hs0 : ∀ t i, ∫ ω, s t ω i ∂P = 0)
    (hind : ∀ t u, t ≠ u → IndepFun (s t) (s u) P)
    (hss : ∀ t i j, ∫ ω, s t ω i * s t ω j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P)
    (hHi : ∀ t i j, Integrable (fun ω => H t ω i j) P)
    (hH : ∀ t i j, ∫ ω, H t ω i j ∂P = ∫ ω, H 0 ω i j ∂P)
    (hime : ∀ i j, -∫ ω, H 0 ω i j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P)
    {n : ℕ} (hn : 0 < n) (i j : Fin p) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i ∂P = 0 ∧
      -(n : ℝ)⁻¹ * ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, H t ω i j ∂P =
        ∫ ω, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i) *
          ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω j) ∂P := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsi : ∀ t i, Integrable (fun ω => s t ω i) P := fun t i => (hs2 t i).integrable one_le_two
  have hcross : ∀ t u, ∫ ω, s t ω i * s u ω j ∂P =
      if t = u then ∫ ω, s 0 ω i * s 0 ω j ∂P else 0 := by
    intro t u
    split_ifs with htu
    · rw [htu]
      exact hss u i j
    · have hi := (hind t u htu).comp (measurable_pi_apply i) (measurable_pi_apply j)
      have h := hi.integral_mul_eq_mul_integral (hsi t i).aestronglyMeasurable
        (hsi u j).aestronglyMeasurable
      simp only [Function.comp_def, Pi.mul_apply] at h
      rw [h, hs0 t i, zero_mul]
  have hprod : ∀ t u, Integrable (fun ω => s t ω i * s u ω j) P := fun t u =>
    (hs2 t i).integrable_mul (hs2 u j)
  refine ⟨?_, ?_⟩
  · rw [integral_const_mul, integral_finsetSum _ fun t _ => hsi t i]
    simp [hs0]
  · have hL : ∫ ω, (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, H t ω i j ∂P = ∫ ω, H 0 ω i j ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun t _ => hHi t i j]
      simp only [hH, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hinner : ∀ t ∈ Finset.range n,
        ∫ ω, ∑ u ∈ Finset.range n, s t ω i * s u ω j ∂P = ∫ ω, s 0 ω i * s 0 ω j ∂P := by
      intro t ht
      rw [integral_finsetSum _ fun u _ => hprod t u, Finset.sum_congr rfl fun u _ => hcross t u,
        Finset.sum_ite_eq]
      simp [Finset.mem_range.1 ht]
    have e : (fun ω => ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω i) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, s t ω j)) =
        fun ω => (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, ∑ u ∈ Finset.range n, s t ω i * s u ω j := by
      funext ω
      rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    rw [hL, e, integral_const_mul, integral_finsetSum _ fun t _ =>
      integrable_finsetSum _ fun u _ => hprod t u, Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hime]
    field_simp

/-- **Hayashi, Review Question 7.3.2** (p. 486): the conditional information matrix equality for
the linear regression model (`rn_cond_ime`). -/
theorem review_7_3_2 {K : ℕ} (x β₀ : Fin K → ℝ) {s2 : ℝ} (hs : 0 < s2) :
    (∀ d, ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d ∂gaussianReal 0 (Real.toNNReal s2) = 0) ∧
      (∀ d d', -∫ e, rnHess (x ⬝ᵥ β₀ + e, x) (β₀, s2) d d' ∂gaussianReal 0 (Real.toNNReal s2) =
        ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2)) ∧
      ∀ d d', ∫ e, rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d * rnScore (x ⬝ᵥ β₀ + e, x) (β₀, s2) d'
          ∂gaussianReal 0 (Real.toNNReal s2) =
        (x ⬝ᵥ d.1) * (x ⬝ᵥ d'.1) / s2 + d.2 * d'.2 / (2 * s2 ^ 2) :=
  rn_cond_ime x β₀ hs

omit mΩ in
/-- **Hayashi, Review Question 7.3.3** (p. 486), corrected: the first estimator (7.3.14) of
`Avar(θ̂)` at the ML estimate is `diag(σ̂²((1/n)Σ x_t x_t')⁻¹, 2σ̂⁴)`, so its `β`-block **is**
`σ̂²((1/n)Σ x_t x_t')⁻¹`; the printed answer "No" is wrong for (7.3.14) (`rn_first_avar`). It is
right for the second estimator (7.3.15) (`rn_opg_ne`). -/
theorem review_7_3_3 {K n : ℕ} (hn : 0 < n) (X : Matrix (Fin n) (Fin K) ℝ)
    (hX : (Xᵀ * X).det ≠ 0) (y : Fin n → ℝ) (hS : 0 < olsResid X y ⬝ᵥ olsResid X y) :
    (-rnHmat X y (olsCoef X y, olsResid X y ⬝ᵥ olsResid X y / n))⁻¹ =
      fromBlocks ((olsResid X y ⬝ᵥ olsResid X y / n) • ((n : ℝ)⁻¹ • (Xᵀ * X))⁻¹) 0 0
        ((2 * (olsResid X y ⬝ᵥ olsResid X y / n) ^ 2) • 1) :=
  (rn_first_avar hn X hX y hS).2

/-! ### §7.4 -/

omit mΩ in
/-- **Hayashi, Review Question 7.4.2** (p. 496), the GMM part of (7.4.18): with
`∂Qₙ(θ)/∂θ = −Gₙ(θ)'Ŵgₙ(θ)` and the mean value expansion `gₙ(θ̃) = gₙ(θ₀) + Gₙ(θ̄)(θ̃ − θ₀)`
(row-wise mean values, F6's `eq_7_3_5`),
`√n ∂Qₙ(θ̃)/∂θ = −Gₙ(θ̃)'Ŵ√n gₙ(θ₀) − Gₙ(θ̃)'ŴGₙ(θ̄)√n(θ̃ − θ₀)`. -/
theorem review_7_4_2 {p K : ℕ} (G Gbar : Matrix (Fin K) (Fin p) ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (g0 : Fin K → ℝ) (θt θ₀ : Fin p → ℝ) (c : ℝ) :
    c • (-(Gᵀ *ᵥ (W *ᵥ (g0 + Gbar *ᵥ (θt - θ₀))))) =
      -(Gᵀ *ᵥ (W *ᵥ (c • g0))) - (Gᵀ * W * Gbar) *ᵥ (c • (θt - θ₀)) := by
  simp only [mulVec_add, mulVec_smul, smul_neg, smul_add, ← mulVec_mulVec]
  abel

/-- The scalar trinity limit without `Σ = −Ψ`: if `√n(θ̂ − θ₀) →d N(0, Σ/Ψ²)` (written
`(√Σ/(−Ψ))Z`, `Z ~ N(0, 1)`), the limit of `n(θ̂ − θ₀)²(−Ψ)` is `(Σ/(−Ψ))Z²`, which is
`χ²(1)` if and only if `Σ = −Ψ`. -/
theorem rq_scaled_chisq {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) :
    HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) ↔
      sig = -psi := by
  have hp : 0 < -psi := neg_pos.2 hpsi
  have hf : (fun z : ℝ => -psi * (√sig / -psi * z) ^ 2) = fun z => sig / -psi * z ^ 2 := by
    funext z
    rw [mul_pow, div_pow, Real.sq_sqrt hsig.le]
    field_simp
  have hz2 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := ncdf_setIntegral_eq MeasurableSet.univ fun z : ℝ => z ^ 2
    simp only [Measure.restrict_univ] at h
    rw [h]
    have := (rn_std_moments).2.2.1
    rw [← this]
    congr 1
    funext z
    ring
  rw [hf]
  constructor
  · intro h
    have h1 := h.integral_comp (f := id) aestronglyMeasurable_id
    have h2 := chisq_sq_gaussian.integral_comp (f := id) aestronglyMeasurable_id
    simp only [Function.comp_def, id] at h1 h2
    rw [integral_const_mul, hz2, mul_one] at h1
    rw [hz2] at h2
    rw [← h2] at h1
    have hpne : psi ≠ 0 := hpsi.ne
    field_simp at h1
    linarith
  · intro h
    rw [h, div_self hp.ne']
    simpa using chisq_sq_gaussian

/-- **Hayashi, Review Question 7.4.3** (p. 496): the LR statistic is not asymptotically `χ²`
without `Σ = −Ψ`: in the scalar case its limit `(Σ/(−Ψ))Z²` (from (7.4.27)) has law `χ²(1)` if
and only if `Σ = −Ψ` (`rq_scaled_chisq`). -/
theorem review_7_4_3 {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) :
    HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) ↔
      sig = -psi :=
  rq_scaled_chisq hpsi hsig

/-- **Hayashi, Review Question 7.4.4** (p. 496): with serially correlated `w_t`, the statistics
of Table 7.2 estimate `Avar` by `E[s s'] = −Ψ` while `√n(θ̂ − θ₀)` has the long-run variance
`Σ ≠ E[s s']` in its sandwich; in the scalar case each statistic's limit is `(Σ/(−Ψ))Z²`, which
is `χ²(1)` only if `Σ = −Ψ`: none of the three is asymptotically `χ²` in general. -/
theorem review_7_4_4 {psi sig : ℝ} (hpsi : psi < 0) (hsig : 0 < sig) (hne : sig ≠ -psi) :
    ¬ HasLaw (fun z => -psi * (√sig / -psi * z) ^ 2) (chiSq 1) (gaussianReal 0 1) :=
  fun h => hne ((rq_scaled_chisq hpsi hsig).1 h)

omit mΩ in
/-- **Hayashi, Review Question 7.4.5** (p. 496), the algebra of (7.4.31): with the Lagrange
first-order condition `∂Qₙ(θ̃)/∂θ = −Ã'γₙ`, the robust LM statistic
`n(∂Qₙ/∂θ)'Ψ̃⁻¹Ã'[ÃΨ̃⁻¹Σ̃Ψ̃⁻¹Ã']⁻¹ÃΨ̃⁻¹(∂Qₙ/∂θ)` equals `(√nγₙ)'B̃M̃⁻¹B̃(√nγₙ)` with
`B̃ = ÃΨ̃⁻¹Ã'`, `M̃ = ÃΨ̃⁻¹Σ̃Ψ̃⁻¹Ã'`. -/
theorem review_7_4_5_alg {p r : ℕ} (A : Matrix (Fin r) (Fin p) ℝ)
    (Psi Sig : Matrix (Fin p) (Fin p) ℝ) (γ : Fin r → ℝ) (n : ℝ) (hn : 0 ≤ n) :
    n * ((-(Aᵀ *ᵥ γ)) ⬝ᵥ ((Psi⁻¹ * Aᵀ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹ * A * Psi⁻¹) *ᵥ
        (-(Aᵀ *ᵥ γ)))) =
      (√n • γ) ⬝ᵥ (((A * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Aᵀ)) *ᵥ
        (√n • γ)) := by
  set M := (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ)⁻¹
  have e1 : (-(Aᵀ *ᵥ γ)) ⬝ᵥ ((Psi⁻¹ * Aᵀ * M * A * Psi⁻¹) *ᵥ (-(Aᵀ *ᵥ γ))) =
      γ ⬝ᵥ (((A * Psi⁻¹ * Aᵀ) * M * (A * Psi⁻¹ * Aᵀ)) *ᵥ γ) := by
    rw [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, nopt_transpose, dotProduct_comm]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [e1, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hn]

omit mΩ in
/-- Hayashi, Review Question 7.4.5: `Avar(√nγₙ) = B⁻¹MB⁻¹` (the first equality in (7.4.23),
valid without `Σ = −Ψ`) has inverse `BM⁻¹B`, `B = AΨ⁻¹A'`, `M = AΨ⁻¹ΣΨ⁻¹A'`. -/
theorem review_7_4_5_inv {r : ℕ} {B M : Matrix (Fin r) (Fin r) ℝ} (hB : B.det ≠ 0)
    (hM : M.det ≠ 0) : (B⁻¹ * M * B⁻¹)⁻¹ = B * M⁻¹ * B := by
  refine Matrix.inv_eq_right_inv ?_
  have hBu := isUnit_iff_ne_zero.2 hB
  have hMu := isUnit_iff_ne_zero.2 hM
  calc B⁻¹ * M * B⁻¹ * (B * M⁻¹ * B) = B⁻¹ * M * (B⁻¹ * B) * M⁻¹ * B := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [nonsing_inv_mul _ hBu, Matrix.mul_one, Matrix.mul_assoc B⁻¹,
          mul_nonsing_inv _ hMu, Matrix.mul_one, nonsing_inv_mul _ hBu]

/-- **Hayashi, Review Question 7.4.5** (p. 496): the robust LM statistic (7.4.31) is
asymptotically `χ²(r)` without `Σ = −Ψ`: if `√nγₙ →d N(0, V)` with `V = B⁻¹MB⁻¹` positive
definite (the first equality in (7.4.23)) and `Ã, Ψ̃, Σ̃ →p A, Ψ, Σ`, then
`LM = (√nγₙ)'B̃M̃⁻¹B̃(√nγₙ) →d Z'V⁻¹Z ~ χ²(r)`. -/
theorem review_7_4_5 {Ω' : Type*} [MeasurableSpace Ω'] {p r : ℕ} (hr : 0 < r) {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    {A : Matrix (Fin r) (Fin p) ℝ} {Psi Sig : Matrix (Fin p) (Fin p) ℝ}
    (hPsi : Psi.det ≠ 0) (hB : (A * Psi⁻¹ * Aᵀ).det ≠ 0)
    (hM : (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ).det ≠ 0)
    (hV : ((A * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹).PosDef)
    (hd : TendstoInDistribution d atTop Z (fun _ => P) P')
    (hZ : HasLaw Z (multivariateGaussian 0
      ((A * Psi⁻¹ * Aᵀ)⁻¹ * (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)) P')
    {At : ℕ → Ω → Matrix (Fin r) (Fin p) ℝ} {Psit Sigt : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : PlimMat P At A) (hPs : PlimMat P Psit Psi) (hSg : PlimMat P Sigt Sig)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (d n ω)
      (mulVecE ((At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
        (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
        (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (d n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (d n ω)
      (mulVecE ((At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
        (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
        (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (d n ω))) atTop
      (fun ω => inner ℝ (Z ω) (mulVecE ((A * Psi⁻¹ * Aᵀ)⁻¹ *
        (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)⁻¹ (Z ω))) (fun _ => P) P' ∧
      HasLaw (fun ω => inner ℝ (Z ω) (mulVecE ((A * Psi⁻¹ * Aᵀ)⁻¹ *
        (A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ) * (A * Psi⁻¹ * Aᵀ)⁻¹)⁻¹ (Z ω))) (chiSq r) P' := by
  set B := A * Psi⁻¹ * Aᵀ
  set M := A * Psi⁻¹ * Sig * Psi⁻¹ * Aᵀ
  have hPi := cmt_plimMat_inv hPs hPsi
  have hAt := Hayashi.SingleEquationGMM.gasy_plimMat_transpose hA
  have hBt : PlimMat P (fun n ω => At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) B :=
    cmt_plimMat_mul (cmt_plimMat_mul hA hPi) hAt
  have hMt : PlimMat P (fun n ω => At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)
      M := cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul (cmt_plimMat_mul hA hPi) hSg) hPi)
        hAt
  have hW : PlimMat P (fun n ω => (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ) *
      (At n ω * (Psit n ω)⁻¹ * Sigt n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)⁻¹ *
      (At n ω * (Psit n ω)⁻¹ * (At n ω)ᵀ)) (B⁻¹ * M * B⁻¹)⁻¹ := by
    rw [review_7_4_5_inv hB hM]
    exact cmt_plimMat_mul (cmt_plimMat_mul hBt (cmt_plimMat_inv hMt hM)) hBt
  refine ⟨slutsky_quadForm hd hW hm, ?_⟩
  have h := Econometrics.ExtremumEstimators.trin_chisq hr hV.posSemidef hZ 1
    (by simpa using hV)
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [mulVecE]

omit mΩ in
/-- **Hayashi, Review Question 7.4.7** (p. 497), the algebra of (7.4.27) for GMM: with
`Qₙ(θ) = −½gₙ(θ)'Ŵgₙ(θ)` (symmetric `Ŵ`), the expansion (7.4.33)
`gₙ(θ̃) = gₙ(θ̂) + Gₙ(θ̂)(θ̃ − θ̂) + ρₙ` and the first-order condition `Gₙ(θ̂)'Ŵgₙ(θ̂) = 0`,
`2n[Qₙ(θ̂) − Qₙ(θ̃)] = n(θ̃ − θ̂)'G'ŴG(θ̃ − θ̂) + n[2gₙ(θ̂)'Ŵρₙ + 2(GΔ)'Ŵρₙ + ρₙ'Ŵρₙ]`,
`Δ = θ̃ − θ̂`, exactly (the cross term `gₙ(θ̂)'ŴGΔ` vanishes by the first-order condition). The
remaining `o_p` step (the bracket vanishes when `√nρₙ →p 0`) is not formalised. -/
theorem review_7_4_7 {p K : ℕ} (g : Fin K → ℝ) (G : Matrix (Fin K) (Fin p) ℝ)
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : Wᵀ = W) (hfoc : Gᵀ *ᵥ (W *ᵥ g) = 0)
    (Δ : Fin p → ℝ) (ρ : Fin K → ℝ) (n : ℝ) :
    2 * n * (-(1 / 2) * (g ⬝ᵥ (W *ᵥ g)) -
        -(1 / 2) * ((g + G *ᵥ Δ + ρ) ⬝ᵥ (W *ᵥ (g + G *ᵥ Δ + ρ)))) =
      n * (Δ ⬝ᵥ ((Gᵀ * W * G) *ᵥ Δ)) +
        n * (2 * (g ⬝ᵥ (W *ᵥ ρ)) + 2 * ((G *ᵥ Δ) ⬝ᵥ (W *ᵥ ρ)) + ρ ⬝ᵥ (W *ᵥ ρ)) := by
  have hcross : (G *ᵥ Δ) ⬝ᵥ (W *ᵥ g) = 0 := by
    rw [← nopt_transpose, hfoc, zero_dotProduct]
  have hq : Δ ⬝ᵥ ((Gᵀ * W * G) *ᵥ Δ) = (G *ᵥ Δ) ⬝ᵥ (W *ᵥ (G *ᵥ Δ)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm, nopt_transpose, dotProduct_comm]
  rw [hq]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, nopt_symm hW g (G *ᵥ Δ),
    nopt_symm hW g ρ, nopt_symm hW (G *ᵥ Δ) ρ, hcross]
  ring

/-! ### §7.5 -/

/-- **Hayashi, Review Question 7.5.1** (p. 500): if `Qₙ` is concave, the Newton–Raphson step
does not decrease the quadratic approximation: with `H` symmetric, nonsingular and equal to the
second derivative of `Qₙ` along every line through `θ̂_j`,
`Qₙ(θ̂_j) + s'Δ + ½Δ'HΔ − Qₙ(θ̂_j) = −½Δ'HΔ ≥ 0` (`nopt_nr_gain`, `nopt_concave_nsd`). -/
theorem review_7_5_1 {p : ℕ} {Qn : (Fin p → ℝ) → ℝ} (hc : ConcaveOn ℝ Set.univ Qn)
    (θj : Fin p → ℝ) (s : Fin p → ℝ) {H : Matrix (Fin p) (Fin p) ℝ} (hdet : H.det ≠ 0)
    (hd : ∀ v, Differentiable ℝ fun t : ℝ => Qn (θj + t • v))
    (h2 : ∀ v, HasDerivAt (deriv fun t : ℝ => Qn (θj + t • v)) (v ⬝ᵥ (H *ᵥ v)) 0) :
    Qn θj ≤ noptQuad (Qn θj) s H θj (noptNR s H θj) := by
  have hg := nopt_nr_gain (Qn θj) s hdet θj
  have := nopt_concave_nsd hc θj (noptNR s H θj - θj) (hd _) (h2 _)
  linarith

/-- **Hayashi, Review Question 7.5.2** ((7.5.12), p. 500): Gauss–Newton for NLS
(`nopt_gn_nls`). -/
theorem review_7_5_2 {p n : ℕ} (hn : 0 < n) (D : Matrix (Fin n) (Fin p) ℝ)
    (hD : (Dᵀ * D).det ≠ 0) (r : Fin n → ℝ) (θj : Fin p → ℝ) :
    IsMaxOn (fun θ => -(n : ℝ)⁻¹ * ((r - D *ᵥ (θ - θj)) ⬝ᵥ (r - D *ᵥ (θ - θj)))) Set.univ
        (θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r))) ∧
      θj + ((n : ℝ)⁻¹ • (Dᵀ * D))⁻¹ *ᵥ ((n : ℝ)⁻¹ • (Dᵀ *ᵥ r)) = θj + olsCoef D r :=
  nopt_gn_nls hn D hD r θj

end Hayashi.ExtremumEstimators

set_option linter.style.longLine false
#print axioms Hayashi.ExtremumEstimators.ebasMxx
#print axioms Hayashi.ExtremumEstimators.ebas_memLp_dot
#print axioms Hayashi.ExtremumEstimators.ebas_integrable_mul
#print axioms Hayashi.ExtremumEstimators.ebas_integrable_dot
#print axioms Hayashi.ExtremumEstimators.ebas_mulVec
#print axioms Hayashi.ExtremumEstimators.ebas_bilin
#print axioms Hayashi.ExtremumEstimators.ebas_quad
#print axioms Hayashi.ExtremumEstimators.ebas_measure_ne
#print axioms Hayashi.ExtremumEstimators.ebas_integral_mul_condExp
#print axioms Hayashi.ExtremumEstimators.ebas_weighted_quad
#print axioms Hayashi.ExtremumEstimators.ebas_weighted_det
#print axioms Hayashi.ExtremumEstimators.probDensity
#print axioms Hayashi.ExtremumEstimators.probLin
#print axioms Hayashi.ExtremumEstimators.eq_7_1_14
#print axioms Hayashi.ExtremumEstimators.prob_pos
#print axioms Hayashi.ExtremumEstimators.prob_density
#print axioms Hayashi.ExtremumEstimators.prob_condMean
#print axioms Hayashi.ExtremumEstimators.prob_measurable
#print axioms Hayashi.ExtremumEstimators.eq_7_1_15
#print axioms Hayashi.ExtremumEstimators.eq_7_2_4
#print axioms Hayashi.ExtremumEstimators.eq_7_2_5
#print axioms Hayashi.ExtremumEstimators.example_7_6
#print axioms Hayashi.ExtremumEstimators.eq_7_2_14
#print axioms Hayashi.ExtremumEstimators.prob_abs_dot_le
#print axioms Hayashi.ExtremumEstimators.footnote_9
#print axioms Hayashi.ExtremumEstimators.example_7_9_ident
#print axioms Hayashi.ExtremumEstimators.example_7_9_integrable
#print axioms Hayashi.ExtremumEstimators.example_7_9
#print axioms Hayashi.ExtremumEstimators.probCoin
#print axioms Hayashi.ExtremumEstimators.prob_coin_isProbabilityMeasure
#print axioms Hayashi.ExtremumEstimators.example_7_9_instance
#print axioms Hayashi.ExtremumEstimators.probScoreFac
#print axioms Hayashi.ExtremumEstimators.probHessFac
#print axioms Hayashi.ExtremumEstimators.prob_deriv_pdf
#print axioms Hayashi.ExtremumEstimators.prob_one_sub_pos
#print axioms Hayashi.ExtremumEstimators.prob_scoreFac_true
#print axioms Hayashi.ExtremumEstimators.prob_scoreFac_false
#print axioms Hayashi.ExtremumEstimators.prob_hessFac_true
#print axioms Hayashi.ExtremumEstimators.prob_hessFac_false
#print axioms Hayashi.ExtremumEstimators.prob_line
#print axioms Hayashi.ExtremumEstimators.prob_hasDerivAt_log
#print axioms Hayashi.ExtremumEstimators.eq_7_3_21
#print axioms Hayashi.ExtremumEstimators.prob_hasDerivAt_scoreFac
#print axioms Hayashi.ExtremumEstimators.eq_7_3_22
#print axioms Hayashi.ExtremumEstimators.example_7_11_braces
#print axioms Hayashi.ExtremumEstimators.example_7_11_printed_false
#print axioms Hayashi.ExtremumEstimators.eq_7_3_26
#print axioms Hayashi.ExtremumEstimators.eq_7_3_23
#print axioms Hayashi.ExtremumEstimators.prob_integral_bool
#print axioms Hayashi.ExtremumEstimators.prob_cond_pointwise
#print axioms Hayashi.ExtremumEstimators.eq_7_3_24
#print axioms Hayashi.ExtremumEstimators.example_7_11_nonsing
#print axioms Hayashi.ExtremumEstimators.eq_7_3_24_instance
#print axioms Hayashi.ExtremumEstimators.nrLogF
#print axioms Hayashi.ExtremumEstimators.nrDens
#print axioms Hayashi.ExtremumEstimators.nr_dens_pos
#print axioms Hayashi.ExtremumEstimators.nr_log_dens
#print axioms Hayashi.ExtremumEstimators.nr_dens_lintegral
#print axioms Hayashi.ExtremumEstimators.nr_dens_measurable
#print axioms Hayashi.ExtremumEstimators.eq_7_1_13
#print axioms Hayashi.ExtremumEstimators.nrX
#print axioms Hayashi.ExtremumEstimators.nrY
#print axioms Hayashi.ExtremumEstimators.nr_mObjective
#print axioms Hayashi.ExtremumEstimators.example_7_2
#print axioms Hayashi.ExtremumEstimators.nrTau
#print axioms Hayashi.ExtremumEstimators.nrTauInv
#print axioms Hayashi.ExtremumEstimators.nrLogFt
#print axioms Hayashi.ExtremumEstimators.nrLin
#print axioms Hayashi.ExtremumEstimators.eq_7_2_7
#print axioms Hayashi.ExtremumEstimators.nr_logF_measurable
#print axioms Hayashi.ExtremumEstimators.nr_logFt_concave
#print axioms Hayashi.ExtremumEstimators.example_7_7
#print axioms Hayashi.ExtremumEstimators.example_7_7_not_concave
#print axioms Hayashi.ExtremumEstimators.nr_section_null
#print axioms Hayashi.ExtremumEstimators.example_7_8_ident
#print axioms Hayashi.ExtremumEstimators.example_7_8_moment
#print axioms Hayashi.ExtremumEstimators.example_7_8_integrable
#print axioms Hayashi.ExtremumEstimators.example_7_8
#print axioms Hayashi.ExtremumEstimators.example_7_8_instance
#print axioms Hayashi.ExtremumEstimators.rnScoreB
#print axioms Hayashi.ExtremumEstimators.rnScoreS
#print axioms Hayashi.ExtremumEstimators.rnScore
#print axioms Hayashi.ExtremumEstimators.rnHess
#print axioms Hayashi.ExtremumEstimators.rn_score_eq
#print axioms Hayashi.ExtremumEstimators.eq_7_3_17_score
#print axioms Hayashi.ExtremumEstimators.eq_7_3_17_hessian
#print axioms Hayashi.ExtremumEstimators.eq_7_3_17_outer
#print axioms Hayashi.ExtremumEstimators.rn_pow_pdf
#print axioms Hayashi.ExtremumEstimators.rn_pow_one_pdf
#print axioms Hayashi.ExtremumEstimators.rn_std_moments
#print axioms Hayashi.ExtremumEstimators.rn_gauss_map
#print axioms Hayashi.ExtremumEstimators.rn_gauss_pow
#print axioms Hayashi.ExtremumEstimators.rn_gauss_moments
#print axioms Hayashi.ExtremumEstimators.rn_score_poly
#print axioms Hayashi.ExtremumEstimators.rn_hess_poly
#print axioms Hayashi.ExtremumEstimators.rn_cond_ime
#print axioms Hayashi.ExtremumEstimators.rn_indep_poly
#print axioms Hayashi.ExtremumEstimators.eq_7_3_18
#print axioms Hayashi.ExtremumEstimators.eq_7_3_18_instance
#print axioms Hayashi.ExtremumEstimators.rn_plim_const
#print axioms Hayashi.ExtremumEstimators.rn_plim_sum
#print axioms Hayashi.ExtremumEstimators.rn_plim_dot
#print axioms Hayashi.ExtremumEstimators.rn_plim_mulVec
#print axioms Hayashi.ExtremumEstimators.rnHbarF
#print axioms Hayashi.ExtremumEstimators.eq_7_3_19
#print axioms Hayashi.ExtremumEstimators.rnHbar
#print axioms Hayashi.ExtremumEstimators.rn_hbar_ml
#print axioms Hayashi.ExtremumEstimators.rnBasis
#print axioms Hayashi.ExtremumEstimators.rnHmat
#print axioms Hayashi.ExtremumEstimators.rn_first_avar
#print axioms Hayashi.ExtremumEstimators.rnOPG
#print axioms Hayashi.ExtremumEstimators.rnX0
#print axioms Hayashi.ExtremumEstimators.rnY0
#print axioms Hayashi.ExtremumEstimators.rn_opg_ne
#print axioms Hayashi.ExtremumEstimators.nmMean
#print axioms Hayashi.ExtremumEstimators.nmSS
#print axioms Hayashi.ExtremumEstimators.nmLogF
#print axioms Hayashi.ExtremumEstimators.nm_logF_eq
#print axioms Hayashi.ExtremumEstimators.eq_7_1_8
#print axioms Hayashi.ExtremumEstimators.nm_ss_decomp
#print axioms Hayashi.ExtremumEstimators.example_7_1_ml
#print axioms Hayashi.ExtremumEstimators.nmG
#print axioms Hayashi.ExtremumEstimators.example_7_1_gmm
#print axioms Hayashi.ExtremumEstimators.noptQuad
#print axioms Hayashi.ExtremumEstimators.noptNR
#print axioms Hayashi.ExtremumEstimators.nopt_symm
#print axioms Hayashi.ExtremumEstimators.nopt_expand
#print axioms Hayashi.ExtremumEstimators.eq_7_5_3
#print axioms Hayashi.ExtremumEstimators.eq_7_5_3_max
#print axioms Hayashi.ExtremumEstimators.nopt_nr_gain
#print axioms Hayashi.ExtremumEstimators.nopt_concave_nsd
#print axioms Hayashi.ExtremumEstimators.eq_7_5_4
#print axioms Hayashi.ExtremumEstimators.eq_7_5_6
#print axioms Hayashi.ExtremumEstimators.eq_7_5_7
#print axioms Hayashi.ExtremumEstimators.nopt_transpose
#print axioms Hayashi.ExtremumEstimators.nopt_gmm_grad
#print axioms Hayashi.ExtremumEstimators.nopt_gmm_hess
#print axioms Hayashi.ExtremumEstimators.nopt_gn_eq_nr
#print axioms Hayashi.ExtremumEstimators.eq_7_5_9
#print axioms Hayashi.ExtremumEstimators.eq_7_5_10
#print axioms Hayashi.ExtremumEstimators.eq_7_5_11
#print axioms Hayashi.ExtremumEstimators.nopt_gn_nls
#print axioms Hayashi.ExtremumEstimators.nopt_newton_step
#print axioms Hayashi.ExtremumEstimators.nopt_newton_converges
#print axioms Hayashi.ExtremumEstimators.nopt_newton_instance
#print axioms Hayashi.ExtremumEstimators.eq_7_1_19
#print axioms Hayashi.ExtremumEstimators.ngmmCES
#print axioms Hayashi.ExtremumEstimators.example_7_4
#print axioms Hayashi.ExtremumEstimators.eq_7_1_23
#print axioms Hayashi.ExtremumEstimators.ngmm_uprime
#print axioms Hayashi.ExtremumEstimators.eq_7_1_26
#print axioms Hayashi.ExtremumEstimators.eq_7_1_27
#print axioms Hayashi.ExtremumEstimators.eq_7_1_28
#print axioms Hayashi.ExtremumEstimators.ngmm_orth_of_condMean
#print axioms Hayashi.ExtremumEstimators.ngmmUnif
#print axioms Hayashi.ExtremumEstimators.ngmm_unif_isProbabilityMeasure
#print axioms Hayashi.ExtremumEstimators.ngmm_unif_integral
#print axioms Hayashi.ExtremumEstimators.ngmmQuad
#print axioms Hayashi.ExtremumEstimators.ngmm_rq714
#print axioms Hayashi.ExtremumEstimators.ngmm_not_consistent
#print axioms Hayashi.ExtremumEstimators.ngmm_not_invariant
#print axioms Hayashi.ExtremumEstimators.ngmm_rank
#print axioms Hayashi.ExtremumEstimators.ngmm_concave
#print axioms Hayashi.ExtremumEstimators.ngmm_hessian
#print axioms Hayashi.ExtremumEstimators.eff_info_quad
#print axioms Hayashi.ExtremumEstimators.eq_7_3_37
#print axioms Hayashi.ExtremumEstimators.eq_7_3_37_instance
#print axioms Hayashi.ExtremumEstimators.eff_J
#print axioms Hayashi.ExtremumEstimators.effG
#print axioms Hayashi.ExtremumEstimators.eff_G_gram
#print axioms Hayashi.ExtremumEstimators.eff_J_instance
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_a
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_b
#print axioms Hayashi.ExtremumEstimators.exer_const
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_c
#print axioms Hayashi.ExtremumEstimators.exerSig
#print axioms Hayashi.ExtremumEstimators.exer_sig_inv
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_d_wald
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_d_score
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_d_lm
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_d_lr
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_e
#print axioms Hayashi.ExtremumEstimators.exercise_7_3_f'
#print axioms Hayashi.ExtremumEstimators.review_7_1_1
#print axioms Hayashi.ExtremumEstimators.review_7_1_2
#print axioms Hayashi.ExtremumEstimators.review_7_1_4
#print axioms Hayashi.ExtremumEstimators.review_7_1_5
#print axioms Hayashi.ExtremumEstimators.review_7_2_3
#print axioms Hayashi.ExtremumEstimators.review_7_2_4
#print axioms Hayashi.ExtremumEstimators.review_7_2_6
#print axioms Hayashi.ExtremumEstimators.review_7_2_7
#print axioms Hayashi.ExtremumEstimators.review_7_3_1
#print axioms Hayashi.ExtremumEstimators.review_7_3_2
#print axioms Hayashi.ExtremumEstimators.review_7_3_3
#print axioms Hayashi.ExtremumEstimators.review_7_4_2
#print axioms Hayashi.ExtremumEstimators.rq_scaled_chisq
#print axioms Hayashi.ExtremumEstimators.review_7_4_3
#print axioms Hayashi.ExtremumEstimators.review_7_4_4
#print axioms Hayashi.ExtremumEstimators.review_7_4_5_alg
#print axioms Hayashi.ExtremumEstimators.review_7_4_5_inv
#print axioms Hayashi.ExtremumEstimators.review_7_4_5
#print axioms Hayashi.ExtremumEstimators.review_7_4_7
#print axioms Hayashi.ExtremumEstimators.review_7_5_1
#print axioms Hayashi.ExtremumEstimators.review_7_5_2
