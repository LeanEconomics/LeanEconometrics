import HAYLargeSampleTheory.Projection
import HAYLargeSampleTheory.Instance
import HAYLargeSampleTheory.EstimatingS
import EMFAsymptotics.LLN
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import HAYLargeSampleTheory.OLSAsymptotics
import EMFAsymptotics.StochasticOrder
import HAYLargeSampleTheory.Homoskedasticity
import HANLeastSquaresRegression.CovarianceEstimation
import EMFMatrixAlgebra.Partitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt
import EMFAsymptotics.MaxBound
import EMFAsymptotics.DeltaMethod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import HAYLargeSampleTheory.Testing
import EMFSamplingDistributions.NormalCdf
import EMFSamplingDistributions.CriticalValues
import EMFAsymptotics.CDF
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import EMFAsymptotics.IndependentJoint
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The projection model under random sampling: Assumptions 7.1 and 7.2

Hansen, *Econometrics* (2022), §7.1, p. 162, and §7.3, p. 165. The data are a sequence
`(Yᵢ, Xᵢ)`, `i = 0, 1, 2, …` (the book's `i = 1, …, n`), with `Xᵢ ∈ ℝᵏ = EuclideanSpace ℝ k`,
on a probability space `(Ω, P)`. The estimators and population moments are those of the
Hayashi Chapter 2 project (`Hayashi.LargeSampleTheory`): `Q̂_XX = sxx`, `Q̂_XY = sxy`,
`β̂ = olsB`, `Q̂_Xe = gbar`, `Q_XX = sigmaXX`, `Ω = smat`, `V_β = avar` (7.8).

Defined here: `Q_XY = E[XY]` (`qXY`), the linear projection coefficient
`β = Q_XX⁻¹Q_XY` (`projCoef`), **Assumption 7.1** (`Assumption71`) and **Assumption 7.2**
(`Assumption72`).

Proved (proposal decision 1: Hansen's i.i.d. setting is reduced to Hayashi's ergodic
stationary one):
* under Assumption 7.1 the projection error `e = Y − X'β` is orthogonal to `X`
  (`setup_orth`, from Hayashi's (2.9.6)), and Hayashi's Assumptions 2.1–2.4 hold with `β` the
  projection coefficient (`setup_olsAssumptions`; i.i.d. data are ergodic stationary by F5's
  `erg_randomSample`);
* under Assumption 7.2, `Xe` has finite second moments, is an m.d.s. (an i.i.d. mean-zero
  sequence, Hayashi's `inst_mdsVec_of_iid`), and the regressors satisfy Hayashi's
  Assumption 2.6 (`setup_g_memLp_two`, `setup_mds`, `setup_assumption26`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-- Hansen, p. 162: `Q_XY = E[XY]`. -/
noncomputable def qXY (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    EuclideanSpace ℝ k :=
  WithLp.toLp 2 fun a => ∫ ω, x 0 ω a * y 0 ω ∂P

/-- Hansen, p. 162 (Section 2.18): the linear projection coefficient
`β = (E[XX'])⁻¹E[XY] = Q_XX⁻¹Q_XY`. -/
noncomputable def projCoef (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    EuclideanSpace ℝ k :=
  mulVecE (sigmaXX P x)⁻¹ (qXY P y x)

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 7.1** (p. 162): (1) the pairs `(Yᵢ, Xᵢ)` are i.i.d.; (2) `E Y² < ∞`;
(3) `E‖X‖² < ∞`; (4) `Q_XX = E[XX']` is positive definite. -/
structure Assumption71 : Prop where
  /-- 7.1.1: `(Yᵢ, Xᵢ)` is a random sample. -/
  sample : RandomSample P (fun t ω => (y t ω, x t ω))
  /-- 7.1.2: `E Y² < ∞`. -/
  y_sq : MemLp (y 0) 2 P
  /-- 7.1.3: `E‖X‖² < ∞`. -/
  x_sq : MemLp (x 0) 2 P
  /-- 7.1.4: `Q_XX > 0`. -/
  posDef : (sigmaXX P x).PosDef

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 7.2** (p. 165): (1) the pairs `(Yᵢ, Xᵢ)` are i.i.d.; (2) `E Y⁴ < ∞`;
(3) `E‖X‖⁴ < ∞`; (4) `Q_XX = E[XX']` is positive definite. -/
structure Assumption72 : Prop where
  /-- 7.2.1: `(Yᵢ, Xᵢ)` is a random sample. -/
  sample : RandomSample P (fun t ω => (y t ω, x t ω))
  /-- 7.2.2: `E Y⁴ < ∞`. -/
  y_four : MemLp (y 0) 4 P
  /-- 7.2.3: `E‖X‖⁴ < ∞`. -/
  x_four : MemLp (x 0) 4 P
  /-- 7.2.4: `Q_XX > 0`. -/
  posDef : (sigmaXX P x).PosDef

variable {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- `4⁻¹ + 4⁻¹ = 2⁻¹`: the Hölder exponents `(4, 4, 2)`. -/
theorem setup_holder_four : ENNReal.HolderTriple 4 4 2 := ⟨by
  have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  rw [h, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

omit [DecidableEq k] in
/-- Assumption 7.2 implies Assumption 7.1 (fourth moments imply second moments). -/
theorem Assumption72.toAssumption71 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    Assumption71 P y x :=
  ⟨h.sample, h.y_four.mono_exponent (by norm_num), h.x_four.mono_exponent (by norm_num),
    h.posDef⟩

omit [DecidableEq k] in
/-- The dependent variable is measurable. -/
theorem Assumption71.meas_y (h : Assumption71 P y x) (t : ℕ) : Measurable (y t) :=
  measurable_fst.comp (h.sample.measurable t)

omit [DecidableEq k] in
/-- The regressors are measurable. -/
theorem Assumption71.meas_x (h : Assumption71 P y x) (t : ℕ) : Measurable (x t) :=
  measurable_snd.comp (h.sample.measurable t)

omit [DecidableEq k] [Fintype k] in
/-- Every observation of a function of the data has the law of the first:
`E f(Yᵢ, Xᵢ) = E f(Y₀, X₀)`. -/
theorem setup_integral_comp (hS : RandomSample P (fun t ω => (y t ω, x t ω))) (t : ℕ)
    {f : ℝ × EuclideanSpace ℝ k → ℝ} (hf : Measurable f) :
    ∫ ω, f (y t ω, x t ω) ∂P = ∫ ω, f (y 0 ω, x 0 ω) ∂P :=
  ((hS.identDistrib t).comp hf).integral_eq

omit [DecidableEq k] in
/-- The projection error `e = Y − X'β` is square integrable when `Y` and `X` are. -/
theorem setup_err_memLp (hy : MemLp (y 0) 2 P) (hx : MemLp (x 0) 2 P)
    (β : EuclideanSpace ℝ k) : MemLp (olsErr y x β 0) 2 P :=
  hy.sub (proj_memLp_inner hx β)

omit [DecidableEq k] in
/-- With square-integrable `Y` and `X`, `Xe` is integrable (Cauchy–Schwarz). -/
theorem setup_g_integrable (hy : MemLp (y 0) 2 P) (hx : MemLp (x 0) 2 P)
    (β : EuclideanSpace ℝ k) : Integrable (olsG y x β 0) P := by
  have h := (setup_err_memLp hy hx β).smul hx (r := 1)
  exact memLp_one_iff_integrable.1 h

/-- Hansen, (2.25) as used on p. 163: under Assumption 7.1 the projection error is orthogonal
to the regressors, `E[Xe] = 0` (Hayashi's (2.9.6)). -/
theorem setup_orth (h : Assumption71 P y x) (a : k) :
    ∫ ω, x 0 ω a * olsErr y x (projCoef P y x) 0 ω ∂P = 0 :=
  (eq_2_9_6 h.y_sq h.x_sq h.posDef.det_pos.ne' (projCoef P y x)).2 rfl a

/-- Under Assumption 7.1, Hayashi's Assumptions 2.1–2.4 hold with `β` the projection
coefficient: i.i.d. data are ergodic stationary (F5 `erg_randomSample`), `E[Xe] = 0`, and
`Q_XX` is nonsingular. -/
theorem setup_olsAssumptions [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    OLSAssumptions P y x (projCoef P y x) := by
  obtain ⟨hst, herg⟩ := erg_randomSample h.sample
  refine ⟨h.meas_y, h.meas_x, hst, herg, h.x_sq, setup_g_integrable h.y_sq h.x_sq _,
    fun t a => ?_, h.posDef.det_pos.ne'⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k =>
      w.2 a * (w.1 - inner ℝ w.2 (projCoef P y x)) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h1 := setup_integral_comp h.sample t hf
  simp only at h1
  simp only [olsErr]
  rw [h1]
  exact setup_orth h a

omit [DecidableEq k] in
/-- `‖X‖⁴ < ∞` gives finite fourth moments of every coordinate. -/
theorem setup_coord_memLp {p : ℝ≥0∞} {X : Ω → EuclideanSpace ℝ k} (hX : MemLp X p P) (a : k) :
    MemLp (fun ω => X ω a) p P :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hX

omit [DecidableEq k] in
/-- Under Assumption 7.2 the error has four moments, `E e⁴ < ∞` (Hansen, p. 165, Theorem
2.9.6). -/
theorem setup_err_memLp_four (h : Assumption72 P y x) (β : EuclideanSpace ℝ k) :
    MemLp (olsErr y x β 0) 4 P := by
  have hb : MemLp (fun ω => inner ℝ (x 0 ω) β) 4 P := by
    have h1 := memLp_finsetSum' (μ := P) (p := 4) Finset.univ
      (f := fun a ω => β a * x 0 ω a) fun a _ => (setup_coord_memLp h.x_four a).const_mul _
    convert h1 using 1
    funext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]
  exact h.y_four.sub hb

omit [DecidableEq k] in
/-- Hansen, (7.6), p. 165: under Assumption 7.2, `Xe` has finite second moments, so
`Ω = E[XX'e²] < ∞` (the Cauchy–Schwarz argument of p. 166). -/
theorem setup_g_memLp_two (h : Assumption72 P y x) (β : EuclideanSpace ℝ k) :
    MemLp (olsG y x β 0) 2 P := by
  have := setup_holder_four
  exact (setup_err_memLp_four h β).smul h.x_four

omit [DecidableEq k] in
/-- Under Assumption 7.2, Hayashi's Assumption 2.6 (finite fourth moments of the regressors,
`E[(XₐX_b)²] < ∞`). -/
theorem setup_assumption26 (h : Assumption72 P y x) : Assumption26 P x := fun a b => by
  have := setup_holder_four
  exact (setup_coord_memLp h.x_four a).mul (setup_coord_memLp h.x_four b)

omit [DecidableEq k] in
/-- Under random sampling, `Xᵢeᵢ` is a random sample. -/
theorem setup_g_randomSample (hS : RandomSample P (fun t ω => (y t ω, x t ω)))
    (β : EuclideanSpace ℝ k) : RandomSample P (olsG y x β) :=
  hS.comp (setup_measurable_gmap β)

/-- Hansen, p. 165: under Assumption 7.1 the products `Xᵢeᵢ` are i.i.d. with mean zero, hence
a martingale difference sequence with respect to their own past (Hayashi's
`inst_mdsVec_of_iid`): Hansen's i.i.d. projection setting satisfies Hayashi's Assumption 2.5
apart from the nonsingularity of `Ω`. -/
theorem setup_mds [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (olsG y x (projCoef P y x)) := by
  refine ⟨_, inst_mdsVec_of_iid (setup_g_randomSample h.sample _)
    (setup_g_integrable h.y_sq h.x_sq _) fun a => ?_⟩
  simp only [olsG, PiLp.smul_apply, smul_eq_mul]
  rw [← setup_orth h a]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Designs satisfying Assumptions 7.1 and 7.2

Hansen, *Econometrics* (2022), §§7.1–7.3, pp. 162–165. Non-vacuity of `Assumption71` and
`Assumption72`:

* **a heteroskedastic design** (`insth_assumption72`): on `(ℝ × ℝ)^ℕ` with i.i.d. pairs
  `(Zᵢ, Uᵢ)` of independent `N(0, 1)` variables, the regressor `Xᵢ = Zᵢ` (`k = 1`) and the
  dependent variable `Yᵢ = ZᵢUᵢ`. Then `Q_XX = 1`, the projection coefficient is `β = 0`, the
  error is `e = ZU` with `E[e² | X] = X²`, and `Ω = E[X²e²] = E Z⁴ > 0`
  (`insth_projCoef`, `insth_omega`, `insth_omega_pos`);
* **a homoskedastic design** (`insto_assumption72`): Hayashi Ch 2's regression of i.i.d.
  `N(0, 1)` observations on a constant (`instP`, `instY`, `instX`), which satisfies conditional
  homoskedasticity with `σ² = 1` (Hayashi's `inst_assumptions`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

/-- The law of one pair `(Z, U)`: two independent standard normals. -/
noncomputable def insthLaw : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The sample space `(ℝ × ℝ)^ℕ` with i.i.d. pairs `(Zᵢ, Uᵢ)`. -/
noncomputable def insthP : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ => insthLaw

/-- The regressor `Xᵢ = Zᵢ` (`k = 1`). -/
noncomputable def insthX : ℕ → (ℕ → ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => WithLp.toLp 2 fun _ => (ω t).1

/-- The dependent variable `Yᵢ = ZᵢUᵢ`. -/
def insthY : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun t ω => (ω t).1 * (ω t).2

/-- `insthLaw` is a probability measure. -/
theorem insth_isProbabilityMeasure_law : IsProbabilityMeasure insthLaw := by
  unfold insthLaw
  infer_instance

/-- `insthP` is a probability measure. -/
theorem insth_isProbabilityMeasure : IsProbabilityMeasure insthP := by
  have := insth_isProbabilityMeasure_law
  unfold insthP
  infer_instance

/-- The pairs `(Zᵢ, Uᵢ)` are a random sample from `N(0, 1) ⊗ N(0, 1)`. -/
theorem insth_randomSample : RandomSample insthP (fun t ω => ω t) := by
  have := insth_isProbabilityMeasure_law
  exact (randomSample_coord insthLaw).1

/-- `E f(Z₀, U₀) = ∫ f d(N(0, 1) ⊗ N(0, 1))`. -/
theorem insth_integral_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω 0) ∂insthP = ∫ z, f z ∂insthLaw := by
  have := insth_isProbabilityMeasure_law
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0
  rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable
    hf.aestronglyMeasurable]
  rfl

/-- `Z₀` has every moment. -/
theorem insth_memLp_fst (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).1) p insthP := by
  have := insth_isProbabilityMeasure_law
  have hmp := (measurePreserving_fst (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `U₀` has every moment. -/
theorem insth_memLp_snd (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℕ → ℝ × ℝ => (ω 0).2) p insthP := by
  have := insth_isProbabilityMeasure_law
  have hmp := (measurePreserving_snd (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)).comp
    (measurePreserving_eval_infinitePi (fun _ : ℕ => insthLaw) 0)
  exact (memLp_id_gaussianReal' p hp).comp_measurePreserving hmp

/-- `8⁻¹ + 8⁻¹ = 4⁻¹`. -/
theorem insth_holder_eight : ENNReal.HolderTriple 8 8 4 := ⟨by
  have h : (8 : ℝ≥0∞) = 4 * 2 := by norm_num
  rw [h, ENNReal.mul_inv (by simp) (by simp), ← two_mul, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]⟩

/-- `E[f(Z)g(U)] = E f(Z) · E g(U)` (independence of `Z` and `U`). -/
theorem insth_integral_mul (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f (ω 0).1 * g (ω 0).2 ∂insthP =
      (∫ z, f z ∂gaussianReal 0 1) * ∫ u, g u ∂gaussianReal 0 1 := by
  rw [insth_integral_eq (f := fun z => f z.1 * g z.2)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  exact integral_prod_mul f g

/-- `E Z² = 1`. -/
theorem insth_integral_sq : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- `E Z⁴ > 0`. -/
theorem insth_integral_four_pos : 0 < ∫ z, z ^ 4 ∂gaussianReal 0 1 := by
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero
  have hi : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 4).integrable_norm_pow
      (by norm_num)
    simpa [Even.pow_abs (by decide : Even 4)] using h
  rw [integral_pos_iff_support_of_nonneg (fun z => by positivity) hi]
  have hs : Function.support (fun z : ℝ => z ^ 4) = {0}ᶜ := by
    ext z
    simp
  rw [hs, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _)]
  simp

/-- The regressor coordinate. -/
theorem insth_x_apply (t : ℕ) (ω : ℕ → ℝ × ℝ) (a : Fin 1) : insthX t ω a = (ω t).1 := rfl

/-- `Q_XX = E Z² = 1`. -/
theorem insth_sigmaXX : sigmaXX insthP insthX = 1 := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [sigmaXX, insth_x_apply, Matrix.of_apply, Matrix.one_apply_eq]
  have h := insth_integral_mul (fun z => z ^ 2) (fun _ => 1) (by fun_prop) measurable_const
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [← insth_integral_sq, ← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `Q_XY = E[Z²U] = 0`. -/
theorem insth_qXY : qXY insthP insthY insthX = 0 := by
  ext a
  rw [Fin.fin_one_eq_zero a]
  simp only [qXY, insth_x_apply, insthY, PiLp.zero_apply]
  have h := insth_integral_mul (fun z => z ^ 2) (fun u => u) (by fun_prop) measurable_id
  simp only [integral_id_gaussianReal, mul_zero] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- The projection coefficient is `β = 0`. -/
theorem insth_projCoef : projCoef insthP insthY insthX = 0 := by
  rw [projCoef, insth_qXY]
  ext a
  simp [mulVecE]

/-- `Ω = E[X²e²] = E Z⁴ · E U² = E Z⁴`. -/
theorem insth_omega : smat insthP insthY insthX 0 = !![∫ z, z ^ 4 ∂gaussianReal 0 1] := by
  ext a b
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  simp only [smat, olsG, olsErr, insth_x_apply, insthY, inner_zero_right, sub_zero,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.empty_val']
  have h := insth_integral_mul (fun z => z ^ 4) (fun u => u ^ 2) (by fun_prop) (by fun_prop)
  rw [insth_integral_sq, mul_one] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- `Ω > 0` in the heteroskedastic design. -/
theorem insth_omega_pos : (smat insthP insthY insthX 0).PosDef := by
  rw [insth_omega]
  have hd : !![∫ z, z ^ 4 ∂gaussianReal 0 1] =
      Matrix.diagonal fun _ : Fin 1 => ∫ z, z ^ 4 ∂gaussianReal 0 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    rfl
  rw [hd]
  exact Matrix.posDef_diagonal_iff.2 fun _ => insth_integral_four_pos

/-- **Non-vacuity of Assumption 7.2 (and so 7.1)**: the heteroskedastic design
`Y = ZU`, `X = Z` with independent `Z, U ~ N(0, 1)` satisfies Assumption 7.2. -/
theorem insth_assumption72 : Assumption72 insthP insthY insthX := by
  have hS := insth_randomSample
  have h8 := insth_holder_eight
  refine ⟨hS.comp (f := fun z : ℝ × ℝ => (z.1 * z.2,
    (WithLp.toLp 2 fun _ => z.1 : EuclideanSpace ℝ (Fin 1)))) ?_, ?_, ?_, ?_⟩
  · exact (measurable_fst.mul measurable_snd).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_fst)).measurable
  · exact (insth_memLp_fst 8 (by simp)).mul (insth_memLp_snd 8 (by simp))
  · have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).comp_memLp'
        (insth_memLp_fst 4 (by simp))
    convert h using 1
    funext ω
    ext a
    rw [Fin.fin_one_eq_zero a]
    simp [insth_x_apply]
  · rw [insth_sigmaXX]
    exact Matrix.PosDef.one

/-- **Non-vacuity, homoskedastic design**: Hayashi Ch 2's regression of i.i.d. `N(0, 1)`
observations on a constant satisfies Assumption 7.2. -/
theorem insto_assumption72 : Assumption72 instP instY instX := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hxc : Measurable fun _ : ℝ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
    measurable_const
  refine ⟨hS.comp (f := fun z : ℝ => (z, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
    (measurable_id.prodMk hxc), inst_memLp_coord 0 4, memLp_const _, ?_⟩
  have hsxx : sigmaXX instP instX = 1 := by
    ext a b
    simp [sigmaXX, inst_x_apply, Matrix.one_apply, Fin.fin_one_eq_zero a,
      Fin.fin_one_eq_zero b]
  rw [hsxx]
  exact Matrix.PosDef.one

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of the least squares estimator

Hansen, *Econometrics* (2022), §7.2, pp. 162–164.

Proved: (7.1) `Q̂_XX →p Q_XX` and `Q̂_XY →p Q_XY` (`eq_7_1`), the representation
`β̂ = Q̂_XX⁻¹Q̂_XY` and (7.3) `β̂ − β = Q̂_XX⁻¹Q̂_Xe` on the event `det Q̂_XX ≠ 0` (`eq_7_3`),
**Theorem 7.1** (`theorem_7_1`), (7.2) and (7.4) `β̂ = β + o_p(1)` (`eq_7_4`).

Reduction (proposal decision 1): `Q̂_XX →p Q_XX`, `Q̂_Xe →p 0` and `β̂ →p β` are Hayashi's
`setup_plim_sxx`, `setup_plim_gbar` and Proposition 2.1(a) (`prop_2_1_a`) applied through
`setup_olsAssumptions`; `Q̂_XY →p Q_XY` is F4's WLLN (Theorem 6.1) and `Q̂_XX⁻¹ →p Q_XX⁻¹` is
F4's `cmt_plimMat_inv`.
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- Hansen, (7.1), p. 163: under Assumption 7.1, `Q̂_XY = n⁻¹ Σ XᵢYᵢ →p E[XY] = Q_XY`. -/
theorem cons_plim_sxy [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (sxy y x) atTop (fun _ => qXY P y x) := by
  have hS : RandomSample P (fun t ω => y t ω • x t ω) :=
    h.sample.comp (f := fun w : ℝ × EuclideanSpace ℝ k => w.1 • w.2)
      (measurable_fst.smul measurable_snd)
  have hint : Integrable (fun ω => y 0 ω • x 0 ω) P :=
    memLp_one_iff_integrable.1 (h.y_sq.smul h.x_sq (r := 1))
  have h1 := theorem_6_1 hS hint
  have hq : (∫ ω, y 0 ω • x 0 ω ∂P) = qXY P y x := by
    ext a
    rw [clt_integral_euclidean_apply hint a]
    simp only [qXY, PiLp.smul_apply, smul_eq_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  rw [hq] at h1
  exact h1

omit [DecidableEq k] in
/-- Hansen, (7.1), p. 163: under Assumption 7.1, `Q̂_XX = n⁻¹ Σ XᵢXᵢ' →p Q_XX` and
`Q̂_XY →p Q_XY`. -/
theorem eq_7_1 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    PlimMat P (sxx x) (sigmaXX P x) ∧
      TendstoInMeasure P (sxy y x) atTop (fun _ => qXY P y x) := by
  classical
  exact ⟨setup_plim_sxx (setup_olsAssumptions h), cons_plim_sxy h⟩

omit mΩ in
/-- Hansen, p. 163: the OLS estimator is the function `g(A, b) = A⁻¹b` of the sample moments,
`β̂ = Q̂_XX⁻¹Q̂_XY`. -/
theorem cons_olsB_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    olsB y x n ω = mulVecE (sxx x n ω)⁻¹ (sxy y x n ω) := rfl

omit mΩ in
/-- Hansen, (7.3), p. 163 (from (4.6)): `β̂ − β = Q̂_XX⁻¹Q̂_Xe` with `Q̂_Xe = n⁻¹ Σ Xᵢeᵢ`, whenever
`Q̂_XX` is invertible (Hayashi's (2.3.7)). -/
theorem eq_7_3 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (h : (sxx x n ω).det ≠ 0) :
    olsB y x n ω - β = mulVecE (sxx x n ω)⁻¹ (gbar y x β n ω) :=
  eq_2_3_7 y x β n ω h

/-- Hansen, **Theorem 7.1** (Consistency of Least Squares, p. 164): under Assumption 7.1,
`Q̂_XX →p Q_XX`, `Q̂_XY →p Q_XY`, `Q̂_XX⁻¹ →p Q_XX⁻¹`, `Q̂_Xe →p 0` and `β̂ →p β` (the
projection coefficient). -/
theorem theorem_7_1 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    PlimMat P (sxx x) (sigmaXX P x) ∧
      TendstoInMeasure P (sxy y x) atTop (fun _ => qXY P y x) ∧
      PlimMat P (fun n ω => (sxx x n ω)⁻¹) (sigmaXX P x)⁻¹ ∧
      TendstoInMeasure P (gbar y x (projCoef P y x)) atTop (fun _ => 0) ∧
      TendstoInMeasure P (olsB y x) atTop (fun _ => projCoef P y x) := by
  have hA := setup_olsAssumptions h
  exact ⟨setup_plim_sxx hA, cons_plim_sxy h, cmt_plimMat_inv (setup_plim_sxx hA) hA.rank,
    setup_plim_gbar hA, prop_2_1_a hA⟩

/-- Hansen, (7.2), p. 163: `β̂ = Q̂_XX⁻¹Q̂_XY →p Q_XX⁻¹Q_XY = β`, by the CMT applied to
`g(A, b) = A⁻¹b`, continuous at `A = Q_XX` (an independent route to `theorem_7_1`). -/
theorem eq_7_2 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => projCoef P y x) := by
  have hA : PlimMat P (fun n ω => (sxx x n ω)⁻¹) (sigmaXX P x)⁻¹ :=
    cmt_plimMat_inv (eq_7_1 h).1 h.posDef.det_pos.ne'
  have h1 := setup_plim_mulVecE (A := fun n ω => (sxx x n ω)⁻¹) (v := sxy y x) hA (eq_7_1 h).2
  exact h1

/-- Hansen, (7.4), p. 164: `β̂ = β + o_p(1)`. -/
theorem eq_7_4 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    Isop P (fun n ω => olsB y x n ω - projCoef P y x) (fun _ => 1) := by
  have h1 := (eq_7_2 h)
  rw [tendstoInMeasure_iff_norm] at h1
  unfold Isop
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine (h1 ε hε).congr' (Eventually.of_forall fun n => ?_)
  congr 1
  ext ω
  simp

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Asymptotic normality of the least squares estimator

Hansen, *Econometrics* (2022), §7.3, pp. 165–167.

Proved: `Ω = E[XX'e²]` (`normal_smat_apply`); **Theorem 7.2**, (7.6) `Ω < ∞` and (7.7)
`n^{−1/2} Σ Xᵢeᵢ →d N(0, Ω)` (`theorem_7_2`); (7.5) `√n(β̂ − β) = Q̂_XX⁻¹ n^{−1/2} Σ Xᵢeᵢ` on
`det Q̂_XX ≠ 0` (`eq_7_5`); **Theorem 7.3** with (7.8) `V_β = Q_XX⁻¹ΩQ_XX⁻¹`
(`theorem_7_3`) and its consequence `β̂ = β + O_p(n^{−1/2})` (`normal_isOp`); under (7.10)
`cov(XX', e²) = 0`, (7.11) `Ω = Q_XXσ²` and `V_β = Q_XX⁻¹σ² = V⁰_β` (`eq_7_11`); and, for
the conditional variance `σ²(x)` of the CEF model, `nV_β̂ →p V_β` with
`V_β̂ = (X'X)⁻¹(X'DX)(X'X)⁻¹` of (7.9) (`eq_7_9`), via the sandwich identity
`n(X'X)⁻¹(Σ wᵢXᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹(n⁻¹ Σ wᵢXᵢXᵢ')Q̂_XX⁻¹` (`normal_sandwich_eq`).

Reduction (proposal decision 1): Theorem 7.2 is F4's multivariate CLT (Theorem 6.3) for the
i.i.d. mean-zero `Xᵢeᵢ`; Theorem 7.3 is Hayashi's `ols_asymp_normal` (Proposition 2.1(b)
without the nonsingularity of `S = Ω`), whose m.d.s. hypothesis holds because `Xᵢeᵢ` is an
i.i.d. mean-zero sequence (`setup_mds`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- Hansen, p. 165: `Ω = E[(Xe)(Xe)'] = E[XX'e²]`. -/
theorem normal_smat_apply (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (a b : k) :
    smat P y x β a b = ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P := by
  simp only [smat, Matrix.of_apply, olsG, PiLp.smul_apply, smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by ring)

/-- Hansen, **Theorem 7.2** (p. 166): under Assumption 7.2, (7.6) `Ω < ∞` (every
`E[XₐX_b e²]` is finite, as `E‖Xe‖² < ∞`) and (7.7) `n^{−1/2} Σ Xᵢeᵢ →d N(0, Ω)`. -/
theorem theorem_7_2 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    MemLp (olsG y x (projCoef P y x) 0) 2 P ∧
      (∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b * olsErr y x (projCoef P y x) 0 ω ^ 2) P) ∧
      TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ •
          ∑ t ∈ Finset.range n, olsG y x (projCoef P y x) t ω) atTop id (fun _ => P)
        (multivariateGaussian 0 (smat P y x (projCoef P y x))) := by
  have h1 := h.toAssumption71
  set β := projCoef P y x
  have hA := setup_olsAssumptions h1
  have hg2 := setup_g_memLp_two h β
  refine ⟨hg2, fun a b => ?_, ?_⟩
  · have h2 := ((setup_coord_memLp hg2 a).mul (setup_coord_memLp hg2 b) (r := 1))
    refine (memLp_one_iff_integrable.1 h2).congr (Eventually.of_forall fun ω => ?_)
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  · obtain ⟨ℱ, hmds⟩ := setup_mds h1
    have hclt := theorem_6_3 (setup_g_randomSample h.sample β) hg2
    rw [setup_integral_g hA, mdsclt_covMat_eq hmds 0] at hclt
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [sub_zero]
    exact ols_sqrt_smul_gbar y x β n ω

omit mΩ in
/-- Hansen, (7.5), p. 165: `√n(β̂ − β) = Q̂_XX⁻¹ (n^{−1/2} Σ Xᵢeᵢ)` when `Q̂_XX` is invertible. -/
theorem eq_7_5 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (h : (sxx x n ω).det ≠ 0) :
    √(n : ℝ) • (olsB y x n ω - β) =
      mulVecE (sxx x n ω)⁻¹ ((√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω) := by
  rw [eq_7_3 y x β n ω h, ← ols_mulVecE_smul, ols_sqrt_smul_gbar]

/-- Hansen, **Theorem 7.3** (Asymptotic Normality of Least Squares Estimator, p. 166): under
Assumption 7.2, `√n(β̂ − β) →d N(0, V_β)` with (7.8) `V_β = Q_XX⁻¹ΩQ_XX⁻¹`,
`Q_XX = E[XX']`, `Ω = E[XX'e²]` (`Ω` may be singular). -/
theorem theorem_7_3 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - projCoef P y x)) atTop
      id (fun _ => P) (multivariateGaussian 0 (avar P y x (projCoef P y x))) :=
  ols_asymp_normal (setup_olsAssumptions h.toAssumption71) (setup_mds h.toAssumption71)
    (setup_g_memLp_two h _)

/-- Hansen, p. 166: `V_β = Q_XX⁻¹ΩQ_XX⁻¹` is positive semidefinite (a covariance matrix). -/
theorem normal_avar_posSemidef [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    (avar P y x (projCoef P y x)).PosSemidef := by
  obtain ⟨ℱ, hmds⟩ := setup_mds h.toAssumption71
  have hS := clt_covMat_posSemidef (setup_g_memLp_two h (projCoef P y x))
  rw [mdsclt_covMat_eq hmds 0] at hS
  have h2 := hS.mul_mul_conjTranspose_same (sigmaXX P x)⁻¹
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
    ols_sigmaXX_transpose] at h2
  exact h2

/-- Hansen, p. 166: Theorem 7.3 implies `β̂ = β + O_p(n^{−1/2})`. -/
theorem normal_isOp [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    IsOp P (fun n ω => olsB y x n ω - projCoef P y x) (fun n => (√(n : ℝ))⁻¹) := by
  have h1 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
  unfold IsOp
  simpa only [inv_inv] using h1

omit [DecidableEq k] in
/-- Hansen, (7.11), p. 167: under (7.10) `cov(XX', e²) = 0`, i.e.
`E[XₐX_b e²] = E[XₐX_b]E[e²]`, `Ω = Q_XXσ²` with `σ² = E e²`. -/
theorem normal_omega_eq (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k)
    (h : ∀ a b, ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P =
      (∫ ω, x 0 ω a * x 0 ω b ∂P) * ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) :
    smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x := by
  ext a b
  rw [normal_smat_apply, h, Matrix.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Hansen, (7.11), p. 167: under (7.10), `Ω = Q_XXσ²` and
`V_β = Q_XX⁻¹ΩQ_XX⁻¹ = Q_XX⁻¹σ² = V⁰_β`. -/
theorem eq_7_11 (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k)
    (h : ∀ a b, ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P =
      (∫ ω, x 0 ω a * x 0 ω b ∂P) * ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) :
    smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x ∧
      avar P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹ := by
  have h1 := normal_omega_eq P y x β h
  exact ⟨h1, by rw [avar, h1, homo_inv_smul_inv]⟩

omit mΩ in
/-- Hansen, p. 167 and p. 172: the sandwich identity
`n(X'X)⁻¹(Σ wᵢXᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹(n⁻¹ Σ wᵢXᵢXᵢ')Q̂_XX⁻¹` linking the finite-sample covariance
matrices of Chapter 4 (`covSandwich`) with their asymptotic scaling. -/
theorem normal_sandwich_eq (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (w : Fin n → ℝ) :
    (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω) w =
      (sxx x n ω)⁻¹ * (Matrix.of fun a b => (n : ℝ)⁻¹ *
        ∑ i : Fin n, w i * (x i ω a * x i ω b)) * (sxx x n ω)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM : (∑ i, w i • vecMulVec (dataX x n ω i) (dataX x n ω i)) =
      (n : ℝ) • Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i : Fin n, w i * (x i ω a * x i ω b) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, dataX, Matrix.of_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  rw [Hansen.LeastSquaresRegression.covSandwich, homo_XtX, homo_inv_smul hn', hM]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (n : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) * (n : ℝ)⁻¹)) = 1 by field_simp, one_smul]

/-- Hansen, (7.9) and p. 167: in the CEF model with conditional variance
`σ²(x) = E[e² | X = x]` (here: any measurable `σ²` with `E[XX'σ²(X)] = Ω`), the exact
conditional variance `V_β̂ = (X'X)⁻¹(X'DX)(X'X)⁻¹`, `D = diag(σ²(Xᵢ))`, satisfies
`nV_β̂ →p V_β` under Assumption 7.1. -/
theorem eq_7_9 [IsProbabilityMeasure P] (h : Assumption71 P y x)
    {s2 : EuclideanSpace ℝ k → ℝ} (hs2 : Measurable s2)
    (hint : ∀ a b, Integrable (fun ω => s2 (x 0 ω) * (x 0 ω a * x 0 ω b)) P)
    (hΩ : ∀ a b, ∫ ω, s2 (x 0 ω) * (x 0 ω a * x 0 ω b) ∂P = smat P y x (projCoef P y x) a b) :
    PlimMat P (fun n ω => (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω)
      (fun i => s2 (x i ω))) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h
  have hM : PlimMat P (fun n ω => Matrix.of fun a b => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, s2 (x t ω) * (x t ω a * x t ω b)) (smat P y x (projCoef P y x)) := by
    intro a b
    have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => s2 w.2 * (w.2 a * w.2 b) :=
      (hs2.comp measurable_snd).mul (((covstat_measurable_coord a).comp measurable_snd).mul
        ((covstat_measurable_coord b).comp measurable_snd))
    have h1 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf (hint a b)
    rw [hΩ a b] at h1
    exact h1
  have hQ := cmt_plimMat_inv (setup_plim_sxx hA) hA.rank
  have h2 := cmt_plimMat_mul (cmt_plimMat_mul hQ hM) hQ
  intro a b
  refine (h2 a b).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [normal_sandwich_eq x hn ω]
  have hfin : (Matrix.of fun c d => (n : ℝ)⁻¹ *
      ∑ i : Fin n, s2 (x i ω) * (x i ω c * x i ω d)) = Matrix.of fun c d => (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, s2 (x t ω) * (x t ω c * x t ω d) := by
    ext c d
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun t => s2 (x t ω) * (x t ω c * x t ω d)) n]
  rw [hfin]

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Joint distribution of the coefficient estimators

Hansen, *Econometrics* (2022), §7.4, pp. 168–170, and Exercises 7.4–7.5 (p. 190).

Proved:
* the two-regressor homoskedastic case: with mean-zero, unit-variance regressors with
  correlation `ρ`, `V⁰_β = σ²Q_XX⁻¹ = σ²/(1 − ρ²)·[[1, −ρ], [−ρ, 1]]` (`jd_homo_two`), so
  positively correlated regressors give negatively correlated estimators (`jd_homo_two_neg`);
* the heteroskedastic four-point example (Exercise 7.4 (a)–(f), `exercise_7_4`): `Q_XX`,
  `Ω`, and the corrected `V_β = Q_XX⁻¹ΩQ_XX⁻¹ = (2/3)[[1, 1/4], [1/4, 1]]` with correlation
  `1/4` (`jd_example_vbeta`, `jd_example_corr`). The book prints the prefactor `9/16` for
  `16/9` and the result `(4/3)[[1, 1/4], [1/4, 1]]`; both are false
  (`jd_example_printed_false`; corrections 1);
* the partitioned inverse used on p. 170 and the homoskedastic covariance
  `cov(β̂₁, β̂₂) = −σ²Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹` (`jd_homo_cov12`, from F1's `eq_A_3`), and the
  partitioned sandwich formulas (7.13)–(7.16) (`eq_7_14`, `eq_7_15`, `eq_7_16`; Exercise 7.5,
  `exercise_7_5`).

The four-point law is represented by its probabilities on the support
`(X₁, X₂) ∈ {(1, 1), (−1, −1), (1, −1), (−1, 1)}` and the conditional second moments
`E[e² | X]`; expectations involving `e²` are computed by the law of iterated expectations
`E[g(X)e²] = E[g(X)E[e² | X]]`.
-/

namespace Hansen.AsymptoticLeastSquares

open Matrix Econometrics.MatrixAlgebra

/-! ### Two regressors, homoskedastic -/

/-- Hansen, p. 168: with two mean-zero, unit-variance regressors with correlation `ρ`
(`|ρ| < 1`) and a homoskedastic error,
`V⁰_β = σ²Q_XX⁻¹ = σ²/(1 − ρ²)·[[1, −ρ], [−ρ, 1]]`. -/
theorem jd_homo_two (σ2 ρ : ℝ) (hρ : ρ ^ 2 < 1) :
    σ2 • (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (σ2 / (1 - ρ ^ 2)) • !![1, -ρ; -ρ, 1] := by
  have h1 : (1 - ρ ^ 2) ≠ 0 := by linarith
  have hinv : (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 - ρ ^ 2)⁻¹ • !![1, -ρ; -ρ, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  rw [hinv, smul_smul, div_eq_mul_inv]

/-- Hansen, p. 168: if the regressors are positively correlated (`0 < ρ < 1`) and `σ² > 0`, the
coefficient estimators are negatively correlated: the off-diagonal entry of `V⁰_β` is
negative. -/
theorem jd_homo_two_neg {σ2 ρ : ℝ} (hσ : 0 < σ2) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (σ2 • (!![1, ρ; ρ, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) 0 1 < 0 := by
  rw [jd_homo_two σ2 ρ (by nlinarith)]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  have : 0 < 1 - ρ ^ 2 := by nlinarith
  have : 0 < σ2 / (1 - ρ ^ 2) := div_pos hσ this
  nlinarith

/-! ### The heteroskedastic four-point example (Exercise 7.4) -/

/-- The support points `(X₁, X₂)`: `(1, 1)`, `(−1, −1)`, `(1, −1)`, `(−1, 1)`. -/
def jdX1 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- The second regressor at the support points. -/
def jdX2 : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- The probabilities `3/8, 3/8, 1/8, 1/8`. -/
noncomputable def jdProb : Fin 4 → ℝ := ![3 / 8, 3 / 8, 1 / 8, 1 / 8]

/-- `E[e² | X]`: `5/4` when `X₁ = X₂`, `1/4` when `X₁ ≠ X₂`. -/
noncomputable def jdS2 : Fin 4 → ℝ := ![5 / 4, 5 / 4, 1 / 4, 1 / 4]

/-- The expectation of a function of `X` under the four-point law. -/
noncomputable def jdE (f : Fin 4 → ℝ) : ℝ := ∑ i, jdProb i * f i

/-- The four-point law is a probability distribution. -/
theorem jd_prob : (∀ i, 0 ≤ jdProb i) ∧ ∑ i, jdProb i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [jdProb] <;> norm_num
  · simp [jdProb, Fin.sum_univ_four]
    norm_num

/-- Hansen, **Exercise 7.4** (p. 190), (a)–(f): `E X₁ = 0`, `E X₁² = 1`, `E X₁X₂ = 1/2`,
`E e² = 1`, `E X₁²e² = 1`, `E X₁X₂e² = 7/8` (with `E[g(X)e²] = E[g(X)E[e² | X]]`). -/
theorem exercise_7_4 :
    jdE jdX1 = 0 ∧ jdE (fun i => jdX1 i ^ 2) = 1 ∧ jdE (fun i => jdX1 i * jdX2 i) = 1 / 2 ∧
      jdE jdS2 = 1 ∧ jdE (fun i => jdX1 i ^ 2 * jdS2 i) = 1 ∧
      jdE (fun i => jdX1 i * jdX2 i * jdS2 i) = 7 / 8 := by
  simp only [jdE, Fin.sum_univ_four, jdProb, jdX1, jdX2, jdS2]
  norm_num

/-- Hansen, p. 168: the regressors are mean zero with unit variance (by symmetry also
`E X₂ = 0`, `E X₂² = 1`, `E X₂²e² = 1`) and correlation `1/2`. -/
theorem jd_example_x2 :
    jdE jdX2 = 0 ∧ jdE (fun i => jdX2 i ^ 2) = 1 ∧ jdE (fun i => jdX2 i ^ 2 * jdS2 i) = 1 := by
  simp only [jdE, Fin.sum_univ_four, jdProb, jdX2, jdS2]
  norm_num

/-- `Q_XX = [[1, 1/2], [1/2, 1]]` and `Ω = E[XX'e²] = [[1, 7/8], [7/8, 1]]` in the example. -/
theorem jd_example_moments :
    (Matrix.of fun a b => jdE fun i => ![jdX1, jdX2] a i * ![jdX1, jdX2] b i) =
        !![1, 1 / 2; 1 / 2, 1] ∧
      (Matrix.of fun a b => jdE fun i => ![jdX1, jdX2] a i * ![jdX1, jdX2] b i * jdS2 i) =
        !![1, 7 / 8; 7 / 8, 1] := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [jdE, Fin.sum_univ_four, jdProb, jdX1, jdX2, jdS2] <;> norm_num

/-- `Q_XX⁻¹ = (4/3)[[1, −1/2], [−1/2, 1]]`. -/
theorem jd_example_qinv :
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (4 / 3 : ℝ) • !![1, -1 / 2; -1 / 2, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Hansen, p. 169, corrected: in the heteroskedastic example
`V_β = Q_XX⁻¹ΩQ_XX⁻¹ = (16/9)[[1, −1/2], [−1/2, 1]]Ω[[1, −1/2], [−1/2, 1]]
= (2/3)[[1, 1/4], [1/4, 1]]`. -/
theorem jd_example_vbeta :
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (16 / 9 : ℝ) • (!![1, -1 / 2; -1 / 2, 1] * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (2 / 3 : ℝ) • !![1, 1 / 4; 1 / 4, 1] := by
  rw [jd_example_qinv]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Hansen, p. 169: the estimators are positively correlated, with correlation
`V₁₂/√(V₁₁V₂₂) = 1/4`. -/
theorem jd_example_corr :
    ((2 / 3 : ℝ) * (1 / 4)) / √((2 / 3 : ℝ) * (2 / 3)) = 1 / 4 := by
  rw [Real.sqrt_mul_self (by norm_num)]
  norm_num

/-- Hansen, p. 169, **as printed: false** (corrections 1). Neither printed line is `V_β`:
`(9/16)[[1, −1/2], [−1/2, 1]]Ω[[1, −1/2], [−1/2, 1]] ≠ V_β` and
`(4/3)[[1, 1/4], [1/4, 1]] ≠ V_β`. -/
theorem jd_example_printed_false :
    (9 / 16 : ℝ) • (!![1, -1 / 2; -1 / 2, 1] * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, -1 / 2; -1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)) ≠
      (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ∧
    (4 / 3 : ℝ) • (!![1, 1 / 4; 1 / 4, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≠
      (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![1, 7 / 8; 7 / 8, 1] *
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
  rw [jd_example_vbeta.2]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00

/-! ### Partitioned formulas -/

variable {k₁ k₂ : Type*} [Fintype k₁] [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂]

/-- Hansen, p. 170 (from (2.43)): under homoskedasticity `V⁰_β = σ²Q_XX⁻¹`, whose off-diagonal
block is `cov(β̂₁, β̂₂) = −σ²Q₁₁·₂⁻¹Q₁₂Q₂₂⁻¹`. -/
theorem jd_homo_cov12 (σ2 : ℝ) (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ)
    (Q₂₁ : Matrix k₂ k₁ ℝ) (Q₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    (σ2 • (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₂ =
      -(σ2 • ((Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * Q₁₂ * Q₂₂⁻¹)) := by
  rw [eq_A_3 Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁, fromBlocks_smul, toBlocks_fromBlocks₁₂,
    smul_neg]

omit [DecidableEq k₁] [DecidableEq k₂] in
/-- The blocks of a sandwich `M Ω M` with `M = [[A, B], [C, D]]` partitioned conformably. -/
theorem jd_sandwich_blocks {A : Matrix k₁ k₁ ℝ} {B : Matrix k₁ k₂ ℝ} {C : Matrix k₂ k₁ ℝ}
    {D : Matrix k₂ k₂ ℝ} (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) :
    (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₁₁ =
        (A * O₁₁ + B * O₂₁) * A + (A * O₁₂ + B * O₂₂) * C ∧
      (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₂₁ =
        (C * O₁₁ + D * O₂₁) * A + (C * O₁₂ + D * O₂₂) * C ∧
      (fromBlocks A B C D * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ * fromBlocks A B C D).toBlocks₂₂ =
        (C * O₁₁ + D * O₂₁) * B + (C * O₁₂ + D * O₂₂) * D := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [fromBlocks_multiply]

/-- The two Schur-complement forms of the off-diagonal blocks of `Q_XX⁻¹` ((2.43), F1's
`part_inv_two_forms`). -/
theorem jd_offdiag_forms (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ)
    (Q₂₁ : Matrix k₂ k₁ ℝ) (Q₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    -((Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * Q₁₂ * Q₂₂⁻¹) = -(Q₁₁⁻¹ * Q₁₂ * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹) ∧
      -(Q₂₂⁻¹ * Q₂₁ * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹) =
        -((Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * Q₂₁ * Q₁₁⁻¹) := by
  obtain ⟨f₂, f₁⟩ := part_inv_two_forms Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  have e := fromBlocks_inj.mp (f₂.symm.trans f₁)
  exact ⟨e.2.1, e.2.2.1⟩

/-- Hansen, (7.13)–(7.16), p. 170 (**Exercise 7.5**): with `Q_XX` and `Ω` partitioned
conformably with `β = (β₁, β₂)`, the blocks of `V_β = Q_XX⁻¹ΩQ_XX⁻¹` are
`V₁₁ = Q₁₁·₂⁻¹(Ω₁₁ − Q₁₂Q₂₂⁻¹Ω₂₁ − Ω₁₂Q₂₂⁻¹Q₂₁ + Q₁₂Q₂₂⁻¹Ω₂₂Q₂₂⁻¹Q₂₁)Q₁₁·₂⁻¹`,
`V₂₁ = Q₂₂·₁⁻¹(Ω₂₁ − Q₂₁Q₁₁⁻¹Ω₁₁ − Ω₂₂Q₂₂⁻¹Q₂₁ + Q₂₁Q₁₁⁻¹Ω₁₂Q₂₂⁻¹Q₂₁)Q₁₁·₂⁻¹` and
`V₂₂ = Q₂₂·₁⁻¹(Ω₂₂ − Q₂₁Q₁₁⁻¹Ω₁₂ − Ω₂₁Q₁₁⁻¹Q₁₂ + Q₂₁Q₁₁⁻¹Ω₁₁Q₁₁⁻¹Q₁₂)Q₂₂·₁⁻¹`. -/
theorem exercise_7_5 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₁ =
      (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * (O₁₁ - Q₁₂ * Q₂₂⁻¹ * O₂₁ - O₁₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₁₂ * Q₂₂⁻¹ * O₂₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ ∧
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₁ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₁ - Q₂₁ * Q₁₁⁻¹ * O₁₁ - O₂₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₂₁ * Q₁₁⁻¹ * O₁₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ ∧
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₂ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₂ - Q₂₁ * Q₁₁⁻¹ * O₁₂ - O₂₁ * Q₁₁⁻¹ * Q₁₂ +
        Q₂₁ * Q₁₁⁻¹ * O₁₁ * Q₁₁⁻¹ * Q₁₂) * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ := by
  obtain ⟨hB, hC⟩ := jd_offdiag_forms Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁
  rw [eq_A_3 Q₁₁ Q₁₂ Q₂₁ Q₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁]
  set A := (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹
  set D := (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹
  obtain ⟨b11, b21, b22⟩ := jd_sandwich_blocks (A := A) (B := -(A * Q₁₂ * Q₂₂⁻¹))
    (C := -(D * Q₂₁ * Q₁₁⁻¹)) (D := D) O₁₁ O₁₂ O₂₁ O₂₂
  refine ⟨?_, ?_, ?_⟩
  · rw [b11, ← hC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [b21, show (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₂ + D * O₂₂) * -(D * Q₂₁ * Q₁₁⁻¹) =
      (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₂ + D * O₂₂) * -(Q₂₂⁻¹ * Q₂₁ * A) by rw [hC]]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel
  · rw [b22, show (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₁ + D * O₂₁) * -(A * Q₁₂ * Q₂₂⁻¹) =
      (-(D * Q₂₁ * Q₁₁⁻¹) * O₁₁ + D * O₂₁) * -(Q₁₁⁻¹ * Q₁₂ * D) by rw [hB]]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc]
    abel

/-- Hansen, (7.14), p. 170. -/
theorem eq_7_14 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₁₁ =
      (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ * (O₁₁ - Q₁₂ * Q₂₂⁻¹ * O₂₁ - O₁₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₁₂ * Q₂₂⁻¹ * O₂₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).1

/-- Hansen, (7.15), p. 170. -/
theorem eq_7_15 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₁ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₁ - Q₂₁ * Q₁₁⁻¹ * O₁₁ - O₂₂ * Q₂₂⁻¹ * Q₂₁ +
        Q₂₁ * Q₁₁⁻¹ * O₁₂ * Q₂₂⁻¹ * Q₂₁) * (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).2.1

/-- Hansen, (7.16), p. 170. -/
theorem eq_7_16 (Q₁₁ : Matrix k₁ k₁ ℝ) (Q₁₂ : Matrix k₁ k₂ ℝ) (Q₂₁ : Matrix k₂ k₁ ℝ)
    (Q₂₂ : Matrix k₂ k₂ ℝ) (O₁₁ : Matrix k₁ k₁ ℝ) (O₁₂ : Matrix k₁ k₂ ℝ) (O₂₁ : Matrix k₂ k₁ ℝ)
    (O₂₂ : Matrix k₂ k₂ ℝ) (h₁₁ : Q₁₁.det ≠ 0) (h₂₂ : Q₂₂.det ≠ 0)
    (h₁₁₂ : (Q₁₁ - Q₁₂ * Q₂₂⁻¹ * Q₂₁).det ≠ 0) (h₂₂₁ : (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂).det ≠ 0) :
    ((fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹ * fromBlocks O₁₁ O₁₂ O₂₁ O₂₂ *
        (fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂)⁻¹).toBlocks₂₂ =
      (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ * (O₂₂ - Q₂₁ * Q₁₁⁻¹ * O₁₂ - O₂₁ * Q₁₁⁻¹ * Q₁₂ +
        Q₂₁ * Q₁₁⁻¹ * O₁₁ * Q₁₁⁻¹ * Q₁₂) * (Q₂₂ - Q₂₁ * Q₁₁⁻¹ * Q₁₂)⁻¹ :=
  (exercise_7_5 Q₁₁ Q₁₂ Q₂₁ Q₂₂ O₁₁ O₁₂ O₂₁ O₂₂ h₁₁ h₂₂ h₁₁₂ h₂₂₁).2.2

omit [DecidableEq k₂] in
/-- Hansen, p. 175: with the selector `R = [I; 0]`, `V_θ = R'V_βR = V₁₁`, the upper-left block of
(7.13). -/
theorem jd_selector (V : Matrix (k₁ ⊕ k₂) (k₁ ⊕ k₂) ℝ) :
    (Matrix.fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ)).transpose * V *
        Matrix.fromRows (1 : Matrix k₁ k₁ ℝ) (0 : Matrix k₂ k₁ ℝ) = V.toBlocks₁₁ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.toBlocks₁₁, Fintype.sum_sum_type, Matrix.one_apply]

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Consistency of variance and covariance matrix estimators

Hansen, *Econometrics* (2022), §§7.5–7.8, pp. 170–173.

Proved:
* (7.17) and (7.18), the residual-square decompositions (`eq_7_17`, `eq_7_18`; Hayashi's
  (2.3.10)–(2.3.11)), and **Theorem 7.4**: `σ̂² →p σ²`, `s² →p σ²` (`theorem_7_4`);
* **Theorem 7.5**: `V̂⁰_β = Q̂_XX⁻¹s² →p V⁰_β = Q_XX⁻¹σ²` without homoskedasticity
  (`theorem_7_5`);
* (7.19) `V̂^HC0_β = Q̂_XX⁻¹Ω̂Q̂_XX⁻¹` with `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (`omegaHat`, `vHC0`), and the
  identities of §7.8, `V̂^HC0_β = nV̂^HC0_β̂` and `V̂⁰_β = nV̂⁰_β̂` with the Chapter 4 estimators
  (`vest_vHC0_eq`, `vest_vHom_eq`);
* the book's proof of (7.20): the triangle bound (7.21) (entry by entry: for the matrix norm
  the text leaves unspecified, every entry of `XX'` is bounded by `‖X‖²`), the Schwarz bound
  (7.22), the combined bound (7.23) and its convergence to `0` (`eq_7_21`, `eq_7_22`,
  `eq_7_23`, `eq_7_20`), with the Hölder moment `E‖X‖³|e| < ∞` (`vest_holder_moment`);
* **Theorem 7.6**: `Ω̂ →p Ω` and `V̂^HC0_β →p V_β` (`theorem_7_6`).

Reduction: Theorem 7.4 is Hayashi's Review Question 2.3.5 and Proposition 2.2
(`ols_review_2_3_5`, `prop_2_2`); Theorem 7.6 is Hayashi's Proposition 2.4 with
Proposition 2.1(c) (`prop_2_4`, `prop_2_1_c`), whose hypotheses (Assumption 2.6,
`E‖Xe‖² < ∞`) follow from Assumption 7.2 (`setup_assumption26`, `setup_g_memLp_two`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-! ### Error variance -/

/-- Hansen, p. 170: `σ̂² = n⁻¹ Σ êᵢ²` with the OLS residuals `êᵢ = Yᵢ − Xᵢ'β̂`. -/
noncomputable def sigma2Hat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2

omit mΩ [DecidableEq k] in
/-- Hansen, (7.17), p. 170: `êᵢ² = eᵢ² − 2eᵢXᵢ'(β̂ − β) + (β̂ − β)'XᵢXᵢ'(β̂ − β)` (for any `β̂`). -/
theorem eq_7_17 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (x t ω) βhat) ^ 2 = olsErr y x β t ω ^ 2 -
      2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β) + inner ℝ (x t ω) (βhat - β) ^ 2 := by
  rw [eq_2_3_10 y x β βhat, olsG, real_inner_smul_right, real_inner_comm (x t ω)]
  ring

omit mΩ in
/-- Hansen, (7.18), p. 170:
`σ̂² = n⁻¹ Σ eᵢ² − 2(n⁻¹ Σ eᵢXᵢ')(β̂ − β) + (β̂ − β)'(n⁻¹ Σ XᵢXᵢ')(β̂ − β)`. -/
theorem eq_7_18 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) :
    sigma2Hat y x n ω = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω ^ 2 -
      2 * inner ℝ (olsB y x n ω - β) (gbar y x β n ω) +
      inner ℝ (olsB y x n ω - β) (mulVecE (sxx x n ω) (olsB y x n ω - β)) :=
  ols_resid_sq_mean y x β (olsB y x n ω) n ω

/-- Hansen, **Theorem 7.4** (p. 171): under Assumption 7.1, `σ̂² →p σ²` and `s² →p σ²`, where
`σ² = E e²` is the variance of the projection error. -/
theorem theorem_7_4 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (sigma2Hat y x) atTop
        (fun _ => ∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) ∧
      TendstoInMeasure P (olsS2L y x) atTop
        (fun _ => ∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) := by
  have hA := setup_olsAssumptions h
  have he : Integrable (fun ω => olsErr y x (projCoef P y x) 0 ω ^ 2) P :=
    (setup_err_memLp h.y_sq h.x_sq _).integrable_sq
  exact ⟨ols_review_2_3_5 hA.meas_y hA.meas_x hA.stationary hA.ergodic hA.x_sq hA.g_int he
    (prop_2_1_a hA), prop_2_2 hA he⟩

/-- Hansen, **Theorem 7.5** (p. 171): under Assumption 7.1, `V̂⁰_β = Q̂_XX⁻¹s² →p
V⁰_β = Q_XX⁻¹σ²`; homoskedasticity is not needed. -/
theorem theorem_7_5 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      ((∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹) := by
  have hA := setup_olsAssumptions h
  have hs := (theorem_7_4 h).2
  have hQ := cmt_plimMat_inv (setup_plim_sxx hA) hA.rank
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact cmt_plim_mul hs (hQ i j)

/-! ### Heteroskedasticity-robust covariance matrix estimation -/

/-- Hansen, p. 171: `Ω̂ = n⁻¹ Σ XᵢXᵢ'êᵢ²` (Hayashi's `Ŝ` with the OLS residuals). -/
noncomputable def omegaHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  sHat y x (olsB y x)

/-- Hansen, (7.19), p. 171: `V̂^HC0_β = Q̂_XX⁻¹Ω̂Q̂_XX⁻¹`. -/
noncomputable def vHC0 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaHat y x)

omit mΩ in
/-- Hansen, p. 172 and §7.8 (p. 173): `V̂^HC0_β = nV̂^HC0_β̂`, with `V̂^HC0_β̂` the HC0 estimator
(4.36) of Chapter 4 computed from the first `n` observations. -/
theorem vest_vHC0_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC0 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC0 (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHC0, normal_sandwich_eq x hn ω]
  simp only [vHC0, avarHat, omegaHat, sHat, homo_olsResid_eq y x hn ω]
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 *
    (x t ω a * x t ω b)) n]

omit mΩ in
/-- Hansen, §7.8 (p. 173): `V̂⁰_β = Q̂_XX⁻¹s² = nV̂⁰_β̂` with `V̂⁰_β̂ = (X'X)⁻¹s²` of (4.35). -/
theorem vest_vHom_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    olsS2L y x n ω • (sxx x n ω)⁻¹ =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHom (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHom, homo_olsS2_eq y x hn ω]
  exact (eq_2_6_2 y x hn ω).2

/-- Hansen, **Theorem 7.6** (p. 173): under Assumption 7.2, `Ω̂ →p Ω` and `V̂^HC0_β →p V_β`. -/
theorem theorem_7_6 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    PlimMat P (omegaHat y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (vHC0 y x) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hS := prop_2_4 hA.meas_y hA.meas_x hA.stationary hA.ergodic (setup_assumption26 h)
    (setup_g_memLp_two h _) (prop_2_1_a hA)
  exact ⟨hS, prop_2_1_c hA hS⟩

/-! ### The book's proof of (7.20) -/

omit [DecidableEq k] in
/-- Every coordinate of `x` is bounded by `‖x‖`. -/
theorem vest_abs_coord_le (v : EuclideanSpace ℝ k) (a : k) : |v a| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v a
  simpa [Real.norm_eq_abs] using h

omit [DecidableEq k] in
/-- `|xₐx_b| ≤ ‖x‖²`: every entry of `xx'` is bounded by `‖xx'‖ = ‖x‖²`. -/
theorem vest_abs_mul_coord_le (v : EuclideanSpace ℝ k) (a b : k) : |v a * v b| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (vest_abs_coord_le v a) (vest_abs_coord_le v b) (abs_nonneg _)
    (norm_nonneg _)

omit mΩ [DecidableEq k] in
/-- Hansen, (7.21), p. 172, entry by entry:
`|(n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²))ₐ_b| ≤ n⁻¹ Σ ‖Xᵢ‖²|êᵢ² − eᵢ²|`. -/
theorem eq_7_21 (x : ℕ → Ω → EuclideanSpace ℝ k) (u v : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (a b : k) :
    |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * (u t ω - v t ω)| ≤
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 * |u t ω - v t ω| := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t _ => ?_)) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (vest_abs_mul_coord_le _ a b) (abs_nonneg _)

omit mΩ [DecidableEq k] in
/-- Hansen, (7.22), p. 172: `|êᵢ² − eᵢ²| ≤ 2|eᵢ|‖Xᵢ‖‖β̂ − β‖ + ‖Xᵢ‖²‖β̂ − β‖²`. -/
theorem eq_7_22 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2| ≤
      2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2 := by
  rw [eq_7_17 y x β βhat]
  have hi := abs_real_inner_le_norm (x t ω) (βhat - β)
  have hsq : inner ℝ (x t ω) (βhat - β) ^ 2 ≤ (‖x t ω‖ * ‖βhat - β‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
  calc |olsErr y x β t ω ^ 2 - 2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β) +
          inner ℝ (x t ω) (βhat - β) ^ 2 - olsErr y x β t ω ^ 2|
        = |-(2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β)) +
          inner ℝ (x t ω) (βhat - β) ^ 2| := by ring_nf
    _ ≤ |2 * olsErr y x β t ω * inner ℝ (x t ω) (βhat - β)| +
          |inner ℝ (x t ω) (βhat - β) ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
    _ ≤ 2 * |olsErr y x β t ω| * (‖x t ω‖ * ‖βhat - β‖) + (‖x t ω‖ * ‖βhat - β‖) ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (inner ℝ (x t ω) (βhat - β)))]
        exact add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) hsq
    _ = 2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2 := by
        ring

omit mΩ [DecidableEq k] in
/-- Hansen, (7.23), p. 172, entry by entry: with `d = ‖β̂ − β‖`,
`|(n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²))ₐ_b| ≤ 2(n⁻¹ Σ ‖Xᵢ‖³|eᵢ|)d + (n⁻¹ Σ ‖Xᵢ‖⁴)d²`. -/
theorem eq_7_23 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (a b : k) :
    |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b *
        ((y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2)| ≤
      2 * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 3 * |olsErr y x β t ω|) *
          ‖βhat - β‖ +
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 4) * ‖βhat - β‖ ^ 2 := by
  refine (eq_7_21 x (fun t ω => (y t ω - inner ℝ (x t ω) βhat) ^ 2)
    (fun t ω => olsErr y x β t ω ^ 2) n ω a b).trans ?_
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 *
          |(y t ω - inner ℝ (x t ω) βhat) ^ 2 - olsErr y x β t ω ^ 2|
        ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, ‖x t ω‖ ^ 2 *
          (2 * |olsErr y x β t ω| * ‖x t ω‖ * ‖βhat - β‖ + ‖x t ω‖ ^ 2 * ‖βhat - β‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (eq_7_22 y x β βhat t ω) (by positivity)) hn
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> ring

omit [DecidableEq k] in
/-- Hansen, p. 172 (Hölder's inequality (B.31)): under Assumption 7.2, `E‖X‖³|e| < ∞`. -/
theorem vest_holder_moment (h : Assumption72 P y x) (β : EuclideanSpace ℝ k) :
    Integrable (fun ω => ‖x 0 ω‖ ^ 3 * |olsErr y x β 0 ω|) P := by
  have := setup_holder_four
  have hx := h.x_four.norm
  have he := (setup_err_memLp_four h β).norm
  have h1 : MemLp (fun ω => ‖x 0 ω‖ * ‖x 0 ω‖) 2 P := hx.mul hx
  have h2 : MemLp (fun ω => ‖olsErr y x β 0 ω‖ * ‖x 0 ω‖) 2 P := he.mul hx
  have h3 := memLp_one_iff_integrable.1 (h2.mul h1 (r := 1))
  refine h3.congr (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Real.norm_eq_abs]
  ring

omit [DecidableEq k] in
/-- If `|Zₙ| ≤ Wₙ` and `Wₙ →p 0` then `Zₙ →p 0`. -/
theorem vest_tendstoInMeasure_of_abs_le {Z W : ℕ → Ω → ℝ} (h : ∀ n ω, |Z n ω| ≤ W n ω)
    (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hW ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hW ε hε)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  change ε ≤ dist (Z n ω) 0 at hω
  change ε ≤ dist (W n ω) 0
  rw [Real.dist_0_eq_abs] at hω ⊢
  exact hω.trans ((h n ω).trans (le_abs_self _))

/-- Hansen, (7.20), p. 172, by the book's argument (7.21)–(7.23): under Assumption 7.2,
`n⁻¹ Σ XᵢXᵢ'(êᵢ² − eᵢ²) →p 0` (entry by entry). -/
theorem eq_7_20 [IsProbabilityMeasure P] (h : Assumption72 P y x) (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b *
      ((y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 - olsErr y x (projCoef P y x) t ω ^ 2))
      atTop (fun _ => 0) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have hf3 : Measurable fun w : ℝ × EuclideanSpace ℝ k =>
      ‖w.2‖ ^ 3 * |w.1 - inner ℝ w.2 β| :=
    Continuous.measurable (by fun_prop)
  have hf4 : Measurable fun w : ℝ × EuclideanSpace ℝ k => ‖w.2‖ ^ 4 :=
    Continuous.measurable (by fun_prop)
  have hA3 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf3
    (vest_holder_moment h β)
  have hA4 := estS_ergmean hA.meas_y hA.meas_x hA.stationary hA.ergodic hf4
    (h.x_four.integrable_norm_pow (by norm_num))
  have hd : TendstoInMeasure P (fun n ω => ‖olsB y x n ω - β‖) atTop (fun _ => 0) := by
    have h1 := prop_2_1_a hA
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr' (Eventually.of_forall fun n => ?_)
    congr 1
    ext ω
    simp [β]
  have hW := cmt_plim_add (cmt_plim_mul (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const
    (P := P) (tendsto_const_nhds (x := (2 : ℝ)))) hA3) hd) (cmt_plim_mul hA4 (cmt_plim_mul hd hd))
  simp only [mul_zero, add_zero] at hW
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) hW
  have h1 := eq_7_23 y x β (olsB y x n ω) n ω a b
  exact h1.trans (le_of_eq (by simp only [olsErr]; ring))

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Uniformly consistent residuals and asymptotic leverage

Hansen, *Econometrics* (2022), §7.20, pp. 187–188, and §7.21, pp. 188–189.

Proved:
* (7.39) `êᵢ = eᵢ − Xᵢ'(β̂ − β)` and (7.40) `|êᵢ − eᵢ| ≤ ‖Xᵢ‖‖β̂ − β‖` (`eq_7_39`, `eq_7_40`),
  the bounded-regressor case `|êᵢ − eᵢ| ≤ B‖β̂ − β‖` (`lev_bounded_regressor`), and
  **Theorem 7.16**: under Assumption 7.2 and `E‖X‖ʳ < ∞`,
  `max_{i≤n} |êᵢ − eᵢ| = o_p(n^{−1/2+1/r})` (`theorem_7_16`, (7.41));
* the leverage `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ = n⁻¹Xᵢ'Q̂_XX⁻¹Xᵢ` (`lev`, `lev_eq_leverage`), the bound
  (7.42) in the form `|hᵢᵢ| ≤ n⁻¹ c_n max_{j≤n} ‖Xⱼ‖²` with `c_n = Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` (`eq_7_42`),
  and **Theorem 7.17**: `max_{i≤n} hᵢᵢ = o_p(n^{2/r−1})` (`theorem_7_17`), hence (7.24)
  `h*_n = max hᵢᵢ = o_p(1)` under Assumption 7.1 (`eq_7_24`).

Departure: the book bounds `hᵢᵢ` by the Quadratic Inequality with `λ_max((X'X)⁻¹) =
λ_min(X'X)⁻¹`; here the cruder constant `Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` (also `≥ λ_max(Q̂_XX⁻¹)`) is used,
whose convergence to `Σₐ_b |(Q_XX⁻¹)ₐ_b|` is the CMT applied to Theorem 7.1. The theorems
hold for every `r > 0` (the book states `r ≥ 2` for Theorem 7.17), and the maxima are of
`|êᵢ − eᵢ|` and `|hᵢᵢ|` over the first `n` observations (F4's `maxNorm`, Theorem 6.15).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit mΩ in
/-- `maxNorm` is nonnegative. -/
theorem lev_maxNorm_nonneg {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (n : ℕ)
    (ω : Ω) : 0 ≤ maxNorm Y n ω :=
  NNReal.coe_nonneg _

omit mΩ in
/-- If every `‖Yᵢ‖`, `i < n`, is at most `c ≥ 0`, so is their maximum. -/
theorem lev_maxNorm_le {E : Type*} [NormedAddCommGroup E] {Y : ℕ → Ω → E} {n : ℕ} {ω : Ω}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i < n, ‖Y i ω‖ ≤ c) : maxNorm Y n ω ≤ c := by
  have h1 : ((Finset.range n).sup fun i => ‖Y i ω‖₊) ≤ ⟨c, hc⟩ :=
    Finset.sup_le fun i hi => by
      change ‖Y i ω‖ ≤ c
      exact h i (Finset.mem_range.1 hi)
  exact_mod_cast h1

omit mΩ in
/-- The maximum over no observations is `0`. -/
theorem lev_maxNorm_zero {E : Type*} [NormedAddCommGroup E] (Y : ℕ → Ω → E) (ω : Ω) :
    maxNorm Y 0 ω = 0 := by
  simp [maxNorm]

omit [DecidableEq k] in
/-- If `|Zₙ| ≤ Wₙ` on events `Eₙ` with `P(Eₙᶜ) → 0` and `Wₙ →p 0`, then `Zₙ →p 0`. -/
theorem lev_tendstoInMeasure_of_abs_le_on {Z W : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0)) (h : ∀ n, ∀ ω ∈ E n, |Z n ω| ≤ W n ω)
    (hW : TendstoInMeasure P W atTop (fun _ => 0)) :
    TendstoInMeasure P Z atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist] at hW ⊢
  intro ε hε
  have h2 := (hW ε hε).add hE
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  change ε ≤ dist (Z n ω) 0 at hω
  by_cases hω' : ω ∈ E n
  · left
    change ε ≤ dist (W n ω) 0
    rw [Real.dist_0_eq_abs] at hω ⊢
    exact hω.trans ((h n ω hω').trans (le_abs_self _))
  · exact Or.inr hω'

/-! ### Uniformly consistent residuals -/

omit mΩ [DecidableEq k] in
/-- Hansen, (7.39), p. 187: `êᵢ = Yᵢ − Xᵢ'β̂ = eᵢ − Xᵢ'(β̂ − β)`. -/
theorem eq_7_39 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (x t ω) βhat = olsErr y x β t ω - inner ℝ (x t ω) (βhat - β) :=
  eq_2_3_9 y x β βhat t ω

omit mΩ [DecidableEq k] in
/-- Hansen, (7.40), p. 187 (Schwarz inequality): `|êᵢ − eᵢ| = |Xᵢ'(β̂ − β)| ≤ ‖Xᵢ‖‖β̂ − β‖`. -/
theorem eq_7_40 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) - olsErr y x β t ω| ≤ ‖x t ω‖ * ‖βhat - β‖ := by
  rw [eq_7_39 y x β βhat, sub_sub_cancel_left, abs_neg]
  exact abs_real_inner_le_norm _ _

omit mΩ [DecidableEq k] in
/-- Hansen, p. 188: with a bounded regressor `‖Xᵢ‖ ≤ B`, `|êᵢ − eᵢ| ≤ B‖β̂ − β‖`. -/
theorem lev_bounded_regressor (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) {B : ℝ} (hB : ∀ t ω, ‖x t ω‖ ≤ B) (t : ℕ) (ω : Ω) :
    |(y t ω - inner ℝ (x t ω) βhat) - olsErr y x β t ω| ≤ B * ‖βhat - β‖ :=
  (eq_7_40 y x β βhat t ω).trans (mul_le_mul_of_nonneg_right (hB t ω) (norm_nonneg _))

/-- `max_{i<n} |êᵢ − eᵢ|` with the OLS residuals from the first `n` observations. -/
noncomputable def residMax (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  maxNorm (fun t ω' => (y t ω' - inner ℝ (x t ω') (olsB y x n ω')) - olsErr y x β t ω') n ω

omit mΩ in
/-- Hansen, p. 188: `max_{i≤n} |êᵢ − eᵢ| ≤ (max_{i≤n} ‖Xᵢ‖)‖β̂ − β‖`. -/
theorem lev_residMax_le (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    residMax y x β n ω ≤ maxNorm x n ω * ‖olsB y x n ω - β‖ :=
  lev_maxNorm_le (mul_nonneg (lev_maxNorm_nonneg x n ω) (norm_nonneg _)) fun i hi =>
    (eq_7_40 y x β (olsB y x n ω) i ω).trans (mul_le_mul_of_nonneg_right
      (maxbound_norm_le_maxNorm x hi ω) (norm_nonneg _))

/-- Hansen, **Theorem 7.16** (p. 188), (7.41): under Assumption 7.2 and `E‖X‖ʳ < ∞` (`r > 0`),
`max_{1≤i≤n} |êᵢ − eᵢ| = o_p(n^{−1/2+1/r})`. -/
theorem theorem_7_16 [IsProbabilityMeasure P] (h : Assumption72 P y x) {r : ℝ} (hr : 0 < r)
    (hX : Integrable (fun ω => ‖x 0 ω‖ ^ r) P) :
    Isop P (residMax y x (projCoef P y x)) (fun n => (n : ℝ) ^ (-(1 / 2) + 1 / r)) := by
  set β := projCoef P y x
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have h1 := theorem_6_15_randomSample hxS hr hX
  have h2 : IsOpOne P (fun (n : ℕ) ω => ‖√(n : ℝ) • (olsB y x n ω - β)‖) := by
    have h3 := stochorder_isOpOne_of_tendstoInDistribution (theorem_7_3 h)
    exact fun ε hε => (h3 ε hε).imp fun M hM => by simpa using hM
  have h4 := stochorder_isop_mul_isOpOne h1 h2
  unfold Isop
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) h4
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [residMax, lev_maxNorm_zero, smul_zero, abs_zero]
    exact mul_nonneg (by simp) (norm_nonneg _)
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : ((n : ℝ) ^ (-(1 / 2) + 1 / r))⁻¹ = (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) := by
      rw [← Real.rpow_neg hn'.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn']
      congr 1
      ring
    rw [smul_eq_mul, ha, abs_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ residMax y x β n ω from lev_maxNorm_nonneg _ n ω)), norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) * residMax y x β n ω
        ≤ (n : ℝ) ^ (-r⁻¹) * √(n : ℝ) * (maxNorm x n ω * ‖olsB y x n ω - β‖) :=
          mul_le_mul_of_nonneg_left (lev_residMax_le y x β n ω) (by positivity)
      _ = (n : ℝ) ^ (-r⁻¹) * maxNorm x n ω * (√(n : ℝ) * ‖olsB y x n ω - β‖) := by ring

/-! ### Asymptotic leverage -/

/-- Hansen, (3.40) as used on p. 188: the leverage `hᵢᵢ = Xᵢ'(X'X)⁻¹Xᵢ = n⁻¹Xᵢ'Q̂_XX⁻¹Xᵢ` of
observation `i` in the regression on the first `n` observations. -/
noncomputable def lev (x : ℕ → Ω → EuclideanSpace ℝ k) (n t : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * inner ℝ (x t ω) (mulVecE (sxx x n ω)⁻¹ (x t ω))

/-- `h*_n = max_{i≤n} |hᵢᵢ|`. -/
noncomputable def levMax (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  maxNorm (fun t ω' => lev x n t ω') n ω

omit mΩ in
/-- `lev` is Chapter 3's leverage `Xᵢ'(X'X)⁻¹Xᵢ` of the data matrix of the first `n`
observations. -/
theorem lev_eq_leverage (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (i : Fin n) : Hayashi.FiniteSampleOLS.leverage (dataX x n ω) i = lev x n i ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Hayashi.FiniteSampleOLS.leverage, homo_XtX, homo_inv_smul hn', Matrix.smul_mulVec,
    dotProduct_smul, lev]
  simp only [smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE]
  congr 1
  rw [dotProduct_comm]
  rfl

omit mΩ [DecidableEq k] in
/-- `|v'Av| ≤ (Σₐ_b |Aₐ_b|)‖v‖²`. -/
theorem lev_abs_quad_le (A : Matrix k k ℝ) (v : EuclideanSpace ℝ k) :
    |inner ℝ v (mulVecE A v)| ≤ (∑ a, ∑ b, |A a b|) * ‖v‖ ^ 2 := by
  have he : inner ℝ v (mulVecE A v) = ∑ a, ∑ b, v a * A a b * v b := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, mulVecE, dotProduct,
      Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have h1 := vest_abs_mul_coord_le v a b
  calc |v a * A a b * v b| = |A a b| * |v a * v b| := by rw [abs_mul, abs_mul, abs_mul]; ring
    _ ≤ |A a b| * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

omit mΩ in
/-- Hansen, (7.42), p. 189, with the constant `c_n = Σₐ_b |(Q̂_XX⁻¹)ₐ_b|` in place of
`λ_min(n⁻¹X'X)⁻¹`: `|hᵢᵢ| ≤ c_n n⁻¹ max_{j≤n} ‖Xⱼ‖²` for `i < n`. -/
theorem eq_7_42 (x : ℕ → Ω → EuclideanSpace ℝ k) {n t : ℕ} (ht : t < n) (ω : Ω) :
    |lev x n t ω| ≤ (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2) := by
  rw [lev, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have h1 := lev_abs_quad_le (sxx x n ω)⁻¹ (x t ω)
  have h2 : ‖x t ω‖ ^ 2 ≤ maxNorm x n ω ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (maxbound_norm_le_maxNorm x ht ω) 2
  have hc : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  calc (n : ℝ)⁻¹ * |inner ℝ (x t ω) (mulVecE (sxx x n ω)⁻¹ (x t ω))|
      ≤ (n : ℝ)⁻¹ * ((∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * maxNorm x n ω ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hc))
          (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = _ := by ring

omit mΩ in
/-- `max_{i≤n} |hᵢᵢ| ≤ c_n n⁻¹ max_{j≤n} ‖Xⱼ‖²`. -/
theorem lev_levMax_le (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    levMax x n ω ≤ (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) * ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2) := by
  have hc : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  exact lev_maxNorm_le (by positivity) fun i hi => by
    rw [Real.norm_eq_abs]
    exact eq_7_42 x hi ω

/-- Hansen, **Theorem 7.17** (p. 189): if `Xᵢ` is i.i.d. with `Q_XX > 0` and `E‖X‖ʳ < ∞`
(`r > 0`; the book takes `r ≥ 2`), then `max_{1≤i≤n} hᵢᵢ = o_p(n^{2/r−1})` (stated for
`max |hᵢᵢ|`). -/
theorem theorem_7_17 [IsProbabilityMeasure P] (hxS : RandomSample P x) (hx2 : MemLp (x 0) 2 P)
    (hQ : (sigmaXX P x).PosDef) {r : ℝ} (hr : 0 < r)
    (hX : Integrable (fun ω => ‖x 0 ω‖ ^ r) P) :
    Isop P (levMax x) (fun n => (n : ℝ) ^ (2 / r - 1)) := by
  have hst := erg_randomSample hxS
  have hsxx : PlimMat P (sxx x) (sigmaXX P x) := fun a b =>
    (ergthm_second_moment hxS.measurable hst.1 hst.2 hx2 a b).2
  have hQi := cmt_plimMat_inv hsxx hQ.det_pos.ne'
  have hc : TendstoInMeasure P (fun n ω => ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) atTop
      (fun _ => ∑ a, ∑ b, |(sigmaXX P x)⁻¹ a b|) :=
    setup_plim_sum Finset.univ fun a _ => setup_plim_sum Finset.univ fun b _ =>
      theorem_6_6 (hQi a b) continuous_abs.continuousAt
  have h1 : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ) ^ (-r⁻¹) * maxNorm x n ω) atTop
      (fun _ => 0) := theorem_6_15_randomSample hxS hr hX
  have h2 := cmt_plim_mul hc (cmt_plim_mul h1 h1)
  simp only [mul_zero] at h2
  unfold Isop
  refine vest_tendstoInMeasure_of_abs_le (fun n ω => ?_) h2
  have hcn : 0 ≤ ∑ a, ∑ b, |(sxx x n ω)⁻¹ a b| :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [levMax, lev_maxNorm_zero, smul_zero, abs_zero]
    simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have ha : ((n : ℝ) ^ (2 / r - 1))⁻¹ * (n : ℝ)⁻¹ = ((n : ℝ) ^ (-r⁻¹)) ^ 2 := by
      rw [← Real.rpow_neg hn'.le, ← Real.rpow_neg_one, ← Real.rpow_add hn',
        ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
      congr 1
      push_cast
      ring
    dsimp only
    rw [smul_eq_mul, abs_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ levMax x n ω from lev_maxNorm_nonneg _ n ω))]
    calc ((n : ℝ) ^ (2 / r - 1))⁻¹ * levMax x n ω
        ≤ ((n : ℝ) ^ (2 / r - 1))⁻¹ * ((∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) *
            ((n : ℝ)⁻¹ * maxNorm x n ω ^ 2)) :=
          mul_le_mul_of_nonneg_left (lev_levMax_le x n ω) (by positivity)
      _ = (∑ a, ∑ b, |(sxx x n ω)⁻¹ a b|) *
            ((((n : ℝ) ^ (2 / r - 1))⁻¹ * (n : ℝ)⁻¹) * maxNorm x n ω ^ 2) := by ring
      _ = _ := by rw [ha]; ring

/-- Hansen, (7.24), p. 174: under Assumption 7.1, `h*_n = max_{1≤i≤n} hᵢᵢ = o_p(1)`
(Theorem 7.17 with `r = 2`). -/
theorem eq_7_24 [IsProbabilityMeasure P] (h : Assumption71 P y x) :
    TendstoInMeasure P (levMax x) atTop (fun _ => 0) := by
  have hxS : RandomSample P x := h.sample.comp (f := Prod.snd) measurable_snd
  have hX : Integrable (fun ω => ‖x 0 ω‖ ^ (2 : ℝ)) P := by
    have h1 := h.x_sq.integrable_norm_pow (p := 2) (by norm_num)
    exact h1.congr (Eventually.of_forall fun ω => (Real.rpow_two _).symm)
  have h1 := theorem_7_17 hxS h.x_sq h.posDef (by norm_num : (0 : ℝ) < 2) hX
  unfold Isop at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  dsimp only
  rw [show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, inv_one, one_smul]

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Alternative covariance matrix estimators: HC1, HC2, HC3

Hansen, *Econometrics* (2022), §7.9, pp. 173–174.

Defined: `V̂^HC1_β = (n/(n − k))V̂^HC0_β` (`vHC1`); `Ω̄ = n⁻¹ Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²`
(`omegaBar`) and `Ω̃ = n⁻¹ Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²` (`omegaTilde`), and
`V̂^HC2_β = Q̂_XX⁻¹Ω̄Q̂_XX⁻¹`, `V̂^HC3_β = Q̂_XX⁻¹Ω̃Q̂_XX⁻¹` (`vHC2`, `vHC3`), which are `n` times
Chapter 4's (4.37)–(4.39) (`ahc_vHC1_eq`, `ahc_vHC2_eq`, `ahc_vHC3_eq`).

Proved: **Theorem 7.7**, `Ω̃ →p Ω`, `Ω̄ →p Ω`, `V̂^HC1_β, V̂^HC2_β, V̂^HC3_β →p V_β`
(`theorem_7_7`), by the book's argument: each entry of `Ω̄ − Ω̂` (and `Ω̃ − Ω̂`) is bounded by
`(n⁻¹ Σ ‖Xᵢ‖²êᵢ²)·|(1 − h*_n)⁻¹ − 1|` (`ahc_entry_bound`, `ahc_weight_bound_one`,
`ahc_weight_bound_two`), where the average is `tr Ω̂ →p tr Ω` and `h*_n = o_p(1)` by (7.24).

Printed error (corrections 2): the text says `V̂^HC2_β` and `V̂^HC3_β` use `Ω̃` (weights
`(1 − hᵢᵢ)⁻²`) and `Ω̄` (weights `(1 − hᵢᵢ)⁻¹`) "respectively"; by (4.38)–(4.39) the pairing is
the reverse (HC2 uses `(1 − hᵢᵢ)⁻¹`, HC3 `(1 − hᵢᵢ)⁻²`). The definitions here follow (4.38)–(4.39);
Theorem 7.7 holds either way.
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- A leverage-weighted `Ω̂`: `n⁻¹ Σ wᵢ êᵢ² XᵢXᵢ'` with weights `wᵢ = w(hᵢᵢ)`. -/
noncomputable def omegaW (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ)
    (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    f (lev x n t ω) * (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 * (x t ω a * x t ω b)

/-- Hansen, p. 174: `Ω̄ = n⁻¹ Σ (1 − hᵢᵢ)⁻¹XᵢXᵢ'êᵢ²` (the HC2 weights of (4.38)). -/
noncomputable def omegaBar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  omegaW (fun h => (1 - h)⁻¹) y x

/-- Hansen, p. 174: `Ω̃ = n⁻¹ Σ (1 − hᵢᵢ)⁻²XᵢXᵢ'êᵢ²` (the HC3 weights of (4.39)). -/
noncomputable def omegaTilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  omegaW (fun h => ((1 - h) ^ 2)⁻¹) y x

/-- Hansen, p. 174: `V̂^HC1_β = nV̂^HC1_β̂ = (n/(n − k))V̂^HC0_β`. -/
noncomputable def vHC1 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  ((n : ℝ) / ((n : ℝ) - Fintype.card k)) • vHC0 y x n ω

/-- Hansen, p. 174: `V̂^HC2_β = Q̂_XX⁻¹Ω̄Q̂_XX⁻¹`. -/
noncomputable def vHC2 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaBar y x)

/-- Hansen, p. 174: `V̂^HC3_β = Q̂_XX⁻¹Ω̃Q̂_XX⁻¹`. -/
noncomputable def vHC3 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → Matrix k k ℝ :=
  avarHat x (omegaTilde y x)

omit mΩ in
/-- Hansen, p. 173: `V̂^HC1_β = nV̂^HC1_β̂` with (4.37). -/
theorem ahc_vHC1_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC1 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC1 (dataX x n ω) (dataY y n ω) := by
  rw [Hansen.LeastSquaresRegression.covHC1, smul_comm, ← vest_vHC0_eq y x hn ω, vHC1,
    Fintype.card_fin]

omit mΩ in
/-- The weighted sandwich `n(X'X)⁻¹(Σ f(hᵢᵢ)êᵢ²XᵢXᵢ')(X'X)⁻¹ = Q̂_XX⁻¹Ω_f Q̂_XX⁻¹`. -/
theorem ahc_sandwich_eq (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ}
    (hn : 0 < n) (ω : Ω) :
    (n : ℝ) • Hansen.LeastSquaresRegression.covSandwich (dataX x n ω) (fun i =>
        f (Hayashi.FiniteSampleOLS.leverage (dataX x n ω) i) *
          Hayashi.FiniteSampleOLS.olsResid (dataX x n ω) (dataY y n ω) i ^ 2) =
      avarHat x (omegaW f y x) n ω := by
  rw [normal_sandwich_eq x hn ω]
  simp only [lev_eq_leverage x hn ω, homo_olsResid_eq y x hn ω, avarHat, omegaW]
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t => f (lev x n t ω) *
    (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 * (x t ω a * x t ω b)) n]

omit mΩ in
/-- Hansen, p. 173: `V̂^HC2_β = nV̂^HC2_β̂` with (4.38). -/
theorem ahc_vHC2_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC2 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC2 (dataX x n ω) (dataY y n ω) :=
  (ahc_sandwich_eq (fun h => (1 - h)⁻¹) y x hn ω).symm

omit mΩ in
/-- Hansen, p. 173: `V̂^HC3_β = nV̂^HC3_β̂` with (4.39). -/
theorem ahc_vHC3_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    vHC3 y x n ω =
      (n : ℝ) • Hansen.LeastSquaresRegression.covHC3 (dataX x n ω) (dataY y n ω) :=
  (ahc_sandwich_eq (fun h => ((1 - h) ^ 2)⁻¹) y x hn ω).symm

/-! ### The bound of p. 174 -/

omit [DecidableEq k] in
/-- `|xₐx_b| ≤ Σ_c x_c²`. -/
theorem ahc_abs_mul_le_sum (v : EuclideanSpace ℝ k) (a b : k) :
    |v a * v b| ≤ ∑ c, v c * v c := by
  have ha : v a * v a ≤ ∑ c, v c * v c :=
    Finset.single_le_sum (f := fun c => v c * v c) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ a)
  have hb : v b * v b ≤ ∑ c, v c * v c :=
    Finset.single_le_sum (f := fun c => v c * v c) (fun c _ => mul_self_nonneg _)
      (Finset.mem_univ b)
  have h2 : 2 * |v a * v b| ≤ v a * v a + v b * v b := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
  linarith

omit mΩ in
/-- Hansen, p. 174 (triangle inequality): if every weight satisfies `|wᵢ − 1| ≤ c` then every
entry of `n⁻¹ Σ wᵢêᵢ²XᵢXᵢ' − Ω̂` is bounded by `c · n⁻¹ Σ êᵢ²‖Xᵢ‖² = c · tr Ω̂`. -/
theorem ahc_entry_bound (f : ℝ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ)
    (ω : Ω) {c : ℝ} (hc : 0 ≤ c) (hw : ∀ t < n, |f (lev x n t ω) - 1| ≤ c) (a b : k) :
    |omegaW f y x n ω a b - omegaHat y x n ω a b| ≤ c * ∑ d, omegaHat y x n ω d d := by
  set e : ℕ → ℝ := fun t => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 with he
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  have hL : omegaW f y x n ω a b - omegaHat y x n ω a b = (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, (f (lev x n t ω) - 1) * e t * (x t ω a * x t ω b) := by
    simp only [omegaW, omegaHat, sHat, Matrix.of_apply, he]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have hR : c * ∑ d, omegaHat y x n ω d d = (n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, c * e t * ∑ d, x t ω d * x t ω d := by
    simp only [omegaHat, sHat, Matrix.of_apply, he, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hL, hR, abs_mul, abs_of_nonneg hn0]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun t ht => ?_)) hn0
  have het : 0 ≤ e t := sq_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg het]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hw t (Finset.mem_range.1 ht)) het)
    (ahc_abs_mul_le_sum _ a b) (abs_nonneg _) (mul_nonneg hc het)

/-- For `|h| ≤ m < 1`: `|(1 − h)⁻¹ − 1| ≤ m/(1 − m)`. -/
theorem ahc_weight_bound_one {h m : ℝ} (hh : |h| ≤ m) (hm : m < 1) :
    |(1 - h)⁻¹ - 1| ≤ m / (1 - m) := by
  have h1 : 0 < 1 - m := by linarith
  have h2 : 1 - m ≤ |1 - h| := by
    have := neg_abs_le h
    rw [abs_of_pos (by linarith [le_abs_self h] : (0 : ℝ) < 1 - h)]
    linarith [le_abs_self h]
  have hne : 1 - h ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h2
    linarith
  rw [show (1 - h)⁻¹ - 1 = h / (1 - h) by field_simp; ring, abs_div]
  exact div_le_div₀ ((abs_nonneg h).trans hh) hh h1 h2

/-- For `|h| ≤ m < 1`: `|(1 − h)⁻² − 1| ≤ m(2 + m)/(1 − m)²`. -/
theorem ahc_weight_bound_two {h m : ℝ} (hh : |h| ≤ m) (hm : m < 1) :
    |((1 - h) ^ 2)⁻¹ - 1| ≤ m * (2 + m) / (1 - m) ^ 2 := by
  have h1 : 0 < 1 - m := by linarith
  have h2 : 1 - m ≤ 1 - h := by linarith [le_abs_self h]
  have hpos : 0 < 1 - h := lt_of_lt_of_le h1 h2
  have h3 : (1 - m) ^ 2 ≤ (1 - h) ^ 2 := pow_le_pow_left₀ h1.le h2 2
  have h4 : |h * (2 - h)| ≤ m * (2 + m) := by
    rw [abs_mul]
    have : |2 - h| ≤ 2 + m := by
      refine (abs_sub _ _).trans ?_
      rw [abs_two]
      linarith
    exact mul_le_mul hh this (abs_nonneg _) ((abs_nonneg h).trans hh)
  rw [show ((1 - h) ^ 2)⁻¹ - 1 = h * (2 - h) / (1 - h) ^ 2 by field_simp; ring, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (1 - h) ^ 2)]
  exact div_le_div₀ (by nlinarith [abs_nonneg h]) h4 (by positivity) h3

/-! ### Theorem 7.7 -/

/-- Hansen, p. 174: if the weights satisfy `|f(h) − 1| ≤ φ(m)` whenever `|h| ≤ m < 1/2`, with `φ`
continuous at `0` and `φ(0) = 0`, then under Assumption 7.2
`n⁻¹ Σ f(hᵢᵢ)êᵢ²XᵢXᵢ' →p Ω` (because `h*_n = o_p(1)` and `tr Ω̂ = O_p(1)`). -/
theorem ahc_plim_omegaW [IsProbabilityMeasure P] (h : Assumption72 P y x) (f φ : ℝ → ℝ)
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = 0)
    (hb : ∀ hh m : ℝ, |hh| ≤ m → m < 1 / 2 → |f hh - 1| ≤ φ m)
    (hφn : ∀ m : ℝ, 0 ≤ m → m < 1 / 2 → 0 ≤ φ m) :
    PlimMat P (omegaW f y x) (smat P y x (projCoef P y x)) := by
  have hΩ := (theorem_7_6 h).1
  have hlev := eq_7_24 h.toAssumption71
  have hE : Tendsto (fun n => P {ω | levMax x n ω < 1 / 2}ᶜ) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_dist.1 hlev) (1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    have h2 : 1 / 2 ≤ levMax x n ω := not_lt.1 hω
    change 1 / 2 ≤ dist (levMax x n ω) 0
    rw [Real.dist_0_eq_abs]
    exact h2.trans (le_abs_self _)
  have htr : TendstoInMeasure P (fun n ω => ∑ d, omegaHat y x n ω d d) atTop
      (fun _ => ∑ d, smat P y x (projCoef P y x) d d) :=
    setup_plim_sum Finset.univ fun d _ => hΩ d d
  have hW := cmt_plim_mul (theorem_6_6 hlev hφ) htr
  rw [hφ0, zero_mul] at hW
  intro a b
  have hD : TendstoInMeasure P (fun n ω => omegaW f y x n ω a b - omegaHat y x n ω a b) atTop
      (fun _ => 0) := by
    refine lev_tendstoInMeasure_of_abs_le_on hE (fun n ω hω => ?_) hW
    have hω' : levMax x n ω < 1 / 2 := hω
    refine ahc_entry_bound f y x n ω (hφn _ (lev_maxNorm_nonneg _ n ω) hω') (fun t ht => ?_) a b
    refine hb _ _ ?_ hω'
    have h1 := maxbound_norm_le_maxNorm (fun t ω' => lev x n t ω') ht ω
    rwa [Real.norm_eq_abs] at h1
  have h2 := cmt_plim_add hD (hΩ a b)
  rw [zero_add] at h2
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp

/-- Hansen, **Theorem 7.7** (p. 174): under Assumption 7.2, `Ω̃ →p Ω`, `Ω̄ →p Ω`,
`V̂^HC1_β →p V_β`, `V̂^HC2_β →p V_β` and `V̂^HC3_β →p V_β`. -/
theorem theorem_7_7 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    PlimMat P (omegaTilde y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (omegaBar y x) (smat P y x (projCoef P y x)) ∧
      PlimMat P (vHC1 y x) (avar P y x (projCoef P y x)) ∧
      PlimMat P (vHC2 y x) (avar P y x (projCoef P y x)) ∧
      PlimMat P (vHC3 y x) (avar P y x (projCoef P y x)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hT : PlimMat P (omegaTilde y x) (smat P y x (projCoef P y x)) :=
    ahc_plim_omegaW h _ (fun m => m * (2 + m) / (1 - m) ^ 2)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
      (fun hh m hhm hm => ahc_weight_bound_two hhm (by linarith))
      (fun m hm0 hm => div_nonneg (mul_nonneg hm0 (by linarith)) (sq_nonneg _))
  have hB : PlimMat P (omegaBar y x) (smat P y x (projCoef P y x)) :=
    ahc_plim_omegaW h _ (fun m => m / (1 - m))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)) (by simp)
      (fun hh m hhm hm => ahc_weight_bound_one hhm (by linarith))
      (fun m hm0 hm => div_nonneg hm0 (by linarith))
  refine ⟨hT, hB, fun i j => ?_, prop_2_1_c hA hB, prop_2_1_c hA hT⟩
  have h1 := cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (ols_tendsto_n_div (k := k))) ((theorem_7_6 h).2 i j)
  rw [one_mul] at h1
  exact h1

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Functions of parameters

Hansen, *Econometrics* (2022), §7.10, pp. 175–177.

Defined: **Assumption 7.3** (`Assumption73`) for `θ = r(β) : ℝᵏ → ℝ^q` with derivative matrix
`R(β)'` (`Rf β : Matrix q k ℝ`, the transpose of Hansen's `k × q` matrix `R`), and the plug-in
covariance estimator (7.28) `V̂_θ = R̂'V̂_βR̂` (`vTheta`).

Proved: **Theorem 7.8** (`theorem_7_8`); **Theorem 7.9**, (7.25)
`√n(θ̂ − θ) →d N(0, R'V_βR)` (`theorem_7_9`); the linear case and the selector matrix
(`func_linear_assumption73`, which also shows Assumption 7.3 is satisfiable); the ratio
`θ = βⱼ/β_l`, its gradient (7.26) and `V_θ = V_jj/β_l² + V_llβⱼ²/β_l⁴ − 2V_jlβⱼ/β_l³`
(`eq_7_26`, `func_ratio_vtheta`); **Theorem 7.10**: `V̂_θ →p V_θ` for any consistent `V̂_β`
(`theorem_7_10`), in particular the HC0 estimator (measurable: `func_measurable_vHC0`) and the
homoskedastic (7.29) (`eq_7_29`).

Reduction: Theorem 7.8 is F4's CMT (Theorem 6.6) and Theorem 7.9 F4's delta method
(`theorem_6_8_gaussian`) applied to Theorem 7.3.
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

variable (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q) (Rf : EuclideanSpace ℝ k → Matrix q k ℝ)
  (β : EuclideanSpace ℝ k) in
/-- Hansen, **Assumption 7.3** (p. 175): `r : ℝᵏ → ℝ^q` is (measurable and) differentiable at
the true `β` with derivative `v ↦ R'v`, where `R' = Rf β` (Hansen's `R = ∂r(β)'/∂β` is `k × q`),
`Rf` is continuous at `β` (continuous differentiability: `Rf z` is the derivative formula at
`z`), and `R` has rank `q`. -/
structure Assumption73 : Prop where
  /-- `r` is measurable. -/
  meas : Measurable r
  /-- The derivative formula is measurable. -/
  measR : Measurable Rf
  /-- `r` is differentiable at `β` with derivative `R'`. -/
  deriv : ∃ G : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q,
    HasFDerivAt r G β ∧ ∀ v, G v = mulVecE (Rf β) v
  /-- `R(·)` is continuous at `β`. -/
  cont : ∀ i j, ContinuousAt (fun z => Rf z i j) β
  /-- `R` has rank `q`. -/
  rank : (Rf β).rank = Fintype.card q

omit [DecidableEq k] [DecidableEq q] in
/-- Hansen, p. 175: a linear `r(β) = R'β` with `R` of rank `q` satisfies Assumption 7.3 (at every
`β`); e.g. the selector `R = [I; 0]` and `r(β) = x'β` (§7.14). -/
theorem func_linear_assumption73 (Rt : Matrix q k ℝ) (hR : Rt.rank = Fintype.card q)
    (β : EuclideanSpace ℝ k) : Assumption73 (mulVecE Rt) (fun _ => Rt) β := by
  refine ⟨(slutsky_continuous_mulVecE Rt).measurable, measurable_const, ?_,
    fun i j => continuousAt_const, hR⟩
  let L : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q :=
    LinearMap.toContinuousLinearMap
      { toFun := mulVecE Rt
        map_add' := fun u v => by ext i; simp [mulVecE, Matrix.mulVec_add]
        map_smul' := fun c v => by ext i; simp [mulVecE, Matrix.mulVec_smul] }
  exact ⟨L, L.hasFDerivAt, fun v => rfl⟩

/-- Hansen, **Theorem 7.8** (p. 175): under Assumption 7.1, if `r` is continuous at `β`,
`θ̂ = r(β̂) →p θ = r(β)`. -/
theorem theorem_7_8 [IsProbabilityMeasure P] (h : Assumption71 P y x)
    {F : Type*} [PseudoMetricSpace F] {r : EuclideanSpace ℝ k → F}
    (hr : ContinuousAt r (projCoef P y x)) :
    TendstoInMeasure P (fun n ω => r (olsB y x n ω)) atTop (fun _ => r (projCoef P y x)) :=
  theorem_6_6 (Z := olsB y x) (c := projCoef P y x) (eq_7_2 h) hr

/-- Hansen, **Theorem 7.9** (Asymptotic Distribution of Functions of Parameters, p. 175),
(7.25): under Assumptions 7.2 and 7.3, `√n(θ̂ − θ) →d N(0, V_θ)`, `V_θ = R'V_βR`. -/
theorem theorem_7_9 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (r (olsB y x n ω) - r (projCoef P y x))) atTop id (fun _ => P)
      (multivariateGaussian 0
        (Rf (projCoef P y x) * avar P y x (projCoef P y x) * (Rf (projCoef P y x)).transpose)) := by
  obtain ⟨G, hG, hGR⟩ := h3.deriv
  have hA := setup_olsAssumptions h.toAssumption71
  exact theorem_6_8_gaussian (normal_avar_posSemidef h) (theorem_7_3 h) hG hGR
    fun n => (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).aemeasurable

/-! ### The ratio `βⱼ/β_l` -/

omit [Fintype k] [DecidableEq k] in
/-- Hansen, (7.26), p. 176: for `θ = βⱼ/β_l` (`j ≠ l`, `β_l ≠ 0`) the derivative is
`v ↦ R'v` with `R = (1/β_l)eⱼ − (βⱼ/β_l²)e_l`. -/
theorem eq_7_26 [Finite k] {β : EuclideanSpace ℝ k} {j l : k} (hl : β l ≠ 0) :
    HasFDerivAt (fun b : EuclideanSpace ℝ k => b j / b l)
      ((β l)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) j) -
        (β j / β l ^ 2) • (EuclideanSpace.proj (𝕜 := ℝ) l)) β := by
  have := Fintype.ofFinite k
  have hj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := k) j).hasFDerivAt (x := β)
  have hl' := (EuclideanSpace.proj (𝕜 := ℝ) (ι := k) l).hasFDerivAt (x := β)
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hl).comp β hl'
  have h1 := hj.mul hi
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  · ext v
    simp [EuclideanSpace.proj]
    field_simp
    ring
  · simp [div_eq_mul_inv]

/-- Hansen, p. 176: with `R = (1/β_l)eⱼ − (βⱼ/β_l²)e_l` and symmetric `V_β`,
`V_θ = R'V_βR = V_jj/β_l² + V_llβⱼ²/β_l⁴ − 2V_jlβⱼ/β_l³`. -/
theorem func_ratio_vtheta (V : Matrix k k ℝ) (hV : V.transpose = V) (j l : k)
    (bj bl : ℝ) (hl : bl ≠ 0) :
    (bl⁻¹ • Pi.single j 1 - (bj / bl ^ 2) • Pi.single l 1 : k → ℝ) ⬝ᵥ
        V.mulVec (bl⁻¹ • Pi.single j 1 - (bj / bl ^ 2) • Pi.single l 1) =
      V j j / bl ^ 2 + V l l * bj ^ 2 / bl ^ 4 - 2 * V j l * bj / bl ^ 3 := by
  have hlj : V l j = V j l := by
    have := congrFun (congrFun hV j) l
    simpa using this
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, Matrix.mulVec_single_one, single_dotProduct, smul_eq_mul,
    one_mul]
  rw [Matrix.col_apply, Matrix.col_apply, Matrix.col_apply, Matrix.col_apply, hlj]
  field_simp
  ring

/-! ### Covariance matrix estimation for `θ` -/

/-- `Ω̂` is measurable when the data are. -/
theorem func_measurable_omegaHat (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable (omegaHat y x n) := by
  have hb := setup_measurable_olsB hy hx n
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [omegaHat, sHat, Matrix.of_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact (((hy t).sub ((continuous_fst.inner continuous_snd).measurable.comp
    ((hx t).prodMk hb))).pow_const 2).mul (((covstat_measurable_coord a).comp (hx t)).mul
      ((covstat_measurable_coord b).comp (hx t)))

/-- `V̂^HC0_β` is measurable when the data are. -/
theorem func_measurable_vHC0 (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable (vHC0 y x n) :=
  test_measurable_avarHat hx (func_measurable_omegaHat hy hx) n

/-- Hansen, (7.28), p. 176: `V̂_θ = R̂'V̂_βR̂` with `R̂ = R(β̂)`. -/
noncomputable def vTheta (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Vhat : ℕ → Ω → Matrix k k ℝ) (n : ℕ) (ω : Ω) :
    Matrix q q ℝ :=
  Rf (olsB y x n ω) * Vhat n ω * (Rf (olsB y x n ω)).transpose

omit [Fintype q] [DecidableEq q] in
/-- Hansen, **Theorem 7.10** (p. 177): under Assumptions 7.2 and 7.3, for any consistent
`V̂_β →p V_β` (Theorems 7.6–7.7: HC0–HC3), `V̂_θ = R̂'V̂_βR̂ →p V_θ = R'V_βR`. -/
theorem theorem_7_10 [Finite q] [IsProbabilityMeasure P] (h : Assumption71 P y x)
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (hc : ∀ i j, ContinuousAt (fun z => Rf z i j)
      (projCoef P y x)) {Vhat : ℕ → Ω → Matrix k k ℝ} {V : Matrix k k ℝ}
    (hV : PlimMat P Vhat V) :
    PlimMat P (vTheta Rf y x Vhat) (Rf (projCoef P y x) * V * (Rf (projCoef P y x)).transpose) := by
  have hb := eq_7_2 h
  have hR : PlimMat P (fun n ω => Rf (olsB y x n ω)) (Rf (projCoef P y x)) := fun i j =>
    theorem_6_6 (Z := olsB y x) (c := projCoef P y x) hb (hc i j)
  have hRt : PlimMat P (fun n ω => (Rf (olsB y x n ω)).transpose)
      (Rf (projCoef P y x)).transpose := fun i j => hR j i
  exact cmt_plimMat_mul (cmt_plimMat_mul hR hV) hRt

omit [Fintype q] [DecidableEq q] in
/-- Hansen, (7.29), p. 176: the homoskedastic `V̂⁰_θ = R̂'Q̂_XX⁻¹R̂s² →p R'Q_XX⁻¹Rσ²`. -/
theorem eq_7_29 [Finite q] [IsProbabilityMeasure P] (h : Assumption71 P y x)
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (hc : ∀ i j, ContinuousAt (fun z => Rf z i j)
      (projCoef P y x)) :
    PlimMat P (vTheta Rf y x (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹))
      (Rf (projCoef P y x) * ((∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) •
        (sigmaXX P x)⁻¹) * (Rf (projCoef P y x)).transpose) :=
  theorem_7_10 h hc (theorem_7_5 h)

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Standard errors, t-statistics, confidence intervals and Wald statistics

Hansen, *Econometrics* (2022), §§7.11–7.18, pp. 177–186.

Defined: the asymptotic standard error `s(θ̂ⱼ) = √(n⁻¹[V̂_θ]ⱼⱼ)` (`seTheta`, §7.11 and (7.30)), the
t-statistic (7.33) (`tStat`), the interval (7.35) (`ciTheta`) and the Wald statistic (7.37)
(`waldTheta`); **Assumption 7.4** is the hypothesis `(R'V_βR).PosDef`.

Proved: **Theorem 7.11** (`theorem_7_11`), (7.34) `P[|Z| ≤ u] = 2Φ(u) − 1` (`eq_7_34`),
**Theorem 7.12** (coverage `→ 2Φ(c) − 1`, and `→ 1 − α` for `c = Φ⁻¹(1 − α/2)`:
`theorem_7_12`, `inf_ci_coverage_alpha`), the forecast-error variance (7.36) (`eq_7_36`),
`W = T²` for `q = 1` (`inf_wald_eq_tsq`), **Theorem 7.13** (`theorem_7_13`), **Theorem 7.14**
(homoskedastic Wald (7.38), `theorem_7_14`), and the asymptotic coverage of the confidence
ellipse of §7.18 (`inf_region_coverage`). Non-vacuity: the heteroskedastic design of `Instance`
satisfies Assumptions 7.2–7.4 for `r(β) = β` (`inst_assumption74`), and the homoskedastic
design satisfies the hypotheses of Theorem 7.14 (`insto_homoskedastic`).

Reduction: the t-ratio is Hayashi's scalar Slutsky step `test_div_sqrt` and the Wald limit his
`test_wald_core` (F4's `lemma_2_4_d` with F3's `χ²` law of `Z'V⁻¹Z`); the convergence of
coverage probabilities is F4's cdf characterisation of `→d` (`cdf_tendstoInDistribution_iff`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open Econometrics.SamplingDistributions Econometrics.MatrixAlgebra
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
  {q : Type*} [Fintype q] [DecidableEq q]

/-- Hansen, §7.11 (p. 177) and (7.30): the asymptotic standard error of `θ̂ⱼ`,
`s(θ̂ⱼ) = √([V̂_θ̂]ⱼⱼ) = √(n⁻¹[R̂'V̂_βR̂]ⱼⱼ)`. -/
noncomputable def seTheta (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (n : ℕ) (ω : Ω) :
    ℝ :=
  √((n : ℝ)⁻¹ * vTheta Rf y x Vhat n ω j j)

/-- Hansen, (7.33), p. 179: the t-statistic `T(θ) = (θ̂ⱼ − θ)/s(θ̂ⱼ)` for the `j`-th component of
`θ = r(β)`. -/
noncomputable def tStat (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (r (olsB y x n ω) j - θ) / seTheta Rf y x Vhat j n ω

/-- Hansen, (7.35), p. 180: the interval `Ĉ = [θ̂ⱼ − c·s(θ̂ⱼ), θ̂ⱼ + c·s(θ̂ⱼ)]`. -/
noncomputable def ciTheta (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (j : q) (c : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (r (olsB y x n ω) j - c * seTheta Rf y x Vhat j n ω)
    (r (olsB y x n ω) j + c * seTheta Rf y x Vhat j n ω)

/-- Hansen, (7.37), p. 184: the Wald statistic `W(θ) = n(θ̂ − θ)'V̂_θ⁻¹(θ̂ − θ)`. -/
noncomputable def waldTheta (r : EuclideanSpace ℝ k → EuclideanSpace ℝ q)
    (Rf : EuclideanSpace ℝ k → Matrix q k ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Vhat : ℕ → Ω → Matrix k k ℝ) (θ : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (r (olsB y x n ω) - θ)
    (mulVecE (vTheta Rf y x Vhat n ω)⁻¹ (r (olsB y x n ω) - θ))

/-! ### Measurability -/

omit [Fintype q] [DecidableEq q] in
/-- `V̂_θ` is measurable. -/
theorem inf_measurable_vTheta {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (hRf : Measurable Rf) (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hVm : ∀ n, Measurable (Vhat n)) (n : ℕ) :
    Measurable (vTheta Rf y x Vhat n) := by
  have hR : Measurable fun ω => Rf (olsB y x n ω) := hRf.comp (setup_measurable_olsB hy hx n)
  have hRt : Measurable fun ω => (Rf (olsB y x n ω)).transpose :=
    Measurable.of_eval_matrix _ fun i j => hR.eval_matrix
  exact setup_measurable_matMul (setup_measurable_matMul hR (hVm n)) hRt

omit [Fintype q] [DecidableEq q] in
/-- The t-statistic is measurable. -/
theorem inf_measurable_tStat [Finite q] {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q}
    {Rf : EuclideanSpace ℝ k → Matrix q k ℝ} (hr : Measurable r) (hRf : Measurable Rf)
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hVm : ∀ n, Measurable (Vhat n)) (j : q) (θ : ℝ) (n : ℕ) :
    Measurable (tStat r Rf y x Vhat j θ n) := by
  have h1 : Measurable fun ω => r (olsB y x n ω) j :=
    (covstat_measurable_coord j).comp (hr.comp (setup_measurable_olsB hy hx n))
  have h2 : Measurable fun ω => vTheta Rf y x Vhat n ω j j :=
    (inf_measurable_vTheta hRf hy hx hVm n).eval_matrix
  exact (h1.sub measurable_const).div (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul h2))

/-! ### The t-statistic -/

/-- A coordinate of an asymptotically normal vector: if `√n Wₙ →d N(0, V)` then
`√n Wₙⱼ →d N(0, V_jj)`. -/
theorem inf_coord_clt [IsProbabilityMeasure P] {W : ℕ → Ω → EuclideanSpace ℝ q}
    {V : Matrix q q ℝ} (hV : V.PosSemidef)
    (hW : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • W n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 V)) (j : q) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * W n ω j) atTop id (fun _ => P)
      (gaussianReal 0 (V j j).toNNReal) := by
  have h1 := hW.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- `a/√(n⁻¹D) = √n·a/√D` for `n ≥ 1`. -/
theorem inf_div_sqrt_eq (a D : ℝ) {n : ℕ} (hn : 0 < n) :
    a / √((n : ℝ)⁻¹ * D) = √(n : ℝ) * a / √D := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_mul (inv_nonneg.2 hn'.le), Real.sqrt_inv]
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  by_cases hD : √D = 0
  · simp [hD]
  · field_simp

omit [DecidableEq q] in
/-- Hansen, **Theorem 7.11** (p. 180): under Assumptions 7.2, 7.3 and 7.4
(`V_θ = R'V_βR > 0`), for any consistent measurable `V̂_β` (Theorems 7.6–7.7),
`T(θ) →d Z ~ N(0, 1)` and `|T(θ)| →d |Z|`. -/
theorem theorem_7_11 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) :
    TendstoInDistribution (tStat r Rf y x Vhat j (r (projCoef P y x) j)) atTop id (fun _ => P)
        (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n ω => |tStat r Rf y x Vhat j (r (projCoef P y x) j) n ω|)
        atTop (fun z : ℝ => |z|) (fun _ => P) (gaussianReal 0 1) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  have hc := inf_coord_clt (W := fun n ω => r (olsB y x n ω) - r (projCoef P y x))
    h4.posSemidef (theorem_7_9 h h3) j
  have hD := theorem_7_10 h.toAssumption71 h3.cont hV j j
  have hDm : ∀ n, Measurable fun ω => vTheta Rf y x Vhat n ω j j := fun n =>
    (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n).eval_matrix
  have h1 := test_div_sqrt h4.diag_pos hc hD hDm
  have hT : TendstoInDistribution (tStat r Rf y x Vhat j (r (projCoef P y x) j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
    refine setup_tendstoInDistribution_congr h1 1 (fun n hn ω => ?_) fun n =>
      (inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j _ n).aemeasurable
    simp only [tStat, seTheta, PiLp.sub_apply]
    rw [inf_div_sqrt_eq _ _ hn]
  exact ⟨hT, hT.continuous_comp continuous_abs⟩

/-- Hansen, (7.34), p. 180: for `Z ~ N(0, 1)` and `u ≥ 0`, `P[|Z| ≤ u] = 2Φ(u) − 1`. -/
theorem eq_7_34 {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {z : ℝ | |z| ≤ u} = 2 * normCDF u - 1 := by
  have hset : {z : ℝ | |z| ≤ u} = Set.Icc (-u) u := by
    ext z
    simp [abs_le]
  have h1 : (gaussianReal 0 1).real (Set.Icc (-u) u) =
      (gaussianReal 0 1).real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic (-u)) := by
    have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
    have hd : Set.Ioc (-u) u = Set.Iic u \ Set.Iic (-u) := by
      ext z
      simp [and_comm]
    rw [measureReal_congr (Ioc_ae_eq_Icc (μ := gaussianReal 0 1)).symm, hd,
      measureReal_sdiff (Set.Iic_subset_Iic.2 (by linarith)) measurableSet_Iic]
  rw [hset, h1, ← cdf_eq_real, ← cdf_eq_real, ← normCDF, ← normCDF, ncdf_neg]
  ring

/-- The map `v ↦ P[|Z| ≤ v]` is continuous at every `c > 0`. -/
theorem inf_continuousAt_abs_cdf {c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun v => (gaussianReal 0 1).real {z : ℝ | |z| ≤ v}) c := by
  have h1 : ContinuousAt (fun v => 2 * normCDF v - 1) c :=
    ((ncdf_continuous.const_mul 2).sub continuous_const).continuousAt
  refine h1.congr ?_
  filter_upwards [eventually_gt_nhds hc] with v hv
  exact (eq_7_34 hv.le).symm

/-- On `s(θ̂ⱼ) > 0`, `θ ∈ Ĉ` iff `|T(θ)| ≤ c` (p. 180). -/
theorem inf_mem_ci_iff {θhat se θ c : ℝ} (hs : 0 < se) :
    θ ∈ Set.Icc (θhat - c * se) (θhat + c * se) ↔ |(θhat - θ) / se| ≤ c := by
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- If `Dₙ →p v > 0` then `P[Dₙ ≤ 0] → 0`. -/
theorem inf_prob_nonpos {D : ℕ → Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hD : TendstoInMeasure P D atTop (fun _ => v)) :
    Tendsto (fun n => P {ω | D n ω ≤ 0}) atTop (𝓝 0) := by
  have h1 := (tendstoInMeasure_iff_dist.1 hD) v hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  change D n ω ≤ 0 at hω
  change v ≤ dist (D n ω) v
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
  linarith

omit [DecidableEq q] in
/-- Hansen, **Theorem 7.12** (p. 181): under Assumptions 7.2–7.4, for the interval (7.35) with
any `c > 0`, `P[θⱼ ∈ Ĉ] → P[|Z| ≤ c] = 2Φ(c) − 1`. -/
theorem theorem_7_12 [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => P.real {ω | r (projCoef P y x) j ∈ ciTheta r Rf y x Vhat j c n ω}) atTop
      (𝓝 (2 * normCDF c - 1)) := by
  classical
  have hA := setup_olsAssumptions h.toAssumption71
  set θ := r (projCoef P y x) j
  set T := tStat r Rf y x Vhat j θ
  have hTm := inf_measurable_tStat h3.meas h3.measR hA.meas_y hA.meas_x hVm j θ
  have hT := (theorem_7_11 h h3 h4 hV hVm j).2
  have hB := (cdf_tendstoInDistribution_iff
    (fun n => (continuous_abs.measurable.comp (hTm n)).aemeasurable)
    continuous_abs.measurable.aemeasurable).1 hT c (inf_continuousAt_abs_cdf hc)
  rw [eq_7_34 hc.le] at hB
  -- the event `s(θ̂ⱼ) = 0` has vanishing probability
  set E : ℕ → Set Ω := fun n => {ω | vTheta Rf y x Vhat n ω j j ≤ 0}
  have hE : Tendsto (fun n => P.real (E n)) atTop (𝓝 0) := by
    have h1 := inf_prob_nonpos h4.diag_pos (theorem_7_10 h.toAssumption71 h3.cont hV j j)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [measureReal_def]
    exact h2
  have hsub : ∀ n, 0 < n → ∀ ω, ω ∉ E n →
      (θ ∈ ciTheta r Rf y x Vhat j c n ω ↔ |T n ω| ≤ c) := fun n hn ω hω => by
    have hD : 0 < vTheta Rf y x Vhat n ω j j := not_le.1 hω
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact inf_mem_ci_iff (Real.sqrt_pos.2 (mul_pos (inv_pos.2 hn') hD))
  have hup : ∀ᶠ n in atTop, P.real {ω | θ ∈ ciTheta r Rf y x Vhat j c n ω} ≤
      P.real {ω | |T n ω| ≤ c} + P.real (E n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hsub n hn ω hωE).1 hω)
  have hlo : ∀ᶠ n in atTop, P.real {ω | |T n ω| ≤ c} - P.real (E n) ≤
      P.real {ω | θ ∈ ciTheta r Rf y x Vhat j c n ω} := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_le_iff_le_add]
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases hωE : ω ∈ E n
    · exact Or.inr hωE
    · exact Or.inl ((hsub n hn ω hωE).2 hω)
  have hL1 := hB.sub hE
  have hL2 := hB.add hE
  rw [sub_zero] at hL1
  rw [add_zero] at hL2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1 hL2 hlo hup

omit [DecidableEq q] in
/-- Hansen, Theorem 7.12 (p. 181) with `c = Φ⁻¹(1 − α/2)`: `P[θⱼ ∈ Ĉ] → 1 − α`. (With the
rounded `c = 1.96` the limit is `2Φ(1.96) − 1`, not exactly `0.95`; corrections 4.) -/
theorem inf_ci_coverage_alpha [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) (j : q) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | r (projCoef P y x) j ∈
      ciTheta r Rf y x Vhat j (quantile (cdf (gaussianReal 0 1)) (1 - α / 2)) n ω}) atTop
      (𝓝 (1 - α)) := by
  classical
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := 1) one_ne_zero
  have hsymm : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  obtain ⟨hc, h2, -⟩ := quantile_two_sided (gaussianReal 0 1) (fun z => measure_singleton z)
    hsymm hα0 hα1
  have h1 := theorem_7_12 h h3 h4 hV hVm j hc
  have he : 2 * normCDF (quantile (cdf (gaussianReal 0 1)) (1 - α / 2)) - 1 = 1 - α := by
    rw [← eq_7_34 hc.le]
    have hs : {z : ℝ | |z| ≤ quantile (cdf (gaussianReal 0 1)) (1 - α / 2)} =
        {z : ℝ | quantile (cdf (gaussianReal 0 1)) (1 - α / 2) < |z|}ᶜ := by
      ext z
      simp
    rw [hs, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
      continuous_abs.measurable), h2]
  rwa [he] at h1

/-! ### Forecast intervals -/

/-- Hansen, (7.36), p. 184: if the out-of-sample error `e` is independent of the in-sample
`Z = x'(β̂ − β)` and `E e = 0`, the forecast error `e − Z` has
`E[(e − Z)²] = E e² + E Z²` (`= σ²(x) + x'V_β̂x` conditionally on `X_{n+1} = x`). -/
theorem eq_7_36 [IsProbabilityMeasure P] {e Z : Ω → ℝ} (he : MemLp e 2 P) (hZ : MemLp Z 2 P)
    (hind : IndepFun e Z P) (he0 : ∫ ω, e ω ∂P = 0) :
    ∫ ω, (e ω - Z ω) ^ 2 ∂P = ∫ ω, e ω ^ 2 ∂P + ∫ ω, Z ω ^ 2 ∂P := by
  have hcross : ∫ ω, e ω * Z ω ∂P = 0 := by
    have h1 := hind.integral_mul_eq_mul_integral he.aestronglyMeasurable hZ.aestronglyMeasurable
    simp only [Pi.mul_apply] at h1
    rw [h1, he0, zero_mul]
  have hi1 : Integrable (fun ω => e ω ^ 2) P := he.integrable_sq
  have hi2 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  have hi3 : Integrable (fun ω => e ω * Z ω) P := he.integrable_mul hZ
  have hexp : (fun ω => (e ω - Z ω) ^ 2) =
      fun ω => e ω ^ 2 - 2 * (e ω * Z ω) + Z ω ^ 2 := funext fun ω => by ring
  rw [hexp, integral_add (f := fun ω => e ω ^ 2 - 2 * (e ω * Z ω)) (g := fun ω => Z ω ^ 2)
    (hi1.sub (hi3.const_mul 2)) hi2,
    integral_sub (f := fun ω => e ω ^ 2) (g := fun ω => 2 * (e ω * Z ω)) hi1 (hi3.const_mul 2),
    integral_const_mul, hcross]
  ring

/-! ### Wald statistics -/

/-- Hansen, p. 184: for `q = 1`, `W(θ) = n(θ̂ − θ)V̂_θ⁻¹(θ̂ − θ) = T(θ)²` (for `V̂_θ ≥ 0`). -/
theorem inf_wald_eq_tsq (a D : ℝ) (n : ℕ) (hD : 0 ≤ D) :
    (n : ℝ) * (a * (D⁻¹ * a)) = (a / √((n : ℝ)⁻¹ * D)) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) hD),
    div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Hansen, **Theorem 7.13** (p. 184): under Assumptions 7.2, 7.3 and 7.4, for any consistent
measurable `V̂_β`, `W(θ) →d χ²_q`. (`χ²_q` is a probability law by F3's
`chisq_isProbabilityMeasure`.) -/
theorem theorem_7_13 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) :
    TendstoInDistribution (waldTheta r Rf y x Vhat (r (projCoef P y x))) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  have hc := theorem_7_9 h h3
  have hQn := theorem_7_10 h.toAssumption71 h3.cont hV
  have hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      inner ℝ (√(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x)))
        (mulVecE (vTheta Rf y x Vhat n ω)⁻¹
          (√(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x))))) P := fun n => by
    have h0 : Measurable fun ω => r (olsB y x n ω) - r (projCoef P y x) :=
      (h3.meas.comp (setup_measurable_olsB hA.meas_y hA.meas_x n)).sub measurable_const
    have hv : Measurable fun ω => √(n : ℝ) • (r (olsB y x n ω) - r (projCoef P y x)) :=
      h0.const_smul (√(n : ℝ))
    have hQm : Measurable fun ω => (vTheta Rf y x Vhat n ω)⁻¹ :=
      setup_measurable_inv.comp (inf_measurable_vTheta h3.measR hA.meas_y hA.meas_x hVm n)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core h4 hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right, waldTheta]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

omit [DecidableEq q] in
/-- Under `E[e² | X] = σ² > 0`, `R'V_βR = R'Q_XX⁻¹Rσ²` is positive definite when `R` has
rank `q` (no separate Assumption 7.4 is needed). -/
theorem inf_homo_posDef [IsProbabilityMeasure P] (h : Assumption72 P y x) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) {Rt : Matrix q k ℝ}
    (hR : Rt.rank = Fintype.card q) :
    avar P y x (projCoef P y x) = σ2 • (sigmaXX P x)⁻¹ ∧
      (Rt * avar P y x (projCoef P y x) * Rt.transpose).PosDef := by
  have hav := eq_2_6_5 (h.toAssumption71.meas_x 0) (setup_g_memLp_two h _) h27
  refine ⟨hav, ?_⟩
  have hB : (σ2 • (sigmaXX P x)⁻¹).PosDef := h.posDef.inv.smul h27.1
  have h1 := (theorem_A_4_1 (σ2 • (sigmaXX P x)⁻¹) Rt.transpose).2 hB
    (by rw [Matrix.rank_transpose, hR])
  rw [Matrix.transpose_transpose] at h1
  rw [hav]
  exact h1

/-- Hansen, (7.38) and **Theorem 7.14** (p. 185): under Assumptions 7.2 and 7.3 and
`E[e² | X] = σ² > 0`, the homoskedastic Wald statistic `W⁰(θ)` (with
`V̂⁰_θ = R̂'Q̂_XX⁻¹R̂s²`) satisfies `W⁰(θ) →d χ²_q`. -/
theorem theorem_7_14 [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x)) {σ2 : ℝ}
    (h27 : Assumption27 P y x (projCoef P y x) σ2) :
    TendstoInDistribution (waldTheta r Rf y x (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      (r (projCoef P y x))) atTop id (fun _ => P) (chiSq (Fintype.card q)) := by
  have hA := setup_olsAssumptions h.toAssumption71
  obtain ⟨hav, h4⟩ := inf_homo_posDef h h27 h3.rank
  have hE := (homo_integral_sq (hA.meas_x 0) h27).2
  have hV : PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
      (avar P y x (projCoef P y x)) := by
    have h1 := theorem_7_5 h.toAssumption71
    rw [hE] at h1
    rw [hav]
    exact h1
  have hVm : ∀ n, Measurable fun ω => olsS2L y x n ω • (sxx x n ω)⁻¹ := fun n =>
    (homo_measurable_s2 hA.meas_y hA.meas_x n).smul
      (setup_measurable_inv.comp (setup_measurable_sxx hA.meas_x n))
  exact theorem_7_13 h h3 h4 hV hVm

/-- Hansen, §7.18 (p. 185): the confidence ellipse `Ĉ = {θ : W(θ) ≤ c_{1−α}}`, `c_{1−α}` the
`1 − α` quantile of `χ²_q`, has asymptotic coverage `P[θ ∈ Ĉ] → 1 − α`. -/
theorem inf_region_coverage [IsProbabilityMeasure P] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] (h : Assumption72 P y x)
    {r : EuclideanSpace ℝ k → EuclideanSpace ℝ q} {Rf : EuclideanSpace ℝ k → Matrix q k ℝ}
    (h3 : Assumption73 r Rf (projCoef P y x))
    (h4 : (Rf (projCoef P y x) * avar P y x (projCoef P y x) *
      (Rf (projCoef P y x)).transpose).PosDef)
    {Vhat : ℕ → Ω → Matrix k k ℝ} (hV : PlimMat P Vhat (avar P y x (projCoef P y x)))
    (hVm : ∀ n, Measurable (Vhat n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n => P.real {ω | waldTheta r Rf y x Vhat (r (projCoef P y x)) n ω ≤
      quantile (cdf (chiSq (Fintype.card q))) (1 - α)}) atTop (𝓝 (1 - α)) := by
  have hk : 0 < Fintype.card q := Fintype.card_pos
  have hA := setup_olsAssumptions h.toAssumption71
  have hW := theorem_7_13 h h3 h4 hV hVm
  have hWm : ∀ n, AEMeasurable (waldTheta r Rf y x Vhat (r (projCoef P y x)) n) P := fun n =>
    hW.forall_aemeasurable n
  have hcdf : (fun v => (chiSq (Fintype.card q)).real {z | id z ≤ v}) =
      cdf (chiSq (Fintype.card q)) := funext fun v => by
    rw [cdf_eq_real]
    rfl
  have h1 := (cdf_tendstoInDistribution_iff hWm aemeasurable_id).1 hW
    (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
    (by rw [hcdf]; exact (cv_chiSq_continuous hk).continuousAt)
  have h2 := (cv_chiSq_quantile hk (by linarith : (0 : ℝ) < 1 - α) (by linarith)).1
  rw [show (chiSq (Fintype.card q)).real {z | id z ≤ quantile (cdf (chiSq (Fintype.card q)))
    (1 - α)} = cdf (chiSq (Fintype.card q)) (quantile (cdf (chiSq (Fintype.card q))) (1 - α))
    from congrFun hcdf _, h2] at h1
  exact h1

/-! ### Non-vacuity -/

/-- **Non-vacuity of Assumptions 7.2–7.4**: in the heteroskedastic design (`X = Z`, `Y = ZU`),
`r(β) = β` (with `R = I`) satisfies Assumption 7.3 and `V_θ = V_β = Ω > 0` (Assumption 7.4). -/
theorem insth_assumption74 :
    Assumption72 insthP insthY insthX ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef insthP insthY insthX) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) * avar insthP insthY insthX (projCoef insthP insthY insthX) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose).PosDef := by
  refine ⟨insth_assumption72, func_linear_assumption73 1 Matrix.rank_one _, ?_⟩
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, avar, insth_sigmaXX, inv_one,
    Matrix.one_mul, Matrix.mul_one, insth_projCoef]
  exact insth_omega_pos

/-- The projection coefficient of Hayashi's constant-regressor design is `β = 0`. -/
theorem insto_projCoef : projCoef instP instY instX = 0 := by
  have hq : qXY instP instY instX = 0 := by
    ext a
    simp [qXY, inst_x_apply, instY, inst_integral_coord]
  rw [projCoef, hq]
  ext a
  simp [mulVecE]

/-- **Non-vacuity of Theorem 7.14**: Hayashi Ch 2's regression of i.i.d. `N(0, 1)` observations on
a constant satisfies Assumption 7.2 and `E[e² | X] = σ² = 1 > 0`, and `r(β) = β` satisfies
Assumption 7.3. -/
theorem insto_homoskedastic :
    Assumption72 instP instY instX ∧
      Assumption27 instP instY instX (projCoef instP instY instX) 1 ∧
      Assumption73 (mulVecE (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1)
        (projCoef instP instY instX) := by
  rw [insto_projCoef]
  exact ⟨insto_assumption72, inst_assumptions.2.2.2, func_linear_assumption73 1 Matrix.rank_one _⟩

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Edgeworth expansion (§7.19): the printed Cramér condition and the two-sided cancellation

Hansen, *Econometrics* (2022), §7.19, pp. 186–187. **Theorem 7.15** itself (the Edgeworth
expansion of the t-ratio, quoted from *Probability and Statistics for Economists*, Theorem 9.11,
without proof) is deferred (proposal decision 6). Proved here:

* the printed Cramér condition `E[exp(t(‖e‖⁴ + ‖X‖⁴))] ≤ B < 1` can never hold for `t ≥ 0`
  (`edge_cramer_printed_false`, corrections 3; the intended condition is
  `limsup_{|t|→∞} |E[exp(it(·))]| ≤ B < 1`, on the characteristic function);
* the algebra behind the coverage statements of p. 187: if
  `Fₙ(x) = Φ(x) + n^{−1/2}p₁(x)φ(x) + n^{−1}p₂(x)φ(x) + Rₙ(x)` with `p₁` even and `p₂` odd,
  the `n^{−1/2}` terms cancel in the two-sided probability,
  `Fₙ(z) − Fₙ(−z) = 2Φ(z) − 1 + 2n^{−1}p₂(z)φ(z) + Rₙ(z) − Rₙ(−z)` (`edge_two_sided`), while the
  one-sided probability keeps them (`edge_one_sided`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory Econometrics.SamplingDistributions
open scoped ENNReal

/-- Hansen, Theorem 7.15 (p. 187), **printed condition: false** (corrections 3). For every
`t ≥ 0` and every nonnegative random variable `W` (here `‖e‖⁴ + ‖X‖⁴`),
`E[exp(tW)] ≥ 1`, so `E[exp(tW)] ≤ B < 1` never holds and the theorem as printed is vacuous. -/
theorem edge_cramer_printed_false {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂P := by
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg ht (hW ω)))

/-- Hansen, p. 187 (two-sided interval): with `p₁` even and `p₂` odd, the `n^{−1/2}` terms of
the expansion cancel, `Fₙ(z) − Fₙ(−z) = 2Φ(z) − 1 + 2n^{−1}p₂(z)φ(z) + Rₙ(z) − Rₙ(−z)`. -/
theorem edge_two_sided (p₁ p₂ R : ℝ → ℝ) (hp₁ : ∀ x, p₁ (-x) = p₁ x)
    (hp₂ : ∀ x, p₂ (-x) = -p₂ x) (n z : ℝ) :
    (normCDF z + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z) -
        (normCDF (-z) + n ^ (-(1 / 2 : ℝ)) * p₁ (-z) * normPDF (-z) +
          n⁻¹ * p₂ (-z) * normPDF (-z) + R (-z)) =
      2 * normCDF z - 1 + 2 * n⁻¹ * p₂ z * normPDF z + (R z - R (-z)) := by
  rw [ncdf_neg, ncdf_pdf_neg, hp₁, hp₂]
  ring

/-- Hansen, p. 187 (one-sided interval): at `z = z_{1−α}` with `Φ(z) = 1 − α` (the printed
"`Φ(z_{1−α}) − 1 − α`" is a typo for this), `Fₙ(z) = 1 − α + n^{−1/2}p₁(z)φ(z) + n^{−1}p₂(z)φ(z)
+ Rₙ(z)`: the `n^{−1/2}` term remains. -/
theorem edge_one_sided (p₁ p₂ R : ℝ → ℝ) (n z α : ℝ) (hz : normCDF z = 1 - α) :
    normCDF z + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z =
      1 - α + n ^ (-(1 / 2 : ℝ)) * p₁ z * normPDF z + n⁻¹ * p₂ z * normPDF z + R z := by
  rw [hz]

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 7.1–7.7

Hansen, *Econometrics* (2022), §7.22, pp. 189–191. Exercises 7.4 and 7.5 are in
`JointDistribution` (`exercise_7_4`, `exercise_7_5`).

Proved:
* **Exercise 7.1**: the short regression of `Y` on `X₁` has
  `plim β̃₁ = β₁ + Q₁₁⁻¹Q₁₂β₂`, consistent iff `Q₁₂β₂ = 0` (`exercise_7_1`);
* **Exercise 7.2**: ridge regression with fixed `λ` is consistent (`exercise_7_2`);
* **Exercise 7.3**: with `λ = cn`, `plim β̂ = (Q_XX + cI)⁻¹Q_XXβ` (`exercise_7_3`);
* **Exercise 7.6**: the method of moments estimator of `β` is OLS (`exercise_7_6`), and that of
  `Ω` is `Ω̂` (by definition, `omegaHat`);
* **Exercise 7.7**: with measurement error `Y = Y* + u`, `E[Xu] = 0`, `β` is the projection
  coefficient of `Y` on `X` (a), `β̂` is consistent (b) and asymptotically
  `N(0, Q_XX⁻¹E[XX'(e + u)²]Q_XX⁻¹)` (c) (`exercise_7_7_a`, `exercise_7_7_bc`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- `E[Xₐ(Z'v)] = (E[XZ']v)ₐ` for square-integrable `X`, `Z`. -/
theorem ex_integral_coord_inner {l : Type*} [Fintype l] {X : Ω → EuclideanSpace ℝ k}
    {Z : Ω → EuclideanSpace ℝ l} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) (v : EuclideanSpace ℝ l)
    (a : k) :
    ∫ ω, X ω a * inner ℝ (Z ω) v ∂P =
      mulVecE (Matrix.of fun a b => ∫ ω, X ω a * Z ω b ∂P) v a := by
  have hi : ∀ b, Integrable (fun ω => X ω a * Z ω b) P := fun b =>
    memLp_one_iff_integrable.1 ((setup_coord_memLp hX a).mul (setup_coord_memLp hZ b) (r := 1))
  have he : (fun ω => X ω a * inner ℝ (Z ω) v) = fun ω => ∑ b, X ω a * Z ω b * v b := by
    funext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he, integral_finsetSum _ fun b _ => (hi b).mul_const _]
  simp only [slutsky_mulVecE_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun b _ => integral_mul_const _ _

/-! ### Exercise 7.1 -/

/-- Hansen, **Exercise 7.1** (p. 189): in `Y = X₁'β₁ + X₂'β₂ + e` with `E[X₁e] = 0`, the OLS
coefficient of the regression of `Y` on `X₁` alone has
`plim β̃₁ = β₁ + Q₁₁⁻¹Q₁₂β₂` (`Q₁₁ = E[X₁X₁']`, `Q₁₂ = E[X₁X₂']`), and it is consistent for `β₁`
iff `Q₁₂β₂ = 0`. -/
theorem exercise_7_1 [IsProbabilityMeasure P] {l : Type*} [Fintype l]
    {x₂ : ℕ → Ω → EuclideanSpace ℝ l} (h : Assumption71 P y x) (hx₂ : MemLp (x₂ 0) 2 P)
    {β₁ : EuclideanSpace ℝ k} {β₂ : EuclideanSpace ℝ l}
    (horth : ∀ a, ∫ ω, x 0 ω a *
      (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β₁ + mulVecE (sigmaXX P x)⁻¹
        (mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂)) ∧
      (β₁ + mulVecE (sigmaXX P x)⁻¹
          (mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂) = β₁ ↔
        mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P) β₂ = 0) := by
  set Q₁₂ : Matrix k l ℝ := Matrix.of fun a b => ∫ ω, x 0 ω a * x₂ 0 ω b ∂P
  set w := mulVecE (sigmaXX P x)⁻¹ (mulVecE Q₁₂ β₂)
  have hQ : (sigmaXX P x).det ≠ 0 := h.posDef.det_pos.ne'
  have hb : β₁ + w = projCoef P y x := by
    refine (eq_2_9_6 h.y_sq h.x_sq hQ (β₁ + w)).1 fun a => ?_
    have hyi : Integrable (fun ω => x 0 ω a *
        (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂)) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        ((h.y_sq.sub (proj_memLp_inner h.x_sq β₁)).sub (proj_memLp_inner hx₂ β₂)) (r := 1))
    have h2i : Integrable (fun ω => x 0 ω a * inner ℝ (x₂ 0 ω) β₂) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        (proj_memLp_inner hx₂ β₂) (r := 1))
    have h3i : Integrable (fun ω => x 0 ω a * inner ℝ (x 0 ω) w) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        (proj_memLp_inner h.x_sq w) (r := 1))
    have hsplit : (fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) (β₁ + w))) =
        fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) +
          x 0 ω a * inner ℝ (x₂ 0 ω) β₂ - x 0 ω a * inner ℝ (x 0 ω) w := by
      funext ω
      rw [inner_add_right]
      ring
    rw [hsplit, integral_sub (f := fun ω => x 0 ω a *
        (y 0 ω - inner ℝ (x 0 ω) β₁ - inner ℝ (x₂ 0 ω) β₂) + x 0 ω a * inner ℝ (x₂ 0 ω) β₂)
      (g := fun ω => x 0 ω a * inner ℝ (x 0 ω) w) (hyi.add h2i) h3i,
      integral_add hyi h2i, horth a, zero_add,
      ex_integral_coord_inner h.x_sq hx₂, ex_integral_coord_inner h.x_sq h.x_sq]
    have hm : mulVecE (Matrix.of fun a b => ∫ ω, x 0 ω a * x 0 ω b ∂P) w = mulVecE Q₁₂ β₂ := by
      change mulVecE (sigmaXX P x) (mulVecE (sigmaXX P x)⁻¹ (mulVecE Q₁₂ β₂)) = _
      ext c
      simp only [mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mul]
    rw [hm, sub_self]
  refine ⟨?_, ?_⟩
  · rw [hb]
    exact eq_7_2 h
  · constructor
    · intro he
      have hw : w = 0 := by simpa using he
      have := congrArg (mulVecE (sigmaXX P x)) hw
      ext c
      have hc := congrFun (congrArg WithLp.ofLp this) c
      simp only [w, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ), Matrix.one_mul] at hc
      simpa [mulVecE] using hc
    · intro he
      simp only [w, he]
      ext c
      simp [mulVecE]

/-! ### Exercises 7.2–7.3: ridge regression -/

/-- Hansen, (7.43), p. 189: the ridge estimator `β̂ = (Σ XᵢXᵢ' + λₙI)⁻¹ Σ XᵢYᵢ`, written with
`Σ XᵢXᵢ' = nQ̂_XX` and `Σ XᵢYᵢ = nQ̂_XY`. -/
noncomputable def ridge (lam : ℕ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  mulVecE ((n : ℝ) • sxx x n ω + lam n • (1 : Matrix k k ℝ))⁻¹ ((n : ℝ) • sxy y x n ω)

omit mΩ in
/-- `β̂ = (Q̂_XX + (λₙ/n)I)⁻¹Q̂_XY` for `n ≥ 1`. -/
theorem ex_ridge_eq (lam : ℕ → ℝ) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ}
    (hn : 0 < n) (ω : Ω) :
    ridge lam y x n ω = mulVecE (sxx x n ω + (lam n / n) • (1 : Matrix k k ℝ))⁻¹ (sxy y x n ω) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℝ) • sxx x n ω + lam n • (1 : Matrix k k ℝ) =
      (n : ℝ) • (sxx x n ω + (lam n / n) • (1 : Matrix k k ℝ)) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hn']
  rw [ridge, h1, homo_inv_smul hn']
  ext a
  simp only [slutsky_mulVecE_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

/-- `Q̂_XX + aₙI →p Q_XX` when `aₙ → 0`. -/
theorem ex_plim_sxx_add [IsProbabilityMeasure P] (h : Assumption71 P y x) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    PlimMat P (fun n ω => sxx x n ω + a n • (1 : Matrix k k ℝ)) (sigmaXX P x) := by
  intro i j
  have h1 := cmt_plim_add ((eq_7_1 h).1 i j) (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (ha.mul_const ((1 : Matrix k k ℝ) i j)))
  rw [zero_mul, add_zero] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp

/-- Hansen, **Exercise 7.2** (p. 189): with a fixed `λ > 0`, the ridge estimator is consistent:
`β̂ →p Q_XX⁻¹Q_XY = β`. -/
theorem exercise_7_2 [IsProbabilityMeasure P] (h : Assumption71 P y x) (lam : ℝ) :
    TendstoInMeasure P (ridge (fun _ => lam) y x) atTop (fun _ => projCoef P y x) := by
  have hA : PlimMat P (fun (n : ℕ) ω => sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))
      (sigmaXX P x) :=
    ex_plim_sxx_add h (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hAi : PlimMat P (fun (n : ℕ) ω => (sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))⁻¹)
      (sigmaXX P x)⁻¹ := cmt_plimMat_inv hA h.posDef.det_pos.ne'
  have h1 : TendstoInMeasure P (fun (n : ℕ) ω => mulVecE
      (sxx x n ω + (lam / (n : ℝ)) • (1 : Matrix k k ℝ))⁻¹ (sxy y x n ω)) atTop
      (fun _ => mulVecE (sigmaXX P x)⁻¹ (qXY P y x)) := setup_plim_mulVecE hAi (eq_7_1 h).2
  rw [show projCoef P y x = mulVecE (sigmaXX P x)⁻¹ (qXY P y x) from rfl]
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun ω => (ex_ridge_eq (fun _ => lam) y x hn ω).symm

/-- Hansen, **Exercise 7.3** (p. 189): with `λ = cn`, `c > 0`, the ridge estimator converges to
`(Q_XX + cI)⁻¹Q_XXβ` (in general not `β`). -/
theorem exercise_7_3 [IsProbabilityMeasure P] (h : Assumption71 P y x) {c : ℝ} (hc : 0 < c) :
    TendstoInMeasure P (ridge (fun n => c * n) y x) atTop
      (fun _ => mulVecE (sigmaXX P x + c • (1 : Matrix k k ℝ))⁻¹
        (mulVecE (sigmaXX P x) (projCoef P y x))) := by
  have hpd : (sigmaXX P x + c • (1 : Matrix k k ℝ)).PosDef :=
    h.posDef.add_posSemidef (Matrix.PosDef.one.smul hc).posSemidef
  have hA : PlimMat P (fun n ω => sxx x n ω + c • (1 : Matrix k k ℝ))
      (sigmaXX P x + c • (1 : Matrix k k ℝ)) := by
    intro i j
    have h1 := cmt_plim_add ((eq_7_1 h).1 i j) (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := c * (1 : Matrix k k ℝ) i j)))
    refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
    simp
  have hq : mulVecE (sigmaXX P x) (projCoef P y x) = qXY P y x := by
    ext a
    simp only [projCoef, mulVecE, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.posDef.det_pos.ne'), Matrix.one_mulVec]
  rw [hq]
  have h1 := setup_plim_mulVecE (A := fun n ω => (sxx x n ω + c • (1 : Matrix k k ℝ))⁻¹)
    (v := sxy y x) (cmt_plimMat_inv hA hpd.det_pos.ne') (eq_7_1 h).2
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine Eventually.of_forall fun ω => ?_
  rw [ex_ridge_eq _ y x hn ω, mul_div_cancel_right₀ _ hn']

/-! ### Exercise 7.6 -/

omit mΩ in
/-- Hansen, **Exercise 7.6** (p. 190): the method of moments estimator of `β` solves the sample
analogue `n⁻¹ Σ Xᵢ(Yᵢ − Xᵢ'b) = Q̂_XY − Q̂_XX b = 0` of `E[Xe] = 0`; when `Q̂_XX` is invertible
its unique solution is OLS. (The moment estimator of `Ω = E[XX'e²]` is `Ω̂`, `omegaHat`.) -/
theorem exercise_7_6 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (h : (sxx x n ω).det ≠ 0) (b : EuclideanSpace ℝ k) :
    sxy y x n ω - mulVecE (sxx x n ω) b = 0 ↔ b = olsB y x n ω := by
  have hu := isUnit_iff_ne_zero.2 h
  constructor
  · intro h0
    have h1 : sxy y x n ω = mulVecE (sxx x n ω) b := sub_eq_zero.1 h0
    rw [olsB, h1]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu]
  · intro hb
    rw [hb, olsB, sub_eq_zero]
    ext a
    simp [mulVecE, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]

/-! ### Exercise 7.7 -/

/-- Hansen, **Exercise 7.7 (a)** (p. 190): if `Y* = X'β + e`, `E[Xe] = 0`, `Y = Y* + u` and
`E[Xu] = 0`, then `β` is the linear projection coefficient of `Y` on `X`. -/
theorem exercise_7_7_a (h : Assumption71 P y x) {β : EuclideanSpace ℝ k} {e u : Ω → ℝ}
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω + u ω)
    (hei : ∀ a, Integrable (fun ω => x 0 ω a * e ω) P)
    (hui : ∀ a, Integrable (fun ω => x 0 ω a * u ω) P)
    (he : ∀ a, ∫ ω, x 0 ω a * e ω ∂P = 0) (hu : ∀ a, ∫ ω, x 0 ω a * u ω ∂P = 0) :
    projCoef P y x = β := by
  refine ((eq_2_9_6 h.y_sq h.x_sq h.posDef.det_pos.ne' β).1 fun a => ?_).symm
  have hs : (fun ω => x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β)) =
      fun ω => x 0 ω a * e ω + x 0 ω a * u ω := by
    funext ω
    rw [hy ω]
    ring
  rw [hs, integral_add (hei a) (hui a), he a, hu a, add_zero]

/-- Hansen, **Exercise 7.7 (b)–(c)** (pp. 190–191): under Assumption 7.2 for `(Y, X)`, the OLS
coefficient of `Y` on `X` is consistent for `β` and
`√n(β̂ − β) →d N(0, Q_XX⁻¹ΩQ_XX⁻¹)` with `Ω = E[XX'(e + u)²]`. -/
theorem exercise_7_7_bc [IsProbabilityMeasure P] (h : Assumption72 P y x)
    {β : EuclideanSpace ℝ k} {e u : Ω → ℝ}
    (hy : ∀ ω, y 0 ω = inner ℝ (x 0 ω) β + e ω + u ω)
    (hei : ∀ a, Integrable (fun ω => x 0 ω a * e ω) P)
    (hui : ∀ a, Integrable (fun ω => x 0 ω a * u ω) P)
    (he : ∀ a, ∫ ω, x 0 ω a * e ω ∂P = 0) (hu : ∀ a, ∫ ω, x 0 ω a * u ω ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (avar P y x β)) ∧
      ∀ a b, smat P y x β a b = ∫ ω, x 0 ω a * x 0 ω b * (e ω + u ω) ^ 2 ∂P := by
  have hb := exercise_7_7_a h.toAssumption71 hy hei hui he hu
  refine ⟨hb ▸ eq_7_2 h.toAssumption71, hb ▸ theorem_7_3 h, fun a b => ?_⟩
  rw [normal_smat_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [olsErr, hy ω]
  ring

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 7.8–7.17 and 7.23

Hansen, *Econometrics* (2022), §7.22, pp. 191–194.

Proved:
* a scalar CLT for sample means of a random sample (`exb_scalar_clt`, from Mathlib's
  Lindeberg–Lévy theorem) and the regression orthogonality `E[g(X)e] = 0` from `E[e | X] = 0`
  (`exb_integral_mul_eq_zero`);
* **Exercise 7.8**: `√n(σ̂² − σ²) →d N(0, E e⁴ − σ⁴)` (`exercise_7_8`);
* **Exercise 7.9 (a)** and **Exercise 7.23**: with `E[e | X] = 0`, `β̂ = Σ XᵢYᵢ/Σ Xᵢ²` is
  consistent (`exercise_7_9_a_ols`) and `β̃ = n⁻¹ Σ Yᵢ/Xᵢ` is consistent when `E|e/X| < ∞`
  (`exercise_7_9_a_tilde`, `exercise_7_23`);
* **Exercise 7.11 (a)**: `√n(Ω̃ − Ω) →d N(0, var(X²e²))` (`exercise_7_11_a`);
* **Exercise 7.12**: the gradient of `A = −α²/(2β)` (`exercise_7_12`);
* **Exercise 7.13**: the delta method for `θ = 1/γ` and its standard error (`exercise_7_13`,
  `exercise_7_13_se`);
* **Exercise 7.14**: the gradient of `θ = β₁β₂` and `V_θ` (`exercise_7_14`,
  `exercise_7_14_vtheta`);
* **Exercise 7.16**: a subsample selected by an injective index map is again a random sample
  from the same law, so OLS on it is consistent for the same `β` (`exercise_7_16`);
* **Exercise 7.17**: the standard error of `β̂₁ − β̂₂` (a), and with the reported numbers the
  interval excludes `0` for `ρ̂ = 0` but contains it for `ρ̂ = −1` (c) (`exercise_7_17_a`,
  `exercise_7_17_c`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-! ### Tools -/

/-- The scalar CLT in Hansen's form: for a random sample `Wᵢ` with `E W² < ∞`,
`√n(W̄ₙ − E W) →d N(0, var W)`. -/
theorem exb_scalar_clt [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hW : RandomSample P W)
    (h2 : MemLp (W 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, W t ω - ∫ ω', W 0 ω' ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 Var[W 0; P].toNNReal) := by
  have h1 := tendstoInDistribution_inv_sqrt_mul_sum_sub (P' := gaussianReal 0 Var[W 0; P].toNNReal)
    (Y := id) ⟨aemeasurable_id, Measure.map_id⟩ h2 hW.indep hW.identDistrib
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    have hsq : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    dsimp only
    rw [mul_sub (√(n : ℝ)), ← mul_assoc, clt_sqrt_mul_inv, mul_sub]
    congr 1
    field_simp
    rw [Real.sq_sqrt hn'.le]

/-- With `E[e | X] = 0`, `E[g(X)e] = 0` for every measurable `g` with `g(X)e` integrable. -/
theorem exb_integral_mul_eq_zero [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {e : Ω → ℝ} (he : Integrable e P)
    (hce : P[e | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0) {g : E → ℝ} (hg : Measurable g)
    (hge : Integrable (fun ω => g (X ω) * e ω) P) : ∫ ω, g (X ω) * e ω ∂P = 0 := by
  set m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hX.comap_le
  have hf : StronglyMeasurable[m] (fun ω => g (X ω)) :=
    (hg.comp (comap_measurable X)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hf hge he
  rw [← integral_condExp hm]
  calc ∫ ω, (P[(fun ω => g (X ω)) * e | m]) ω ∂P
      = ∫ ω, ((fun ω => g (X ω)) * P[e | m]) ω ∂P := integral_congr_ae h1
    _ = 0 := by
        have h2 : ((fun ω => g (X ω)) * P[e | m]) =ᵐ[P] 0 :=
          hce.mono fun ω hω => by simp [Pi.mul_apply, hω]
        rw [integral_congr_ae h2]
        simp

/-! ### Exercise 7.8 -/

/-- Hansen, **Exercise 7.8** (p. 191): under Assumption 7.2,
`√n(σ̂² − σ²) →d N(0, E e⁴ − σ⁴)` (`var(e²) = E e⁴ − σ⁴`). -/
theorem exercise_7_8 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        (sigma2Hat y x n ω - ∫ ω', olsErr y x (projCoef P y x) 0 ω' ^ 2 ∂P)) atTop id
      (fun _ => P) (gaussianReal 0
        (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 4 ∂P -
          (∫ ω, olsErr y x (projCoef P y x) 0 ω ^ 2 ∂P) ^ 2).toNNReal) := by
  set β := projCoef P y x
  have hA := setup_olsAssumptions h.toAssumption71
  have he4 := setup_err_memLp_four h β
  have hS : RandomSample P (fun t ω => olsErr y x β t ω ^ 2) :=
    h.sample.comp (f := fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) ^ 2)
      (Continuous.measurable (by fun_prop))
  have hL2 : MemLp (fun ω => olsErr y x β 0 ω ^ 2) 2 P := by
    have := setup_holder_four
    have h1 : MemLp (fun ω => olsErr y x β 0 ω * olsErr y x β 0 ω) 2 P := he4.mul he4
    convert h1 using 1
    funext ω
    ring
  have hclt := exb_scalar_clt hS hL2
  have hvar : Var[fun ω => olsErr y x β 0 ω ^ 2; P] =
      ∫ ω, olsErr y x β 0 ω ^ 4 ∂P - (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) ^ 2 := by
    rw [variance_eq_sub hL2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.pow_apply]; ring)
  rw [hvar] at hclt
  -- the remainder `√n(σ̂² − n⁻¹ Σ eᵢ²) →p 0`
  have hb := theorem_7_3 h
  have hg := setup_plim_gbar hA
  have hd : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (eq_7_2 h.toAssumption71)
  have hq := setup_plim_mulVecE (setup_plim_sxx hA) hd
  have hq' : TendstoInMeasure P (fun n ω => mulVecE (sxx x n ω) (olsB y x n ω - β)) atTop
      (fun _ => 0) := by
    have h0 : mulVecE (sigmaXX P x) (0 : EuclideanSpace ℝ k) = 0 := by ext; simp [mulVecE]
    simpa [h0] using hq
  have hg' : TendstoInMeasure P (gbar y x β) atTop 0 := hg
  have h1 := lemma_2_4_b hb hg'
  have h2 := lemma_2_4_b hb hq'
  have h1' : TendstoInMeasure P (fun (n : ℕ) ω => inner ℝ (gbar y x β n ω)
      (√(n : ℝ) • (olsB y x n ω - β))) atTop (fun _ => 0) := h1
  have h2' : TendstoInMeasure P (fun (n : ℕ) ω => inner ℝ (mulVecE (sxx x n ω)
      (olsB y x n ω - β)) (√(n : ℝ) • (olsB y x n ω - β))) atTop (fun _ => 0) := h2
  have hR := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const (P := P)
    (tendsto_const_nhds (x := (-2 : ℝ)))) h1') h2'
  rw [mul_zero, add_zero] at hR
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) *
      (sigma2Hat y x n ω - ∫ ω', olsErr y x β 0 ω' ^ 2 ∂P)) P := fun n => by
    have hb' := setup_measurable_olsB hA.meas_y hA.meas_x n
    refine (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)).sub
      measurable_const)).aemeasurable
    exact ((hA.meas_y t).sub ((continuous_fst.inner continuous_snd).measurable.comp
      ((hA.meas_x t).prodMk hb'))).pow_const 2
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt ?_ hm
  refine hR.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, eq_7_18 y x β n ω, real_inner_smul_right]
  rw [real_inner_comm (gbar y x β n ω), real_inner_comm (mulVecE (sxx x n ω) _)]
  ring

/-! ### Exercises 7.9 and 7.23 (scalar regressor) -/

/-- Hansen, **Exercise 7.9 (a)** (p. 191), the OLS estimator: in `Y = Xβ + e` with
`E[e | X] = 0`, `X ∈ ℝ`, random sampling and finite second moments, `E X² > 0`,
`β̂ = Σ XᵢYᵢ/Σ Xᵢ² →p β`. -/
theorem exercise_7_9_a_ols [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hY2 : MemLp (Y 0) 2 P)
    (hX2 : MemLp (X 0) 2 P) (hQ : 0 < ∫ ω, X 0 ω ^ 2 ∂P) {β : ℝ}
    (hce : P[fun ω => Y 0 ω - β * X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∑ t ∈ Finset.range n, X t ω * Y t ω) /
      ∑ t ∈ Finset.range n, X t ω ^ 2) atTop (fun _ => β) := by
  have hXm : Measurable (X 0) := measurable_snd.comp (hS.measurable 0)
  have he2 : MemLp (fun ω => Y 0 ω - β * X 0 ω) 2 P := hY2.sub (hX2.const_mul β)
  have hXe : Integrable (fun ω => X 0 ω * (Y 0 ω - β * X 0 ω)) P :=
    memLp_one_iff_integrable.1 (hX2.mul he2 (r := 1))
  have horth := exb_integral_mul_eq_zero hXm (he2.integrable one_le_two) hce measurable_id hXe
  have hXX : Integrable (fun ω => X 0 ω ^ 2) P := hX2.integrable_sq
  have hXY : ∫ ω, X 0 ω * Y 0 ω ∂P = β * ∫ ω, X 0 ω ^ 2 ∂P := by
    have hs : (fun ω => X 0 ω * Y 0 ω) =
        fun ω => β * X 0 ω ^ 2 + X 0 ω * (Y 0 ω - β * X 0 ω) := funext fun ω => by ring
    rw [hs, integral_add (hXX.const_mul β) hXe, integral_const_mul]
    simp only [id] at horth
    rw [horth, add_zero]
  have h1 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 * w.1)
    (measurable_snd.mul measurable_fst)) (memLp_one_iff_integrable.1 (hX2.mul hY2 (r := 1)))
  have h2 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 2) (measurable_snd.pow_const 2))
    hXX
  have h3 := cmt_plim_div h1 h2 hQ.ne'
  simp only at h3
  rw [hXY, mul_div_cancel_right₀ _ hQ.ne'] at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [sampleMean, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    exact mul_div_mul_left _ _ hn'

/-- Hansen, **Exercise 7.9 (a)** (p. 191), the estimator `β̃ = n⁻¹ Σ Yᵢ/Xᵢ`: in `Y = Xβ + e`
with `E[e | X] = 0` and `X ≠ 0`, `β̃` is consistent provided `E|e/X| < ∞` (then
`E[e/X] = 0`). -/
theorem exercise_7_9_a_tilde [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hX0 : ∀ t ω, X t ω ≠ 0) {β : ℝ}
    (he : Integrable (fun ω => Y 0 ω - β * X 0 ω) P)
    (hdiv : Integrable (fun ω => (Y 0 ω - β * X 0 ω) / X 0 ω) P)
    (hce : P[fun ω => Y 0 ω - β * X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Y t ω / X t ω) atTop
      (fun _ => β) := by
  have hXm : Measurable (X 0) := measurable_snd.comp (hS.measurable 0)
  have hYX : ∀ t ω, Y t ω / X t ω = β + (Y t ω - β * X t ω) / X t ω := fun t ω => by
    field_simp [hX0 t ω]
    ring
  have hint : Integrable (fun ω => Y 0 ω / X 0 ω) P :=
    ((integrable_const β).add hdiv).congr (Eventually.of_forall fun ω => (hYX 0 ω).symm)
  have horth := exb_integral_mul_eq_zero hXm he hce (g := fun z => z⁻¹) measurable_inv
    (hdiv.congr (Eventually.of_forall fun ω => by simp [div_eq_mul_inv, mul_comm]))
  have hE : ∫ ω, Y 0 ω / X 0 ω ∂P = β := by
    rw [integral_congr_ae (Eventually.of_forall fun ω => hYX 0 ω),
      integral_add (integrable_const β) hdiv, integral_const]
    have h0 : ∫ ω, (Y 0 ω - β * X 0 ω) / X 0 ω ∂P = 0 := by
      rw [← horth]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp [div_eq_mul_inv, mul_comm])
    simp [h0]
  have h1 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.1 / w.2)
    (measurable_fst.div measurable_snd)) hint
  simp only at h1
  rw [hE] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sampleMean]

/-- Hansen, **Exercise 7.23** (p. 194): in `Y = X + e` with `E[e | X] = 0`, `X ≠ 0`,
`β̃ = n⁻¹ Σ Yᵢ/Xᵢ` is consistent for `β = 1` whenever `E|e/X| < ∞` (the condition asked for). -/
theorem exercise_7_23 [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hX0 : ∀ t ω, X t ω ≠ 0)
    (he : Integrable (fun ω => Y 0 ω - X 0 ω) P)
    (hdiv : Integrable (fun ω => (Y 0 ω - X 0 ω) / X 0 ω) P)
    (hce : P[fun ω => Y 0 ω - X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, Y t ω / X t ω) atTop
      (fun _ => 1) := by
  refine exercise_7_9_a_tilde hS hX0 (β := 1) ?_ ?_ ?_ <;> simpa using ‹_›

/-! ### Exercise 7.11 -/

/-- Hansen, **Exercise 7.11 (a)** (p. 191): with `X ∈ ℝ`, `Ω̃ = n⁻¹ Σ Xᵢ²eᵢ²` satisfies
`√n(Ω̃ − Ω) →d N(0, var(X²e²))`, `Ω = E[X²e²]`, when `E[X⁴e⁴] < ∞`. -/
theorem exercise_7_11_a [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (β : ℝ)
    (h4 : MemLp (fun ω => X 0 ω ^ 2 * (Y 0 ω - β * X 0 ω) ^ 2) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, X t ω ^ 2 * (Y t ω - β * X t ω) ^ 2 -
          ∫ ω', X 0 ω' ^ 2 * (Y 0 ω' - β * X 0 ω') ^ 2 ∂P)) atTop id (fun _ => P)
      (gaussianReal 0 Var[fun ω => X 0 ω ^ 2 * (Y 0 ω - β * X 0 ω) ^ 2; P].toNNReal) :=
  exb_scalar_clt (W := fun t ω => X t ω ^ 2 * (Y t ω - β * X t ω) ^ 2)
    (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 2 * (w.1 - β * w.2) ^ 2)
      (Continuous.measurable (by fun_prop))) h4

/-! ### Exercises 7.12–7.14: functions of the coefficients -/

/-- Hansen, **Exercise 7.12** (p. 192): the area `A = −α²/(2β)` (`β ≠ 0`, coefficients
`θ = (α, β)` as coordinates `0`, `1`) has gradient `(−α/β, α²/(2β²))`, the `R` of the delta
method for `Â = −α̂²/(2β̂)`. -/
theorem exercise_7_12 {θ : EuclideanSpace ℝ (Fin 2)} (hβ : θ 1 ≠ 0) :
    HasFDerivAt (fun b : EuclideanSpace ℝ (Fin 2) => -(b 0) ^ 2 / (2 * b 1))
      ((-(θ 0 / θ 1)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (θ 0 ^ 2 / (2 * θ 1 ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) θ := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := θ)
  have hi := (hasFDerivAt_inv (𝕜 := ℝ) hβ).comp θ h1
  have h2 := ((h0.mul h0).mul hi).const_mul (-(1 / 2) : ℝ)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
  · ext v
    simp [EuclideanSpace.proj]
    field_simp
    ring
  · simp [EuclideanSpace.proj, Function.comp_def]
    ring

/-- Hansen, **Exercise 7.13** (p. 192): if `√n(γ̂ − γ) →d N(0, V_γ)` with `γ ≠ 0` (e.g. the
reverse-regression coefficient `γ̂ = Σ XᵢYᵢ/Σ Yᵢ²`), then `θ̂ = 1/γ̂` satisfies
`√n(θ̂ − θ) →d N(0, V_γ/γ⁴)` (delta method with derivative `−1/γ²`). -/
theorem exercise_7_13 [IsProbabilityMeasure P] {γhat : ℕ → Ω → ℝ} {γ : ℝ} (hγ : γ ≠ 0)
    {v : NNReal}
    (h : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (γhat n ω - γ)) atTop id
      (fun _ => P) (gaussianReal 0 v)) (hm : ∀ n, Measurable (γhat n)) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * ((γhat n ω)⁻¹ - γ⁻¹)) atTop id
      (fun _ => P) (gaussianReal 0 (⟨1 / γ ^ 4, by positivity⟩ * v)) := by
  have h1 := delta_method_real h (hasDerivAt_inv hγ) fun n => (hm n).inv.aemeasurable
  have he : (NNReal.mk ((-(γ ^ 2)⁻¹) ^ 2) (sq_nonneg _)) = ⟨1 / γ ^ 4, by positivity⟩ := by
    apply Subtype.ext
    change (-(γ ^ 2)⁻¹) ^ 2 = 1 / γ ^ 4
    field_simp
  rw [he] at h1
  exact h1

/-- Hansen, **Exercise 7.13 (d)** (p. 192): the asymptotic standard error of `θ̂ = 1/γ̂` is
`s(θ̂) = √((1/γ̂²)² s(γ̂)²) = s(γ̂)/γ̂²`. -/
theorem exercise_7_13_se {g s : ℝ} (hg : g ≠ 0) (hs : 0 ≤ s) :
    √((-(g ^ 2)⁻¹) ^ 2 * s ^ 2) = s / g ^ 2 := by
  rw [show (-(g ^ 2)⁻¹) ^ 2 * s ^ 2 = (s / g ^ 2) ^ 2 by field_simp,
    Real.sqrt_sq (div_nonneg hs (by positivity))]

/-- Hansen, **Exercise 7.14** (p. 192): `θ = β₁β₂` has gradient `R = (β₂, β₁)`; with `V_β`
symmetric, `V_θ = R'V_βR = β₂²V₁₁ + β₁²V₂₂ + 2β₁β₂V₁₂`. -/
theorem exercise_7_14 (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun b : EuclideanSpace ℝ (Fin 2) => b 0 * b 1)
      (θ 1 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        θ 0 • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) θ := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := θ)
  refine ((h0.mul h1).congr_fderiv ?_)
  ext v
  simp [EuclideanSpace.proj]
  ring

/-- Hansen, Exercise 7.14 (b) (p. 192): `V_θ = R'V_βR` with `R = (β₂, β₁)`. -/
theorem exercise_7_14_vtheta (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : V 1 0 = V 0 1) (b1 b2 : ℝ) :
    ![b2, b1] ⬝ᵥ V.mulVec ![b2, b1] = b2 ^ 2 * V 0 0 + b1 ^ 2 * V 1 1 + 2 * b1 * b2 * V 0 1 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hV]
  ring

/-! ### Exercises 7.16–7.17 -/

/-- Hansen, **Exercise 7.16** (p. 192): a subsample `(Y_{σ(i)}, X_{σ(i)})` selected by an
injective index map `σ` (a selection fixed independently of the data) is again a random sample
satisfying Assumption 7.1 with the same projection coefficient, so least squares on the
subsample is consistent for `β`. -/
theorem exercise_7_16 [IsProbabilityMeasure P] (h : Assumption71 P y x) {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) :
    Assumption71 P (fun t => y (σ t)) (fun t => x (σ t)) ∧
      projCoef P (fun t => y (σ t)) (fun t => x (σ t)) = projCoef P y x ∧
      TendstoInMeasure P (olsB (fun t => y (σ t)) (fun t => x (σ t))) atTop
        (fun _ => projCoef P y x) := by
  have hS : RandomSample P (fun t ω => (y (σ t) ω, x (σ t) ω)) :=
    ⟨fun i => h.sample.measurable (σ i), h.sample.indep.precomp hσ,
      fun i => (h.sample.identDistrib (σ i)).trans (h.sample.identDistrib (σ 0)).symm⟩
  have hid := h.sample.identDistrib (σ 0)
  have hQ : sigmaXX P (fun t => x (σ t)) = sigmaXX P x := by
    ext a b
    exact setup_integral_comp h.sample (σ 0) (f := fun w => w.2 a * w.2 b)
      (((covstat_measurable_coord a).comp measurable_snd).mul
        ((covstat_measurable_coord b).comp measurable_snd))
  have hq : qXY P (fun t => y (σ t)) (fun t => x (σ t)) = qXY P y x := by
    ext a
    exact setup_integral_comp h.sample (σ 0) (f := fun w => w.2 a * w.1)
      (((covstat_measurable_coord a).comp measurable_snd).mul measurable_fst)
  have h71 : Assumption71 P (fun t => y (σ t)) (fun t => x (σ t)) :=
    ⟨hS, ((hid.comp measurable_fst).memLp_iff).2 h.y_sq,
      ((hid.comp measurable_snd).memLp_iff).2 h.x_sq, by rw [hQ]; exact h.posDef⟩
  have hp : projCoef P (fun t => y (σ t)) (fun t => x (σ t)) = projCoef P y x := by
    rw [projCoef, projCoef, hQ, hq]
  refine ⟨h71, hp, ?_⟩
  rw [← hp]
  exact eq_7_2 h71

/-- Hansen, **Exercise 7.17 (a)** (p. 192): for `θ = β₁ − β₂`, `R = (1, −1)` and
`V_β̂ = [[s₁², ρs₁s₂], [ρs₁s₂, s₂²]]`, `s(θ̂)² = R'V_β̂R = s₁² + s₂² − 2ρs₁s₂`; the interval is
`θ̂ ± 1.96·s(θ̂)`. -/
theorem exercise_7_17_a (s1 s2 ρ : ℝ) :
    ![1, -1] ⬝ᵥ (!![s1 ^ 2, ρ * s1 * s2; ρ * s1 * s2, s2 ^ 2] : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ![1, -1] = s1 ^ 2 + s2 ^ 2 - 2 * ρ * s1 * s2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Hansen, **Exercise 7.17 (c)** (p. 193): with `β̂₁ = 1.0`, `β̂₂ = 0.8`,
`s(β̂₁) = s(β̂₂) = 0.07`, whether the 95% interval for `β₁ − β₂` excludes `0` depends on `ρ̂`:
it does for `ρ̂ = 0` and does not for `ρ̂ = −1`, so the reported information does not support the
claim `β₁ > β₂` without `ρ̂`. -/
theorem exercise_7_17_c :
    0 < (1.0 - 0.8 : ℝ) - 1.96 * √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * 0 * 0.07 * 0.07) ∧
      (1.0 - 0.8 : ℝ) - 1.96 * √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07) < 0 := by
  constructor
  · have h : √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * 0 * 0.07 * 0.07) < 0.2 / 1.96 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  · have h : √((0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07) = 0.14 := by
      rw [show (0.07 : ℝ) ^ 2 + 0.07 ^ 2 - 2 * (-1) * 0.07 * 0.07 = 0.14 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h]
    norm_num

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 7.15, 7.20, 7.24, 7.25 and 7.27

Hansen, *Econometrics* (2022), §7.22, pp. 192–195.

Proved:
* **Exercise 7.15**: `β̂ = Σ Xᵢ³Yᵢ/Σ Xᵢ⁴` satisfies `√n(β̂ − β) →d N(0, E[X⁶e²]/(E X⁴)²)`
  (`exercise_7_15`);
* **Exercise 7.20**: weighted least squares is least squares on `(√W Y, √W X)`; its explicit
  form (a), the population parameter `β_W = E[WXX']⁻¹E[WXY]` (b), consistency (c) and
  asymptotic normality with `Ω_W = E[W²XX'e²]` (d) (`exercise_7_20_a`, `exercise_7_20`);
* **Exercise 7.24**: with multiplicative measurement error, `plim β̂ = βE[v]/E[v²]`, consistent
  when `E v = E v²` (`exercise_7_24`);
* **Exercise 7.25**: with `W = w(X)`, `plim β̃ = E[WXX']⁻¹E[WXY]`, which equals `β` when
  `E[WXe] = 0`, e.g. when `E[e | X] = 0` (`exercise_7_25`);
* **Exercise 7.27**: OLS on the subsample `‖X‖ ≤ c` is consistent and asymptotically normal
  when `E[e | X] = 0` and `E[XX'1{‖X‖ ≤ c}] > 0` (`exercise_7_27`); the latter condition, which
  the book does not state, cannot be dropped (`exercise_7_27_needs_rank`, corrections 5).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-! ### Exercise 7.20: weighted least squares -/

/-- The weighted data `(√Wᵢ Yᵢ, √Wᵢ Xᵢ)`: the dependent variable. -/
noncomputable def wY (w y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun t ω => √(w t ω) * y t ω

/-- The weighted regressors `√Wᵢ Xᵢ`. -/
noncomputable def wX (w : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    ℕ → Ω → EuclideanSpace ℝ k :=
  fun t ω => √(w t ω) • x t ω

omit [Fintype k] mΩ [DecidableEq k] in
/-- `Q̂ = n⁻¹ Σ Wᵢ XᵢXᵢ'` for the weighted data. -/
theorem exc_sxx_wX (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) :
    sxx (wX w x) n ω = Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      w t ω * (x t ω a * x t ω b) := by
  ext a b
  rw [setup_sxx_apply]
  simp only [wX, PiLp.smul_apply, smul_eq_mul, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have h := Real.mul_self_sqrt (hw t ω)
  calc √(w t ω) * x t ω a * (√(w t ω) * x t ω b)
      = (√(w t ω) * √(w t ω)) * (x t ω a * x t ω b) := by ring
    _ = _ := by rw [h]

omit mΩ [DecidableEq k] in
/-- `n⁻¹ Σ (√Wᵢ Yᵢ)(√Wᵢ Xᵢ) = n⁻¹ Σ WᵢXᵢYᵢ`. -/
theorem exc_sxy_w (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    sxy (wY w y) (wX w x) n ω = sampleMean (fun t ω => (w t ω * y t ω) • x t ω) n ω := by
  simp only [sxy, sampleMean, wY, wX, smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  calc √(w t ω) * y t ω * √(w t ω) = (√(w t ω) * √(w t ω)) * y t ω := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hw t ω)]

omit mΩ in
/-- Hansen, **Exercise 7.20 (a)** (p. 193): the minimiser of `Σ Wᵢ(Yᵢ − Xᵢ'β)²` (least squares
on the weighted data) is `β̂ = (Σ WᵢXᵢXᵢ')⁻¹(Σ WᵢXᵢYᵢ)`, here in averages. -/
theorem exercise_7_20_a (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    olsB (wY w y) (wX w x) n ω = mulVecE (Matrix.of fun a b => (n : ℝ)⁻¹ *
        ∑ t ∈ Finset.range n, w t ω * (x t ω a * x t ω b))⁻¹
      (sampleMean (fun t ω => (w t ω * y t ω) • x t ω) n ω) := by
  rw [olsB, exc_sxx_wX w hw, exc_sxy_w w hw]

omit [Fintype k] [DecidableEq k] in
/-- `E[(√W Xₐ)(√W X_b)] = E[W XₐX_b]`. -/
theorem exc_sigmaXX_w (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω)
    (x : ℕ → Ω → EuclideanSpace ℝ k) :
    sigmaXX P (wX w x) = Matrix.of fun a b => ∫ ω, w 0 ω * (x 0 ω a * x 0 ω b) ∂P := by
  ext a b
  simp only [sigmaXX, wX, PiLp.smul_apply, smul_eq_mul, Matrix.of_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  calc √(w 0 ω) * x 0 ω a * (√(w 0 ω) * x 0 ω b)
      = (√(w 0 ω) * √(w 0 ω)) * (x 0 ω a * x 0 ω b) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hw 0 ω)]

omit [Fintype k] [DecidableEq k] in
/-- `E[(√W Xₐ)(√W Y)] = E[W XₐY]`. -/
theorem exc_qXY_w (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) :
    qXY P (wY w y) (wX w x) = WithLp.toLp 2 fun a => ∫ ω, w 0 ω * x 0 ω a * y 0 ω ∂P := by
  ext a
  simp only [qXY, wX, wY, PiLp.smul_apply, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  calc √(w 0 ω) * x 0 ω a * (√(w 0 ω) * y 0 ω)
      = (√(w 0 ω) * √(w 0 ω)) * x 0 ω a * y 0 ω := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hw 0 ω)]

omit [DecidableEq k] in
/-- The weighted errors: `Ω_W = E[(√W X)(√W X)'(√W e)²] = E[W²XX'e²]`. -/
theorem exc_smat_w (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) (a b : k) :
    smat P (wY w y) (wX w x) β a b =
      ∫ ω, w 0 ω ^ 2 * (x 0 ω a * x 0 ω b) * olsErr y x β 0 ω ^ 2 ∂P := by
  rw [normal_smat_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have h := Real.mul_self_sqrt (hw 0 ω)
  simp only [olsErr, wX, wY, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
  calc √(w 0 ω) * x 0 ω a * (√(w 0 ω) * x 0 ω b) *
        (√(w 0 ω) * y 0 ω - √(w 0 ω) * inner ℝ (x 0 ω) β) ^ 2
      = (√(w 0 ω) * √(w 0 ω)) ^ 2 * (x 0 ω a * x 0 ω b) * (y 0 ω - inner ℝ (x 0 ω) β) ^ 2 := by
        ring
    _ = _ := by rw [h]

/-- Hansen, **Exercise 7.20 (b)–(d)** (p. 193): if the weighted data satisfy Assumption 7.1
(`E[WY²]`, `E[W‖X‖²]` finite, `E[WXX'] > 0`), the WLS estimator converges to the population
parameter `β_W = E[WXX']⁻¹E[WXY]` (no further assumption, e.g. no model for `E[Y | X]`); under
Assumption 7.2 for the weighted data, `√n(β̂ − β_W) →d N(0, E[WXX']⁻¹Ω_W E[WXX']⁻¹)` with
`Ω_W = E[W²XX'e²]`, `e = Y − X'β_W`. -/
theorem exercise_7_20 [IsProbabilityMeasure P] (w : ℕ → Ω → ℝ) (hw : ∀ t ω, 0 ≤ w t ω) :
    (Assumption71 P (wY w y) (wX w x) →
      projCoef P (wY w y) (wX w x) = mulVecE (Matrix.of fun a b =>
          ∫ ω, w 0 ω * (x 0 ω a * x 0 ω b) ∂P)⁻¹
        (WithLp.toLp 2 fun a => ∫ ω, w 0 ω * x 0 ω a * y 0 ω ∂P) ∧
      TendstoInMeasure P (olsB (wY w y) (wX w x)) atTop
        (fun _ => projCoef P (wY w y) (wX w x))) ∧
    (Assumption72 P (wY w y) (wX w x) →
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
          (olsB (wY w y) (wX w x) n ω - projCoef P (wY w y) (wX w x))) atTop id (fun _ => P)
        (multivariateGaussian 0 (avar P (wY w y) (wX w x) (projCoef P (wY w y) (wX w x))))) := by
  refine ⟨fun h => ⟨?_, eq_7_2 h⟩, fun h => theorem_7_3 h⟩
  rw [projCoef, exc_sigmaXX_w w hw, exc_qXY_w w hw]

/-- Hansen, **Exercise 7.25** (p. 194): with weights `W = w(X) ≥ 0`, `plim β̃ = E[WXX']⁻¹E[WXY]`
(Exercise 7.20), and this equals `β` if `E[WXe] = 0` for `e = Y − X'β` (in particular if
`E[e | X] = 0`; without it `β̃` is in general inconsistent for the projection coefficient). -/
theorem exercise_7_25 [IsProbabilityMeasure P] {w : ℕ → Ω → ℝ} (hw : ∀ t ω, 0 ≤ w t ω)
    (h : Assumption71 P (wY w y) (wX w x)) {β : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, w 0 ω * x 0 ω a * olsErr y x β 0 ω ∂P = 0) :
    TendstoInMeasure P (olsB (wY w y) (wX w x)) atTop (fun _ => β) := by
  have hb : β = projCoef P (wY w y) (wX w x) := by
    refine (eq_2_9_6 h.y_sq h.x_sq h.posDef.det_pos.ne' β).1 fun a => ?_
    rw [← horth a]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hs := Real.mul_self_sqrt (hw 0 ω)
    simp only [olsErr, wX, wY, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
    calc √(w 0 ω) * x 0 ω a * (√(w 0 ω) * y 0 ω - √(w 0 ω) * inner ℝ (x 0 ω) β)
        = (√(w 0 ω) * √(w 0 ω)) * x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) β) := by ring
      _ = _ := by rw [hs]
  rw [hb]
  exact eq_7_2 h

/-- Hansen, **Exercise 7.27** (p. 195): OLS on the subsample `‖Xᵢ‖ ≤ c`, i.e. WLS with
`W = 1{‖X‖ ≤ c}`, is consistent for `β` when `E[e | X] = 0`, provided
`E[XX'1{‖X‖ ≤ c}] > 0` (part of Assumption 7.1 for the trimmed data; not stated in the book),
and is asymptotically normal under Assumption 7.2 for the trimmed data. -/
theorem exercise_7_27 [IsProbabilityMeasure P] {c : ℝ} (hx0 : Measurable (x 0))
    (h : Assumption71 P (wY (fun t ω => if ‖x t ω‖ ≤ c then 1 else 0) y)
      (wX (fun t ω => if ‖x t ω‖ ≤ c then 1 else 0) x)) {β : EuclideanSpace ℝ k}
    (he : Integrable (olsErr y x β 0) P)
    (hce : P[olsErr y x β 0 | MeasurableSpace.comap (x 0) inferInstance] =ᵐ[P] 0)
    (hint : ∀ a, Integrable (fun ω => (if ‖x 0 ω‖ ≤ c then 1 else 0) * x 0 ω a *
      olsErr y x β 0 ω) P) :
    TendstoInMeasure P (olsB (wY (fun t ω => if ‖x t ω‖ ≤ c then 1 else 0) y)
      (wX (fun t ω => if ‖x t ω‖ ≤ c then 1 else 0) x)) atTop (fun _ => β) := by
  refine exercise_7_25 (fun t ω => by split_ifs <;> norm_num) h fun a => ?_
  have hg : Measurable fun v : EuclideanSpace ℝ k => (if ‖v‖ ≤ c then (1 : ℝ) else 0) * v a :=
    (Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const
      measurable_const).mul (covstat_measurable_coord a)
  exact exb_integral_mul_eq_zero hx0 he hce hg (hint a)

omit mΩ in
/-- Hansen, Exercise 7.27, **as printed: incomplete** (corrections 5): without
`E[XX'1{‖X‖ ≤ c}] > 0` the trimmed estimator need not even be defined. If every regressor
satisfies `‖Xᵢ‖ > c` (e.g. `Xᵢ = v` with `‖v‖ > c`), the trimmed moment matrix
`n⁻¹ Σ XᵢXᵢ'1{‖Xᵢ‖ ≤ c}` is `0` for every `n` (so `β̃` is `0` in Lean's convention, and not
consistent for any `β ≠ 0`). -/
theorem exercise_7_27_needs_rank {c : ℝ} (y : ℕ → Ω → ℝ) (v : EuclideanSpace ℝ k)
    (hv : c < ‖v‖) (n : ℕ) (ω : Ω) :
    sxx (wX (fun _ _ => if ‖v‖ ≤ c then 1 else 0) (fun _ _ => v)) n ω = 0 ∧
      olsB (wY (fun _ _ => if ‖v‖ ≤ c then 1 else 0) y)
        (wX (fun _ _ => if ‖v‖ ≤ c then 1 else 0) (fun _ _ => v)) n ω = 0 := by
  have hw : ¬ ‖v‖ ≤ c := not_le.2 hv
  have h0 : sxx (wX (fun _ _ => if ‖v‖ ≤ c then 1 else 0) (fun _ _ => v)) n ω = 0 := by
    ext a b
    simp [setup_sxx_apply, wX, hw]
  refine ⟨h0, ?_⟩
  rw [olsB, h0, Matrix.inv_zero]
  ext a
  simp [mulVecE]

/-! ### Exercise 7.24 -/

/-- Regression through the origin with a scalar regressor: `Σ XᵢYᵢ/Σ Xᵢ² →p E[XY]/E[X²]`. -/
theorem exc_ratio_plim [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hY2 : MemLp (Y 0) 2 P)
    (hX2 : MemLp (X 0) 2 P) (hQ : ∫ ω, X 0 ω ^ 2 ∂P ≠ 0) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∑ t ∈ Finset.range n, X t ω * Y t ω) /
      ∑ t ∈ Finset.range n, X t ω ^ 2) atTop
      (fun _ => (∫ ω, X 0 ω * Y 0 ω ∂P) / ∫ ω, X 0 ω ^ 2 ∂P) := by
  have h1 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 * w.1)
    (measurable_snd.mul measurable_fst)) (memLp_one_iff_integrable.1 (hX2.mul hY2 (r := 1)))
  have h2 := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 2) (measurable_snd.pow_const 2))
    hX2.integrable_sq
  have h3 := cmt_plim_div h1 h2 hQ
  simp only at h3
  refine h3.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [sampleMean, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_div_mul_left _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))

/-- Hansen, **Exercise 7.24** (p. 194): in `Y = X*β + e` with the observed `X = X*v`, where
`v > 0` is a random scale error and `X*`, `v`, `e` are mutually independent with `E e = 0`, the
least squares estimator has `plim β̂ = βE[v]/E[v²]` (a); for `β ≠ 0` it is consistent iff
`E[v] = E[v²]` (b), a non-trivial condition (other than `v = 1`; it says
`var(v) = E[v](1 − E[v])`). -/
theorem exercise_7_24 [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) (hY2 : MemLp (Y 0) 2 P)
    (hX2 : MemLp (X 0) 2 P) {Xs v e : Ω → ℝ} {β : ℝ} (hY : ∀ ω, Y 0 ω = Xs ω * β + e ω)
    (hX : ∀ ω, X 0 ω = Xs ω * v ω) (hXs : Measurable Xs) (hvm : Measurable v)
    (hem : Measurable e) (hi01 : IndepFun Xs v P)
    (hi2 : IndepFun (fun ω => (Xs ω, v ω)) e P) (he0 : ∫ ω, e ω ∂P = 0)
    (hXs2 : Integrable (fun ω => Xs ω ^ 2) P) (hv2 : MemLp v 2 P) (hei : Integrable e P)
    (hXs1 : Integrable Xs P)
    (hpos : 0 < ∫ ω, Xs ω ^ 2 ∂P) (hvpos : 0 < ∫ ω, v ω ^ 2 ∂P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (∑ t ∈ Finset.range n, X t ω * Y t ω) /
        ∑ t ∈ Finset.range n, X t ω ^ 2) atTop
        (fun _ => β * (∫ ω, v ω ∂P) / ∫ ω, v ω ^ 2 ∂P) ∧
      (β ≠ 0 → (β * (∫ ω, v ω ∂P) / ∫ ω, v ω ^ 2 ∂P = β ↔
        ∫ ω, v ω ∂P = ∫ ω, v ω ^ 2 ∂P)) := by
  have hvi : Integrable v P := hv2.integrable one_le_two
  have hA : IndepFun (fun ω => Xs ω ^ 2) v P := hi01.comp (measurable_id.pow_const 2) measurable_id
  have hB : IndepFun (fun ω => Xs ω ^ 2) (fun ω => v ω ^ 2) P :=
    hi01.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hC : IndepFun (fun ω => Xs ω * v ω) e P :=
    hi2.comp (measurable_fst.mul measurable_snd) measurable_id
  have hXX : ∫ ω, X 0 ω ^ 2 ∂P = (∫ ω, Xs ω ^ 2 ∂P) * ∫ ω, v ω ^ 2 ∂P := by
    have h1 := hB.integral_mul_eq_mul_integral (hXs.pow_const 2).aestronglyMeasurable
      (hvm.pow_const 2).aestronglyMeasurable
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [hX ω, mul_pow])
  have hXv : Integrable (fun ω => Xs ω ^ 2 * v ω) P := hA.integrable_mul hXs2 hvi
  have hXve : Integrable (fun ω => Xs ω * v ω * e ω) P :=
    hC.integrable_mul (hi01.integrable_mul hXs1 hvi) hei
  have hXY : ∫ ω, X 0 ω * Y 0 ω ∂P = β * ((∫ ω, Xs ω ^ 2 ∂P) * ∫ ω, v ω ∂P) := by
    have hs : (fun ω => X 0 ω * Y 0 ω) =
        fun ω => β * (Xs ω ^ 2 * v ω) + Xs ω * v ω * e ω := funext fun ω => by
      rw [hX ω, hY ω]
      ring
    have h1 := hA.integral_mul_eq_mul_integral (hXs.pow_const 2).aestronglyMeasurable
      hvm.aestronglyMeasurable
    have h2 := hC.integral_mul_eq_mul_integral (hXs.mul hvm).aestronglyMeasurable
      hem.aestronglyMeasurable
    simp only [Pi.mul_apply] at h1 h2
    rw [hs, integral_add (hXv.const_mul β) hXve, integral_const_mul, h1, h2, he0]
    ring
  have hQ : ∫ ω, X 0 ω ^ 2 ∂P ≠ 0 := by
    rw [hXX]
    positivity
  have h1 := exc_ratio_plim hS hY2 hX2 hQ
  rw [hXY, hXX] at h1
  have hc : β * ((∫ ω, Xs ω ^ 2 ∂P) * ∫ ω, v ω ∂P) /
      ((∫ ω, Xs ω ^ 2 ∂P) * ∫ ω, v ω ^ 2 ∂P) = β * (∫ ω, v ω ∂P) / ∫ ω, v ω ^ 2 ∂P := by
    field_simp
  rw [hc] at h1
  refine ⟨h1, fun hβ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [div_eq_iff hvpos.ne'] at h
    exact mul_left_cancel₀ hβ h
  · rw [h]
    field_simp

/-! ### Exercise 7.15 -/

/-- Hansen, **Exercise 7.15** (p. 192): in `Y = Xβ + e` with `E[e | X] = 0`, `X ∈ ℝ`, the
estimator `β̂ = Σ Xᵢ³Yᵢ/Σ Xᵢ⁴` satisfies `√n(β̂ − β) →d N(0, E[X⁶e²]/(E X⁴)²)` (given
`E[X⁶e²] < ∞` and `0 < E X⁴ < ∞`). -/
theorem exercise_7_15 [IsProbabilityMeasure P] {Y X : ℕ → Ω → ℝ}
    (hS : RandomSample P (fun t ω => (Y t ω, X t ω))) {β : ℝ}
    (he : Integrable (fun ω => Y 0 ω - β * X 0 ω) P)
    (hce : P[fun ω => Y 0 ω - β * X 0 ω | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P] 0)
    (h6 : MemLp (fun ω => X 0 ω ^ 3 * (Y 0 ω - β * X 0 ω)) 2 P)
    (h4 : Integrable (fun ω => X 0 ω ^ 4) P) (h4pos : 0 < ∫ ω, X 0 ω ^ 4 ∂P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * ((∑ t ∈ Finset.range n,
        X t ω ^ 3 * Y t ω) / (∑ t ∈ Finset.range n, X t ω ^ 4) - β)) atTop id (fun _ => P)
      (gaussianReal 0 ((∫ ω, X 0 ω ^ 6 * (Y 0 ω - β * X 0 ω) ^ 2 ∂P) /
        (∫ ω, X 0 ω ^ 4 ∂P) ^ 2).toNNReal) := by
  set d := ∫ ω, X 0 ω ^ 4 ∂P
  have hXm : Measurable (X 0) := measurable_snd.comp (hS.measurable 0)
  have hWS : RandomSample P (fun t ω => X t ω ^ 3 * (Y t ω - β * X t ω)) :=
    hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 3 * (w.1 - β * w.2)) (Continuous.measurable (by fun_prop))
  have hW0 : ∫ ω, X 0 ω ^ 3 * (Y 0 ω - β * X 0 ω) ∂P = 0 :=
    exb_integral_mul_eq_zero hXm he hce (g := fun z => z ^ 3) (measurable_id.pow_const 3)
      (h6.integrable one_le_two)
  have hvar : Var[fun ω => X 0 ω ^ 3 * (Y 0 ω - β * X 0 ω); P] =
      ∫ ω, X 0 ω ^ 6 * (Y 0 ω - β * X 0 ω) ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero h6.aestronglyMeasurable.aemeasurable hW0]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have hN := exb_scalar_clt hWS h6
  rw [hW0, hvar] at hN
  have hD := theorem_6_1 (hS.comp (f := fun w : ℝ × ℝ => w.2 ^ 4) (measurable_snd.pow_const 4)) h4
  have hU := theorem_6_6 hD (continuousAt_inv₀ h4pos.ne')
  have hUm : ∀ n, AEMeasurable (fun ω => (sampleMean (fun t ω => X t ω ^ 4) n ω)⁻¹) P := fun n =>
    (randomSample_measurable_sampleMean
      (fun t => (measurable_snd.comp (hS.measurable t)).pow_const 4) n).inv.aemeasurable
  have h1 := hN.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * d⁻¹)
      (gaussianReal 0 ((∫ ω, X 0 ω ^ 6 * (Y 0 ω - β * X 0 ω) ^ 2 ∂P) / d ^ 2).toNNReal)
      (gaussianReal 0 (∫ ω, X 0 ω ^ 6 * (Y 0 ω - β * X 0 ω) ^ 2 ∂P).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => id z * d⁻¹) = (· * d⁻¹) from rfl, gaussianReal_map_mul_const,
      mul_zero]
    congr 1
    have hv0 : 0 ≤ ∫ ω, X 0 ω ^ 6 * (Y 0 ω - β * X 0 ω) ^ 2 ∂P :=
      integral_nonneg fun ω => by positivity
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv0,
      Real.coe_toNNReal _ (div_nonneg hv0 (sq_nonneg d))]
    field_simp
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw
  have hYm : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) * ((∑ t ∈ Finset.range n,
      X t ω ^ 3 * Y t ω) / (∑ t ∈ Finset.range n, X t ω ^ 4) - β)) P := fun n => by
    have hy : ∀ t, Measurable (Y t) := fun t => measurable_fst.comp (hS.measurable t)
    have hx : ∀ t, Measurable (X t) := fun t => measurable_snd.comp (hS.measurable t)
    exact (measurable_const.mul (((Finset.measurable_sum _ fun t _ =>
      ((hx t).pow_const 3).mul (hy t)).div (Finset.measurable_sum _ fun t _ =>
        (hx t).pow_const 4)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ hYm
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (inf_prob_nonpos h4pos hD) (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_)
  change sampleMean (fun t ω => X t ω ^ 4) n ω ≤ 0
  by_contra hpos
  rw [not_le] at hpos
  apply hω
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleMean] at hpos
    · exact hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS4 : 0 < ∑ t ∈ Finset.range n, X t ω ^ 4 := by
    simp only [sampleMean, smul_eq_mul] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.2 hn'.le)
  have hsplit : ∑ t ∈ Finset.range n, X t ω ^ 3 * Y t ω =
      β * ∑ t ∈ Finset.range n, X t ω ^ 4 +
        ∑ t ∈ Finset.range n, X t ω ^ 3 * (Y t ω - β * X t ω) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [Pi.sub_apply, sampleMean, smul_eq_mul, sub_zero]
  rw [hsplit]
  field_simp
  ring

/-! ### Exercise 7.22 -/

/-- Hansen, **Exercise 7.22 (a)** (p. 193): in `Y = X'β + e`, `Z = X'βγ + u` with `E[Xu] = 0`
(implied by `E[u | X] = 0`) and `β ≠ 0`, the two-step estimator
`γ̂ = Σ (Xᵢ'β̂)Zᵢ/Σ (Xᵢ'β̂)² = β̂'Q̂_XZ/β̂'Q̂_XXβ̂` is consistent for `γ`. -/
theorem exercise_7_22_a [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (h : Assumption71 P y x)
    (hz : Assumption71 P z x) {γ : ℝ} {u : Ω → ℝ}
    (hzu : ∀ ω, z 0 ω = γ * inner ℝ (x 0 ω) (projCoef P y x) + u ω)
    (hui : ∀ a, Integrable (fun ω => x 0 ω a * u ω) P) (hu : ∀ a, ∫ ω, x 0 ω a * u ω ∂P = 0)
    (hβ : projCoef P y x ≠ 0) :
    TendstoInMeasure P (fun n ω => inner ℝ (olsB y x n ω) (sxy z x n ω) /
      inner ℝ (olsB y x n ω) (mulVecE (sxx x n ω) (olsB y x n ω))) atTop (fun _ => γ) := by
  have hip : Continuous fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k => inner ℝ p.1 p.2 :=
    continuous_fst.inner continuous_snd
  have hb := eq_7_2 h
  have hnum := theorem_6_6_pair (X := olsB y x) (Y := sxy z x) hb (cons_plim_sxy hz)
    hip.continuousAt
  have hden := theorem_6_6_pair (X := olsB y x)
    (Y := fun n ω => mulVecE (sxx x n ω) (olsB y x n ω)) hb
    (setup_plim_mulVecE (A := sxx x) (v := olsB y x) (eq_7_1 h).1 hb) hip.continuousAt
  have hQβ : 0 < inner ℝ (projCoef P y x) (mulVecE (sigmaXX P x) (projCoef P y x)) := by
    have h1 := h.posDef.dotProduct_mulVec_pos (x := (projCoef P y x).ofLp) (fun h0 => hβ (by
      ext a
      simpa using congrFun h0 a))
    simp only [star_trivial] at h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simpa [mulVecE] using h1
  have hq : qXY P z x = γ • mulVecE (sigmaXX P x) (projCoef P y x) := by
    ext a
    have hxa : Integrable (fun ω => x 0 ω a * inner ℝ (x 0 ω) (projCoef P y x)) P :=
      memLp_one_iff_integrable.1 ((setup_coord_memLp h.x_sq a).mul
        (proj_memLp_inner h.x_sq (projCoef P y x)) (r := 1))
    have hs : (fun ω => x 0 ω a * z 0 ω) =
        fun ω => γ * (x 0 ω a * inner ℝ (x 0 ω) (projCoef P y x)) + x 0 ω a * u ω :=
      funext fun ω => by
        rw [hzu ω]
        ring
    simp only [qXY, PiLp.smul_apply, smul_eq_mul]
    rw [hs, integral_add (hxa.const_mul γ) (hui a), integral_const_mul, hu a, add_zero,
      ex_integral_coord_inner h.x_sq h.x_sq]
    rfl
  have h3 := cmt_plim_div hnum hden hQβ.ne'
  rw [hq, real_inner_smul_right, mul_div_cancel_right₀ _ hQβ.ne'] at h3
  exact h3

end Hansen.AsymptoticLeastSquares

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 7.19: least squares on the two halves of a split sample

Hansen, *Econometrics* (2022), §7.22, Exercise 7.19, p. 193.

With `2n` observations split into two halves of `n`, least squares on each half gives `β̂₁`
and `β̂₂`, and `√n(β̂₁ − β̂₂) →d N(0, 2V_β)`. The two estimators are independent (they are
functions of disjoint blocks of an i.i.d. sample), each is asymptotically `N(0, V_β)`
(Theorem 7.3, `theorem_7_3`), and the joint convergence of independent sequences (F4
`indjoint_sub_gaussian`) gives the limit of the difference.

* `split_sub_gaussian`: the general step: independent `β̂₁`, `β̂₂` with
  `√n(β̂ⱼ − β) →d N(0, V)` give `√n(β̂₁ − β̂₂) →d N(0, 2V)`.
* `exercise_7_19`: under Assumption 7.2, with the halves the even- and odd-numbered
  observations (`splitEven`, `splitOdd`). Hansen splits at random; for an i.i.d. sample any
  split of the `2n` observations into two halves that does not depend on the data gives the same
  joint law of `(β̂₁, β̂₂)`, so a fixed split is used (corrections 15). Supporting results: the
  halves are random samples satisfying Assumption 7.2 with the same `β` and `V_β`
  (`split_assumption72_even`, `split_assumption72_odd`, `split_projCoef_odd`, `split_avar_odd`),
  and the two estimators are independent (`split_indepFun_olsB`).
-/

namespace Hansen.AsymptoticLeastSquares

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.LargeSampleTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}

/-- Hansen, Exercise 7.19, p. 193 (the general step): if `β̂₁ₙ` and `β̂₂ₙ` are independent for
each `n` and `√n(β̂ⱼ − β) →d N(0, V)` for `j = 1, 2`, then `√n(β̂₁ − β̂₂) →d N(0, 2V)`. -/
theorem split_sub_gaussian [IsProbabilityMeasure P] {b₁ b₂ : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} {V : Matrix k k ℝ} (hV : V.PosSemidef)
    (h₁ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (h₂ : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₂ n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 V))
    (hind : ∀ n, IndepFun (b₁ n) (b₂ n) P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - b₂ n ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((2 : ℝ) • V)) := by
  have hφ : ∀ n : ℕ, Measurable fun z : EuclideanSpace ℝ k => √(n : ℝ) • (z - β) := fun _ => by
    fun_prop
  have h := indjoint_sub_gaussian hV hV h₁ h₂ fun n => (hind n).comp (hφ n) (hφ n)
  have he : (fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - b₂ n ω)) =
      fun (n : ℕ) ω => √(n : ℝ) • (b₁ n ω - β) - √(n : ℝ) • (b₂ n ω - β) := by
    funext n ω
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [he, two_smul]
  exact h

/-- The even-numbered observations `Z₀, Z₂, Z₄, …` (the first half of a split sample). -/
def splitEven {α : Type*} (z : ℕ → Ω → α) : ℕ → Ω → α := fun t => z (2 * t)

/-- The odd-numbered observations `Z₁, Z₃, Z₅, …` (the second half of a split sample). -/
def splitOdd {α : Type*} (z : ℕ → Ω → α) : ℕ → Ω → α := fun t => z (2 * t + 1)

omit [Fintype k] [DecidableEq k] in
/-- The even-numbered observations of a random sample are a random sample. -/
theorem split_randomSample_even (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    RandomSample P (fun t ω => (splitEven y t ω, splitEven x t ω)) :=
  ⟨fun t => h.measurable (2 * t),
    h.indep.precomp (g := fun t => 2 * t) fun a b hab => by simpa using hab,
    fun t => h.identDistrib (2 * t)⟩

omit [Fintype k] [DecidableEq k] in
/-- The odd-numbered observations of a random sample are a random sample. -/
theorem split_randomSample_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    RandomSample P (fun t ω => (splitOdd y t ω, splitOdd x t ω)) :=
  ⟨fun t => h.measurable (2 * t + 1),
    h.indep.precomp (g := fun t => 2 * t + 1) fun a b hab => by simpa using hab,
    fun t => (h.identDistrib (2 * t + 1)).trans (h.identDistrib 1).symm⟩

omit [Fintype k] [DecidableEq k] in
/-- In a random sample, `E φ(Y₁, X₁) = E φ(Y₀, X₀)` for measurable `φ`. -/
theorem split_integral_one (h : RandomSample P (fun t ω => (y t ω, x t ω)))
    {φ : ℝ × EuclideanSpace ℝ k → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (y 1 ω, x 1 ω) ∂P = ∫ ω, φ (y 0 ω, x 0 ω) ∂P :=
  ((h.identDistrib 1).comp hφ).integral_eq

omit [Fintype k] [DecidableEq k] in
/-- The odd half has the same `Q_XX` as the sample. -/
theorem split_sigmaXX_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    sigmaXX P (splitOdd x) = sigmaXX P x := by
  ext a b
  exact split_integral_one (φ := fun p => p.2 a * p.2 b) h (by fun_prop)

omit [Fintype k] [DecidableEq k] in
/-- The odd half has the same `Q_XY` as the sample. -/
theorem split_qXY_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    qXY P (splitOdd y) (splitOdd x) = qXY P y x := by
  ext a
  exact split_integral_one (φ := fun p => p.2 a * p.1) h (by fun_prop)

/-- The odd half has the same projection coefficient `β` as the sample. -/
theorem split_projCoef_odd (h : RandomSample P (fun t ω => (y t ω, x t ω))) :
    projCoef P (splitOdd y) (splitOdd x) = projCoef P y x := by
  rw [projCoef, projCoef, split_sigmaXX_odd h, split_qXY_odd h]

/-- The odd half has the same asymptotic variance `V_β = Q_XX⁻¹ΩQ_XX⁻¹` as the sample. -/
theorem split_avar_odd (h : RandomSample P (fun t ω => (y t ω, x t ω)))
    (β : EuclideanSpace ℝ k) : avar P (splitOdd y) (splitOdd x) β = avar P y x β := by
  have hS : smat P (splitOdd y) (splitOdd x) β = smat P y x β := by
    ext a b
    exact split_integral_one
      (φ := fun p => ((p.1 - inner ℝ p.2 β) • p.2) a * ((p.1 - inner ℝ p.2 β) • p.2) b) h
      (by fun_prop)
  rw [avar, avar, split_sigmaXX_odd h, hS]

omit [DecidableEq k] in
/-- The even half satisfies Assumption 7.2. -/
theorem split_assumption72_even (h : Assumption72 P y x) :
    Assumption72 P (splitEven y) (splitEven x) :=
  ⟨split_randomSample_even h.sample, h.y_four, h.x_four, h.posDef⟩

omit [DecidableEq k] in
/-- The odd half satisfies Assumption 7.2. -/
theorem split_assumption72_odd (h : Assumption72 P y x) :
    Assumption72 P (splitOdd y) (splitOdd x) := by
  have h1 := h.sample.identDistrib 1
  refine ⟨split_randomSample_odd h.sample, ?_, ?_, ?_⟩
  · exact (h1.comp measurable_fst).memLp_iff.2 h.y_four
  · exact (h1.comp measurable_snd).memLp_iff.2 h.x_four
  · rw [split_sigmaXX_odd h.sample]
    exact h.posDef

/-- The least squares estimators on the two halves are independent: they are functions of
disjoint sets of observations of an i.i.d. sample. -/
theorem split_indepFun_olsB (h : RandomSample P (fun t ω => (y t ω, x t ω))) (n : ℕ) :
    IndepFun (olsB (splitEven y) (splitEven x) n) (olsB (splitOdd y) (splitOdd x) n) P := by
  set W : ℕ → Ω → ℝ × EuclideanSpace ℝ k := fun t ω => (y t ω, x t ω) with hW
  set mW : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (W i) inferInstance
  have hI : iIndep mW P := (iIndepFun_iff_iIndep _ _ _).1 h.indep
  have hle : ∀ i, mW i ≤ mΩ := fun i => (h.measurable i).comap_le
  set S : Set ℕ := Set.range fun t => 2 * t
  set T : Set ℕ := Set.range fun t => 2 * t + 1
  have hST : Disjoint S T := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp only at hb
    omega
  have hInd := indep_iSup_of_disjoint hle hI hST
  have hWS : ∀ i ∈ S, Measurable[⨆ j ∈ S, mW j] (W i) := fun i hi =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ S) => mW j) i hi)
  have hWT : ∀ i ∈ T, Measurable[⨆ j ∈ T, mW j] (W i) := fun i hi =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ T) => mW j) i hi)
  have hbE : Measurable[⨆ j ∈ S, mW j] (olsB (splitEven y) (splitEven x) n) :=
    setup_measurable_olsB (mΩ := ⨆ j ∈ S, mW j)
      (fun t => measurable_fst.comp (hWS (2 * t) ⟨t, rfl⟩))
      (fun t => measurable_snd.comp (hWS (2 * t) ⟨t, rfl⟩)) n
  have hbO : Measurable[⨆ j ∈ T, mW j] (olsB (splitOdd y) (splitOdd x) n) :=
    setup_measurable_olsB (mΩ := ⨆ j ∈ T, mW j)
      (fun t => measurable_fst.comp (hWT (2 * t + 1) ⟨t, rfl⟩))
      (fun t => measurable_snd.comp (hWT (2 * t + 1) ⟨t, rfl⟩)) n
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right
    (indep_of_indep_of_le_left hInd (measurable_iff_comap_le.1 hbE))
    (measurable_iff_comap_le.1 hbO))

/-- Hansen, **Exercise 7.19**, p. 193: split `2n` observations into two halves of `n` (here the
even- and odd-numbered observations; any data-independent split has the same joint law) and let
`β̂₁`, `β̂₂` be least squares on each half. Under Assumption 7.2,
`√n(β̂₁ − β̂₂) →d N(0, 2V_β)`. -/
theorem exercise_7_19 [IsProbabilityMeasure P] (h : Assumption72 P y x) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) •
        (olsB (splitEven y) (splitEven x) n ω - olsB (splitOdd y) (splitOdd x) n ω)) atTop id
      (fun _ => P) (multivariateGaussian 0 ((2 : ℝ) • avar P y x (projCoef P y x))) := by
  have h₁ := theorem_7_3 (split_assumption72_even h)
  have h₂ := theorem_7_3 (split_assumption72_odd h)
  rw [split_projCoef_odd h.sample, split_avar_odd h.sample] at h₂
  exact split_sub_gaussian (normal_avar_posSemidef h) h₁ h₂ (split_indepFun_olsB h.sample)

end Hansen.AsymptoticLeastSquares

set_option linter.style.longLine false
#print axioms Hansen.AsymptoticLeastSquares.qXY
#print axioms Hansen.AsymptoticLeastSquares.projCoef
#print axioms Hansen.AsymptoticLeastSquares.Assumption71
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.mk
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.sample
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.y_sq
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.x_sq
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.posDef
#print axioms Hansen.AsymptoticLeastSquares.Assumption72
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.mk
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.sample
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.y_four
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.x_four
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.posDef
#print axioms Hansen.AsymptoticLeastSquares.setup_holder_four
#print axioms Hansen.AsymptoticLeastSquares.Assumption72.toAssumption71
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.meas_y
#print axioms Hansen.AsymptoticLeastSquares.Assumption71.meas_x
#print axioms Hansen.AsymptoticLeastSquares.setup_integral_comp
#print axioms Hansen.AsymptoticLeastSquares.setup_err_memLp
#print axioms Hansen.AsymptoticLeastSquares.setup_g_integrable
#print axioms Hansen.AsymptoticLeastSquares.setup_orth
#print axioms Hansen.AsymptoticLeastSquares.setup_olsAssumptions
#print axioms Hansen.AsymptoticLeastSquares.setup_coord_memLp
#print axioms Hansen.AsymptoticLeastSquares.setup_err_memLp_four
#print axioms Hansen.AsymptoticLeastSquares.setup_g_memLp_two
#print axioms Hansen.AsymptoticLeastSquares.setup_assumption26
#print axioms Hansen.AsymptoticLeastSquares.setup_g_randomSample
#print axioms Hansen.AsymptoticLeastSquares.setup_mds
#print axioms Hansen.AsymptoticLeastSquares.insthLaw
#print axioms Hansen.AsymptoticLeastSquares.insthP
#print axioms Hansen.AsymptoticLeastSquares.insthX
#print axioms Hansen.AsymptoticLeastSquares.insthY
#print axioms Hansen.AsymptoticLeastSquares.insth_isProbabilityMeasure_law
#print axioms Hansen.AsymptoticLeastSquares.insth_isProbabilityMeasure
#print axioms Hansen.AsymptoticLeastSquares.insth_randomSample
#print axioms Hansen.AsymptoticLeastSquares.insth_integral_eq
#print axioms Hansen.AsymptoticLeastSquares.insth_memLp_fst
#print axioms Hansen.AsymptoticLeastSquares.insth_memLp_snd
#print axioms Hansen.AsymptoticLeastSquares.insth_holder_eight
#print axioms Hansen.AsymptoticLeastSquares.insth_integral_mul
#print axioms Hansen.AsymptoticLeastSquares.insth_integral_sq
#print axioms Hansen.AsymptoticLeastSquares.insth_integral_four_pos
#print axioms Hansen.AsymptoticLeastSquares.insth_x_apply
#print axioms Hansen.AsymptoticLeastSquares.insth_sigmaXX
#print axioms Hansen.AsymptoticLeastSquares.insth_qXY
#print axioms Hansen.AsymptoticLeastSquares.insth_projCoef
#print axioms Hansen.AsymptoticLeastSquares.insth_omega
#print axioms Hansen.AsymptoticLeastSquares.insth_omega_pos
#print axioms Hansen.AsymptoticLeastSquares.insth_assumption72
#print axioms Hansen.AsymptoticLeastSquares.insto_assumption72
#print axioms Hansen.AsymptoticLeastSquares.cons_plim_sxy
#print axioms Hansen.AsymptoticLeastSquares.eq_7_1
#print axioms Hansen.AsymptoticLeastSquares.cons_olsB_eq
#print axioms Hansen.AsymptoticLeastSquares.eq_7_3
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_1
#print axioms Hansen.AsymptoticLeastSquares.eq_7_2
#print axioms Hansen.AsymptoticLeastSquares.eq_7_4
#print axioms Hansen.AsymptoticLeastSquares.normal_smat_apply
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_2
#print axioms Hansen.AsymptoticLeastSquares.eq_7_5
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_3
#print axioms Hansen.AsymptoticLeastSquares.normal_avar_posSemidef
#print axioms Hansen.AsymptoticLeastSquares.normal_isOp
#print axioms Hansen.AsymptoticLeastSquares.normal_omega_eq
#print axioms Hansen.AsymptoticLeastSquares.eq_7_11
#print axioms Hansen.AsymptoticLeastSquares.normal_sandwich_eq
#print axioms Hansen.AsymptoticLeastSquares.eq_7_9
#print axioms Hansen.AsymptoticLeastSquares.jd_homo_two
#print axioms Hansen.AsymptoticLeastSquares.jd_homo_two_neg
#print axioms Hansen.AsymptoticLeastSquares.jdX1
#print axioms Hansen.AsymptoticLeastSquares.jdX2
#print axioms Hansen.AsymptoticLeastSquares.jdProb
#print axioms Hansen.AsymptoticLeastSquares.jdS2
#print axioms Hansen.AsymptoticLeastSquares.jdE
#print axioms Hansen.AsymptoticLeastSquares.jd_prob
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_4
#print axioms Hansen.AsymptoticLeastSquares.jd_example_x2
#print axioms Hansen.AsymptoticLeastSquares.jd_example_moments
#print axioms Hansen.AsymptoticLeastSquares.jd_example_qinv
#print axioms Hansen.AsymptoticLeastSquares.jd_example_vbeta
#print axioms Hansen.AsymptoticLeastSquares.jd_example_corr
#print axioms Hansen.AsymptoticLeastSquares.jd_example_printed_false
#print axioms Hansen.AsymptoticLeastSquares.jd_homo_cov12
#print axioms Hansen.AsymptoticLeastSquares.jd_sandwich_blocks
#print axioms Hansen.AsymptoticLeastSquares.jd_offdiag_forms
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_5
#print axioms Hansen.AsymptoticLeastSquares.eq_7_14
#print axioms Hansen.AsymptoticLeastSquares.eq_7_15
#print axioms Hansen.AsymptoticLeastSquares.eq_7_16
#print axioms Hansen.AsymptoticLeastSquares.jd_selector
#print axioms Hansen.AsymptoticLeastSquares.sigma2Hat
#print axioms Hansen.AsymptoticLeastSquares.eq_7_17
#print axioms Hansen.AsymptoticLeastSquares.eq_7_18
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_4
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_5
#print axioms Hansen.AsymptoticLeastSquares.omegaHat
#print axioms Hansen.AsymptoticLeastSquares.vHC0
#print axioms Hansen.AsymptoticLeastSquares.vest_vHC0_eq
#print axioms Hansen.AsymptoticLeastSquares.vest_vHom_eq
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_6
#print axioms Hansen.AsymptoticLeastSquares.vest_abs_coord_le
#print axioms Hansen.AsymptoticLeastSquares.vest_abs_mul_coord_le
#print axioms Hansen.AsymptoticLeastSquares.eq_7_21
#print axioms Hansen.AsymptoticLeastSquares.eq_7_22
#print axioms Hansen.AsymptoticLeastSquares.eq_7_23
#print axioms Hansen.AsymptoticLeastSquares.vest_holder_moment
#print axioms Hansen.AsymptoticLeastSquares.vest_tendstoInMeasure_of_abs_le
#print axioms Hansen.AsymptoticLeastSquares.eq_7_20
#print axioms Hansen.AsymptoticLeastSquares.lev_maxNorm_nonneg
#print axioms Hansen.AsymptoticLeastSquares.lev_maxNorm_le
#print axioms Hansen.AsymptoticLeastSquares.lev_maxNorm_zero
#print axioms Hansen.AsymptoticLeastSquares.lev_tendstoInMeasure_of_abs_le_on
#print axioms Hansen.AsymptoticLeastSquares.eq_7_39
#print axioms Hansen.AsymptoticLeastSquares.eq_7_40
#print axioms Hansen.AsymptoticLeastSquares.lev_bounded_regressor
#print axioms Hansen.AsymptoticLeastSquares.residMax
#print axioms Hansen.AsymptoticLeastSquares.lev_residMax_le
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_16
#print axioms Hansen.AsymptoticLeastSquares.lev
#print axioms Hansen.AsymptoticLeastSquares.levMax
#print axioms Hansen.AsymptoticLeastSquares.lev_eq_leverage
#print axioms Hansen.AsymptoticLeastSquares.lev_abs_quad_le
#print axioms Hansen.AsymptoticLeastSquares.eq_7_42
#print axioms Hansen.AsymptoticLeastSquares.lev_levMax_le
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_17
#print axioms Hansen.AsymptoticLeastSquares.eq_7_24
#print axioms Hansen.AsymptoticLeastSquares.omegaW
#print axioms Hansen.AsymptoticLeastSquares.omegaBar
#print axioms Hansen.AsymptoticLeastSquares.omegaTilde
#print axioms Hansen.AsymptoticLeastSquares.vHC1
#print axioms Hansen.AsymptoticLeastSquares.vHC2
#print axioms Hansen.AsymptoticLeastSquares.vHC3
#print axioms Hansen.AsymptoticLeastSquares.ahc_vHC1_eq
#print axioms Hansen.AsymptoticLeastSquares.ahc_sandwich_eq
#print axioms Hansen.AsymptoticLeastSquares.ahc_vHC2_eq
#print axioms Hansen.AsymptoticLeastSquares.ahc_vHC3_eq
#print axioms Hansen.AsymptoticLeastSquares.ahc_abs_mul_le_sum
#print axioms Hansen.AsymptoticLeastSquares.ahc_entry_bound
#print axioms Hansen.AsymptoticLeastSquares.ahc_weight_bound_one
#print axioms Hansen.AsymptoticLeastSquares.ahc_weight_bound_two
#print axioms Hansen.AsymptoticLeastSquares.ahc_plim_omegaW
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_7
#print axioms Hansen.AsymptoticLeastSquares.Assumption73
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.mk
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.meas
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.measR
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.deriv
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.cont
#print axioms Hansen.AsymptoticLeastSquares.Assumption73.rank
#print axioms Hansen.AsymptoticLeastSquares.func_linear_assumption73
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_8
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_9
#print axioms Hansen.AsymptoticLeastSquares.eq_7_26
#print axioms Hansen.AsymptoticLeastSquares.func_ratio_vtheta
#print axioms Hansen.AsymptoticLeastSquares.func_measurable_omegaHat
#print axioms Hansen.AsymptoticLeastSquares.func_measurable_vHC0
#print axioms Hansen.AsymptoticLeastSquares.vTheta
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_10
#print axioms Hansen.AsymptoticLeastSquares.eq_7_29
#print axioms Hansen.AsymptoticLeastSquares.seTheta
#print axioms Hansen.AsymptoticLeastSquares.tStat
#print axioms Hansen.AsymptoticLeastSquares.ciTheta
#print axioms Hansen.AsymptoticLeastSquares.waldTheta
#print axioms Hansen.AsymptoticLeastSquares.inf_measurable_vTheta
#print axioms Hansen.AsymptoticLeastSquares.inf_measurable_tStat
#print axioms Hansen.AsymptoticLeastSquares.inf_coord_clt
#print axioms Hansen.AsymptoticLeastSquares.inf_div_sqrt_eq
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_11
#print axioms Hansen.AsymptoticLeastSquares.eq_7_34
#print axioms Hansen.AsymptoticLeastSquares.inf_continuousAt_abs_cdf
#print axioms Hansen.AsymptoticLeastSquares.inf_mem_ci_iff
#print axioms Hansen.AsymptoticLeastSquares.inf_prob_nonpos
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_12
#print axioms Hansen.AsymptoticLeastSquares.inf_ci_coverage_alpha
#print axioms Hansen.AsymptoticLeastSquares.eq_7_36
#print axioms Hansen.AsymptoticLeastSquares.inf_wald_eq_tsq
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_13
#print axioms Hansen.AsymptoticLeastSquares.inf_homo_posDef
#print axioms Hansen.AsymptoticLeastSquares.theorem_7_14
#print axioms Hansen.AsymptoticLeastSquares.inf_region_coverage
#print axioms Hansen.AsymptoticLeastSquares.insth_assumption74
#print axioms Hansen.AsymptoticLeastSquares.insto_projCoef
#print axioms Hansen.AsymptoticLeastSquares.insto_homoskedastic
#print axioms Hansen.AsymptoticLeastSquares.edge_cramer_printed_false
#print axioms Hansen.AsymptoticLeastSquares.edge_two_sided
#print axioms Hansen.AsymptoticLeastSquares.edge_one_sided
#print axioms Hansen.AsymptoticLeastSquares.ex_integral_coord_inner
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_1
#print axioms Hansen.AsymptoticLeastSquares.ridge
#print axioms Hansen.AsymptoticLeastSquares.ex_ridge_eq
#print axioms Hansen.AsymptoticLeastSquares.ex_plim_sxx_add
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_2
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_3
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_6
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_7_a
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_7_bc
#print axioms Hansen.AsymptoticLeastSquares.exb_scalar_clt
#print axioms Hansen.AsymptoticLeastSquares.exb_integral_mul_eq_zero
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_8
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_9_a_ols
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_9_a_tilde
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_23
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_11_a
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_12
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_13
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_13_se
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_14
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_14_vtheta
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_16
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_17_a
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_17_c
#print axioms Hansen.AsymptoticLeastSquares.wY
#print axioms Hansen.AsymptoticLeastSquares.wX
#print axioms Hansen.AsymptoticLeastSquares.exc_sxx_wX
#print axioms Hansen.AsymptoticLeastSquares.exc_sxy_w
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_20_a
#print axioms Hansen.AsymptoticLeastSquares.exc_sigmaXX_w
#print axioms Hansen.AsymptoticLeastSquares.exc_qXY_w
#print axioms Hansen.AsymptoticLeastSquares.exc_smat_w
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_20
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_25
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_27
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_27_needs_rank
#print axioms Hansen.AsymptoticLeastSquares.exc_ratio_plim
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_24
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_15
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_22_a
#print axioms Hansen.AsymptoticLeastSquares.split_sub_gaussian
#print axioms Hansen.AsymptoticLeastSquares.splitEven
#print axioms Hansen.AsymptoticLeastSquares.splitOdd
#print axioms Hansen.AsymptoticLeastSquares.split_randomSample_even
#print axioms Hansen.AsymptoticLeastSquares.split_randomSample_odd
#print axioms Hansen.AsymptoticLeastSquares.split_integral_one
#print axioms Hansen.AsymptoticLeastSquares.split_sigmaXX_odd
#print axioms Hansen.AsymptoticLeastSquares.split_qXY_odd
#print axioms Hansen.AsymptoticLeastSquares.split_projCoef_odd
#print axioms Hansen.AsymptoticLeastSquares.split_avar_odd
#print axioms Hansen.AsymptoticLeastSquares.split_assumption72_even
#print axioms Hansen.AsymptoticLeastSquares.split_assumption72_odd
#print axioms Hansen.AsymptoticLeastSquares.split_indepFun_olsB
#print axioms Hansen.AsymptoticLeastSquares.exercise_7_19
