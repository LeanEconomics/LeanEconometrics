import EMFAsymptotics.Slutsky
import EMFAsymptotics.LLN
import EMFErgodicStationary.ErgodicTheorem
import EMFErgodicStationary.MDSCLT
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import EMFSamplingDistributions.GaussianQuadratic
import EMFMatrixAlgebra.Loewner
import EMFAsymptotics.DeltaMethod
import HAYFiniteSampleOLS.Restricted
import LSLinearProjections.LinearProjection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import EMFSamplingDistributions.ChiSquared
import EMFErgodicStationary.MDS
import EMFAsymptotics.FixedRegressors
import EMFErgodicStationary.SampleMean
import EMFSamplingDistributions.Noncentral
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The large-sample OLS model: data, estimators and Assumptions 2.1–2.5

Hayashi, *Econometrics* (2000), §2.3, pp. 109–113. The data are a process `(yᵢ, xᵢ)`,
`i = 0, 1, 2, …` (the book's `i = 1, 2, …`), on a probability space `(Ω, P)`, with `xᵢ` in
`ℝᴷ = EuclideanSpace ℝ k`. Everything is stated for the first `n` observations
`i = 0, …, n − 1`.

Defined here:
* the error `εᵢ = yᵢ − xᵢ'β` of Assumption 2.1 (`olsErr`) and `gᵢ = xᵢ·εᵢ` (`olsG`);
* the sample moments `S_xx = (1/n) Σ xᵢxᵢ'` (2.3.6) (`sxx`), `s_xy = (1/n) Σ xᵢyᵢ` (`sxy`), the OLS
  estimator `b = S_xx⁻¹ s_xy` (`olsB`; as in the book, `b` takes an arbitrary value, here
  `S_xx⁻¹ = 0`, when `S_xx` is singular), `ḡ = (1/n) Σ gᵢ` (`gbar`);
* the population moments `Σ_xx = E(xᵢxᵢ')` (`sigmaXX`), `S = E(gᵢgᵢ')` (`smat`) and
  `Avar(b) = Σ_xx⁻¹ S Σ_xx⁻¹` (2.3.4) (`avar`);
* Assumptions 2.1–2.4 (`OLSAssumptions`: linearity is the definition of `εᵢ`; ergodic
  stationarity of `(yᵢ, xᵢ)`; predetermined regressors `E(xᵢεᵢ) = 0`; the rank condition),
  Assumption 2.5 (`Assumption25`: `gᵢ` an m.d.s. with finite, nonsingular `S`), Assumption 2.6
  (`Assumption26`, fourth moments of the regressors) and Assumption 2.7 (`Assumption27`,
  conditional homoskedasticity). A model satisfying all of them is in `Instance`.

Proved: the sampling-error identity (2.3.7) in the form valid for every sample,
`b − β = S_xx⁻¹ḡ + (S_xx⁻¹S_xx − I)β` (`setup_b_sub_beta`), whose second term vanishes when
`S_xx` is nonsingular; measurability of the estimators; and the consequences of Assumption 2.2
used throughout (functions of the data are ergodic stationary, `S_xx →p Σ_xx`, `ḡ →p 0`), with
the probability-limit lemmas they need (`setup_plim_mulVecE`, `setup_prob_det_eq_zero`,
`setup_tendstoInMeasure_of_ne_zero`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]

/-! ### Data, estimators and population moments -/

/-- Hayashi, **Assumption 2.1** (linearity, p. 109): the error `εᵢ = yᵢ − xᵢ'β`. -/
noncomputable def olsErr (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) :
    ℕ → Ω → ℝ :=
  fun t ω => y t ω - inner ℝ (x t ω) β

/-- Hayashi, Assumption 2.3 (p. 110): `gᵢ = xᵢ·εᵢ`. -/
noncomputable def olsG (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) :
    ℕ → Ω → EuclideanSpace ℝ k :=
  fun t ω => olsErr y x β t ω • x t ω

/-- Hayashi, (2.3.6), p. 113: `S_xx = (1/n) Σ xᵢxᵢ'`. -/
noncomputable def sxx (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  sampleMeanMat (fun t ω => vecMulVec (x t ω : k → ℝ) (x t ω : k → ℝ)) n ω

/-- Hayashi, p. 111: `s_xy = (1/n) Σ xᵢ·yᵢ`. -/
noncomputable def sxy (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ k :=
  sampleMean (fun t ω => y t ω • x t ω) n ω

/-- Hayashi, p. 111: the OLS estimator `b = S_xx⁻¹ s_xy` (an arbitrary value, `0`, if `S_xx` is
singular, since Lean's inverse of a singular matrix is `0`). -/
noncomputable def olsB (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ k :=
  mulVecE (sxx x n ω)⁻¹ (sxy y x n ω)

/-- Hayashi, (2.3.7), p. 114: `ḡ = (1/n) Σ gᵢ`. -/
noncomputable def gbar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  sampleMean (olsG y x β) n ω

/-- Hayashi, Assumption 2.4 (p. 110): `Σ_xx = E(xᵢxᵢ')`. -/
noncomputable def sigmaXX (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k) : Matrix k k ℝ :=
  Matrix.of fun a b => ∫ ω, x 0 ω a * x 0 ω b ∂P

/-- Hayashi, Assumption 2.5 (p. 110): `S = E(gᵢgᵢ')`. -/
noncomputable def smat (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) : Matrix k k ℝ :=
  Matrix.of fun a b => ∫ ω, olsG y x β 0 ω a * olsG y x β 0 ω b ∂P

/-- Hayashi, (2.3.4), p. 113: `Avar(b) = Σ_xx⁻¹ S Σ_xx⁻¹`. -/
noncomputable def avar (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) : Matrix k k ℝ :=
  (sigmaXX P x)⁻¹ * smat P y x β * (sigmaXX P x)⁻¹

/-- Hayashi, (2.3.5), p. 113: `Avar(b)^ = S_xx⁻¹ Ŝ S_xx⁻¹` for an estimator `Ŝ` of `S`. -/
noncomputable def avarHat (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ)
    (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  (sxx x n ω)⁻¹ * Shat n ω * (sxx x n ω)⁻¹

/-! ### The assumptions -/

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
  (β : EuclideanSpace ℝ k) in
/-- Hayashi, **Assumptions 2.1–2.4** (pp. 109–110). Linearity (2.1) is the definition of
`εᵢ = yᵢ − xᵢ'β` (`olsErr`). (2.2) `{yᵢ, xᵢ}` is jointly stationary and ergodic. (2.3)
predetermined regressors, `E(xᵢₖεᵢ) = 0` (with `E|xᵢεᵢ| < ∞`, implicit in the book). (2.4)
`Σ_xx = E(xᵢxᵢ')` is finite (`E‖xᵢ‖² < ∞`) and nonsingular. -/
structure OLSAssumptions : Prop where
  /-- The dependent variable is measurable. -/
  meas_y : ∀ t, Measurable (y t)
  /-- The regressors are measurable. -/
  meas_x : ∀ t, Measurable (x t)
  /-- Assumption 2.2: `{yᵢ, xᵢ}` is jointly strictly stationary. -/
  stationary : IsStrictlyStationary P (fun t ω => (y t ω, x t ω))
  /-- Assumption 2.2: `{yᵢ, xᵢ}` is ergodic. -/
  ergodic : IsErgodicProc P (fun t ω => (y t ω, x t ω))
  /-- Assumption 2.4: `E(xᵢxᵢ')` is finite. -/
  x_sq : MemLp (x 0) 2 P
  /-- `E(xᵢεᵢ)` exists. -/
  g_int : Integrable (olsG y x β 0) P
  /-- Assumption 2.3: `E(xᵢₖεᵢ) = 0` for all `i` and `k`. -/
  predetermined : ∀ t a, ∫ ω, x t ω a * olsErr y x β t ω ∂P = 0
  /-- Assumption 2.4: `Σ_xx` is nonsingular. -/
  rank : (sigmaXX P x).det ≠ 0

variable (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
  (β : EuclideanSpace ℝ k) in
/-- Hayashi, **Assumption 2.5** (p. 110): `{gᵢ}` is a martingale difference sequence (with
respect to some filtration to which it is adapted, e.g. its own past), `S = E(gᵢgᵢ')` is finite
and nonsingular. -/
structure Assumption25 : Prop where
  /-- `{gᵢ}` is an m.d.s. -/
  mds : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (olsG y x β)
  /-- `E(gᵢgᵢ')` is finite. -/
  g_sq : MemLp (olsG y x β 0) 2 P
  /-- `S` is nonsingular. -/
  S_nonsing : (smat P y x β).det ≠ 0

/-- Hayashi, **Assumption 2.6** (finite fourth moments for regressors, p. 123):
`E[(xᵢₖxᵢⱼ)²]` exists and is finite for all `k, j`. -/
def Assumption26 (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k) : Prop :=
  ∀ a b, MemLp (fun ω => x 0 ω a * x 0 ω b) 2 P

/-- Hayashi, **Assumption 2.7** (conditional homoskedasticity, (2.6.1), p. 126):
`E(εᵢ² | xᵢ) = σ² > 0`. -/
def Assumption27 (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (σ2 : ℝ) : Prop :=
  0 < σ2 ∧ ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance] =ᵐ[P]
    fun _ => σ2

/-! ### Algebra -/

omit mΩ [Fintype k] [DecidableEq k] in
/-- The coordinates of `sxx`. -/
theorem setup_sxx_apply (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (a b : k) : sxx x n ω a b = (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b := by
  simp [sxx, sampleMeanMat, Matrix.sum_apply, vecMulVec_apply]

omit mΩ [DecidableEq k] in
/-- `s_xy = S_xx β + ḡ` (Assumption 2.1 summed). -/
theorem setup_sxy_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    sxy y x n ω = mulVecE (sxx x n ω) β + gbar y x β n ω := by
  ext a
  simp only [sxy, gbar, olsG, olsErr, sampleMean, mulVecE, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    setup_sxx_apply, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have h1 : (∑ b, ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b) * β b) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (∑ b, β b * x t ω b) * x t ω a := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit mΩ in
/-- Hayashi, (2.3.7), p. 114, in a form valid for every sample:
`b − β = S_xx⁻¹ḡ + (S_xx⁻¹S_xx − I)β` (the second term is `0` when `S_xx` is nonsingular). -/
theorem setup_b_sub_beta (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    olsB y x n ω - β = mulVecE (sxx x n ω)⁻¹ (gbar y x β n ω) +
      mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β := by
  rw [olsB, setup_sxy_eq y x β]
  ext a
  simp only [mulVecE, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add, Matrix.mulVec_add,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

omit mΩ in
/-- When `S_xx` is nonsingular, (2.3.7) holds as printed: `b − β = S_xx⁻¹ḡ`. -/
theorem eq_2_3_7 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n : ℕ) (ω : Ω) (h : (sxx x n ω).det ≠ 0) :
    olsB y x n ω - β = mulVecE (sxx x n ω)⁻¹ (gbar y x β n ω) := by
  rw [setup_b_sub_beta, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), sub_self]
  ext a
  simp [mulVecE]

/-! ### Measurability -/

omit mΩ in
/-- Matrix inversion is Borel measurable (`A⁻¹ = (det A)⁻¹ adj A`). -/
theorem setup_measurable_inv : Measurable (fun A : Matrix k k ℝ => A⁻¹) := by
  have h : (fun A : Matrix k k ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

omit mΩ in
/-- `(A, v) ↦ Av` is continuous. -/
theorem setup_continuous_mulVecE {ι κ : Type*} [Fintype κ] :
    Continuous (fun p : (ι → κ → ℝ) × EuclideanSpace ℝ κ => mulVecE (Matrix.of p.1) p.2) :=
  (PiLp.continuous_toLp 2 _).comp
    (Continuous.matrix_mulVec continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

omit mΩ in
/-- `(A, v) ↦ Av` is measurable. -/
theorem setup_measurable_mulVecE {ι κ : Type*} [Finite ι] [Fintype κ] :
    Measurable (fun p : Matrix ι κ ℝ × EuclideanSpace ℝ κ => mulVecE p.1 p.2) :=
  setup_continuous_mulVecE.measurable

/-- Products of measurable random matrices are measurable. -/
theorem setup_measurable_matMul {ι κ μ : Type*} [Fintype κ] {A : Ω → Matrix ι κ ℝ}
    {B : Ω → Matrix κ μ ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun ω => A ω * B ω :=
  Measurable.of_eval_matrix _ fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => hA.eval_matrix.mul hB.eval_matrix

omit [DecidableEq k] [Fintype k] in
/-- `S_xx` is measurable when the regressors are. -/
theorem setup_measurable_sxx [Finite k] {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hx : ∀ t, Measurable (x t)) (n : ℕ) : Measurable (sxx x n) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp_rw [setup_sxx_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun t _ =>
    ((covstat_measurable_coord a).comp (hx t)).mul ((covstat_measurable_coord b).comp (hx t)))

omit [DecidableEq k] in
/-- The errors are measurable. -/
theorem setup_measurable_err {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (β : EuclideanSpace ℝ k) (t : ℕ) :
    Measurable (olsErr y x β t) :=
  (hy t).sub ((continuous_id.inner continuous_const).measurable.comp (hx t))

omit [DecidableEq k] in
/-- `gᵢ` is measurable. -/
theorem setup_measurable_g {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (β : EuclideanSpace ℝ k) (t : ℕ) :
    Measurable (olsG y x β t) :=
  (setup_measurable_err hy hx β t).smul (hx t)

omit [DecidableEq k] in
/-- `ḡ` is measurable. -/
theorem setup_measurable_gbar {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (β : EuclideanSpace ℝ k) (n : ℕ) :
    Measurable (gbar y x β n) :=
  randomSample_measurable_sampleMean (setup_measurable_g hy hx β) n

omit [DecidableEq k] in
/-- `s_xy` is measurable. -/
theorem setup_measurable_sxy {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (sxy y x n) :=
  randomSample_measurable_sampleMean (fun t => (hy t).smul (hx t)) n

/-- The OLS estimator is measurable. -/
theorem setup_measurable_olsB {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (olsB y x n) :=
  setup_measurable_mulVecE.comp
    ((setup_measurable_inv.comp (setup_measurable_sxx hx n)).prodMk (setup_measurable_sxy hy hx n))

/-! ### Probability limits -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, p. 92: finite sums of convergent sequences converge to the sum of the limits. -/
theorem setup_plim_sum {P : Measure Ω} {α : Type*} (s : Finset α) {X : α → ℕ → Ω → ℝ}
    {c : α → ℝ} (h : ∀ i ∈ s, TendstoInMeasure P (X i) atTop (fun _ => c i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, X i n ω) atTop (fun _ => ∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact cmt_plim_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, p. 92: finite products of convergent sequences converge to the product of the
limits. -/
theorem setup_plim_prod {P : Measure Ω} {α : Type*} (s : Finset α) {X : α → ℕ → Ω → ℝ}
    {c : α → ℝ} (h : ∀ i ∈ s, TendstoInMeasure P (X i) atTop (fun _ => c i)) :
    TendstoInMeasure P (fun n ω => ∏ i ∈ s, X i n ω) atTop (fun _ => ∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact cmt_plim_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, Lemma 2.3(a) (p. 92) for `Aₙvₙ`: `Aₙ →p A` and `vₙ →p v` give `Aₙvₙ →p Av`. -/
theorem setup_plim_mulVecE {P : Measure Ω} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ℕ → Ω → Matrix ι κ ℝ} {A₀ : Matrix ι κ ℝ} {v : ℕ → Ω → EuclideanSpace ℝ κ}
    {v₀ : EuclideanSpace ℝ κ} (hA : PlimMat P A A₀)
    (hv : TendstoInMeasure P v atTop (fun _ => v₀)) :
    TendstoInMeasure P (fun n ω => mulVecE (A n ω) (v n ω)) atTop (fun _ => mulVecE A₀ v₀) := by
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro i
  simp only [slutsky_mulVecE_apply]
  exact setup_plim_sum Finset.univ fun j _ =>
    cmt_plim_mul (hA i j) (modes_tendstoInMeasure_euclidean_iff.1 hv j)

/-- Hayashi, p. 92: `Aₙ →p A₀` gives `det Aₙ →p det A₀`. -/
theorem setup_plim_det {P : Measure Ω} {A : ℕ → Ω → Matrix k k ℝ} {A₀ : Matrix k k ℝ}
    (hA : PlimMat P A A₀) :
    TendstoInMeasure P (fun n ω => (A n ω).det) atTop (fun _ => A₀.det) := by
  classical
  simp only [Matrix.det_apply']
  refine setup_plim_sum Finset.univ fun σ _ => ?_
  exact cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
    (setup_plim_prod Finset.univ fun i _ => hA (σ i) i)

/-- If `Aₙ →p A₀` with `A₀` nonsingular, then `P(det Aₙ = 0) → 0`. -/
theorem setup_prob_det_eq_zero {P : Measure Ω} {A : ℕ → Ω → Matrix k k ℝ} {A₀ : Matrix k k ℝ}
    (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0) :
    Tendsto (fun n => P {ω | (A n ω).det = 0}) atTop (𝓝 0) := by
  have hd := setup_plim_det hA
  rw [tendstoInMeasure_iff_dist] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hd |A₀.det| (abs_pos.2 hA₀)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  change (A n ω).det = 0 at hω
  change |A₀.det| ≤ dist (A n ω).det A₀.det
  rw [hω, Real.dist_eq, zero_sub, abs_neg]

omit [Fintype k] [DecidableEq k] in
/-- A sequence that is nonzero only on events of vanishing probability converges to `0` in
probability (whatever its size there, e.g. `√n` times a term that vanishes when `S_xx` is
nonsingular). -/
theorem setup_tendstoInMeasure_of_ne_zero {P : Measure Ω} {E : Type*} [SeminormedAddCommGroup E]
    {Z : ℕ → Ω → E} (h : Tendsto (fun n => P {ω | Z n ω ≠ 0}) atTop (𝓝 0)) :
    TendstoInMeasure P Z atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => measure_mono fun ω hω => ?_
  change ε ≤ ‖Z n ω - 0‖ at hω
  intro h0
  rw [h0, sub_zero, norm_zero] at hω
  exact absurd hω (not_le.2 hε)

/-- `(S_xx⁻¹S_xx − I)` vanishes off the event `det S_xx = 0`, so any multiple of
`(S_xx⁻¹S_xx − I)β` converges to `0` in probability when `S_xx →p Σ_xx` nonsingular. -/
theorem setup_plim_inv_mul_sub {P : Measure Ω} {A : ℕ → Ω → Matrix k k ℝ} {A₀ : Matrix k k ℝ}
    (hA : PlimMat P A A₀) (hA₀ : A₀.det ≠ 0) (c : ℕ → ℝ) (β : EuclideanSpace ℝ k) :
    TendstoInMeasure P (fun n ω => c n • mulVecE ((A n ω)⁻¹ * A n ω - 1) β) atTop 0 := by
  have hle : ∀ n, P {ω | c n • mulVecE ((A n ω)⁻¹ * A n ω - 1) β ≠ 0} ≤
      P {ω | (A n ω).det = 0} := fun n => measure_mono fun ω hω => by
    change (A n ω).det = 0
    by_contra hne
    apply hω
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hne), sub_self]
    ext a
    simp [mulVecE]
  exact setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (setup_prob_det_eq_zero hA hA₀) (fun _ => zero_le) hle)

/-! ### Consequences of Assumption 2.2 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, p. 102 and p. 110: if `{yᵢ, xᵢ}` is ergodic stationary, every measurable function
`f(yᵢ, xᵢ)` of the data is ergodic stationary. -/
theorem setup_erg_comp' {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    {F : Type*} [MeasurableSpace F] {f : ℝ × EuclideanSpace ℝ k → F} (hf : Measurable f) :
    IsStrictlyStationary P (fun t ω => f (y t ω, x t ω)) ∧
      IsErgodicProc P (fun t ω => f (y t ω, x t ω)) :=
  ⟨stat_comp (fun t => (hy t).prodMk (hx t)) hst hf, erg_comp herg hf⟩

/-- `setup_erg_comp'` under Assumptions 2.1–2.4. -/
theorem setup_erg_comp {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β)
    {F : Type*} [MeasurableSpace F] {f : ℝ × EuclideanSpace ℝ k → F} (hf : Measurable f) :
    IsStrictlyStationary P (fun t ω => f (y t ω, x t ω)) ∧
      IsErgodicProc P (fun t ω => f (y t ω, x t ω)) :=
  setup_erg_comp' h.meas_y h.meas_x h.stationary h.ergodic hf

omit [DecidableEq k] in
/-- Hayashi, p. 111: if `{yᵢ, xᵢ}` is ergodic stationary with `E‖xᵢ‖² < ∞`, then
`S_xx →p Σ_xx` (indeed almost surely). -/
theorem setup_plim_sxx' {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (hx2 : MemLp (x 0) 2 P) :
    PlimMat P (sxx x) (sigmaXX P x) := by
  obtain ⟨hst', herg'⟩ := setup_erg_comp' hy hx hst herg (f := Prod.snd) measurable_snd
  intro a b
  exact (ergthm_second_moment hx hst' herg' hx2 a b).2

/-- Hayashi, p. 111: under Assumptions 2.2 and 2.4, `S_xx →p Σ_xx`. -/
theorem setup_plim_sxx {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) :
    PlimMat P (sxx x) (sigmaXX P x) :=
  setup_plim_sxx' h.meas_y h.meas_x h.stationary h.ergodic h.x_sq

/-- Under Assumptions 2.2–2.3, `E(gᵢ) = 0`. -/
theorem setup_integral_g {P : Measure Ω} {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) :
    ∫ ω, olsG y x β 0 ω ∂P = 0 := by
  ext a
  rw [clt_integral_euclidean_apply h.g_int a]
  simp only [olsG, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  rw [← h.predetermined 0 a]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

omit mΩ [DecidableEq k] in
/-- `gᵢ = f(yᵢ, xᵢ)` with `f` continuous. -/
theorem setup_g_eq_comp (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) :
    olsG y x β = fun t ω => (fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) • w.2)
      (y t ω, x t ω) := rfl

omit mΩ [DecidableEq k] in
/-- The map `(y, x) ↦ (y − x'β)x` is measurable. -/
theorem setup_measurable_gmap (β : EuclideanSpace ℝ k) :
    Measurable (fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) • w.2) :=
  ((continuous_fst.sub (continuous_snd.inner continuous_const)).smul continuous_snd).measurable

omit [DecidableEq k] in
/-- `{gᵢ}` is ergodic stationary under Assumption 2.2. -/
theorem setup_erg_g' {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (β : EuclideanSpace ℝ k) :
    IsStrictlyStationary P (olsG y x β) ∧ IsErgodicProc P (olsG y x β) :=
  setup_erg_comp' hy hx hst herg (setup_measurable_gmap β)

omit [DecidableEq k] in
/-- Hayashi, p. 114: under Assumption 2.2 with `E‖gᵢ‖ < ∞`, `ḡ →p E(gᵢ)`. -/
theorem setup_plim_gbar' {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) {β : EuclideanSpace ℝ k}
    (hg : Integrable (olsG y x β 0) P) :
    TendstoInMeasure P (gbar y x β) atTop (fun _ => ∫ ω, olsG y x β 0 ω ∂P) := by
  obtain ⟨hst', herg'⟩ := setup_erg_g' hy hx hst herg β
  exact (theorem_14_9 (setup_measurable_g hy hx β) hst' herg' hg).2

/-- Hayashi, p. 114: under Assumptions 2.2–2.3, `ḡ →p E(gᵢ) = 0`. -/
theorem setup_plim_gbar {P : Measure Ω} [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k} (h : OLSAssumptions P y x β) :
    TendstoInMeasure P (gbar y x β) atTop (fun _ => 0) := by
  have h2 := setup_plim_gbar' h.meas_y h.meas_x h.stationary h.ergodic h.g_int
  rw [setup_integral_g h] at h2
  exact h2

omit [Fintype k] [DecidableEq k] in
/-- Convergence in distribution only depends on the tail of the sequence: if `Xₙ = Yₙ` for
`n ≥ N` and every `Yₙ` is measurable, `Yₙ` has the limit of `Xₙ`. -/
theorem setup_tendstoInDistribution_congr {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*}
    [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X Y : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q) (N : ℕ)
    (hXY : ∀ n, N ≤ n → ∀ ω, X n ω = Y n ω) (hY : ∀ n, AEMeasurable (Y n) P) :
    TendstoInDistribution Y atTop Z (fun _ => P) Q := by
  refine ⟨hY, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Subtype.ext
  rw [show X n = Y n from funext (hXY n hn)]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A model satisfying Assumptions 2.1–2.7

Hayashi, *Econometrics* (2000), §2.3, p. 110 ("a trivial but important special case of ergodic
stationarity is that `{yᵢ, xᵢ}` is i.i.d."). Non-vacuity of the assumption bundles of `Setup`:

* a vector i.i.d. sequence with mean zero is a martingale difference sequence with respect to its
  own past (`inst_mdsVec_of_iid`), so random samples supply Assumption 2.5's m.d.s. condition;
* the regression of i.i.d. `N(0, 1)` observations on a constant (`K = 1`, `xᵢ = 1`, `β = 0`) on
  the coordinate space `ℝ^ℕ` with the product Gaussian law satisfies Assumptions 2.1–2.7 with
  `σ² = 1` (`inst_assumptions`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A vector random sample with mean zero is an m.d.s. with respect to its own past (the vector
form of F5's `mds_of_iid`, Hayashi (2.2.15), p. 106). -/
theorem inst_mdsVec_of_iid {ι : Type*} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Ω → EuclideanSpace ℝ ι} (hg : RandomSample P g) (hint : Integrable (g 0) P)
    (h0 : ∀ a, ∫ ω, g 0 ω a ∂P = 0) : IsMDSVec P (pastFiltration g hg.measurable) g := by
  intro a
  have hca : Measurable fun y : EuclideanSpace ℝ ι => y a := covstat_measurable_coord a
  have hint' : ∀ k, Integrable (g k) P := fun k => (hg.identDistrib k).integrable_iff.2 hint
  refine ⟨fun k => (hca.comp (mds_measurable_pastFiltration hg.measurable k)).stronglyMeasurable,
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) a).integrable_comp (hint' k), fun k => ?_⟩
  have hind : Indep (MeasurableSpace.comap (g k) inferInstance)
      (pastFiltration g hg.measurable k) P := by
    have h := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (g i) inferInstance)
      (fun i => (hg.measurable i).comap_le) ((iIndepFun_iff_iIndep _ g P).1 hg.indep)
      (S := {k}) (T := Set.Iio k) (Set.disjoint_singleton_left.2 (by simp))
    rwa [iSup_singleton] at h
  have hind' : Indep (MeasurableSpace.comap (fun ω => g k ω a) inferInstance)
      (pastFiltration g hg.measurable k) P := by
    refine indep_of_indep_of_le_left hind ?_
    have : (fun ω => g k ω a) = (fun y : EuclideanSpace ℝ ι => y a) ∘ g k := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hca.comap_le
  have h2 := condExp_indep_eq ((hca.comp (hg.measurable k)).comap_le)
    ((pastFiltration g hg.measurable).le k)
    (comap_measurable (fun ω => g k ω a)).stronglyMeasurable hind'
  have hk : ∫ ω, g k ω a ∂P = ∫ ω, g 0 ω a ∂P :=
    ((hg.identDistrib k).comp hca).integral_eq
  rw [hk, h0 a] at h2
  exact h2

/-! ### The Gaussian location model -/

/-- The sample space `ℝ^ℕ` with i.i.d. `N(0, 1)` coordinates. -/
noncomputable def instP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The dependent variable `yᵢ = εᵢ`, the `i`-th coordinate. -/
def instY : ℕ → (ℕ → ℝ) → ℝ := fun t ω => ω t

/-- The single regressor, the constant `xᵢ = 1`. -/
noncomputable def instX : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- `instP` is a probability measure. -/
theorem inst_isProbabilityMeasure : IsProbabilityMeasure instP := by
  unfold instP
  infer_instance

/-- The coordinates are a random sample from `N(0, 1)`. -/
theorem inst_randomSample :
    RandomSample instP instY ∧ IsSampleFrom instP instY (gaussianReal 0 1) :=
  randomSample_coord (gaussianReal 0 1)

/-- `x'0 = 0`, so `εᵢ = yᵢ`. -/
theorem inst_err (t : ℕ) (ω : ℕ → ℝ) : olsErr instY instX 0 t ω = ω t := by
  simp [olsErr, instY]

/-- The constant regressor has the coordinate `1`. -/
theorem inst_x_apply (t : ℕ) (ω : ℕ → ℝ) (a : Fin 1) : instX t ω a = 1 := by
  rw [Fin.fin_one_eq_zero a]
  simp [instX]

/-- `E yᵢ = 0`. -/
theorem inst_integral_coord (t : ℕ) : ∫ ω, ω t ∂instP = 0 := by
  have h := (inst_randomSample.2 t).integral_eq
  simp only [instY] at h
  rw [h, integral_id_gaussianReal]

/-- `E yᵢ² = 1`. -/
theorem inst_integral_sq (t : ℕ) : ∫ ω, ω t ^ 2 ∂instP = 1 := by
  have hl := inst_randomSample.2 t
  have hc := hl.integral_comp (f := fun z : ℝ => z ^ 2) (by fun_prop)
  simp only [instY, Function.comp_def] at hc
  rw [hc]
  have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp [integral_id_gaussianReal])] at hv
  simpa using hv

/-- Each coordinate is square integrable. -/
theorem inst_memLp_coord (t : ℕ) (p : NNReal) : MemLp (fun ω : ℕ → ℝ => ω t) p instP :=
  (inst_randomSample.2 t).memLp (memLp_id_gaussianReal p)

/-- Hayashi, Assumptions 2.1–2.7 are jointly satisfiable: the regression of i.i.d. `N(0, 1)`
observations on a constant satisfies Assumptions 2.1–2.4 (`OLSAssumptions`), 2.5, 2.6 and 2.7
(with `σ² = 1`). -/
theorem inst_assumptions :
    OLSAssumptions instP instY instX 0 ∧ Assumption25 instP instY instX 0 ∧
      Assumption26 instP instX ∧ Assumption27 instP instY instX 0 1 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hxc : Measurable fun _ : ℝ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) :=
    measurable_const
  -- Assumption 2.2: `(yᵢ, xᵢ) = f(yᵢ)` with `{yᵢ}` i.i.d.
  have hw : RandomSample instP (fun t ω => (instY t ω, instX t ω)) :=
    hS.comp (f := fun z : ℝ => (z, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (measurable_id.prodMk hxc)
  obtain ⟨hst, herg⟩ := erg_randomSample hw
  have hg : ∀ t ω, olsG instY instX 0 t ω = ω t • EuclideanSpace.single 0 1 := fun t ω => by
    simp [olsG, inst_err, instX]
  have hgS : RandomSample instP (olsG instY instX 0) := by
    have := hS.comp (f := fun z : ℝ => z • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      (measurable_id.smul_const _)
    convert this using 2 with t
    funext ω
    exact hg t ω
  have hgi : Integrable (olsG instY instX 0 0) instP := by
    have h := ((inst_memLp_coord 0 1).integrable le_rfl).smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    convert h using 1
    funext ω
    exact hg 0 ω
  have hsxx : sigmaXX instP instX = 1 := by
    ext a b
    simp [sigmaXX, inst_x_apply, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  refine ⟨⟨fun t => measurable_pi_apply t, fun t => measurable_const, hst, herg, memLp_const _,
    hgi, fun t a => ?_, by simp [hsxx]⟩, ⟨⟨_, inst_mdsVec_of_iid hgS hgi fun a => ?_⟩, ?_, ?_⟩,
    fun a b => ?_, one_pos, fun t => ?_⟩
  · simp [inst_x_apply, inst_err, inst_integral_coord]
  · simp [hg, Fin.fin_one_eq_zero a, inst_integral_coord]
  · have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))).comp_memLp' (inst_memLp_coord 0 2)
    convert h using 1
    · funext ω
      exact hg 0 ω
    · norm_num
  · have hsm : smat instP instY instX 0 = 1 := by
      ext a b
      simp [smat, hg, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b, ← sq,
        inst_integral_sq]
    simp [hsm]
  · simp only [inst_x_apply, mul_one]
    exact memLp_const 1
  · have hc : MeasurableSpace.comap (instX t) inferInstance = ⊥ :=
      MeasurableSpace.comap_const _
    rw [hc, condExp_bot]
    simp [inst_err, inst_integral_sq]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Large-sample distribution of the OLS estimator

Hayashi, *Econometrics* (2000), §2.3, pp. 113–117.

Proved:
* **Proposition 2.1**: (a) consistency `b →p β` under Assumptions 2.1–2.4 (`prop_2_1_a`);
  (b) asymptotic normality `√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)` under Assumptions 2.1–2.5
  (`prop_2_1_b`); (c) `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` for any consistent `Ŝ` (`prop_2_1_c`);
* the residual algebra (2.3.9)–(2.3.11) for an arbitrary coefficient estimate (`eq_2_3_9`,
  `eq_2_3_10`, `ols_resid_sq_mean`);
* **Review Question 2.3.5**: the sample mean of squared residuals from any consistent estimate
  converges to `E(εᵢ²)` without orthogonality (`ols_review_2_3_5`), and **Proposition 2.2**:
  `s² →p E(εᵢ²)` (`prop_2_2`).

The book proves (a)–(b) from `b − β = S_xx⁻¹ḡ`; here that identity holds only when `S_xx` is
nonsingular, and the extra term `(S_xx⁻¹S_xx − I)β` (zero off an event whose probability tends
to `0`) is shown to be negligible even after multiplication by `√n`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- `A(cv) = c(Av)`. -/
theorem ols_mulVecE_smul {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ κ) : mulVecE A (c • v) = c • mulVecE A v := by
  ext a
  simp [mulVecE, Matrix.mulVec_smul]

omit mΩ [DecidableEq k] in
/-- `√n ḡ = n^{−1/2} Σ gᵢ`. -/
theorem ols_sqrt_smul_gbar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    √(n : ℝ) • gbar y x β n ω = (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω := by
  simp only [gbar, sampleMean, smul_smul, clt_sqrt_mul_inv]

omit [Fintype k] [DecidableEq k] in
/-- `Σ_xx` is symmetric. -/
theorem ols_sigmaXX_transpose (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ k) :
    (sigmaXX P x).transpose = sigmaXX P x := by
  ext a b
  simp only [sigmaXX, Matrix.transpose_apply, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Hayashi, **Proposition 2.1 (a)** (p. 113): under Assumptions 2.1–2.4, `plim b = β`. -/
theorem prop_2_1_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) := by
  rw [modes_tendstoInMeasure_iff_sub]
  have h1 := setup_plim_mulVecE (cmt_plimMat_inv (setup_plim_sxx h) h.rank) (setup_plim_gbar h)
  have h2 := setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun _ => 1) β
  have h3 := cmt_plim_add h1 h2
  refine h3.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => ?_)
  · simp only [one_smul, setup_b_sub_beta]
  · ext a
    simp [mulVecE]

/-- Asymptotic normality of `b` under Assumptions 2.1–2.4 when `gᵢ` is an m.d.s. with finite
second moments (`S` need not be nonsingular): `√n(b − β) →d N(0, Σ_xx⁻¹SΣ_xx⁻¹)`. -/
theorem ols_asymp_normal [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hmds' : ∃ ℱ : Filtration ℕ mΩ, IsMDSVec P ℱ (olsG y x β))
    (hg2 : MemLp (olsG y x β 0) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (avar P y x β)) := by
  obtain ⟨ℱ, hmds⟩ := hmds'
  obtain ⟨hst, herg⟩ := setup_erg_g' h.meas_y h.meas_x h.stationary h.ergodic β
  have hgm := setup_measurable_g h.meas_y h.meas_x β
  have hclt := theorem_14_11 hmds hgm hst herg hg2
  have hS := clt_covMat_posSemidef hg2
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (sxx x n ω)⁻¹
      ((√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω)) P := fun n => by
    have h1 : Measurable (fun ω => (sxx x n ω)⁻¹) :=
      setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
    have h2 : Measurable (fun ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω) :=
      (Finset.measurable_sum (Finset.range n) fun t _ => hgm t).const_smul ((√(n : ℝ))⁻¹)
    exact (setup_measurable_mulVecE.comp (h1.prodMk h2)).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hclt hA hmeas
  have hcov : (sigmaXX P x)⁻¹ * covMat P (olsG y x β 0) * ((sigmaXX P x)⁻¹).transpose =
      avar P y x β := by
    rw [mdsclt_covMat_eq hmds 0, Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose]
    rfl
  rw [hcov] at h1
  have hY : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) • (olsB y x n ω - β)) P := fun n =>
    (((setup_measurable_olsB h.meas_y h.meas_x n).sub measurable_const).const_smul
      (√(n : ℝ))).aemeasurable
  have h2 := setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun n => √(n : ℝ)) β
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ hY
  refine h2.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, setup_b_sub_beta, smul_add, ← ols_mulVecE_smul, ols_sqrt_smul_gbar]
  abel

/-- Hayashi, **Proposition 2.1 (b)** (p. 113): under Assumptions 2.1–2.5,
`√n(b − β) →d N(0, Avar(b))`, `Avar(b) = Σ_xx⁻¹ S Σ_xx⁻¹` (2.3.4). -/
theorem prop_2_1_b [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (avar P y x β)) :=
  ols_asymp_normal h h5.mds h5.g_sq

/-- Hayashi, **Proposition 2.1 (c)** (p. 113): if `Ŝ →p S`, then under Assumptions 2.2 and 2.4
(the latter needed for `Σ_xx⁻¹` to be the limit of `S_xx⁻¹`),
`Avar(b)^ = S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` (2.3.5). -/
theorem prop_2_1_c [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smat P y x β)) :
    PlimMat P (avarHat x Shat) (avar P y x β) := by
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  exact cmt_plimMat_mul (cmt_plimMat_mul hA hS) hA

/-! ### Residuals and `s²` -/

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.9), p. 115: `eᵢ = yᵢ − xᵢ'β̂ = εᵢ − xᵢ'(β̂ − β)` for any `β̂`. -/
theorem eq_2_3_9 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β βhat : EuclideanSpace ℝ k)
    (t : ℕ) (ω : Ω) :
    y t ω - inner ℝ (x t ω) βhat = olsErr y x β t ω - inner ℝ (x t ω) (βhat - β) := by
  simp only [olsErr, inner_sub_right]
  ring

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.10), p. 115: `eᵢ² = εᵢ² − 2(β̂ − β)'xᵢεᵢ + (β̂ − β)'xᵢxᵢ'(β̂ − β)`. -/
theorem eq_2_3_10 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (t : ℕ) (ω : Ω) :
    (y t ω - inner ℝ (x t ω) βhat) ^ 2 = olsErr y x β t ω ^ 2 -
      2 * inner ℝ (βhat - β) (olsG y x β t ω) + inner ℝ (x t ω) (βhat - β) ^ 2 := by
  rw [eq_2_3_9 y x β βhat, olsG, real_inner_smul_right, real_inner_comm (x t ω)]
  ring

omit mΩ [DecidableEq k] in
/-- `S_xx d = (1/n) Σ (xᵢ'd) xᵢ`. -/
theorem ols_sxx_mulVecE (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) :
    mulVecE (sxx x n ω) d =
      (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, inner ℝ (x t ω) d • x t ω := by
  ext a
  simp only [slutsky_mulVecE_apply, setup_sxx_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, WithLp.ofLp_smul, Pi.smul_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring

omit mΩ [DecidableEq k] in
/-- `d'S_xx d = (1/n) Σ (xᵢ'd)²`. -/
theorem ols_quad_sxx (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) :
    inner ℝ d (mulVecE (sxx x n ω) d) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, inner ℝ (x t ω) d ^ 2 := by
  rw [ols_sxx_mulVecE, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [real_inner_smul_right, real_inner_comm, sq]

omit mΩ [DecidableEq k] in
/-- `(β̂ − β)'ḡ = (1/n) Σ (β̂ − β)'xᵢεᵢ`. -/
theorem ols_inner_gbar (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (d : EuclideanSpace ℝ k) :
    inner ℝ d (gbar y x β n ω) =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, inner ℝ d (olsG y x β t ω) := by
  rw [gbar, sampleMean, real_inner_smul_right, inner_sum]

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.3.11), p. 116, for any `β̂`:
`(1/n) Σ eᵢ² = (1/n) Σ εᵢ² − 2(β̂ − β)'ḡ + (β̂ − β)'S_xx(β̂ − β)`. -/
theorem ols_resid_sq_mean (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β βhat : EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) βhat) ^ 2 =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω ^ 2 -
        2 * inner ℝ (βhat - β) (gbar y x β n ω) +
        inner ℝ (βhat - β) (mulVecE (sxx x n ω) (βhat - β)) := by
  rw [ols_quad_sxx, ols_inner_gbar]
  simp_rw [eq_2_3_10 y x β βhat]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.5** (pp. 116–117): let `ε̂ᵢ = yᵢ − xᵢ'β̂` with `β̂` any
consistent estimator of `β`. Under Assumptions 2.1, 2.2 and finite `E(xᵢεᵢ)`, `E(xᵢxᵢ')` (and
`E(εᵢ²)`), `(1/n) Σ ε̂ᵢ² →p E(εᵢ²)`: the regressors need not be orthogonal to the error. -/
theorem ols_review_2_3_5 [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (hx2 : MemLp (x 0) 2 P)
    (hg : Integrable (olsG y x β 0) P) (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P)
    {βhat : ℕ → Ω → EuclideanSpace ℝ k} (hβ : TendstoInMeasure P βhat atTop (fun _ => β)) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2)
      atTop (fun _ => ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) := by
  -- the three terms of (2.3.11)
  have hfm : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1 - inner ℝ w.2 β) ^ 2 :=
    ((continuous_fst.sub (continuous_snd.inner continuous_const)).pow 2).measurable
  obtain ⟨hst', herg'⟩ := setup_erg_comp' hy hx hst herg hfm
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => olsErr y x β t ω ^ 2)
    (fun t => (setup_measurable_err hy hx β t).pow_const 2) hst' herg' he
  have hd : TendstoInMeasure P (fun n ω => βhat n ω - β) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hβ
    exact this
  have hip : Continuous fun p : EuclideanSpace ℝ k × EuclideanSpace ℝ k => inner ℝ p.1 p.2 :=
    continuous_fst.inner continuous_snd
  have h2 := theorem_6_6_pair hd (setup_plim_gbar' hy hx hst herg hg) hip.continuousAt
  have h3a := setup_plim_mulVecE (setup_plim_sxx' hy hx hst herg hx2) hd
  have h3 := theorem_6_6_pair hd h3a hip.continuousAt
  have hm2 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-2 : ℝ)) atTop (fun _ => -2) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h2' : TendstoInMeasure P (fun n ω => inner ℝ (βhat n ω - β) (gbar y x β n ω)) atTop
      (fun _ => 0) := by simpa using h2
  have h3' : TendstoInMeasure P (fun n ω => inner ℝ (βhat n ω - β)
      (mulVecE (sxx x n ω) (βhat n ω - β))) atTop (fun _ => 0) := by simpa using h3
  have h4 := cmt_plim_add (cmt_plim_add h1 (cmt_plim_mul hm2 h2')) h3'
  simp only [mul_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [sampleMean, smul_eq_mul]
  rw [ols_resid_sq_mean y x β (βhat n ω) n ω]
  ring

/-- Hayashi, (1.2.13) in large samples: `s² = (1/(n − K)) Σ eᵢ²` with OLS residuals. -/
noncomputable def olsS2L (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - Fintype.card k)⁻¹ * ∑ t ∈ Finset.range n, (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2

omit [DecidableEq k] in
/-- `n/(n − K) → 1`. -/
theorem ols_tendsto_n_div : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - Fintype.card k)) atTop
    (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / (1 - (Fintype.card k : ℝ) * (n : ℝ)⁻¹)) atTop
      (𝓝 (1 / (1 - (Fintype.card k : ℝ) * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)))
      (by simp)
  simp only [mul_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Hayashi, **Proposition 2.2** (p. 115): under Assumptions 2.1–2.4, if `E(εᵢ²)` is finite,
`s² = (1/(n − K)) Σ eᵢ² →p E(εᵢ²)`. -/
theorem prop_2_2 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    TendstoInMeasure P (olsS2L y x) atTop (fun _ => ∫ ω, olsErr y x β 0 ω ^ 2 ∂P) := by
  have h1 := ols_review_2_3_5 h.meas_y h.meas_x h.stationary h.ergodic h.x_sq h.g_int he
    (prop_2_1_a h)
  have h2 := cmt_plim_mul h1
    (modes_tendstoInMeasure_of_tendsto_const (P := P) (ols_tendsto_n_div (k := k)))
  rw [mul_one] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [olsS2L]
  field_simp

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hypothesis testing: robust `t`, Wald and nonlinear Wald statistics

Hayashi, *Econometrics* (2000), §2.4, pp. 117–123.

Proved:
* `Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹` is positive definite under Assumptions 2.4–2.5 (`test_avar_posDef`);
* a quadratic form `cₙ'Qₙ⁻¹cₙ` with `cₙ →d N(0, Q)`, `Q > 0`, `Qₙ →p Q` converges to `χ²(#)`
  (`test_wald_core`, Lemma 2.4(d) with F3's `gq_mahalanobis`);
* **Proposition 2.3**: (a) the robust `t`-ratio (2.4.1) is asymptotically `N(0, 1)` under
  `H₀ : βₖ = β̄ₖ` (`prop_2_3_a`); (b) the Wald statistic (2.4.2) is asymptotically `χ²(#r)` under
  `H₀ : Rβ = r` (`prop_2_3_b`); (c) the nonlinear Wald statistic (2.4.11) is asymptotically
  `χ²(#a)` under `H₀ : a(β) = 0`, with (2.4.7)–(2.4.9) (`eq_2_4_7`, `prop_2_3_c`);
* the `t`-test is consistent (p. 120): under a fixed alternative `βₖ ≠ β̄ₖ`,
  `P(|tₖ| > c) → 1` for every `c` (`test_t_consistent`);
* local alternatives (2.4.3)–(2.4.5): along a Pitman drift the `t`-ratio converges to
  `N(μ, 1)`, `μ = γ/√Avar(bₖ)` (`eq_2_4_4`).

The nonlinear Wald test is stated with a matrix function `A(·)` that is continuous at `β` and
equals the derivative of `a` at `β`, which is what the proof uses (the book assumes continuous
first derivatives).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Econometrics.MatrixAlgebra
open scoped ENNReal NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-! ### Gaussian facts -/

/-- `t'Z ~ N(0, t'St)` for `Z ~ N(0, S)`. -/
theorem test_inner_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    HasLaw (fun z : EuclideanSpace ℝ ι => inner ℝ z t)
      (gaussianReal 0 (t.ofLp ⬝ᵥ S.mulVec t.ofLp).toNNReal) (multivariateGaussian 0 S) := by
  refine ⟨by fun_prop, ?_⟩
  have hL' := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ t)
  have hm0 : ∫ z, (innerSL ℝ t) z ∂(multivariateGaussian 0 S) = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have hfun : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ z t := by
    funext z
    rw [innerSL_apply_apply, real_inner_comm]
  have hfun' : (⇑(innerSL ℝ t) : EuclideanSpace ℝ ι → ℝ) = fun z => inner ℝ t z := by
    funext z
    rw [innerSL_apply_apply]
  have hv0 : Var[⇑(innerSL ℝ t); multivariateGaussian 0 S] = t.ofLp ⬝ᵥ S.mulVec t.ofLp := by
    have hc := covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t
    rw [covarianceBilin_multivariateGaussian hS] at hc
    rw [hfun', ← hc]
  rw [hm0, hv0, hfun] at hL'
  exact hL'

/-- Hayashi, p. 119: `Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹` is positive definite under Assumptions 2.4–2.5. -/
theorem test_avar_posDef [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) : (avar P y x β).PosDef := by
  obtain ⟨ℱ, hmds⟩ := h5.mds
  have hS : (smat P y x β).PosSemidef := by
    have h1 := clt_covMat_posSemidef h5.g_sq
    rw [mdsclt_covMat_eq hmds 0] at h1
    exact h1
  have hSd : (smat P y x β).PosDef := hS.posDef_iff_det_ne_zero.2 h5.S_nonsing
  have hrk : ((sigmaXX P x)⁻¹).rank = Fintype.card k :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_nonsing_inv_det_iff.2 (isUnit_iff_ne_zero.2 h.rank)))
  have h2 := (theorem_A_4_1 (smat P y x β) (sigmaXX P x)⁻¹).2 hSd hrk
  rwa [Matrix.transpose_nonsing_inv, ols_sigmaXX_transpose] at h2

/-- Hayashi, Lemma 2.4(d) with a normal limit (pp. 93, 119): if `cₙ →d N(0, Q)` with `Q`
positive definite and `Qₙ →p Q`, then `cₙ'Qₙ⁻¹cₙ →d χ²(#)` (`c'Q⁻¹c ~ χ²`, F3's
`gq_mahalanobis`). -/
theorem test_wald_core {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    {Q : Matrix q q ℝ} (hQ : Q.PosDef) {c : ℕ → Ω → EuclideanSpace ℝ q}
    (hc : TendstoInDistribution c atTop id (fun _ => P) (multivariateGaussian 0 Q))
    {Qn : ℕ → Ω → Matrix q q ℝ} (hQn : PlimMat P Qn Q)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have h1 := lemma_2_4_d hc hQn (theorem_A_4_2 hQ).1 hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ?_
  have h2 := gq_mahalanobis hQ (HasLaw.id (μ := multivariateGaussian 0 Q))
  have he : (fun ω : EuclideanSpace ℝ q =>
      WithLp.ofLp (id ω - 0) ⬝ᵥ (Q⁻¹ *ᵥ WithLp.ofLp (id ω - 0)))
      = fun z => inner ℝ (id z) (mulVecE Q⁻¹ (id z)) := by
    funext z
    simp only [id, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
    exact dotProduct_comm _ _
  rwa [he] at h2

/-! ### Proposition 2.3 -/

/-- Hayashi, (2.4.1), p. 117: the robust `t`-ratio `tₖ = √n(bₖ − β̄ₖ)/√(Avar(b)^ₖₖ)`. -/
noncomputable def tRobust (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (Shat : ℕ → Ω → Matrix k k ℝ) (j : k) (βbar : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)

/-- Hayashi, (2.4.2), p. 118: the Wald statistic `W = n(Rb − r)'{R Avar(b)^ R'}⁻¹(Rb − r)`. -/
noncomputable def waldStat {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ) (R : Matrix q k ℝ)
    (r : EuclideanSpace ℝ q) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (mulVecE R (olsB y x n ω) - r)
    (mulVecE (R * avarHat x Shat n ω * R.transpose)⁻¹ (mulVecE R (olsB y x n ω) - r))

/-- `avarHat` is measurable when `Ŝ` is. -/
theorem test_measurable_avarHat {Shat : ℕ → Ω → Matrix k k ℝ} (hx : ∀ t, Measurable (x t))
    (hS : ∀ n, Measurable (Shat n)) (n : ℕ) : Measurable (avarHat x Shat n) := by
  have hi : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx hx n)
  exact setup_measurable_matMul (setup_measurable_matMul hi (hS n)) hi

/-- Hayashi, **Proposition 2.3 (b)** (p. 118): under Assumptions 2.1–2.5, a consistent `Ŝ`, and
`H₀ : Rβ = r` with `R` (`#r × K`) of full row rank, `W →d χ²(#r)` (2.4.2). -/
theorem prop_2_3_b {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n)) (R : Matrix q k ℝ)
    (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q) (h0 : mulVecE R β = r) :
    TendstoInDistribution (waldStat y x Shat R r) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hb := prop_2_1_b h h5
  have hV := (test_avar_posDef h h5)
  have hc := hb.continuous_comp (slutsky_continuous_mulVecE R)
  have hc' := slutsky_tendstoInDistribution_id_of_hasLaw hc
    ⟨(slutsky_continuous_mulVecE R).aemeasurable,
      slutsky_map_multivariateGaussian_mulVecE R hV.posSemidef⟩
  have hQ : (R * avar P y x β * R.transpose).PosDef := by
    have := (theorem_A_4_1 (avar P y x β) R.transpose).2 hV (by rw [Matrix.rank_transpose, hR])
    rwa [Matrix.transpose_transpose] at this
  have hQn : PlimMat P (fun n ω => R * avarHat x Shat n ω * R.transpose)
      (R * avar P y x β * R.transpose) :=
    cmt_plimMat_mul (cmt_plimMat_mul (fun i j => modes_tendstoInMeasure_of_tendsto_const
      tendsto_const_nhds) (prop_2_1_c h hS)) (fun i j => modes_tendstoInMeasure_of_tendsto_const
      tendsto_const_nhds)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (mulVecE R (√(n : ℝ) • (olsB y x n ω - β)))
      (mulVecE (R * avarHat x Shat n ω * R.transpose)⁻¹
        (mulVecE R (√(n : ℝ) • (olsB y x n ω - β))))) P := fun (n : ℕ) => by
    have hv : Measurable fun ω => mulVecE R (√(n : ℝ) • (olsB y x n ω - β)) :=
      (slutsky_continuous_mulVecE R).measurable.comp
        (((setup_measurable_olsB h.meas_y h.meas_x n).sub measurable_const).const_smul
          (√(n : ℝ)))
    have hA : Measurable fun ω => (R * avarHat x Shat n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (test_measurable_avarHat h.meas_x hSm n)) measurable_const)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc' hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have he : mulVecE R (√(n : ℝ) • (olsB y x n ω - β)) =
      √(n : ℝ) • (mulVecE R (olsB y x n ω) - r) := by
    rw [ols_mulVecE_smul, ← h0]
    congr 1
    ext a
    simp [mulVecE, Matrix.mulVec_sub]
  simp only [Function.comp_apply, he, ols_mulVecE_smul, real_inner_smul_left,
    real_inner_smul_right, waldStat]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Scalar Slutsky for the `t`-ratio: if `Xₙ →d N(0, v)` with `v > 0` and `Dₙ →p v`, then
`Xₙ/√Dₙ →d N(0, 1)` (Lemma 2.4(c), p. 92). -/
theorem test_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal 0 v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal 0 1) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) v :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hv)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√v)⁻¹) (gaussianReal 0 1)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => id z * (√v)⁻¹) = (· * (√v)⁻¹) from rfl,
      gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le, NNReal.coe_one, inv_pow,
      Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- `e_j'Ve_j = V_jj`. -/
theorem test_single_quad (V : Matrix k k ℝ) (j : k) :
    (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ V.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp =
      V j j := by
  simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]

/-- `√n(bⱼ − βⱼ) →d N(0, Avar(b)ⱼⱼ)`, from Proposition 2.1(b). -/
theorem test_coord_clt [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (j : k) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (olsB y x n ω j - β j)) atTop id
      (fun _ => P) (gaussianReal 0 (avar P y x β j j).toNNReal) := by
  have hb := prop_2_1_b h h5
  have hV := test_avar_posDef h h5
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hV.posSemidef (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hl).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp [EuclideanSpace.inner_single_right]

/-- Hayashi, **Proposition 2.3 (a)** (p. 118): under Assumptions 2.1–2.5 and a consistent `Ŝ`,
under `H₀ : βⱼ = β̄ⱼ` the robust `t`-ratio (2.4.1) satisfies `tⱼ →d N(0, 1)`. -/
theorem prop_2_3_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n)) (j : k) :
    TendstoInDistribution (tRobust y x Shat j (β j)) atTop id (fun _ => P) (gaussianReal 0 1) :=
  test_div_sqrt (test_avar_posDef h h5).diag_pos (test_coord_clt h h5 j) (prop_2_1_c h hS j j)
    fun n => (test_measurable_avarHat h.meas_x hSm n).eval_matrix

/-- Hayashi, p. 120: the `t`-test is consistent. If the true `βⱼ` differs from the hypothesised
`β̄ⱼ`, then for every critical value `c`, `P(|tⱼ| ≤ c) → 0`: the power tends to one. -/
theorem test_t_consistent [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (j : k) {βbar : ℝ} (hne : β j ≠ βbar) (c : ℝ) :
    Tendsto (fun n => P {ω | |tRobust y x Shat j βbar n ω| ≤ c}) atTop (𝓝 0) := by
  set v := avar P y x β j j
  have hv : 0 < v := (test_avar_posDef h h5).diag_pos
  set d := (β j - βbar) / √v
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) (Real.sqrt_ne_zero'.2 hv)
  have hb := (modes_tendstoInMeasure_euclidean_iff.1 (prop_2_1_a h)) j
  have hY : TendstoInMeasure P (fun n ω => (olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j))
      atTop (fun _ => d) :=
    theorem_6_6_pair hb (prop_2_1_c h hS j j) (g := fun p : ℝ × ℝ => (p.1 - βbar) / √p.2)
      ((continuous_fst.sub continuous_const).continuousAt.div
        (Real.continuous_sqrt.comp continuous_snd).continuousAt (Real.sqrt_ne_zero'.2 hv))
  rw [tendstoInMeasure_iff_dist] at hY
  have hY2 := hY (|d| / 2) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, c < √(n : ℝ) * (|d| / 2) := by
    have ht : Tendsto (fun n : ℕ => √(n : ℝ) * (|d| / 2)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
    exact (eventually_atTop.1 (ht.eventually_gt_atTop c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hY2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  refine measure_mono fun ω hω => ?_
  change |tRobust y x Shat j βbar n ω| ≤ c at hω
  change |d| / 2 ≤ dist ((olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)) d
  by_contra hlt
  rw [not_le] at hlt
  rw [Real.dist_eq] at hlt
  have hY' : |d| / 2 < |(olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)| := by
    have := abs_sub_abs_le_abs_sub d ((olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j))
    rw [abs_sub_comm] at this
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have ht : |tRobust y x Shat j βbar n ω| =
      √(n : ℝ) * |(olsB y x n ω j - βbar) / √(avarHat x Shat n ω j j)| := by
    rw [tRobust, mul_div_assoc, abs_mul, abs_of_pos hs]
  have := hN n (le_of_max_le_left hn)
  nlinarith

/-- Hayashi, (2.4.4)–(2.4.5), pp. 120–121 (local alternatives): along a Pitman drift
`βₖ⁽ⁿ⁾ = β̄ₖ + γ/√n`, write `tₖ = √n(bₖ − βₖ⁽ⁿ⁾)/√Avar(bₖ)^ + γ/√Avar(bₖ)^`. If the first term
is asymptotically `N(0, 1)` (Proposition 2.3(a) for the `n`-th DGP) and `Avar(bₖ)^ →p Avar(bₖ)`,
then `tₖ →d N(μ, 1)` with `μ = γ/√Avar(bₖ)`. -/
theorem eq_2_4_4 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T D : ℕ → Ω' → ℝ} {v γ : ℝ} (hv : 0 < v)
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal 0 1))
    (hD : TendstoInMeasure Q D atTop (fun _ => v)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => T n ω + γ / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal (γ / √v) 1) := by
  have hc : ContinuousAt (fun z : ℝ => γ / √z) v :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt) (Real.sqrt_ne_zero'.2 hv)
  have h1 := hT.add_of_tendstoInMeasure_const (theorem_6_6 hD hc) fun n =>
    (measurable_const.div (Real.continuous_sqrt.measurable.comp (hDm n))).aemeasurable
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ⟨by fun_prop, ?_⟩
  rw [show (fun z : ℝ => id z + γ / √v) = (· + γ / √v) from rfl, gaussianReal_map_add_const,
    zero_add]


/-! ### Nonlinear restrictions -/

/-- Hayashi, (2.4.11), p. 122: the nonlinear Wald statistic
`W = n·a(b)'{A(b) Avar(b)^ A(b)'}⁻¹a(b)`, with `A(·)` the matrix of first derivatives. -/
noncomputable def waldNL {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (Shat : ℕ → Ω → Matrix k k ℝ)
    (a : EuclideanSpace ℝ k → EuclideanSpace ℝ q) (A : EuclideanSpace ℝ k → Matrix q k ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * inner ℝ (a (olsB y x n ω))
    (mulVecE (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹
      (a (olsB y x n ω)))

/-- Hayashi, (2.4.7), p. 122 (Lemma 2.5 with Proposition 2.1(b)):
`√n[a(b) − a(β)] →d N(0, A(β)Avar(b)A(β)')`. -/
theorem eq_2_4_7 {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β)
    {a : EuclideanSpace ℝ k → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G β)
    {Aβ : Matrix q k ℝ} (hAG : ∀ v, G v = mulVecE Aβ v) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (a (olsB y x n ω) - a β)) atTop id
      (fun _ => P) (multivariateGaussian 0 (Aβ * avar P y x β * Aβ.transpose)) :=
  theorem_6_8_gaussian (test_avar_posDef h h5).posSemidef (prop_2_1_b h h5) ha hAG
    fun n => (ham.comp (setup_measurable_olsB h.meas_y h.meas_x n)).aemeasurable

/-- Hayashi, **Proposition 2.3 (c)** (p. 122): under Assumptions 2.1–2.5, a consistent `Ŝ`, and
`H₀ : a(β) = 0` with `#a` restrictions, where `a` is differentiable at `β` with derivative
`A(β)` of full row rank and `A(·)` is continuous at `β` (entry by entry), the nonlinear Wald
statistic (2.4.11)
satisfies `W →d χ²(#a)`. -/
theorem prop_2_3_c {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P]
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) {Shat : ℕ → Ω → Matrix k k ℝ}
    (hS : PlimMat P Shat (smat P y x β)) (hSm : ∀ n, Measurable (Shat n))
    {a : EuclideanSpace ℝ k → EuclideanSpace ℝ q} (ham : Measurable a)
    {G : EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ q} (ha : HasFDerivAt a G β)
    {A : EuclideanSpace ℝ k → Matrix q k ℝ} (hAm : Measurable A)
    (hAc : ∀ i j, ContinuousAt (fun z => A z i j) β)
    (hAG : ∀ v, G v = mulVecE (A β) v) (hrank : (A β).rank = Fintype.card q) (h0 : a β = 0) :
    TendstoInDistribution (waldNL y x Shat a A) atTop id (fun _ => P)
      (chiSq (Fintype.card q)) := by
  have hV := test_avar_posDef h h5
  have hc := eq_2_4_7 h h5 ham ha hAG
  have hQ : (A β * avar P y x β * (A β).transpose).PosDef := by
    have := (theorem_A_4_1 (avar P y x β) (A β).transpose).2 hV
      (by rw [Matrix.rank_transpose, hrank])
    rwa [Matrix.transpose_transpose] at this
  have hb1 := prop_2_1_a h
  have hAb : PlimMat P (fun n ω => A (olsB y x n ω)) (A β) := by
    intro i j
    exact theorem_6_6 hb1 (hAc i j)
  have hAbt : PlimMat P (fun n ω => (A (olsB y x n ω)).transpose) (A β).transpose := by
    intro i j
    exact hAb j i
  have hQn := cmt_plimMat_mul (cmt_plimMat_mul hAb (prop_2_1_c h hS)) hAbt
  have hbm := setup_measurable_olsB h.meas_y h.meas_x
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • (a (olsB y x n ω) - a β))
      (mulVecE (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹
        (√(n : ℝ) • (a (olsB y x n ω) - a β)))) P := fun n => by
    have hv : Measurable fun ω => √(n : ℝ) • (a (olsB y x n ω) - a β) :=
      ((ham.comp (hbm n)).sub measurable_const).const_smul (√(n : ℝ))
    have hAn : Measurable fun ω => A (olsB y x n ω) := hAm.comp (hbm n)
    have hAt : Measurable fun ω => (A (olsB y x n ω)).transpose :=
      Measurable.of_eval_matrix _ fun i j => hAn.eval_matrix
    have hQm : Measurable fun ω =>
        (A (olsB y x n ω) * avarHat x Shat n ω * (A (olsB y x n ω)).transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul hAn
        (test_measurable_avarHat h.meas_x hSm n)) hAt)
    exact ((continuous_fst.inner continuous_snd).measurable.comp
      (hv.prodMk (setup_measurable_mulVecE.comp (hQm.prodMk hv)))).aemeasurable
  have hW := test_wald_core hQ hc hQn hm
  refine hW.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [h0, sub_zero, ols_mulVecE_smul, real_inner_smul_left, real_inner_smul_right,
    waldNL]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### Review Questions 2.4.1–2.4.3 -/

/-- Hayashi, **Review Question 2.4.1** (p. 123): `SE*(bⱼ) = √(Avar(b)^ⱼⱼ/n) →p 0`. -/
theorem test_review_2_4_1 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {Shat : ℕ → Ω → Matrix k k ℝ} (hS : PlimMat P Shat (smat P y x β)) (j : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(avarHat x Shat n ω j j / n)) atTop (fun _ => 0) := by
  have h1 := cmt_plim_mul (prop_2_1_c h hS j j)
    (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have h2 := theorem_6_6 h1 Real.continuous_sqrt.continuousAt
  simp only [mul_zero, Real.sqrt_zero] at h2
  exact h2.congr_left fun n => Eventually.of_forall fun ω => by
    simp [div_eq_mul_inv, Function.comp_apply]

/-- Hayashi, **Review Question 2.4.2** (p. 123): with `K = 1` and `λ = −log β`, the delta-method
standard error of `λ̂ = −log b` (derivative `−1/b`) is `(1/b)·√(Avar(b)^/n)` when `b > 0`. -/
theorem test_review_2_4_2 {b v : ℝ} (hb : 0 < b) (n : ℝ) :
    √((-1 / b) * v * (-1 / b) / n) = (1 / b) * √(v / n) := by
  have h : (-1 / b) * v * (-1 / b) / n = (1 / b) ^ 2 * (v / n) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.4.3** (p. 123): the Wald statistic is invariant to the
representation of a linear hypothesis: with `R̃ = FR`, `r̃ = Fr` for a nonsingular `F`, `W` is
numerically unchanged (so are its finite-sample and asymptotic distributions). -/
theorem test_review_2_4_3 {q : Type*} [Fintype q] [DecidableEq q] (V : Matrix k k ℝ)
    (R : Matrix q k ℝ) (F : Matrix q q ℝ) (hF : F.det ≠ 0) (hQ : (R * V * R.transpose).det ≠ 0)
    (b : EuclideanSpace ℝ k) (r : EuclideanSpace ℝ q) (c : ℝ) :
    c * inner ℝ (mulVecE (F * R) b - mulVecE F r)
        (mulVecE ((F * R) * V * (F * R).transpose)⁻¹ (mulVecE (F * R) b - mulVecE F r)) =
      c * inner ℝ (mulVecE R b - r) (mulVecE (R * V * R.transpose)⁻¹ (mulVecE R b - r)) := by
  congr 1
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.2 hF
  have hQu : IsUnit (R * V * R.transpose).det := isUnit_iff_ne_zero.2 hQ
  have hinv : ((F * R) * V * (F * R).transpose)⁻¹ =
      F.transpose⁻¹ * (R * V * R.transpose)⁻¹ * F⁻¹ := by
    rw [Matrix.transpose_mul, show F * R * V * (R.transpose * F.transpose) =
      F * (R * V * R.transpose) * F.transpose by simp only [Matrix.mul_assoc],
      Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    exact (Matrix.mul_assoc _ _ _).symm
  have hd : mulVecE (F * R) b - mulVecE F r = mulVecE F (mulVecE R b - r) := by
    ext a
    simp [mulVecE, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hd, hinv]
  have hFt : IsUnit F.transpose.det := by rwa [Matrix.det_transpose]
  have key : ∀ u : q → ℝ,
      (F.transpose⁻¹ * (R * V * R.transpose)⁻¹ * F⁻¹) *ᵥ (F *ᵥ u) ⬝ᵥ (F *ᵥ u) =
        (R * V * R.transpose)⁻¹ *ᵥ u ⬝ᵥ u := by
    intro u
    have hu : F⁻¹ *ᵥ (F *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hFu, Matrix.one_mulVec]
    have hw : ∀ w : q → ℝ, (F.transpose⁻¹ *ᵥ w) ᵥ* F = w := fun w => by
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hFt,
        Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.dotProduct_mulVec, hw]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial, WithLp.ofLp_toLp]
  exact key _

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimating `S = E(εᵢ²xᵢxᵢ')` consistently

Hayashi, *Econometrics* (2000), §2.5, pp. 123–126, with Analytical Exercise 4 (p. 169).

Proved:
* the entrywise expansion of `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` (2.5.1) around the true errors, the
  general-`K` form of (2.5.2)–(2.5.3) (`estS_entry`);
* **Proposition 2.4**: if `β̂` is consistent, `S` is finite and Assumptions 2.1, 2.2 and 2.6 hold,
  then `Ŝ →p S` (`prop_2_4`), for any number of regressors (the book sketches `K = 1`; Analytical
  Exercise 4 asks for the `K = 1` step, which the general proof contains: the cross moments
  `E|xᵢⱼεᵢxᵢₖxᵢₗ|` are finite by Cauchy–Schwarz);
* with `β̂ = b`, (2.5.4): `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)` under Assumptions 2.1–2.6 (`eq_2_5_4`);
* the data-matrix form (2.5.1′) `Ŝ = X'BX/n` with `B = diag(ε̂ᵢ²)` (`eq_2_5_1'`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, (2.5.1), p. 123: `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ'` with `ε̂ᵢ = yᵢ − xᵢ'β̂`. -/
noncomputable def sHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (βhat : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
    (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2 * (x t ω a * x t ω b)

omit mΩ [DecidableEq k] in
/-- Hayashi, (2.5.2)–(2.5.3), pp. 124, for general `K`: with `d = β̂ − β`,
`Ŝₐᵦ = (1/n)Σ gᵢₐgᵢᵦ − 2 Σ_c d_c (1/n)Σ gᵢ_c xᵢₐxᵢᵦ + Σ_{c,e} d_c d_e (1/n)Σ xᵢ_c xᵢₑ xᵢₐxᵢᵦ`. -/
theorem estS_entry (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (βhat : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) (a b : k) :
    sHat y x βhat n ω a b =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsG y x β t ω a * olsG y x β t ω b -
        2 * ∑ c, (βhat n ω - β) c * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          olsG y x β t ω c * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (βhat n ω - β) c * (βhat n ω - β) e * ((n : ℝ)⁻¹ *
          ∑ t ∈ Finset.range n, x t ω c * x t ω e * (x t ω a * x t ω b)) := by
  simp only [sHat, Matrix.of_apply]
  have hpt : ∀ t, (y t ω - inner ℝ (x t ω) (βhat n ω)) ^ 2 * (x t ω a * x t ω b) =
      olsG y x β t ω a * olsG y x β t ω b -
        2 * ∑ c, (βhat n ω - β) c * (olsG y x β t ω c * (x t ω a * x t ω b)) +
        ∑ c, ∑ e, (βhat n ω - β) c * (βhat n ω - β) e *
          (x t ω c * x t ω e * (x t ω a * x t ω b)) := by
    intro t
    have hi : inner ℝ (x t ω) (βhat n ω - β) = ∑ c, (βhat n ω - β) c * x t ω c := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [eq_2_3_9 y x β (βhat n ω), hi]
    simp only [olsG, PiLp.smul_apply, smul_eq_mul]
    set ε := olsErr y x β t ω
    set d := βhat n ω - β
    have e1 : ∑ c, d c * (ε * x t ω c * (x t ω a * x t ω b)) =
        (∑ c, d c * x t ω c) * (ε * (x t ω a * x t ω b)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by ring
    have e2 : ∑ c, ∑ e, d c * d e * (x t ω c * x t ω e * (x t ω a * x t ω b)) =
        (∑ c, d c * x t ω c) ^ 2 * (x t ω a * x t ω b) := by
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [e1, e2]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum (s := Finset.range n)]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.sum_comm (s := Finset.range n) (t := Finset.univ)]
  simp_rw [Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf

omit [Fintype k] [DecidableEq k] in
/-- The ergodic theorem for a sample moment `(1/n) Σ f(yᵢ, xᵢ)` of the data (Hayashi, p. 102). -/
theorem estS_ergmean [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω)))
    {f : ℝ × EuclideanSpace ℝ k → ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => f (y 0 ω, x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (y t ω, x t ω))
      atTop (fun _ => ∫ ω, f (y 0 ω, x 0 ω) ∂P) := by
  have h := (ergthm_comp (X := fun t ω => (y t ω, x t ω)) (fun t => (hy t).prodMk (hx t))
    hst herg hf hint).2
  exact h.congr_left fun n => Eventually.of_forall fun ω => by simp [sampleMean]

omit [DecidableEq k] in
/-- The coordinates of `gᵢ` are functions of the data. -/
theorem estS_measurable_gcoord (β : EuclideanSpace ℝ k) (a : k) :
    Measurable fun w : ℝ × EuclideanSpace ℝ k => ((w.1 - inner ℝ w.2 β) • w.2) a :=
  (covstat_measurable_coord a).comp (setup_measurable_gmap β)

omit [DecidableEq k] in
/-- Hayashi, **Proposition 2.4** (p. 124) and **Analytical Exercise 4** (p. 169): if `β̂` is
consistent for `β`, `S = E(gᵢgᵢ')` is finite (`E‖gᵢ‖² < ∞`), and Assumptions 2.1, 2.2 and 2.6
hold, then `Ŝ = (1/n) Σ ε̂ᵢ²xᵢxᵢ' →p S`, for any number `K` of regressors. -/
theorem prop_2_4 [IsProbabilityMeasure P] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (h26 : Assumption26 P x)
    (hg2 : MemLp (olsG y x β 0) 2 P) {βhat : ℕ → Ω → EuclideanSpace ℝ k}
    (hβ : TendstoInMeasure P βhat atTop (fun _ => β)) :
    PlimMat P (sHat y x βhat) (smat P y x β) := by
  intro a b
  have hd0 : TendstoInMeasure P (fun n ω => βhat n ω - β) atTop (fun _ => 0) := by
    have := modes_tendstoInMeasure_iff_sub.1 hβ
    exact this
  have hd : ∀ c, TendstoInMeasure P (fun n ω => (βhat n ω - β) c) atTop (fun _ => 0) := by
    intro c
    have h := (modes_tendstoInMeasure_euclidean_iff.1 hd0) c
    simpa using h
  have hxm : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 c := fun c =>
    (covstat_measurable_coord c).comp measurable_snd
  -- the three sample moments
  have h1 := estS_ergmean hy hx hst herg ((estS_measurable_gcoord β a).mul
    (estS_measurable_gcoord β b))
    ((lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b))
  have h2 : ∀ c, TendstoInMeasure P (fun n ω => (βhat n ω - β) c * ((n : ℝ)⁻¹ *
      ∑ t ∈ Finset.range n, olsG y x β t ω c * (x t ω a * x t ω b))) atTop (fun _ => 0) := by
    intro c
    have h := estS_ergmean hy hx hst herg ((estS_measurable_gcoord β c).mul
      ((hxm a).mul (hxm b))) ((lln_memLp_two_coord hg2 c).integrable_mul (h26 a b))
    have := cmt_plim_mul (hd c) h
    simp only [zero_mul] at this
    exact this
  have h3 : ∀ c e, TendstoInMeasure P (fun n ω => (βhat n ω - β) c * (βhat n ω - β) e *
      ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω c * x t ω e * (x t ω a * x t ω b))) atTop
      (fun _ => 0) := by
    intro c e
    have h := estS_ergmean hy hx hst herg (((hxm c).mul (hxm e)).mul ((hxm a).mul (hxm b)))
      ((h26 c e).integrable_mul (h26 a b))
    have := cmt_plim_mul (cmt_plim_mul (hd c) (hd e)) h
    simp only [zero_mul] at this
    exact this
  have h2s := setup_plim_sum Finset.univ fun c _ => h2 c
  have h3s := setup_plim_sum Finset.univ fun c _ =>
    setup_plim_sum Finset.univ fun e _ => h3 c e
  have hm2 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-2 : ℝ)) atTop (fun _ => -2) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h4 := cmt_plim_add (cmt_plim_add h1 (cmt_plim_mul hm2 h2s)) h3s
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = sHat y x βhat n ω a b
  rw [estS_entry y x β βhat n ω a b]
  simp only [olsG, olsErr, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- Hayashi, (2.5.4), p. 124: if Assumption 2.6 is added to the hypotheses of Proposition 2.3,
`Ŝ` with the OLS residuals is consistent for `S` and `S_xx⁻¹ŜS_xx⁻¹ →p Avar(b)`. -/
theorem eq_2_5_4 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) :
    PlimMat P (sHat y x (olsB y x)) (smat P y x β) ∧
      PlimMat P (avarHat x (sHat y x (olsB y x))) (avar P y x β) := by
  have hS := prop_2_4 h.meas_y h.meas_x h.stationary h.ergodic h26 h5.g_sq (prop_2_1_a h)
  exact ⟨hS, prop_2_1_c h hS⟩

omit mΩ [Fintype k] [DecidableEq k] in
/-- Hayashi, (2.5.1′), p. 125: `Ŝ = X'BX/n` with `B = diag(ε̂₁², …, ε̂ₙ²)`. -/
theorem eq_2_5_1' {n : ℕ} (X : Matrix (Fin n) k ℝ) (e : Fin n → ℝ) :
    (n : ℝ)⁻¹ • (X.transpose * Matrix.diagonal (fun i => e i ^ 2) * X) =
      Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i, e i ^ 2 * (X i a * X i b) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring


end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Implications of conditional homoskedasticity

Hayashi, *Econometrics* (2000), §2.6, pp. 126–130, with Review Questions 2.6.1–2.6.2.

Proved:
* Example 2.6: `εᵢ = ηᵢf(xᵢ)` with `ηᵢ` independent of `xᵢ` has
  `E(εᵢ² | xᵢ) = f(xᵢ)²E(ηᵢ²)` (`example_2_6`);
* the bridge to Chapter 1: with the data matrix `X` of the first `n` observations,
  `X'X = n·S_xx`, `b` is Chapter 1's `(X'X)⁻¹X'y`, `s²` is Chapter 1's `s²` (`homo_olsCoef_eq`,
  `homo_olsS2_eq`); with `Ŝ = s²S_xx`, `Avar(b)^ = s²S_xx⁻¹ = n·s²(X'X)⁻¹` (2.6.2) (`eq_2_6_2`),
  the robust `t`-ratio equals Chapter 1's `t`-ratio (2.6.3) (`eq_2_6_3`) and the Wald statistic
  equals `#r·F` (p. 128) (`homo_wald_eq_F`);
* (2.6.4): under conditional homoskedasticity `S = σ²Σ_xx` and `E(εᵢ²) = σ²` (`eq_2_6_4`,
  `homo_integral_sq`); hence `Σ_xx` is nonsingular when `S` is (`homo_rank_of_S`) and
  `Avar(b) = σ²Σ_xx⁻¹` (2.6.5) (`eq_2_6_5`);
* **Proposition 2.5** (`prop_2_5_a`, `prop_2_5_b`, `prop_2_5_c_t`, `prop_2_5_c_F`): `b` is
  consistent and asymptotically normal with `Avar(b) = σ²Σ_xx⁻¹`; `s²S_xx⁻¹` is consistent; the
  usual `t`-ratio (1.4.5) is asymptotically `N(0, 1)` and `#r·F` (1.4.9) is asymptotically
  `χ²(#r)`;
* Review Question 2.6.1: without Assumption 2.7, `s²S_xx⁻¹ →p E(εᵢ²)Σ_xx⁻¹`, which is `Avar(b)`
  only if `S = E(εᵢ²)Σ_xx` (`homo_review_2_6_1`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.FiniteSampleOLS

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-! ### Example 2.6 -/

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, **Example 2.6** (p. 127): if `εᵢ = ηᵢf(xᵢ)` with `ηᵢ` independent of `xᵢ`, then
`E(εᵢ² | xᵢ) = f(xᵢ)²E(ηᵢ²)`: unconditionally homoskedastic errors can be conditionally
heteroskedastic. -/
theorem example_2_6 [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ k} {η : Ω → ℝ}
    (hX : Measurable X) (hη : Measurable η) (hind : IndepFun η X P)
    (hη2 : Integrable (fun ω => η ω ^ 2) P) {f : EuclideanSpace ℝ k → ℝ} (hf : Measurable f)
    (hfη : Integrable (fun ω => (η ω * f (X ω)) ^ 2) P) :
    P[fun ω => (η ω * f (X ω)) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω => f (X ω) ^ 2 * ∫ ω', η ω' ^ 2 ∂P := by
  set m := MeasurableSpace.comap X inferInstance
  have hm : m ≤ mΩ := hX.comap_le
  have hfm : StronglyMeasurable[m] fun ω => f (X ω) ^ 2 :=
    ((hf.comp (comap_measurable X)).pow_const 2).stronglyMeasurable
  have he : (fun ω => (η ω * f (X ω)) ^ 2) = (fun ω => f (X ω) ^ 2) * fun ω => η ω ^ 2 := by
    funext ω
    simp only [Pi.mul_apply]
    ring
  rw [he]
  have h1 := condExp_mul_of_stronglyMeasurable_left hfm (by rw [← he]; exact hfη) hη2
  refine h1.trans ?_
  have hind2 : Indep (MeasurableSpace.comap (fun ω => η ω ^ 2) inferInstance) m P := by
    have h := hind.comp (measurable_id.pow_const 2) measurable_id
    exact (IndepFun_iff_Indep _ _ _).1 h
  have h2 := condExp_indep_eq ((hη.pow_const 2).comap_le) hm
    (comap_measurable (fun ω => η ω ^ 2)).stronglyMeasurable hind2
  filter_upwards [h2] with ω hω
  simp only [Pi.mul_apply, hω]

/-! ### The data matrix and Chapter 1's statistics -/

/-- The `n × K` data matrix `X` of the first `n` observations (Hayashi (1.1.8), p. 6). -/
def dataX (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) : Matrix (Fin n) k ℝ :=
  Matrix.of fun i a => x i ω a

/-- The vector `y` of the first `n` observations. -/
def dataY (y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i => y i ω

omit mΩ in
/-- `(cA)⁻¹ = c⁻¹A⁻¹` for `c ≠ 0` (both sides are `0` when `A` is singular). -/
theorem homo_inv_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix k k ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hA' : ¬IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff, not_and_or]
      exact Or.inr hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hA',
      smul_zero]

omit mΩ in
/-- `A⁻¹AA⁻¹ = A⁻¹` for every square matrix (Lean's `A⁻¹ = 0` when `A` is singular). -/
theorem homo_inv_mul_mul_inv (A : Matrix k k ℝ) : A⁻¹ * A * A⁻¹ = A⁻¹ := by
  by_cases hA : IsUnit A.det
  · rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.zero_mul, Matrix.zero_mul]

omit mΩ [DecidableEq k] [Fintype k] in
/-- `X'X = n S_xx`. -/
theorem homo_XtX (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose * dataX x n ω = (n : ℝ) • sxx x n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply, Matrix.smul_apply,
    setup_sxx_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * x i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

omit mΩ [DecidableEq k] in
/-- `X'y = n s_xy`. -/
theorem homo_Xty (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose *ᵥ dataY y n ω = (n : ℝ) • (sxy y x n ω).ofLp := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dataX, dataY, Matrix.of_apply,
    sxy, Econometrics.Asymptotics.sampleMean, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul,
    WithLp.ofLp_sum, Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * y i ω) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit mΩ in
/-- Chapter 1's `b = (X'X)⁻¹X'y` is `S_xx⁻¹s_xy` (Hayashi (1.2.5′), p. 18). -/
theorem homo_olsCoef_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) : olsCoef (dataX x n ω) (dataY y n ω) = (olsB y x n ω).ofLp := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [olsCoef, homo_XtX, homo_Xty, homo_inv_smul hn', Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ hn', one_smul]
  simp [olsB, mulVecE]

omit mΩ in
/-- Chapter 1's residual `eᵢ = yᵢ − xᵢ'b`. -/
theorem homo_olsResid_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (i : Fin n) :
    olsResid (dataX x n ω) (dataY y n ω) i = y i ω - inner ℝ (x i ω) (olsB y x n ω) := by
  rw [olsResid, homo_olsCoef_eq y x hn ω]
  simp only [Pi.sub_apply, dataY, Matrix.mulVec, dotProduct, dataX, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit mΩ in
/-- Chapter 1's `s² = e'e/(n − K)` is `olsS2L`. -/
theorem homo_olsS2_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) : olsS2 (dataX x n ω) (dataY y n ω) = olsS2L y x n ω := by
  simp only [olsS2, olsS2L, dotProduct, homo_olsResid_eq y x hn ω, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => (y i ω - inner ℝ (x i ω) (olsB y x n ω)) *
    (y i ω - inner ℝ (x i ω) (olsB y x n ω))) n, div_eq_inv_mul]
  simp only [sq]

/-- The estimator `Ŝ = s²S_xx` of Section 2.6 (p. 127). -/
noncomputable def sHom (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    Matrix k k ℝ :=
  olsS2L y x n ω • sxx x n ω

omit mΩ in
/-- Hayashi, (2.6.2), p. 127: with `Ŝ = s²S_xx`, `Avar(b)^ = s²S_xx⁻¹ = n·s²(X'X)⁻¹`. -/
theorem eq_2_6_2 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    avarHat x (sHom y x) n ω = olsS2L y x n ω • (sxx x n ω)⁻¹ ∧
      olsS2L y x n ω • (sxx x n ω)⁻¹ =
        (n : ℝ) • (olsS2L y x n ω • ((dataX x n ω).transpose * dataX x n ω)⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨?_, ?_⟩
  · rw [avarHat, sHom, Matrix.mul_smul, Matrix.smul_mul, homo_inv_mul_mul_inv]
  · rw [homo_XtX, homo_inv_smul hn', smul_smul, smul_smul, mul_comm (n : ℝ), mul_assoc,
      mul_inv_cancel₀ hn', mul_one]

omit mΩ in
/-- Hayashi, (2.6.3), p. 127: with `Ŝ = s²S_xx` the robust `t`-ratio is numerically Chapter 1's
`t`-ratio `(bⱼ − β̄ⱼ)/√(s²((X'X)⁻¹)ⱼⱼ)`. -/
theorem eq_2_6_3 (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n)
    (ω : Ω) (j : k) (βbar : ℝ) :
    tRatio (dataX x n ω) (dataY y n ω) j βbar = tRobust y x (sHom y x) j βbar n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  rw [tRatio, tRobust, (eq_2_6_2 y x hn ω).1, homo_olsCoef_eq y x hn ω, homo_olsS2_eq y x hn ω,
    homo_XtX, homo_inv_smul hn']
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show olsS2L y x n ω * ((n : ℝ)⁻¹ * (sxx x n ω)⁻¹ j j) =
      (n : ℝ)⁻¹ * (olsS2L y x n ω * (sxx x n ω)⁻¹ j j) by ring,
    Real.sqrt_mul hn0, Real.sqrt_inv]
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  field_simp

omit mΩ in
/-- Hayashi, p. 128: with `Ŝ = s²S_xx` the Wald statistic (2.4.2) is numerically `#r·F`, `F`
the Chapter 1 ratio (1.4.9). -/
theorem homo_wald_eq_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) :
    (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp =
      waldStat y x (sHom y x) R r n ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : (Fintype.card q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fWald, waldStat, (eq_2_6_2 y x hn ω).1, homo_olsCoef_eq y x hn ω, homo_olsS2_eq y x hn ω,
    homo_XtX, homo_inv_smul hn', smul_smul, mul_comm (olsS2L y x n ω), ← smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, homo_inv_smul (inv_ne_zero hn'), inv_inv,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_assoc', mul_div_cancel_left₀ _ hq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial, WithLp.ofLp_sub]
  rw [dotProduct_comm]


/-! ### `S = σ²Σ_xx` and Proposition 2.5 -/

omit [DecidableEq k] in
/-- Under Assumption 2.7, `E(εᵢ²)` exists and equals `σ²` (Law of Total Expectations, p. 126);
integrability is forced because Lean's conditional expectation of a non-integrable function
is `0 ≠ σ²`. -/
theorem homo_integral_sq [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (h27 : Assumption27 P y x β σ2) :
    Integrable (fun ω => olsErr y x β 0 ω ^ 2) P ∧ ∫ ω, olsErr y x β 0 ω ^ 2 ∂P = σ2 := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P := by
    by_contra hn
    have h := h27.2 0
    rw [condExp_of_not_integrable hn] at h
    obtain ⟨ω, hω⟩ := h.exists
    exact h27.1.ne' (by simpa using hω.symm)
  refine ⟨hint, ?_⟩
  rw [← integral_condExp hm, integral_congr_ae (h27.2 0)]
  simp

omit [DecidableEq k] in
/-- Hayashi, (2.6.4), p. 128: under conditional homoskedasticity `S = E(xᵢxᵢ'εᵢ²) = σ²Σ_xx`. -/
theorem eq_2_6_4 [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (h27 : Assumption27 P y x β σ2) :
    smat P y x β = σ2 • sigmaXX P x := by
  obtain ⟨hint, -⟩ := homo_integral_sq hx0 h27
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smat, sigmaXX, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h27.2 0] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

/-- Hayashi, p. 128: since `S` is nonsingular (Assumption 2.5), `S = σ²Σ_xx` forces `Σ_xx` to
be nonsingular: Assumption 2.4 is implied. -/
theorem homo_rank_of_S [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) : (sigmaXX P x).det ≠ 0 := by
  have h := h5.S_nonsing
  rw [eq_2_6_4 hx0 h5.g_sq h27, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

omit mΩ in
/-- `Σ⁻¹(cΣ)Σ⁻¹ = cΣ⁻¹`. -/
theorem homo_inv_smul_inv (c : ℝ) (A : Matrix k k ℝ) : A⁻¹ * (c • A) * A⁻¹ = c • A⁻¹ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, homo_inv_mul_mul_inv]

/-- Hayashi, (2.6.5), p. 128: under conditional homoskedasticity `Avar(b) = σ²Σ_xx⁻¹`. -/
theorem eq_2_6_5 [IsProbabilityMeasure P] {σ2 : ℝ} (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (h27 : Assumption27 P y x β σ2) :
    avar P y x β = σ2 • (sigmaXX P x)⁻¹ := by
  rw [avar, eq_2_6_4 hx0 hg2 h27, homo_inv_smul_inv]

/-- Hayashi, **Proposition 2.5 (a)** (p. 129): under Assumptions 2.1–2.5 and 2.7, `b` is
consistent and `√n(b − β) →d N(0, σ²Σ_xx⁻¹)`. -/
theorem prop_2_5_a [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
        (fun _ => P) (multivariateGaussian 0 (σ2 • (sigmaXX P x)⁻¹)) := by
  refine ⟨prop_2_1_a h, ?_⟩
  rw [← eq_2_6_5 (h.meas_x 0) h5.g_sq h27]
  exact prop_2_1_b h h5

/-- `s²` is measurable. -/
theorem homo_measurable_s2 (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t)) (n : ℕ) :
    Measurable (olsS2L y x n) := by
  have hb := setup_measurable_olsB hy hx n
  refine measurable_const.mul (Finset.measurable_sum _ fun t _ => ?_)
  exact ((hy t).sub ((continuous_fst.inner continuous_snd).measurable.comp
    ((hx t).prodMk hb))).pow_const 2

/-- `s² →p σ²` and `s²S_xx →p σ²Σ_xx = S` under Assumptions 2.1–2.4 and 2.7 (p. 128). -/
theorem homo_plim_sHom [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h27 : Assumption27 P y x β σ2) :
    TendstoInMeasure P (olsS2L y x) atTop (fun _ => σ2) ∧
      PlimMat P (sHom y x) (σ2 • sigmaXX P x) := by
  obtain ⟨hint, hE⟩ := homo_integral_sq (h.meas_x 0) h27
  have hs := prop_2_2 h hint
  rw [hE] at hs
  refine ⟨hs, fun i j => ?_⟩
  have := cmt_plim_mul hs (setup_plim_sxx h i j)
  exact this

/-- Hayashi, **Proposition 2.5 (b)** (p. 129): under Assumptions 2.1–2.5 and 2.7,
`Avar(b)^ = s²S_xx⁻¹ →p σ²Σ_xx⁻¹ = Avar(b)`. -/
theorem prop_2_5_b [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h27 : Assumption27 P y x β σ2) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹) (σ2 • (sigmaXX P x)⁻¹) := by
  have hs := (homo_plim_sHom h h27).1
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  intro i j
  have := cmt_plim_mul hs (hA i j)
  exact this

/-- Hayashi, **Proposition 2.5 (c)**, `t` part (p. 129): under Assumptions 2.1–2.5 and 2.7 and
`H₀ : βⱼ = β̄ⱼ`, Chapter 1's `t`-ratio (1.4.5) computed from the first `n` observations is
asymptotically `N(0, 1)`. -/
theorem prop_2_5_c_t [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2) (j : k) :
    TendstoInDistribution (fun n ω => tRatio (dataX x n ω) (dataY y n ω) j (β j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hS : PlimMat P (sHom y x) (smat P y x β) := by
    rw [eq_2_6_4 (h.meas_x 0) h5.g_sq h27]
    exact (homo_plim_sHom h h27).2
  have hSm : ∀ n, Measurable (sHom y x n) := fun n =>
    (homo_measurable_s2 h.meas_y h.meas_x n).smul (setup_measurable_sxx h.meas_x n)
  have ht := prop_2_3_a h h5 hS hSm j
  refine setup_tendstoInDistribution_congr ht 1 (fun n hn ω => (eq_2_6_3 y x hn ω j (β j)).symm)
    fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (measurable_const' fun ω ω' => ?_).aemeasurable
    rw [Subsingleton.elim (dataX x 0 ω) (dataX x 0 ω'),
      Subsingleton.elim (dataY y 0 ω) (dataY y 0 ω')]
  · have hm : Measurable (tRobust y x (sHom y x) j (β j) n) :=
      (measurable_const.mul (((covstat_measurable_coord j).comp
        (setup_measurable_olsB h.meas_y h.meas_x n)).sub measurable_const)).div
        (Real.continuous_sqrt.measurable.comp (test_measurable_avarHat h.meas_x hSm n).eval_matrix)
    have he : (fun ω => tRatio (dataX x n ω) (dataY y n ω) j (β j)) =
        tRobust y x (sHom y x) j (β j) n := funext fun ω => eq_2_6_3 y x hn ω j (β j)
    rw [he]
    exact hm.aemeasurable

/-- `sHom` is measurable. -/
theorem homo_measurable_sHom (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable (sHom y x n) :=
  (homo_measurable_s2 hy hx n).smul (setup_measurable_sxx hx n)

/-- Hayashi, **Proposition 2.5 (c)**, `F` part (p. 129): under Assumptions 2.1–2.5 and 2.7 and
`H₀ : Rβ = r` (`R` of full row rank), `#r·F` with Chapter 1's `F` ratio (1.4.9) is
asymptotically `χ²(#r)`. -/
theorem prop_2_5_c_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P] {σ2 : ℝ}
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (R : Matrix q k ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R β = r) :
    TendstoInDistribution
      (fun n ω => (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp) atTop id
      (fun _ => P) (chiSq (Fintype.card q)) := by
  have hS : PlimMat P (sHom y x) (smat P y x β) := by
    rw [eq_2_6_4 (h.meas_x 0) h5.g_sq h27]
    exact (homo_plim_sHom h h27).2
  have hSm := homo_measurable_sHom h.meas_y h.meas_x
  have hW := prop_2_3_b h h5 hS hSm R hR r h0
  refine setup_tendstoInDistribution_congr hW 1 (fun n hn ω => (homo_wald_eq_F y x hn ω R r).symm)
    fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (measurable_const' fun ω ω' => ?_).aemeasurable
    rw [Subsingleton.elim (dataX x 0 ω) (dataX x 0 ω'),
      Subsingleton.elim (dataY y 0 ω) (dataY y 0 ω')]
  · have hb := setup_measurable_olsB h.meas_y h.meas_x n
    have hv : Measurable fun ω => mulVecE R (olsB y x n ω) - r :=
      ((slutsky_continuous_mulVecE R).measurable.comp hb).sub measurable_const
    have hA : Measurable fun ω => (R * avarHat x (sHom y x) n ω * R.transpose)⁻¹ :=
      setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
        measurable_const (test_measurable_avarHat h.meas_x hSm n)) measurable_const)
    have hm : Measurable (waldStat y x (sHom y x) R r n) :=
      measurable_const.mul ((continuous_fst.inner continuous_snd).measurable.comp
        (hv.prodMk (setup_measurable_mulVecE.comp (hA.prodMk hv))))
    have he : (fun ω => (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp) =
        waldStat y x (sHom y x) R r n := funext fun ω => homo_wald_eq_F y x hn ω R r
    rw [he]
    exact hm.aemeasurable

/-- Hayashi, **Review Question 2.6.1** (p. 130): without Assumption 2.7, the finite-sample
formula (2.6.2) `s²S_xx⁻¹` converges to `E(εᵢ²)Σ_xx⁻¹`, which equals `Avar(b)` (2.3.4) if and
only if `S = E(εᵢ²)Σ_xx`: in general (2.6.2) is not consistent for `Avar(b)`. -/
theorem homo_review_2_6_1 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    PlimMat P (fun n ω => olsS2L y x n ω • (sxx x n ω)⁻¹)
        ((∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹) ∧
      ((∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • (sigmaXX P x)⁻¹ = avar P y x β ↔
        smat P y x β = (∫ ω, olsErr y x β 0 ω ^ 2 ∂P) • sigmaXX P x) := by
  set c := ∫ ω, olsErr y x β 0 ω ^ 2 ∂P
  have hs := prop_2_2 h he
  have hA := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  refine ⟨fun i j => ?_, ⟨fun hc => ?_, fun hS => ?_⟩⟩
  · have := cmt_plim_mul hs (hA i j)
    exact this
  · have hu : IsUnit (sigmaXX P x).det := isUnit_iff_ne_zero.2 h.rank
    have h1 : sigmaXX P x * avar P y x β * sigmaXX P x = smat P y x β := by
      rw [avar, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    rw [← h1, ← hc, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu, Matrix.smul_mul,
      Matrix.one_mul]
  · rw [avar, hS, homo_inv_smul_inv]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Testing conditional homoskedasticity

Hayashi, *Econometrics* (2000), §2.7, pp. 131–133, with Review Question 2.7.1.

Proved:
* (2.7.1): under conditional homoskedasticity (with Assumptions 2.1–2.6) the two consistent
  estimators of `S` agree in the limit, `Ŝ − s²S_xx = (1/n) Σ (eᵢ² − s²)xᵢxᵢ' →p 0`
  (`eq_2_7_1`), so every element of `cₙ = (1/n) Σ (eᵢ² − s²)ψᵢ` (2.7.2) converges to `0`
  (`eq_2_7_2`);
* Example 2.7 and Review Question 2.7.1: the counts of unique nonconstant elements of `xᵢxᵢ'`,
  `m = 9` for the Cobb–Douglas regressors `(1, log Q, log(p₁/p₃), log(p₂/p₃))` and `m = 8` for
  `(1, q, q², p)`, computed on the exponent vectors of the monomials (`example_2_7`,
  `review_2_7_1`).

White's Proposition 2.6 (`nR² →d χ²(m)`), which the book cites without stating its moment
condition (c), is not formalised: see the source map and corrections.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, (2.7.1), p. 131: under Assumptions 2.1–2.7, `Ŝ − s²S_xx →p S − σ²Σ_xx = 0`. -/
theorem eq_2_7_1 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2) :
    PlimMat P (fun n ω => sHat y x (olsB y x) n ω - sHom y x n ω) 0 := by
  have h1 := (eq_2_5_4 h h5 h26).1
  have h2 := (homo_plim_sHom h h27).2
  rw [← eq_2_6_4 (h.meas_x 0) h5.g_sq h27] at h2
  intro a b
  have := cmt_plim_add (h1 a b) (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ))
    (h2 a b) (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [mul_neg, mul_one, add_neg_cancel] at this
  refine this.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [sub_eq_add_neg]

/-- Hayashi, (2.7.2), p. 131: every element `(1/n) Σ (eᵢ² − s²)xᵢₐxᵢᵦ` of `cₙ` converges to `0`
in probability under Assumptions 2.1–2.7. -/
theorem eq_2_7_2 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2)
    (a b : k) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      ((y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2 - olsS2L y x n ω) * (x t ω a * x t ω b))
      atTop (fun _ => 0) := by
  refine (eq_2_7_1 h h5 h26 h27 a b).congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [Matrix.sub_apply, sHat, sHom, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    setup_sxx_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The number of unique nonconstant elements of `xx'` when the regressors are the monomials
with exponent vectors `e₀, …` (`e₀ = 0` the constant): the distinct sums `eᵢ + eⱼ`, `i ≤ j`,
other than `0`. -/
def whiteM {r d : ℕ} (e : Fin r → Fin d → ℕ) : ℕ :=
  ((((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≤ ij.2).image
    fun ij => e ij.1 + e ij.2).erase 0).card

/-- Hayashi, **Example 2.7** (p. 132): for the Cobb–Douglas regressors
`(1, log Q, log(p₁/p₃), log(p₂/p₃))` the dimension of `ψᵢ` is `m = 9`. -/
theorem example_2_7 :
    whiteM (r := 4) (d := 3) ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 9 := by
  decide

/-- Hayashi, **Review Question 2.7.1** (p. 133): for `xᵢ = (1, qᵢ, qᵢ², pᵢ)'` there are `8`
unique nonconstant elements in `xᵢxᵢ'` (`qᵢ·qᵢ = 1·qᵢ²`). -/
theorem review_2_7_1 : whiteM (r := 4) (d := 2) ![![0, 0], ![1, 0], ![2, 0], ![0, 1]] = 8 := by
  decide

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Least squares projection

Hayashi, *Econometrics* (2000), §2.9, pp. 137–141, with Analytical Exercise 8 and Review
Questions 2.9.1 and 2.9.3.

Proved:
* Review Question 2.9.1: the forecast error `η = y − E(y | x)` is orthogonal to every
  square-integrable function `φ(x)` (`review_2_9_1`);
* **Proposition 2.7**: `E(y | x)` is the best predictor of `y`, minimising the mean squared
  error over all square-integrable `f(x)` ((2.9.1)–(2.9.4), `prop_2_7`);
* **Proposition 2.8**: the least squares projection `x'β*`, with `β*` satisfying the
  orthogonality condition (2.9.5), is the best linear predictor (`prop_2_8`); with `E(xx')`
  nonsingular, (2.9.5) is equivalent to (2.9.6) `β* = E(xx')⁻¹E(xy)` (`eq_2_9_6`);
* p. 140: under ergodic stationarity and the rank condition OLS is consistent for the projection
  coefficients `β*` whatever the relation between `y` and `x` (`proj_ols_consistent`);
* Analytical Exercise 8, (2.9.7): with a constant, the projection coefficients are
  `γ = Var(x̃)⁻¹Cov(x̃, y)` and `μ = E(y) − γ'E(x̃)`, as Ljungqvist–Sargent's Theorem B.1.1 in
  affine form (`exercise_2_8`);
* Review Question 2.9.3: a linear conditional expectation `E(y | x̃) = μ + γ'x̃` satisfies the
  orthogonality conditions of the projection on `(1, x̃)`, so it is that projection
  (`review_2_9_3`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 2.9.1** (p. 140): the forecast error `η = y − E(y | x)` of the
minimum mean square error forecast is orthogonal to any square-integrable function `φ(x)` of
`x`: `E[ηφ(x)] = 0` (Law of Total Expectations). Here `φ(x)` is any `σ(x)`-measurable
square-integrable variable. -/
theorem review_2_9_1 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[MeasurableSpace.comap X inferInstance] φ) (hφ2 : MemLp φ 2 P) :
    ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X inferInstance] ω) * φ ω ∂P = 0 := by
  have hm : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hc : MemLp (P[Y | MeasurableSpace.comap X inferInstance]) 2 P := hY.condExp one_le_two
  have hYφ : Integrable (φ * Y) P := by
    have := hφ2.integrable_mul hY
    exact this
  have h1 := condExp_mul_of_stronglyMeasurable_left hφ hYφ (hY.integrable one_le_two)
  have h2 : ∫ ω, Y ω * φ ω ∂P = ∫ ω, P[Y | MeasurableSpace.comap X inferInstance] ω * φ ω ∂P := by
    rw [← integral_condExp hm]
    have h3 : ∫ ω, P[fun ω => Y ω * φ ω | MeasurableSpace.comap X inferInstance] ω ∂P =
        ∫ ω, (φ * P[Y | MeasurableSpace.comap X inferInstance]) ω ∂P := by
      refine integral_congr_ae ?_
      have he : (fun ω => Y ω * φ ω) = φ * Y := by
        funext ω
        simp [mul_comm]
      rw [he]
      exact h1
    rw [h3]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])
  have i1 : Integrable (fun ω => Y ω * φ ω) P := hY.integrable_mul hφ2
  have i2 : Integrable (fun ω => P[Y | MeasurableSpace.comap X inferInstance] ω * φ ω) P :=
    hc.integrable_mul hφ2
  simp_rw [sub_mul]
  rw [integral_sub i1 i2, h2, sub_self]

/-- Hayashi, **Proposition 2.7** (p. 138): `E(y | x)` is the best predictor of `y`: for every
`f` with `f(x)` square integrable, `E[(y − E(y | x))²] ≤ E[(y − f(x))²]` ((2.9.4)). -/
theorem prop_2_7 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {X : Ω → E}
    (hX : Measurable X) {Y : Ω → ℝ} (hY : MemLp Y 2 P) {f : E → ℝ} (hf : Measurable f)
    (hfX : MemLp (fun ω => f (X ω)) 2 P) :
    ∫ ω, (Y ω - P[Y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂P ≤
      ∫ ω, (Y ω - f (X ω)) ^ 2 ∂P := by
  set c := P[Y | MeasurableSpace.comap X inferInstance]
  have hc : MemLp c 2 P := hY.condExp one_le_two
  have hg : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω => c ω - f (X ω)) :=
    stronglyMeasurable_condExp.sub (hf.comp (comap_measurable X)).stronglyMeasurable
  have hg2 : MemLp (fun ω => c ω - f (X ω)) 2 P := hc.sub hfX
  have horth := review_2_9_1 hX hY hg hg2
  have hu : MemLp (fun ω => Y ω - c ω) 2 P := hY.sub hc
  -- (2.9.2)–(2.9.3)
  have hexp : (fun ω => (Y ω - f (X ω)) ^ 2) = fun ω => (Y ω - c ω) ^ 2 +
      2 * ((Y ω - c ω) * (c ω - f (X ω))) + (c ω - f (X ω)) ^ 2 := by
    funext ω
    ring
  have i1 : Integrable (fun ω => (Y ω - c ω) ^ 2) P := hu.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((Y ω - c ω) * (c ω - f (X ω)))) P :=
    (hu.integrable_mul hg2).const_mul 2
  have i3 : Integrable (fun ω => (c ω - f (X ω)) ^ 2) P := hg2.integrable_sq
  have i12 : Integrable (fun ω => (Y ω - c ω) ^ 2 + 2 * ((Y ω - c ω) * (c ω - f (X ω)))) P :=
    i1.add i2
  rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul, horth, mul_zero,
    add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _)

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [DecidableEq k] in
/-- `x'd` is square integrable when `x` is. -/
theorem proj_memLp_inner {x : Ω → EuclideanSpace ℝ k} (hx : MemLp x 2 P)
    (d : EuclideanSpace ℝ k) : MemLp (fun ω => inner ℝ (x ω) d) 2 P := by
  have h := memLp_finsetSum' (μ := P) (p := 2) Finset.univ
    (f := fun a ω => d a * x ω a) fun a _ => (lln_memLp_two_coord hx a).const_mul _
  convert h using 1
  funext ω
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_apply]

omit [DecidableEq k] in
/-- Hayashi, **Proposition 2.8** (p. 139): if `β*` satisfies the orthogonality condition
(2.9.5) `E[x(y − x'β*)] = 0`, the least squares projection `x'β*` is the best linear predictor:
`E[(y − x'β*)²] ≤ E[(y − x'β̃)²]` for every `β̃`. -/
theorem prop_2_8 {y : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} (hy : MemLp y 2 P)
    (hx : MemLp x 2 P) {βs : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = 0) (βt : EuclideanSpace ℝ k) :
    ∫ ω, (y ω - inner ℝ (x ω) βs) ^ 2 ∂P ≤ ∫ ω, (y ω - inner ℝ (x ω) βt) ^ 2 ∂P := by
  set d := βs - βt
  have hu : MemLp (fun ω => y ω - inner ℝ (x ω) βs) 2 P := hy.sub (proj_memLp_inner hx βs)
  have hw : MemLp (fun ω => inner ℝ (x ω) d) 2 P := proj_memLp_inner hx d
  have hcross : ∫ ω, (y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d ∂P = 0 := by
    have he : (fun ω => (y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d) =
        fun ω => ∑ a, d a * (x ω a * (y ω - inner ℝ (x ω) βs)) := by
      funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hi : ∀ a ∈ Finset.univ, Integrable
        (fun ω => d a * (x ω a * (y ω - inner ℝ (x ω) βs))) P := fun a _ =>
      ((lln_memLp_two_coord hx a).integrable_mul hu).const_mul _
    rw [he, integral_finsetSum _ hi]
    exact Finset.sum_eq_zero fun a _ => by rw [integral_const_mul, horth a, mul_zero]
  have hexp : (fun ω => (y ω - inner ℝ (x ω) βt) ^ 2) = fun ω => (y ω - inner ℝ (x ω) βs) ^ 2 +
      2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d) + inner ℝ (x ω) d ^ 2 := by
    funext ω
    simp only [d, inner_sub_right]
    ring
  have i1 : Integrable (fun ω => (y ω - inner ℝ (x ω) βs) ^ 2) P := hu.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d)) P :=
    (hu.integrable_mul hw).const_mul 2
  have i3 : Integrable (fun ω => inner ℝ (x ω) d ^ 2) P := hw.integrable_sq
  have i12 : Integrable (fun ω => (y ω - inner ℝ (x ω) βs) ^ 2 +
      2 * ((y ω - inner ℝ (x ω) βs) * inner ℝ (x ω) d)) P := i1.add i2
  rw [hexp, integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross,
    mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _)

/-- Hayashi, (2.9.5)–(2.9.6), p. 139: with `E(xx')` nonsingular, the orthogonality condition
`E[x(y − x'β*)] = 0` holds if and only if `β* = E(xx')⁻¹E(x·y)`. -/
theorem eq_2_9_6 {y : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} (hy : MemLp y 2 P)
    (hx : MemLp x 2 P)
    (hM : (Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P).det ≠ 0) (βs : EuclideanSpace ℝ k) :
    (∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = 0) ↔
      βs = mulVecE (Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P)⁻¹
        (WithLp.toLp 2 fun a => ∫ ω, x ω a * y ω ∂P) := by
  set M : Matrix k k ℝ := Matrix.of fun a b => ∫ ω, x ω a * x ω b ∂P
  set c : k → ℝ := fun a => ∫ ω, x ω a * y ω ∂P
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have key : ∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) βs) ∂P = c a - (M *ᵥ βs.ofLp) a := by
    intro a
    have hxa := lln_memLp_two_coord hx a
    have he : (fun ω => x ω a * (y ω - inner ℝ (x ω) βs)) =
        fun ω => x ω a * y ω - ∑ b, βs b * (x ω a * x ω b) := by
      funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, mul_sub,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have i1 : Integrable (fun ω => x ω a * y ω) P := hxa.integrable_mul hy
    have i2 : ∀ b ∈ Finset.univ, Integrable (fun ω => βs b * (x ω a * x ω b)) P := fun b _ =>
      (hxa.integrable_mul (lln_memLp_two_coord hx b)).const_mul _
    rw [he, integral_sub i1 (integrable_finsetSum _ i2), integral_finsetSum _ i2]
    simp only [integral_const_mul, Matrix.mulVec, dotProduct, M, Matrix.of_apply, c]
    congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  simp_rw [key, sub_eq_zero]
  constructor
  · intro h
    have hv : M *ᵥ βs.ofLp = c := funext fun a => (h a).symm
    ext a
    simp only [mulVecE, PiLp.toLp_apply]
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMu, Matrix.one_mulVec]
  · intro h a
    rw [h]
    simp only [mulVecE, WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]

/-- Hayashi, p. 140: under ergodic stationarity of `{yᵢ, xᵢ}` (Assumption 2.2), finite second
moments and `E(xᵢxᵢ')` nonsingular (Assumption 2.4), the OLS estimator is consistent for the
least squares projection coefficients `β*` (defined by the orthogonality condition (2.9.5)),
whatever the relation between `yᵢ` and `xᵢ`. -/
theorem proj_ols_consistent [IsProbabilityMeasure P] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (hst : IsStrictlyStationary P (fun t ω => (y t ω, x t ω)))
    (herg : IsErgodicProc P (fun t ω => (y t ω, x t ω))) (hx2 : MemLp (x 0) 2 P)
    (hy2 : MemLp (y 0) 2 P) (hrank : (sigmaXX P x).det ≠ 0) {βs : EuclideanSpace ℝ k}
    (horth : ∀ a, ∫ ω, x 0 ω a * (y 0 ω - inner ℝ (x 0 ω) βs) ∂P = 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => βs) := by
  have hu : MemLp (fun ω => y 0 ω - inner ℝ (x 0 ω) βs) 2 P := hy2.sub (proj_memLp_inner hx2 βs)
  have hg : Integrable (olsG y x βs 0) P := by
    have h : MemLp (fun ω => (y 0 ω - inner ℝ (x 0 ω) βs) • x 0 ω) 1 P := hu.smul hx2
    exact memLp_one_iff_integrable.1 h
  have hw : ∀ t, Measurable fun ω => (y t ω, x t ω) := fun t => (hy t).prodMk (hx t)
  refine prop_2_1_a ⟨hy, hx, hst, herg, hx2, hg, fun t a => ?_, hrank⟩
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a * (w.1 - inner ℝ w.2 βs) :=
    ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have hid := ((stat_identDistrib hw hst t).comp hf).integral_eq
  simp only [Function.comp_def] at hid
  simp only [olsErr]
  rw [hid]
  exact horth a

/-- Hayashi, **Analytical Exercise 8** (p. 171) and (2.9.7) (p. 140): with a constant among the
regressors, `x = (1, x̃')'`, the least squares projection `μ + γ'x̃` of `y` is characterised by
`γ' = Cov(y, x̃)Var(x̃)⁻¹` and `μ = E(y) − γ'E(x̃)` (Ljungqvist–Sargent's Theorem B.1.1, proved in
`LSLinearProjections`, in its affine form with a scalar `y`). -/
theorem exercise_2_8 [IsProbabilityMeasure P] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {y : Ω → ℝ} {xt : Ω → κ → ℝ} (hy : MemLp y 2 P) (hx : ∀ j, MemLp (fun ω => xt ω j) 2 P)
    (hS : IsUnit (LS.LinearProjections.lp_cov P xt xt)) (A : Matrix Unit κ ℝ) (a0 : Unit → ℝ) :
    LS.LinearProjections.lp_IsLinearProjection P (fun ω _ => y ω) xt A a0 ↔
      A = LS.LinearProjections.lp_coef P (fun ω _ => y ω) xt ∧
        a0 = LS.LinearProjections.lp_mean P (fun ω _ => y ω) -
          LS.LinearProjections.lp_coef P (fun ω _ => y ω) xt *ᵥ LS.LinearProjections.lp_mean P xt :=
  LS.LinearProjections.theorem_B_1_1 (fun _ => hy) hx hS A a0

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.3** (p. 141): if `E(y | x̃) = μ + γ'x̃`, then `μ + γ'x̃`
satisfies the orthogonality conditions (2.9.5) of the projection on `(1, x̃)`:
`E(y − μ − γ'x̃) = 0` and `E[x̃(y − μ − γ'x̃)] = 0`; so `Ê*(y | 1, x̃) = E(y | x̃)`
(Proposition 2.8 and (2.9.6)). -/
theorem review_2_9_3 [IsProbabilityMeasure P] {xt : Ω → EuclideanSpace ℝ k} (hxm : Measurable xt)
    (hx : MemLp xt 2 P) {y : Ω → ℝ} (hy : MemLp y 2 P) {μ : ℝ} {γ : EuclideanSpace ℝ k}
    (hlin : P[y | MeasurableSpace.comap xt inferInstance] =ᵐ[P]
      fun ω => μ + inner ℝ (xt ω) γ) :
    ∫ ω, (y ω - (μ + inner ℝ (xt ω) γ)) ∂P = 0 ∧
      ∀ a, ∫ ω, xt ω a * (y ω - (μ + inner ℝ (xt ω) γ)) ∂P = 0 := by
  have he : (fun ω => y ω - (μ + inner ℝ (xt ω) γ)) =ᵐ[P]
      fun ω => y ω - P[y | MeasurableSpace.comap xt inferInstance] ω := by
    filter_upwards [hlin] with ω hω
    rw [hω]
  refine ⟨?_, fun a => ?_⟩
  · have h := review_2_9_1 hxm hy (φ := fun _ => (1 : ℝ)) stronglyMeasurable_const
      (memLp_const 1)
    rw [integral_congr_ae he]
    simpa using h
  · have hφ : StronglyMeasurable[MeasurableSpace.comap xt inferInstance] fun ω => xt ω a :=
      ((covstat_measurable_coord a).comp (comap_measurable xt)).stronglyMeasurable
    have h := review_2_9_1 hxm hy hφ (lln_memLp_two_coord hx a)
    have he2 : (fun ω => xt ω a * (y ω - (μ + inner ℝ (xt ω) γ))) =ᵐ[P]
        fun ω => (y ω - P[y | MeasurableSpace.comap xt inferInstance] ω) * xt ω a := by
      filter_upwards [he] with ω hω
      rw [hω]
      ring
    rw [integral_congr_ae he2, h]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Example 2.4: a white noise process that is not strictly stationary

Hayashi, *Econometrics* (2000), Example 2.4 (p. 101), Review Question 2.2.2 (p. 108) and Review
Question 2.9.2 (p. 141). `w` is uniform on `(0, 2π)` and `zᵢ = cos(iw)`, `i = 1, 2, …` (here
`ex24Z i = z_{i+1}`).

Proved:
* `E(zᵢ) = 0`, `Var(zᵢ) = 1/2`, `Cov(zᵢ, zⱼ) = 0` for `i ≠ j` (`ex24_mean`, `ex24_cross`), so
  `{zᵢ}` is white noise (`example_2_4_whiteNoise`);
* `{zᵢ}` is not strictly stationary (`example_2_4_not_stationary`): `z₂ = 2z₁² − 1` always, but
  `z₃ = 2z₂² − 1` fails with positive probability;
* Review Question 2.2.2: `E(z₂ | z₁) = z₂ = 2z₁² − 1 ≠ 0`, so `{zᵢ}` is not an m.d.s.
  (`review_2_2_2`);
* Review Question 2.9.2: for any white noise the zero coefficients satisfy the orthogonality
  conditions (2.9.5) of the projection on `(1, εᵢ₋₁, …, εᵢ₋ₘ)` (`review_2_9_2`), but for the
  process of Example 2.4, `E(z₂ | z₁) ≠ 0` (`review_2_9_2_example`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.ErgodicStationary
open scoped ENNReal

/-- Hayashi, Example 2.4: the uniform distribution on `(0, 2π]`. -/
noncomputable def ex24P : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Hayashi, Example 2.4: `ex24Z i w = z_{i+1} = cos((i + 1)w)`. -/
noncomputable def ex24Z : ℕ → ℝ → ℝ := fun i w => Real.cos (((i : ℝ) + 1) * w)

/-- `ex24P` is a probability measure. -/
theorem ex24_prob : IsProbabilityMeasure ex24P := by
  constructor
  rw [ex24P, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- Expectations under `ex24P` are averages over `(0, 2π]`. -/
theorem ex24_integral (f : ℝ → ℝ) :
    ∫ w, f w ∂ex24P = (2 * Real.pi)⁻¹ * ∫ w in (0 : ℝ)..2 * Real.pi, f w := by
  rw [ex24P, integral_smul_measure, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- `∫₀^{2π} cos(mw) dw = 0` for every integer `m ≠ 0`. -/
theorem ex24_cos_int {m : ℤ} (hm : m ≠ 0) :
    ∫ w in (0 : ℝ)..2 * Real.pi, Real.cos ((m : ℝ) * w) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm', integral_cos, mul_zero,
    Real.sin_zero, sub_zero]
  have : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [this, Real.sin_int_mul_pi, smul_zero]

/-- `E cos(mw) = 0` for every integer `m ≠ 0`. -/
theorem ex24_cos_mean {m : ℤ} (hm : m ≠ 0) : ∫ w, Real.cos ((m : ℝ) * w) ∂ex24P = 0 := by
  rw [ex24_integral, ex24_cos_int hm, mul_zero]

/-- Hayashi, Example 2.4: `E(zᵢ) = 0`. -/
theorem ex24_mean (i : ℕ) : ∫ w, ex24Z i w ∂ex24P = 0 := by
  have h := ex24_cos_mean (m := (i : ℤ) + 1) (by omega)
  simpa [ex24Z] using h

/-- Hayashi, Example 2.4: `E(zᵢzⱼ) = 1/2` if `i = j` and `0` otherwise. -/
theorem ex24_cross (i j : ℕ) :
    ∫ w, ex24Z i w * ex24Z j w ∂ex24P = if i = j then 1 / 2 else 0 := by
  have hpt : ∀ w, ex24Z i w * ex24Z j w =
      (Real.cos (((i : ℤ) - j : ℤ) * w) + Real.cos (((i : ℤ) + j + 2 : ℤ) * w)) / 2 := by
    intro w
    have h1 := Real.cos_sub (((i : ℝ) + 1) * w) (((j : ℝ) + 1) * w)
    have h2 := Real.cos_add (((i : ℝ) + 1) * w) (((j : ℝ) + 1) * w)
    have e1 : ((i : ℤ) - j : ℤ) * w = ((i : ℝ) + 1) * w - ((j : ℝ) + 1) * w := by
      push_cast; ring
    have e2 : ((i : ℤ) + j + 2 : ℤ) * w = ((i : ℝ) + 1) * w + ((j : ℝ) + 1) * w := by
      push_cast; ring
    rw [e1, e2, h1, h2, ex24Z, ex24Z]
    ring
  have hc : ∀ m : ℤ, IntervalIntegrable (fun w => Real.cos ((m : ℝ) * w)) volume 0
      (2 * Real.pi) := fun m => (Real.continuous_cos.comp (continuous_const.mul
        continuous_id)).intervalIntegrable _ _
  have h2 : ((i : ℤ) + j + 2 : ℤ) ≠ 0 := by omega
  rw [ex24_integral]
  simp only [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hc _) (hc _),
    ex24_cos_int h2, add_zero]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, ite_true]
    field_simp
  · have h1 : ((i : ℤ) - j : ℤ) ≠ 0 := by omega
    rw [ex24_cos_int h1]
    simp [hij]

/-- `zᵢ` is measurable. -/
theorem ex24_measurable (i : ℕ) : Measurable (ex24Z i) :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable

/-- `zᵢ` is bounded, hence square integrable. -/
theorem ex24_memLp (i : ℕ) : MemLp (ex24Z i) 2 ex24P := by
  have := ex24_prob
  refine MemLp.of_bound (ex24_measurable i).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Hayashi, **Example 2.4** (p. 101): `{zᵢ}` is white noise: covariance stationary with
`E(zᵢ) = 0`, `Var(zᵢ) = 1/2` and `Cov(zᵢ, zⱼ) = 0` for `i ≠ j`. -/
theorem example_2_4_whiteNoise : IsWhiteNoise ex24P ex24Z := by
  have := ex24_prob
  have hcov : ∀ i j, cov[ex24Z i, ex24Z j; ex24P] = if i = j then 1 / 2 else 0 := fun i j => by
    rw [covariance_eq_sub (ex24_memLp i) (ex24_memLp j), ex24_mean, ex24_mean, mul_zero,
      sub_zero]
    exact ex24_cross i j
  refine ⟨⟨ex24_memLp, fun t => by rw [ex24_mean, ex24_mean], fun t j => ?_⟩, ex24_mean,
    fun j hj => ?_⟩
  · rw [hcov, hcov]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  · rw [autocov, hcov]
    simp [hj]

/-- `z₂ = 2z₁² − 1` (double angle), here `ex24Z 1 = 2 (ex24Z 0)² − 1`. -/
theorem ex24_double (i : ℕ) (w : ℝ) :
    Real.cos (2 * (((i : ℝ) + 1) * w)) = 2 * ex24Z i w ^ 2 - 1 := by
  rw [Real.cos_two_mul, ex24Z]

/-- Hayashi, **Example 2.4** (p. 101): `{zᵢ}` "is not even strictly stationary". -/
theorem example_2_4_not_stationary : ¬ IsStrictlyStationary ex24P ex24Z := by
  have := ex24_prob
  intro hst
  have hpair := stat_map_pair ex24_measurable hst 1 0 1
  set A : Set (ℝ × ℝ) := {q | q.2 = 2 * q.1 ^ 2 - 1}
  have hA : MeasurableSet A :=
    measurableSet_eq_fun measurable_snd (measurable_const.mul (measurable_fst.pow_const 2)
      |>.sub measurable_const)
  have hm : ∀ j k, Measurable fun w => (ex24Z j w, ex24Z k w) := fun j k =>
    (ex24_measurable j).prodMk (ex24_measurable k)
  have h1 : ex24P.map (fun w => (ex24Z 0 w, ex24Z 1 w)) A = 1 := by
    rw [Measure.map_apply (hm 0 1) hA]
    have : (fun w => (ex24Z 0 w, ex24Z 1 w)) ⁻¹' A = Set.univ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Set.mem_univ, iff_true]
      rw [← ex24_double 0 w, ex24Z]
      congr 1
      push_cast
      ring
    rw [this, measure_univ]
  rw [← hpair] at h1
  rw [Measure.map_apply (hm _ _) hA] at h1
  -- the event `cos 3w ≠ cos 4w` has positive probability
  set U : Set ℝ := Set.Ioo 0 (2 * Real.pi) ∩ {w | Real.cos (3 * w) ≠ Real.cos (4 * w)}
  have hUo : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)) (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)))
  have hUne : (Real.pi / 2) ∈ U := by
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, Real.cos_two_pi]
    norm_num
  have hUpos : 0 < ex24P U := by
    rw [ex24P, Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) ?_
    rw [Measure.restrict_apply hUo.measurableSet]
    have hsub : U ⊆ U ∩ Set.Ioc 0 (2 * Real.pi) := fun w hw =>
      ⟨hw, hw.1.1, hw.1.2.le⟩
    exact ((hUo.measure_pos volume ⟨_, hUne⟩).trans_le (measure_mono hsub)).ne'
  have hdisj : U ⊆ ((fun w => (ex24Z (1 + 0) w, ex24Z (1 + 1) w)) ⁻¹' A)ᶜ := by
    intro w hw hA'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A] at hA'
    apply hw.2
    have e3 : ex24Z (1 + 1) w = Real.cos (3 * w) := by
      simp only [ex24Z]
      congr 1
      push_cast
      ring
    have e4 : 2 * ex24Z (1 + 0) w ^ 2 - 1 = Real.cos (4 * w) := by
      rw [← ex24_double, show (4 : ℝ) * w = 2 * ((((1 + 0 : ℕ) : ℝ) + 1) * w) by push_cast; ring]
    rw [← e3, hA', e4]
  have hcompl : ex24P ((fun w => (ex24Z (1 + 0) w, ex24Z (1 + 1) w)) ⁻¹' A)ᶜ = 0 := by
    rw [measure_compl ((hm _ _) hA) (measure_ne_top _ _), h1, measure_univ, tsub_self]
  exact hUpos.ne' (measure_mono_null hdisj hcompl)

/-- `z₂` is not almost surely `0` (`E(z₂²) = 1/2`). -/
theorem ex24_ne_zero : ¬ (ex24Z 1 =ᵐ[ex24P] 0) := by
  intro h0
  have h2 : ∫ w, ex24Z 1 w * ex24Z 1 w ∂ex24P = 0 := by
    have h3 : (fun w => ex24Z 1 w * ex24Z 1 w) =ᵐ[ex24P] fun _ => 0 :=
      h0.mono fun w hw => by
        simp only [Pi.zero_apply] at hw
        simp only [hw, mul_zero]
    rw [integral_congr_ae h3, integral_zero]
  rw [ex24_cross 1 1] at h2
  norm_num at h2

/-- Hayashi, **Review Question 2.2.2** (p. 108): for the white noise of Example 2.4,
`E(z₂ | z₁) = z₂ = 2z₁² − 1` ("you should be able to forecast the future exactly if you know
the value of `z₁`"), so `{zᵢ}` is not a martingale difference sequence (with respect to its own
past). -/
theorem review_2_2_2 :
    ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] =ᵐ[ex24P] ex24Z 1 ∧
      ¬ IsMDS ex24P (pastFiltration ex24Z ex24_measurable) ex24Z := by
  have := ex24_prob
  have hz1 : ex24Z 1 = fun w => 2 * ex24Z 0 w ^ 2 - 1 := by
    funext w
    rw [← ex24_double 0 w, ex24Z]
    congr 1
    push_cast
    ring
  have hm : StronglyMeasurable[pastFiltration ex24Z ex24_measurable 1] (ex24Z 1) := by
    have h0m : Measurable[pastFiltration ex24Z ex24_measurable 1] (ex24Z 0) :=
      mds_measurable_pastFiltration ex24_measurable 0
    rw [hz1]
    exact (((h0m.pow_const 2).const_mul 2).sub_const 1).stronglyMeasurable
  have hce : ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] = ex24Z 1 :=
    condExp_of_stronglyMeasurable ((pastFiltration ex24Z ex24_measurable).le 1) hm
      ((ex24_memLp 1).integrable one_le_two)
  refine ⟨by rw [hce], fun hmds => ?_⟩
  have h0 := hmds.2.2 1
  rw [hce] at h0
  exact ex24_ne_zero h0

/-- Hayashi, **Review Question 2.9.2** (p. 141): for white noise `{εᵢ}` the least squares
projection of `εᵢ` on `(1, εᵢ₋₁, …, εᵢ₋ₘ)` has all coefficients zero — the zero coefficients
satisfy the orthogonality conditions (2.9.5): `E(εᵢ) = 0` and `E(εᵢ₋ⱼεᵢ) = 0` for `1 ≤ j`. -/
theorem review_2_9_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (h : IsWhiteNoise P ε) (i j : ℕ) (hj : 0 < j) :
    ∫ ω, ε i ω ∂P = 0 ∧ ∫ ω, ε i ω * ε (i + j) ω ∂P = 0 := by
  refine ⟨h.2.1 i, ?_⟩
  have h1 := h.1.2.2 i j
  have h2 := h.2.2 j hj.ne'
  rw [autocov] at h2
  rw [h2, covariance_eq_sub (h.1.1 _) (h.1.1 _), h.2.1, h.2.1, mul_zero, sub_zero] at h1
  rw [← h1]
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- Hayashi, **Review Question 2.9.2** (p. 141), the last part: `E(εᵢ | εᵢ₋₁, …) = 0` need not
hold for white noise — for Example 2.4, `E*(z₂ | 1, z₁) = 0` (`review_2_9_2`) while
`E(z₂ | z₁) = z₂ ≠ 0`. -/
theorem review_2_9_2_example :
    ¬ (ex24P[ex24Z 1 | pastFiltration ex24Z ex24_measurable 1] =ᵐ[ex24P] 0) := by
  intro h
  exact ex24_ne_zero (review_2_2_2.1.symm.trans h)

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Testing for serial correlation

Hayashi, *Econometrics* (2000), §2.10, pp. 141–149, with Analytical Exercise 9 and Review
Questions 2.10.2–2.10.3.

The process `{εₜ}` is a strictly stationary, ergodic martingale difference sequence (with
respect to a filtration `ℱ`, `εₜ` being `ℱ (t+1)`-measurable) with own conditional
homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`, as in Proposition 2.9 under the additional ergodicity
condition of Analytical Exercise 9. The population mean `0` is used in the sample
autocovariances (the book allows a known mean to replace the sample mean, p. 142):
`γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} εₜεₜ₋ⱼ` and `ρ̂ⱼ = γ̂ⱼ/γ̂₀` ((2.10.1)–(2.10.2), observations
`ε₀, …, εₙ₋₁`).

Proved (all for `p = 1`, the case of Analytical Exercise 9):
* (a) `gₜ = εₜεₜ₋₁` is a martingale difference sequence (`exercise_2_9_a`);
* (b) `E(gₜ²) = σ⁴` (`exercise_2_9_b`);
* (c) `√n γ̂₁ →d N(0, σ⁴)` (`exercise_2_9_c`);
* (d) `√n ρ̂₁ →d N(0, 1)` (`exercise_2_9_d`), i.e. Proposition 2.9 and (2.10.3) for `p = 1`;
* the Box–Pierce `Q = nρ̂₁² →d χ²(1)` ((2.10.4), `eq_2_10_4`) and Ljung–Box
  `Q = n(n + 2)ρ̂₁²/(n − 1) →d χ²(1)` ((2.10.5), `eq_2_10_5`);
* Review Question 2.10.2: for any `p`, if `√n ρ̂ →d` some limit, the difference between the
  Ljung–Box and Box–Pierce statistics converges to `0` in probability (`review_2_10_2`);
* Review Question 2.10.3: if `γ̃₀, γ̂₀ →p σ² > 0`, `√n γ̃ⱼ` converges in distribution and
  `√n γ̃ⱼ − √n γ̂ⱼ →p 0`, then `√n ρ̃ⱼ − √n ρ̂ⱼ →p 0` (`review_2_10_3`).

No fourth moment is assumed: as in the book, `E(gₜ²) = σ⁴ < ∞` is derived from conditional
homoskedasticity alone, by truncation (`serial_integral_mul_condExp`, `serial_sq_mul_sq`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, (2.10.1), p. 142, with the known mean `0`: `γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} εₜεₜ₋ⱼ`. -/
noncomputable def gammaHat (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), ε (s + j) ω * ε s ω

/-- Hayashi, (2.10.2), p. 142: `ρ̂ⱼ = γ̂ⱼ/γ̂₀`. -/
noncomputable def rhoHat (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  gammaHat ε j n ω / gammaHat ε 0 n ω

/-- The hypotheses of Proposition 2.9 with ergodicity (Analytical Exercise 9): `ε` is a
stationary ergodic m.d.s. with `E(εₜ² | ℱ t) = σ² > 0`. No fourth moment is assumed: the finite
second moments of the products `εₜεₛ` follow from conditional homoskedasticity
(`serial_memLp_mul`). -/
structure SerialHyp (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → ℝ) (σ2 : ℝ) : Prop where
  /-- `ε` is a martingale difference sequence. -/
  mds : IsMDS P ℱ ε
  /-- Strict stationarity. -/
  stationary : IsStrictlyStationary P ε
  /-- Ergodicity. -/
  ergodic : IsErgodicProc P ε
  /-- Own conditional homoskedasticity. -/
  homosk : ∀ t, P[fun ω => ε t ω ^ 2 | ℱ t] =ᵐ[P] fun _ => σ2
  /-- `σ² > 0`. -/
  pos : 0 < σ2

variable {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- The truncation argument behind Hayashi's moment computations under conditional
homoskedasticity (Analytical Exercise 9 (b), (2.B.2)): if `Y ≥ 0` is `m`-measurable and integrable
and `Z ≥ 0` is integrable with `E(Z | m) = c`, then `YZ` is integrable and `E(YZ) = c·E(Y)`. No
moment of the product is assumed: truncate `Y` at `N` (`E(min(Y, N)·Z) = c·E(min(Y, N))`) and let
`N → ∞` (monotone convergence). -/
theorem serial_integral_mul_condExp [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y Z : Ω → ℝ} {c : ℝ} (hY0 : ∀ ω, 0 ≤ Y ω) (hYm : StronglyMeasurable[m] Y)
    (hYi : Integrable Y P) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    (hZ : P[Z | m] =ᵐ[P] fun _ => c) :
    Integrable (fun ω => Y ω * Z ω) P ∧ ∫ ω, Y ω * Z ω ∂P = c * ∫ ω, Y ω ∂P := by
  set Yn : ℕ → Ω → ℝ := fun N ω => min (Y ω) N with hYn
  have hYnm : ∀ N, StronglyMeasurable[m] (Yn N) := fun N =>
    hYm.inf stronglyMeasurable_const
  have hYn0 : ∀ N ω, 0 ≤ Yn N ω := fun N ω => le_min (hY0 ω) (Nat.cast_nonneg N)
  have hYnb : ∀ N ω, ‖Yn N ω‖ ≤ N := fun N ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hYn0 N ω)]
    exact min_le_right _ _
  have hint : ∀ N, Integrable (fun ω => Yn N ω * Z ω) P := fun N =>
    hZi.bdd_mul ((hYnm N).mono hm).aestronglyMeasurable (ae_of_all _ (hYnb N))
  have hYni : ∀ N, Integrable (Yn N) P := fun N =>
    (integrable_const (N : ℝ)).mono' ((hYnm N).mono hm).aestronglyMeasurable
      (ae_of_all _ (hYnb N))
  have heq : ∀ N, ∫ ω, Yn N ω * Z ω ∂P = c * ∫ ω, Yn N ω ∂P := fun N => by
    have h1 := condExp_mul_of_stronglyMeasurable_left (hYnm N) (hint N) hZi
    have h2 : ∫ ω, Yn N ω * Z ω ∂P = ∫ ω, (P[Yn N * Z | m]) ω ∂P :=
      (integral_condExp hm).symm
    rw [h2, integral_congr_ae h1, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with ω hω
    simp only [Pi.mul_apply, hω]
    ring
  have hmono : ∀ ω, Monotone fun N => Yn N ω := fun ω N M hNM =>
    min_le_min le_rfl (Nat.cast_le.2 hNM)
  have htend : ∀ ω, Tendsto (fun N => Yn N ω) atTop (𝓝 (Y ω)) := fun ω => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈Y ω⌉₊] with N hN
    exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))).symm
  -- integrability of the product by monotone convergence of the Lebesgue integrals
  have hYZm := (hYm.mono hm).aestronglyMeasurable.mul hZi.aestronglyMeasurable
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
    (f := fun N ω => ENNReal.ofReal (Yn N ω * Z ω)) (F := fun ω => ENNReal.ofReal (Y ω * Z ω))
    (fun N => (hint N).aemeasurable.ennreal_ofReal)
    (ae_of_all _ fun ω N M hNM => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hmono ω hNM) (hZ0 ω)))
    (ae_of_all _ fun ω => (ENNReal.continuous_ofReal.tendsto _).comp
      ((htend ω).mul_const (Z ω)))
  have hbound : ∀ N, ∫⁻ ω, ENNReal.ofReal (Yn N ω * Z ω) ∂P ≤
      ENNReal.ofReal (|c| * ∫ ω, Y ω ∂P) := fun N => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint N)
      (ae_of_all _ fun ω => mul_nonneg (hYn0 N ω) (hZ0 ω)), heq N]
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    rw [abs_of_nonneg (integral_nonneg (hYn0 N))]
    exact integral_mono (hYni N) hYi fun ω => min_le_left _ _
  have hfin : ∫⁻ ω, ENNReal.ofReal (Y ω * Z ω) ∂P < ∞ :=
    (le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top
  have hYZi : Integrable (fun ω => Y ω * Z ω) P :=
    ⟨hYZm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hY0 ω) (hZ0 ω))).2
      hfin⟩
  refine ⟨hYZi, ?_⟩
  have t1 := integral_tendsto_of_tendsto_of_monotone hint hYZi
    (ae_of_all _ fun ω N M hNM => mul_le_mul_of_nonneg_right (hmono ω hNM) (hZ0 ω))
    (ae_of_all _ fun ω => (htend ω).mul_const (Z ω))
  have t2 := (integral_tendsto_of_tendsto_of_monotone hYni hYi (ae_of_all _ hmono)
    (ae_of_all _ htend)).const_mul c
  simp_rw [heq] at t1
  exact tendsto_nhds_unique t1 t2

/-- The errors are measurable. -/
theorem serial_measurable (h : SerialHyp P ℱ ε σ2) (t : ℕ) : Measurable (ε t) :=
  (h.mds.1 t).measurable.mono (ℱ.le (t + 1)) le_rfl

/-- Conditional homoskedasticity with `σ² > 0` forces `E(εₜ²) < ∞` (the conditional expectation
of a non-integrable function is `0`), so the errors are square integrable. -/
theorem serial_memLp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (t : ℕ) :
    MemLp (ε t) 2 P := by
  have hi : Integrable (fun ω => ε t ω ^ 2) P := by
    by_contra hni
    have h0 := h.homosk t
    rw [condExp_of_not_integrable hni] at h0
    have : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun _ => σ2 := h0
    obtain ⟨ω, hω⟩ := this.exists
    exact h.pos.ne hω
  exact (memLp_two_iff_integrable_sq (serial_measurable h t).aestronglyMeasurable).2 hi

/-- `E(εₜ²) = σ²` (Law of Total Expectations). -/
theorem serial_integral_sq [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (t : ℕ) :
    ∫ ω, ε t ω ^ 2 ∂P = σ2 := by
  rw [← integral_condExp (ℱ.le t), integral_congr_ae (h.homosk t)]
  simp

/-- For `s < t`, `E(εₛ²εₜ²) = σ⁴`, finite (conditional homoskedasticity and
`serial_integral_mul_condExp`). -/
theorem serial_sq_mul_sq [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {s t : ℕ}
    (hst : s < t) :
    Integrable (fun ω => ε s ω ^ 2 * ε t ω ^ 2) P ∧
      ∫ ω, ε s ω ^ 2 * ε t ω ^ 2 ∂P = σ2 ^ 2 := by
  have hr := serial_integral_mul_condExp (P := P) (ℱ.le t) (Y := fun ω => ε s ω ^ 2)
    (Z := fun ω => ε t ω ^ 2) (c := σ2) (fun ω => sq_nonneg _)
    (((h.mds.1 s).mono (ℱ.mono (by omega))).pow 2) (serial_memLp h s).integrable_sq
    (fun ω => sq_nonneg _) (serial_memLp h t).integrable_sq (h.homosk t)
  refine ⟨hr.1, ?_⟩
  rw [hr.2, serial_integral_sq h s]
  ring

/-- For `s < t`, `εₜεₛ` has a finite second moment. -/
theorem serial_memLp_mul [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {s t : ℕ}
    (hst : s < t) : MemLp (fun ω => ε t ω * ε s ω) 2 P := by
  refine (memLp_two_iff_integrable_sq ((serial_measurable h t).mul
    (serial_measurable h s)).aestronglyMeasurable).2 ?_
  refine (serial_sq_mul_sq h hst).1.congr (ae_of_all _ fun ω => ?_)
  simp only [Pi.mul_apply]
  ring

/-- Hayashi, **Analytical Exercise 9 (a)** (p. 172): `gₜ = εₜεₜ₋₁` is a martingale difference
sequence (here `g s = ε (s+1) ε s` with respect to the shifted filtration `ℱ (s+1)`). -/
theorem exercise_2_9_a [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    IsMDS P (mdsNextFiltration ℱ) (fun s ω => ε (s + 1) ω * ε s ω) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact (h.mds.1 (s + 1)).mul ((h.mds.1 s).mono (ℱ.mono (by omega)))
  · exact (serial_memLp h (s + 1)).integrable_mul (serial_memLp h s)
  · have h1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ (s + 1)) (h.mds.1 s)
      ((serial_memLp h s).integrable_mul (serial_memLp h (s + 1)))
      (h.mds.2.1 (s + 1))
    have he : (fun ω => ε (s + 1) ω * ε s ω) = ε s * ε (s + 1) := by
      funext ω
      simp [mul_comm]
    change P[fun ω => ε (s + 1) ω * ε s ω | ℱ (s + 1)] =ᵐ[P] 0
    rw [he]
    filter_upwards [h1, h.mds.2.2 (s + 1)] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

/-- Hayashi, **Analytical Exercise 9 (b)** (p. 172): `E(gₜ²) = σ⁴`. -/
theorem exercise_2_9_b [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (s : ℕ) :
    ∫ ω, (ε (s + 1) ω * ε s ω) ^ 2 ∂P = σ2 ^ 2 := by
  rw [← (serial_sq_mul_sq h (Nat.lt_succ_self s)).2]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- `gₜ = εₜεₜ₋₁` is ergodic stationary (a function of the future path). -/
theorem serial_erg_g [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    IsStrictlyStationary P (fun s ω => ε (s + 1) ω * ε s ω) ∧
      IsErgodicProc P (fun s ω => ε (s + 1) ω * ε s ω) := by
  have hφ : Measurable fun x : ℕ → ℝ => x 1 * x 0 :=
    (measurable_pi_apply 1).mul (measurable_pi_apply 0)
  have h1 := stat_comp_future (serial_measurable h) h.stationary hφ
  have h2 := erg_comp_future h.ergodic hφ
  exact ⟨h1, h2⟩

/-- A sequence with a fixed law is negligible after division by `√n`: if every `uₙ` has the law
of `u₀`, then `uₙ/√n →p 0`. -/
theorem serial_negligible [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hu : ∀ n, Measurable (u n))
    (hid : ∀ n, IdentDistrib (u n) (u 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * u n ω) atTop 0 := by
  have hd : TendstoInDistribution u atTop (u 0) (fun _ => P) P := by
    refine ⟨fun n => (hu n).aemeasurable, (hu 0).aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    apply Subtype.ext
    exact ((hid n).map_eq).symm
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√(n : ℝ))⁻¹) atTop 0 :=
    modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact stochorder_isop_mul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hd)

/-- Hayashi, **Analytical Exercise 9 (c)** (p. 172): `√n γ̂₁ →d N(0, σ⁴)`. -/
theorem exercise_2_9_c [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * gammaHat ε 1 n ω) atTop id (fun _ => P)
      (gaussianReal 0 (σ2 ^ 2).toNNReal) := by
  set g : ℕ → Ω → ℝ := fun s ω => ε (s + 1) ω * ε s ω with hg
  obtain ⟨hst, herg⟩ := serial_erg_g h
  have hgm : ∀ s, Measurable (g s) := fun s =>
    (serial_measurable h (s + 1)).mul (serial_measurable h s)
  have hg2 : MemLp (g 0) 2 P := serial_memLp_mul h (Nat.zero_lt_one)
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (∫ ω, g 0 ω ^ 2 ∂P).toNNReal)
      (gaussianReal 0 (σ2 ^ 2).toNNReal) := by
    rw [show ∫ ω, g 0 ω ^ 2 ∂P = σ2 ^ 2 from exercise_2_9_b h 0]
    exact HasLaw.id
  have h1 := mdsclt_scalar (exercise_2_9_a h) hst herg hg2 hlaw
  have hneg : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * g (n - 1) ω) atTop
      (fun _ => 0) := serial_negligible (u := fun n ω => g (n - 1) ω) (fun n => hgm (n - 1))
    fun n => stat_identDistrib hgm hst (n - 1)
  have hm1 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-1 : ℝ)) atTop (fun _ => -1) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h1 ?_ fun n =>
    (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      (serial_measurable h (s + 1)).mul (serial_measurable h s)))).aemeasurable
  have hneg' := cmt_plim_mul hm1 hneg
  rw [mul_zero] at hneg'
  refine hneg'.congr' ?_ (ae_of_all _ fun ω => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine Eventually.of_forall fun ω => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs : √((m + 1 : ℕ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  simp only [Pi.sub_apply, gammaHat, Nat.add_sub_cancel, Finset.sum_range_succ, hg]
  rw [show √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.range m, ε (s + 1) ω * ε s ω) =
      (√((m + 1 : ℕ) : ℝ))⁻¹ * ∑ s ∈ Finset.range m, ε (s + 1) ω * ε s ω by
    rw [← mul_assoc, clt_sqrt_mul_inv]]
  ring

/-- `γ̂ⱼ` is measurable. -/
theorem serial_measurable_gamma (h : SerialHyp P ℱ ε σ2) (j n : ℕ) :
    Measurable (gammaHat ε j n) :=
  measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    (serial_measurable h (s + j)).mul (serial_measurable h s))

/-- `γ̂₀ →p σ²` (the ergodic theorem, (2.10.1)). -/
theorem serial_plim_gamma0 [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInMeasure P (gammaHat ε 0 ·) atTop (fun _ => σ2) := by
  have hf : Measurable fun z : ℝ => z ^ 2 := measurable_id.pow_const 2
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => ε t ω ^ 2)
    (fun t => (serial_measurable h t).pow_const 2)
    (stat_comp (serial_measurable h) h.stationary hf) (erg_comp h.ergodic hf)
    (serial_memLp h 0).integrable_sq
  rw [serial_integral_sq h 0] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [gammaHat, sampleMean, sq]

/-- Hayashi, **Analytical Exercise 9 (d)** (p. 172) and **Proposition 2.9** with `p = 1`
((2.10.3), p. 143): `√n ρ̂₁ →d N(0, 1)`. -/
theorem exercise_2_9_d [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * rhoHat ε 1 n ω) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hD : TendstoInMeasure P (fun n ω => gammaHat ε 0 n ω * gammaHat ε 0 n ω) atTop
      (fun _ => σ2 * σ2) := cmt_plim_mul (serial_plim_gamma0 h) (serial_plim_gamma0 h)
  have hDm : ∀ n, Measurable (fun ω => gammaHat ε 0 n ω * gammaHat ε 0 n ω) := fun n =>
    (serial_measurable_gamma h 0 n).mul (serial_measurable_gamma h 0 n)
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * gammaHat ε 1 n ω) atTop id
      (fun _ => P) (gaussianReal 0 (σ2 * σ2).toNNReal) := by
    rw [← sq]
    exact exercise_2_9_c h
  have h2 := test_div_sqrt (mul_pos h.pos h.pos) hX hD hDm
  refine h2.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have hnn : 0 ≤ gammaHat ε 0 n ω :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun s _ => by
      simpa using mul_self_nonneg (ε s ω))
  change √(n : ℝ) * gammaHat ε 1 n ω / √(gammaHat ε 0 n ω * gammaHat ε 0 n ω) =
    √(n : ℝ) * rhoHat ε 1 n ω
  rw [Real.sqrt_mul_self hnn, rhoHat, mul_div_assoc]

/-- Hayashi, (2.10.4), p. 143, for `p = 1`: the Box–Pierce statistic `Q = nρ̂₁² →d χ²(1)`. -/
theorem eq_2_10_4 [IsProbabilityMeasure P] [IsProbabilityMeasure (chiSq 1)]
    (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * rhoHat ε 1 n ω ^ 2) atTop id
      (fun _ => P) (chiSq 1) := by
  have h1 := (exercise_2_9_d h).continuous_comp (g := fun z : ℝ => z ^ 2) (continuous_pow 2)
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 chisq_sq_gaussian).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- `(n + a)/(n − b) → 1`. -/
theorem serial_tendsto_ratio (a b : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + a) / ((n : ℝ) - b)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + a * (n : ℝ)⁻¹) / (1 - b * (n : ℝ)⁻¹)) atTop
      (𝓝 ((1 + a * 0) / (1 - b * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))) (by simp)
  simp only [mul_zero, add_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Hayashi, (2.10.5), p. 143, for `p = 1`: the Ljung–Box statistic
`Q = n(n + 2)ρ̂₁²/(n − 1) →d χ²(1)`. -/
theorem eq_2_10_5 [IsProbabilityMeasure P] [IsProbabilityMeasure (chiSq 1)]
    (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (n : ℝ) * ((n : ℝ) + 2) * rhoHat ε 1 n ω ^ 2 / ((n : ℝ) - 1)) atTop id
      (fun _ => P) (chiSq 1) := by
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => ((n : ℝ) + 2) / ((n : ℝ) - 1)) atTop
      (fun _ => 1) := modes_tendstoInMeasure_of_tendsto_const (serial_tendsto_ratio 2 1)
  have h1 := (eq_2_10_4 h).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hc
    fun n => aemeasurable_const
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only
  ring

/-- Hayashi, **Review Question 2.10.2** (p. 149): if `√n(ρ̂₁, …, ρ̂ₚ)' converges in distribution
(to any limit), the difference between the Ljung–Box and the Box–Pierce statistics,
`Σⱼ ((n + 2)/(n − j) − 1)(√n ρ̂ⱼ)²`, converges to `0` in probability. -/
theorem review_2_10_2 {p : ℕ} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {r : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} (hr : TendstoInDistribution r atTop Z (fun _ => P) Q) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ j : Fin p,
      (((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) * r n ω j ^ 2) atTop (fun _ => 0) := by
  have h := setup_plim_sum Finset.univ (X := fun (j : Fin p) (n : ℕ) ω =>
    (((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) * r n ω j ^ 2) (c := fun _ => 0)
    fun j _ => by
      have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) =>
          ((n : ℝ) + 2) / ((n : ℝ) - ((j : ℝ) + 1)) - 1) atTop 0 := by
        have := (serial_tendsto_ratio 2 ((j : ℝ) + 1)).sub_const 1
        rw [sub_self] at this
        exact modes_tendstoInMeasure_of_tendsto_const this
      have hd := hr.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin p) => z j ^ 2)
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.pow 2)
      exact stochorder_isop_mul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hd)
  simpa using h

/-- Hayashi, **Review Question 2.10.3** (p. 149): if `γ̃₀ →p σ²`, `γ̂₀ →p σ²` (`σ² ≠ 0`),
`√n γ̃ⱼ` converges in distribution and `√n γ̃ⱼ − √n γ̂ⱼ →p 0`, then
`√n ρ̃ⱼ − √n ρ̂ⱼ = √n γ̃ⱼ/γ̃₀ − √n γ̂ⱼ/γ̂₀ →p 0`. -/
theorem review_2_10_3 [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {A B c d : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {s : ℝ}
    (hs : s ≠ 0) (hA : TendstoInDistribution A atTop Z (fun _ => P) Q)
    (hAB : TendstoInMeasure P (fun n ω => A n ω - B n ω) atTop (fun _ => 0))
    (hc : TendstoInMeasure P c atTop (fun _ => s)) (hd : TendstoInMeasure P d atTop (fun _ => s)) :
    TendstoInMeasure P (fun n ω => A n ω / c n ω - B n ω / d n ω) atTop (fun _ => 0) := by
  have hinv : ContinuousAt (fun z : ℝ => z⁻¹) s := continuousAt_inv₀ hs
  have h1 : TendstoInMeasure P (fun n ω => (c n ω)⁻¹ - (d n ω)⁻¹) atTop 0 := by
    have := theorem_6_6_pair hc hd (g := fun p : ℝ × ℝ => p.1⁻¹ - p.2⁻¹)
      ((hinv.comp continuousAt_fst).sub (hinv.comp continuousAt_snd))
    simp only [sub_self] at this
    exact this
  have h2 := stochorder_isop_mul_isOpOne h1 (stochorder_isOpOne_of_tendstoInDistribution hA)
  have h3 := cmt_plim_mul hAB (theorem_6_6 hd hinv)
  have h4 := cmt_plim_add h2 h3
  simp only [zero_mul, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [div_eq_mul_inv]
  ring

/-! ### Non-vacuity -/

/-- The hypotheses of Analytical Exercise 9 are satisfiable: an i.i.d. `N(0, 1)` sequence is a
stationary ergodic m.d.s. with respect to its own past, with `E(εₜ² | past) = 1`. -/
theorem serial_instance :
    SerialHyp instP (pastFiltration instY inst_randomSample.1.measurable) instY 1 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, hlaw⟩ := inst_randomSample
  have h0 : ∫ ω, instY 0 ω ∂instP = 0 := inst_integral_coord 0
  have hhom := mds_homoskedastic_of_iid hS ((inst_memLp_coord 0 2)) h0
  have hE : ∫ ω, instY 0 ω ^ 2 ∂instP = 1 := inst_integral_sq 0
  rw [hE] at hhom
  obtain ⟨hst, herg⟩ := erg_randomSample hS
  exact ⟨hhom.1, hst, herg, hhom.2, one_pos⟩

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 2.9 for `p` autocorrelations: Box–Pierce and Ljung–Box

Hayashi, *Econometrics* (2000), §2.10, pp. 142–144: Proposition 2.9 and (2.10.3)–(2.10.5) for an
arbitrary number `p ≥ 1` of autocorrelations, under the hypotheses of Analytical Exercise 9
(`SerialHyp`: `{εₜ}` a strictly stationary, ergodic martingale difference sequence with own
conditional homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`). The population mean `0` is used in the
sample autocovariances (allowed by the book, p. 142); the version with the sample mean `z̄ₙ` is
`prop_2_9_rho_mean` in `ModifiedQ`, a special case of Proposition 2.10.

Proved:
* the vector `hₛ = (εₜεₜ₋₁, …, εₜεₜ₋ₚ)'` (`t = s + p`) is a stationary ergodic m.d.s. with
  `E(hₛhₛ') = σ⁴Iₚ` (`servec_mds`, `servec_erg`, `servec_cov`), the off-diagonal elements
  vanishing by the law of total expectations and the diagonal ones equal to `σ⁴` without any
  fourth-moment assumption (`serial_sq_mul_sq`);
* **Proposition 2.9**: `√n γ̂ →d N(0, σ⁴Iₚ)` (`prop_2_9_gamma`) and `√n ρ̂ →d N(0, Iₚ)`
  (`prop_2_9_rho`), `γ̂ = (γ̂₁, …, γ̂ₚ)'`, `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`;
* (2.10.4): the Box–Pierce `Q = n Σⱼ ρ̂ⱼ² →d χ²(p)` (`eq_2_10_4_p`);
* (2.10.5): the Ljung–Box `Q = n(n + 2) Σⱼ ρ̂ⱼ²/(n − j) →d χ²(p)` (`eq_2_10_5_p`).

The non-ergodic version of Proposition 2.9 (Hall and Heyde, 1980, Theorem 6.7) is not formalised;
the book leaves the ergodic case, proved here, as Analytical Exercise 9.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- The filtration shifted by `p` dates, `k ↦ ℱ (k + p)`. -/
def servecFiltration (ℱ : Filtration ℕ mΩ) (p : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (k + p)
  mono' := fun _ _ h => ℱ.mono (by omega)
  le' := fun k => ℱ.le (k + p)

/-- The vector `hₛ = (εₜεₜ₋₁, …, εₜεₜ₋ₚ)'` at date `t = s + p` (coordinate `j` is lag `j + 1`). -/
noncomputable def servecG (ε : ℕ → Ω → ℝ) (p s : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => ε (s + p) ω * ε (s + (p - (j + 1))) ω

/-- Hayashi, p. 143: `γ̂ = (γ̂₁, …, γ̂ₚ)'` (known mean `0`, (2.10.1)). -/
noncomputable def gammaVec (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaHat ε (j + 1) n ω

/-- Hayashi, p. 143: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'` ((2.10.2)). -/
noncomputable def rhoVec (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => rhoHat ε (j + 1) n ω

/-- `hₛ` is a martingale difference sequence with respect to `ℱ (· + p)`. -/
theorem servec_mds [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    IsMDSVec P (servecFiltration ℱ p) (servecG ε p) := by
  intro j
  have hj := j.isLt
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · change StronglyMeasurable[ℱ (s + 1 + p)]
      (fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω)
    exact ((h.mds.1 (s + p)).mono (ℱ.mono (by omega))).mul
      ((h.mds.1 _).mono (ℱ.mono (by omega)))
  · exact (serial_memLp h _).integrable_mul (serial_memLp h _)
  · change P[fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω | ℱ (s + p)] =ᵐ[P] 0
    have hm : StronglyMeasurable[ℱ (s + p)] (ε (s + (p - (j + 1)))) :=
      (h.mds.1 _).mono (ℱ.mono (by omega))
    have h1 := condExp_mul_of_stronglyMeasurable_left hm
      ((serial_memLp h _).integrable_mul (serial_memLp h (s + p))) (h.mds.2.1 (s + p))
    have he : (fun ω => ε (s + p) ω * ε (s + (p - (j + 1))) ω) =
        ε (s + (p - (j + 1))) * ε (s + p) := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, h.mds.2.2 (s + p)] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

/-- `hₛ` is measurable. -/
theorem servec_measurable (h : SerialHyp P ℱ ε σ2) (p s : ℕ) : Measurable (servecG ε p s) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.2 fun _ => (serial_measurable h _).mul (serial_measurable h _))

/-- `hₛ` is strictly stationary and ergodic (a function of the future path of `ε`). -/
theorem servec_erg [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    IsStrictlyStationary P (servecG ε p) ∧ IsErgodicProc P (servecG ε p) := by
  have hφ : Measurable fun x : ℕ → ℝ =>
      (WithLp.toLp 2 fun j : Fin p => x p * x (p - (j + 1)) : EuclideanSpace ℝ (Fin p)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).mul (measurable_pi_apply _))
  exact ⟨stat_comp_future (serial_measurable h) h.stationary hφ, erg_comp_future h.ergodic hφ⟩

/-- `E‖hₛ‖² < ∞`. -/
theorem servec_memLp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p s : ℕ) :
    MemLp (servecG ε p s) 2 P := by
  refine MemLp.of_eval_piLp fun j => ?_
  have hj := j.isLt
  exact serial_memLp_mul h (by omega)

/-- `E(εₐεᵦεₜ²) = σ²E(εₐεᵦ)` for `a, b < t`. -/
theorem servec_cross [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) {a b t : ℕ}
    (ha : a < t) (hb : b < t) :
    ∫ ω, ε a ω * ε b ω * ε t ω ^ 2 ∂P = σ2 * ∫ ω, ε a ω * ε b ω ∂P := by
  have hdom : Integrable (fun ω => ε a ω * ε b ω * ε t ω ^ 2) P := by
    refine ((serial_sq_mul_sq h ha).1.add (serial_sq_mul_sq h hb).1).mono'
      (((serial_measurable h a).mul (serial_measurable h b)).mul
        ((serial_measurable h t).pow_const 2)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change _ ≤ ε a ω ^ 2 * ε t ω ^ 2 + ε b ω ^ 2 * ε t ω ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ε t ω))]
    have h1 : |ε a ω * ε b ω| ≤ ε a ω ^ 2 + ε b ω ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (ε a ω), abs_nonneg (ε b ω), sq_abs (ε a ω), sq_abs (ε b ω),
        sq_nonneg (|ε a ω| - |ε b ω|)]
    nlinarith [sq_nonneg (ε t ω)]
  have hm : StronglyMeasurable[ℱ t] (fun ω => ε a ω * ε b ω) :=
    ((h.mds.1 a).mono (ℱ.mono (by omega))).mul ((h.mds.1 b).mono (ℱ.mono (by omega)))
  have h1 := condExp_mul_of_stronglyMeasurable_left hm hdom (serial_memLp h t).integrable_sq
  have he : (fun ω => ε a ω * ε b ω * ε t ω ^ 2) =
      (fun ω => ε a ω * ε b ω) * fun ω => ε t ω ^ 2 := rfl
  rw [he, ← integral_condExp (ℱ.le t), integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.homosk t] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

/-- Hayashi, p. 143: `E(hₛhₛ') = σ⁴Iₚ`. -/
theorem servec_cov [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    covMat P (servecG ε p 0) = (σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [mdsclt_covMat_eq (servec_mds h p) 0]
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [servecG, Matrix.of_apply, zero_add, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, PiLp.toLp_apply]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, mul_one]
    rw [← (serial_sq_mul_sq h (s := p - (a + 1)) (t := p) (by omega)).2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · simp only [hab, ite_false, mul_zero]
    have hne : p - (a + 1) ≠ p - (b + 1) := by
      intro he
      exact hab (Fin.ext (by omega))
    have h1 := servec_cross h (a := p - (a + 1)) (b := p - (b + 1)) (t := p) (by omega)
      (by omega)
    have h2 : ∫ ω, ε (p - (a + 1)) ω * ε (p - (b + 1)) ω ∂P = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact theorem_14_10 h.mds (serial_memLp h) hlt
      · rw [← theorem_14_10 h.mds (serial_memLp h) hgt]
        exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    rw [h2, mul_zero] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- The martingale difference CLT for `hₛ`: `n^{−1/2} Σ_{s<n} hₛ →d N(0, σ⁴Iₚ)`. -/
theorem servec_clt [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, servecG ε p s ω)
      atTop id (fun _ => P)
      (multivariateGaussian 0 ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  obtain ⟨hst, herg⟩ := servec_erg h p
  have := theorem_14_11 (servec_mds h p) (servec_measurable h p) hst herg (servec_memLp h p 0)
  rwa [servec_cov h p] at this

omit mΩ in
/-- For `n ≥ p` and lag `j + 1 ≤ p`, `n γ̂ⱼ₊₁` splits into the first `p − j − 1` products and
`Σ_{s<n−p}` of the `j`-th coordinate of `hₛ`. -/
theorem servec_sum_split (ε : ℕ → Ω → ℝ) {p n : ℕ} (hn : p ≤ n) (j : Fin p) (ω : Ω) :
    ∑ s ∈ Finset.range (n - (j + 1)), ε (s + (j + 1)) ω * ε s ω =
      ∑ u ∈ Finset.range (p - (j + 1)), ε (u + (j + 1)) ω * ε u ω +
        ∑ s ∈ Finset.range (n - p), servecG ε p s ω j := by
  have hj := j.isLt
  have hsplit : n - (j + 1) = (p - (j + 1)) + (n - p) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [servecG, PiLp.toLp_apply]
  rw [show p - (j + 1) + s + (j + 1) = s + p by omega,
    show p - (j + 1) + s = s + (p - (j + 1)) by omega]

/-- `√n γ̂` is measurable. -/
theorem servec_measurable_gammaVec (h : SerialHyp P ℱ ε σ2) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • gammaVec ε p n ω := by
  have hg : Measurable fun ω => gammaVec ε p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      serial_measurable_gamma h ((j : ℕ) + 1) n)
  exact hg.const_smul (√(n : ℝ))

/-- Hayashi, **Proposition 2.9** (p. 142) under the ergodicity condition of Analytical Exercise 9,
for any `p`: `√n γ̂ →d N(0, σ⁴Iₚ)`, `γ̂ = (γ̂₁, …, γ̂ₚ)'`. -/
theorem prop_2_9_gamma [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gammaVec ε p n ω) atTop id (fun _ => P)
      (multivariateGaussian 0 ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))) := by
  have hG := servec_measurable h p
  obtain ⟨hst, -⟩ := servec_erg h p
  have hid := stat_identDistrib hG hst
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (servec_clt h p) ?_ fun n =>
    (servec_measurable_gammaVec h p n).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hj := j.isLt
  -- the difference is `n^{−1/2}(B − Σ_{i<p} h_{n−p+i})` for `n ≥ p`
  set B : Ω → ℝ := fun ω => ∑ u ∈ Finset.range (p - (j + 1)), ε (u + (j + 1)) ω * ε u ω
  have hB : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * B ω) atTop (fun _ => 0) :=
    serial_negligible (u := fun _ => B) (fun _ => Finset.measurable_sum _ fun u _ =>
      (serial_measurable h _).mul (serial_measurable h _)) fun _ => IdentDistrib.refl
        (Finset.measurable_sum _ fun u _ =>
          (serial_measurable h _).mul (serial_measurable h _)).aemeasurable
  have hT : ∀ i ∈ Finset.range p, TendstoInMeasure P
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * servecG ε p (n - p + i) ω j) atTop (fun _ => 0) := by
    intro i _
    have hcj : Measurable fun z : EuclideanSpace ℝ (Fin p) => z j :=
      (continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.measurable
    exact serial_negligible (u := fun n ω => servecG ε p (n - p + i) ω j)
      (fun n => hcj.comp (hG _)) fun n => by
        change IdentDistrib _ (fun ω => servecG ε p (0 - p + i) ω j) P P
        rw [show 0 - p + i = i by omega]
        exact ((hid (n - p + i)).trans (hid i).symm).comp hcj
  have hS := setup_plim_sum (Finset.range p) hT
  simp only [Finset.sum_const_zero] at hS
  have hfin := cmt_plim_add hB (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) hS
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [zero_mul, add_zero] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gammaVec,
    gammaHat, WithLp.ofLp_sum, Finset.sum_apply]
  rw [servec_sum_split ε hn j ω]
  have hn' : n = (n - p) + p := by omega
  have hsum : ∑ s ∈ Finset.range n, servecG ε p s ω j =
      ∑ s ∈ Finset.range (n - p), servecG ε p s ω j +
        ∑ i ∈ Finset.range p, servecG ε p (n - p + i) ω j := by
    conv_lhs => rw [hn']
    rw [Finset.sum_range_add]
  rw [hsum, ← mul_assoc, clt_sqrt_mul_inv]
  simp only [B, Finset.mul_sum]
  ring_nf
  simp only [Finset.mul_sum, mul_assoc]

omit mΩ in
/-- `ρ̂ = γ̂₀⁻¹ γ̂` as a matrix–vector product. -/
theorem servec_rho_eq (ε : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) :
    √(n : ℝ) • rhoVec ε p n ω =
      mulVecE ((gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (√(n : ℝ) • gammaVec ε p n ω) := by
  ext j
  simp only [rhoVec, gammaVec, rhoHat, mulVecE, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, WithLp.ofLp_smul]
  ring

/-- Hayashi, **Proposition 2.9** (p. 142) under the ergodicity condition of Analytical Exercise 9,
for any `p`: `√n ρ̂ →d N(0, Iₚ)`, `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`. -/
theorem prop_2_9_rho [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoVec ε p n ω) atTop id (fun _ => P)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have hpos := h.pos
  have hinv : TendstoInMeasure P (fun n ω => (gammaHat ε 0 n ω)⁻¹) atTop (fun _ => σ2⁻¹) :=
    theorem_6_6 (serial_plim_gamma0 h) (continuousAt_inv₀ hpos.ne')
  have hA : PlimMat P (fun n ω => (gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (σ2⁻¹ • 1) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a a = σ2⁻¹ := by simp
      rw [e1]
      refine hinv.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp
    · have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0) :=
        modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a b = 0 := by simp [hab]
      rw [e1]
      refine h0.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp [hab]
  have hS : ((σ2 ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ2)
  have hAm : ∀ n, Measurable fun ω => (gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
    fun n => (serial_measurable_gamma h 0 n).inv.smul_const _
  have hgm := servec_measurable_gammaVec h p
  have hm : ∀ n, AEMeasurable (fun ω => mulVecE
      ((gammaHat ε 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (√(n : ℝ) • gammaVec ε p n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hAm n).prodMk (hgm n))).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS (prop_2_9_gamma h p) hA hm
  have hV : σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) * ((σ2 ^ 2) • 1) *
      (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).transpose = 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul, Matrix.one_mul,
      smul_mul_smul, Matrix.one_mul]
    rw [show σ2⁻¹ * σ2 ^ 2 * σ2⁻¹ = 1 by field_simp, one_smul]
  simp only [hV, multivariateGaussian_zero_one] at h1
  exact h1.congr (fun n => Eventually.of_forall fun ω => (servec_rho_eq ε p n ω).symm) .rfl

/-- Hayashi, (2.10.4), p. 143: the Box–Pierce statistic `Q = n Σⱼ ρ̂ⱼ² →d χ²(p)` (`p ≥ 1`). -/
theorem eq_2_10_4_p [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ∑ j : Fin p, rhoHat ε (j + 1) n ω ^ 2)
      atTop id (fun _ => P) (chiSq p) := by
  have h1 := (prop_2_9_rho h p).continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hlaw := gq_normSq (ι := Fin p) (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin p))))
  rw [Fintype.card_fin] at hlaw
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, smul_eq_mul,
    rhoVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum]

/-- Hayashi, (2.10.5), p. 143: the Ljung–Box statistic `Q = n(n + 2) Σⱼ ρ̂ⱼ²/(n − j) →d χ²(p)`
(`p ≥ 1`), via Review Question 2.10.2 and Lemma 2.4(a). -/
theorem eq_2_10_5_p [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ((n : ℝ) + 2) *
      ∑ j : Fin p, rhoHat ε (j + 1) n ω ^ 2 / ((n : ℝ) - ((j : ℝ) + 1))) atTop id (fun _ => P)
      (chiSq p) := by
  have hd := review_2_10_2 (P := P) (Q := stdGaussian (EuclideanSpace ℝ (Fin p)))
    (prop_2_9_rho h p)
  have h2 := (eq_2_10_4_p (p := p) h).add_of_tendstoInMeasure_const hd fun n =>
    (Finset.measurable_sum _ fun j _ => ((measurable_const.mul
      ((serial_measurable_gamma h _ n).div (serial_measurable_gamma h 0 n))).pow_const 2).const_mul
      _).aemeasurable
  refine h2.congr (fun n => Eventually.of_forall fun ω => ?_) (ae_of_all _ fun ω => by simp)
  simp only [Pi.add_apply, PiLp.smul_apply, smul_eq_mul, rhoVec, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hnj : (n : ℝ) - ((j : ℝ) + 1) = 0
  · rw [hnj, div_zero, div_zero]
    have : (n : ℝ) = (j : ℝ) + 1 := by linarith
    rw [this]
    ring
  · field_simp
    ring

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Testing for serial correlation with predetermined regressors: Proposition 2.10

Hayashi, *Econometrics* (2000), §2.10, pp. 144–147, and Appendix 2.B, pp. 165–168.

Setting: Assumptions 2.1, 2.2 and 2.4 (`OLSAssumptions`; the orthogonality of Assumption 2.3 is
implied) and the two conditions (2.10.15)–(2.10.16), formalised with a filtration `ℱ` to which the
regressors are adapted (`xₜ` is `ℱ t`-measurable) and the errors are adapted one date later
(`εₜ` is `ℱ (t+1)`-measurable), so that `ℱ t` contains `(εₜ₋₁, εₜ₋₂, …, xₜ, xₜ₋₁, …)`:
`E(εₜ | ℱ t) = 0` and `E(εₜ² | ℱ t) = σ² > 0` (`ModQHyp`).

Proved:
* the consequences used in the text: `{εₜ}` satisfies the hypotheses of Proposition 2.9, `gₜ` is an
  m.d.s. with `S = σ²Σ_xx` (Assumption 2.5 holds) — `modq_serialHyp`, `modq_assumption25`;
* Appendix 2.B: the stacked vector `(εₜεₜ₋₁, …, εₜεₜ₋ₚ, xₜ'εₜ)'` is an ergodic stationary m.d.s.
  whose variance (2.B.2) is `[[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]` (`modq_mds`, `modq_cov`), where the
  `j`-th column of `μ` is `μⱼ = E(xₜεₜ₋ⱼ)` (`modqMu`), no fourth moment being assumed;
* the residual algebra (2.10.10)–(2.10.12) (`modq_resid_prod`);
* **Proposition 2.10**: `√n γ̂ →d N(0, σ⁴(Iₚ − Φ))` and `√n ρ̂ →d N(0, Iₚ − Φ)`,
  (2.10.17)–(2.10.18), with `Φ = μ'Σ_xx⁻¹μ/σ²` (`prop_2_10_gamma`, `prop_2_10_rho`);
* (2.10.19): `Φ̂ →p Φ` (`eq_2_10_19`), and (2.10.20): the modified Box–Pierce
  `Q = n ρ̂'(Iₚ − Φ̂)⁻¹ρ̂ →d χ²(p)` when `Iₚ − Φ` is nonsingular (`eq_2_10_20`);
* **Proposition 2.9** with the sample mean `z̄ₙ` in (2.10.1) — the case `xₜ = 1`, where `Φ = 0`
  (`prop_2_9_rho_mean`, `eq_2_10_4_mean`).

Departure (corrections): (2.10.20) needs `Iₚ − Φ` nonsingular, which the book does not state; it
fails, for instance, when a lagged error `εₜ₋ⱼ` (`j ≤ p`) is one of the regressors
(`modq_phi_singular`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
  {ℱ : Filtration ℕ mΩ} {σ2 : ℝ}

variable (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (y : ℕ → Ω → ℝ)
  (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) (σ2 : ℝ) in
/-- Hayashi, (2.10.15)–(2.10.16), p. 146: with `ℱ t ⊇ σ(εₜ₋₁, εₜ₋₂, …, xₜ, xₜ₋₁, …)` (the
regressors adapted to `ℱ`, the errors to `ℱ (· + 1)`), the stronger form of predeterminedness
`E(εₜ | ℱ t) = 0` and the stronger form of conditional homoskedasticity `E(εₜ² | ℱ t) = σ² > 0`. -/
structure ModQHyp : Prop where
  /-- `xₜ` is known at date `t`. -/
  x_adapted : ∀ t, StronglyMeasurable[ℱ t] (x t)
  /-- `εₜ` is known at date `t + 1`. -/
  err_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (olsErr y x β t)
  /-- (2.10.15). -/
  mds : ∀ t, P[olsErr y x β t | ℱ t] =ᵐ[P] 0
  /-- (2.10.16). -/
  homosk : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | ℱ t] =ᵐ[P] fun _ => σ2
  /-- `σ² > 0`. -/
  pos : 0 < σ2

/-- The moment computation behind (2.B.2): if `U, V` are `m`-measurable and square integrable
and `Z ≥ 0` is integrable with `E(Z | m) = c`, then `UVZ` is integrable and
`E(UVZ) = c·E(UV)` (no moment beyond the second is assumed). -/
theorem modq_mul_condExp [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {U V Z : Ω → ℝ} {c : ℝ} (hU : StronglyMeasurable[m] U) (hV : StronglyMeasurable[m] V)
    (hU2 : MemLp U 2 P) (hV2 : MemLp V 2 P) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P)
    (hZ : P[Z | m] =ᵐ[P] fun _ => c) :
    Integrable (fun ω => U ω * V ω * Z ω) P ∧
      ∫ ω, U ω * V ω * Z ω ∂P = c * ∫ ω, U ω * V ω ∂P := by
  have hUU := serial_integral_mul_condExp (mΩ := mΩ) (P := P) hm (Y := fun ω => U ω ^ 2)
    (fun ω => sq_nonneg _)
    ((continuous_pow 2).comp_stronglyMeasurable hU) hU2.integrable_sq hZ0 hZi hZ
  have hVV := serial_integral_mul_condExp (mΩ := mΩ) (P := P) hm (Y := fun ω => V ω ^ 2)
    (fun ω => sq_nonneg _)
    ((continuous_pow 2).comp_stronglyMeasurable hV) hV2.integrable_sq hZ0 hZi hZ
  have hdom : Integrable (fun ω => U ω * V ω * Z ω) P := by
    refine (hUU.1.add hVV.1).mono' (((hU.mono hm).mul (hV.mono hm)).aestronglyMeasurable.mul
      hZi.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    change _ ≤ U ω ^ 2 * Z ω + V ω ^ 2 * Z ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ0 ω)]
    have h1 : |U ω * V ω| ≤ U ω ^ 2 + V ω ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (U ω), abs_nonneg (V ω), sq_abs (U ω), sq_abs (V ω),
        sq_nonneg (|U ω| - |V ω|)]
    nlinarith [hZ0 ω]
  refine ⟨hdom, ?_⟩
  have h1 := condExp_mul_of_stronglyMeasurable_left (hU.mul hV) hdom hZi
  have he : (fun ω => U ω * V ω * Z ω) = U * V * Z := rfl
  rw [he, ← integral_condExp hm, integral_congr_ae h1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hZ] with ω hω
  simp only [Pi.mul_apply, hω]
  ring

omit [DecidableEq k] in
/-- Under (2.10.16) the errors are square integrable. -/
theorem modq_err_memLp [IsProbabilityMeasure P] (hq : ModQHyp P ℱ y x β σ2) (t : ℕ) :
    MemLp (olsErr y x β t) 2 P := by
  have hm : Measurable (olsErr y x β t) := (hq.err_adapted t).measurable.mono (ℱ.le _) le_rfl
  have hi : Integrable (fun ω => olsErr y x β t ω ^ 2) P := by
    by_contra hni
    have h0 := hq.homosk t
    rw [condExp_of_not_integrable hni] at h0
    have : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun _ => σ2 := h0
    obtain ⟨ω, hω⟩ := this.exists
    exact hq.pos.ne hω
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi

/-- Hayashi, p. 146: under (2.10.15)–(2.10.16) and Assumption 2.2 the error satisfies the
hypotheses of Proposition 2.9 (`SerialHyp`). -/
theorem modq_serialHyp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) : SerialHyp P ℱ (olsErr y x β) σ2 := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    (measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd))
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  exact ⟨⟨hq.err_adapted, fun t => (modq_err_memLp hq t).integrable one_le_two, hq.mds⟩,
    hst, herg, hq.homosk, hq.pos⟩

/-- Under Assumptions 2.2 and 2.4 every `xₜ` is square integrable. -/
theorem modq_x_memLp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (t : ℕ) :
    MemLp (x t) 2 P := by
  obtain ⟨hst, -⟩ := setup_erg_comp h (f := Prod.snd) measurable_snd
  exact (stat_identDistrib h.meas_x hst t).memLp_iff.2 h.x_sq

/-- The joint process `wₜ = (yₜ, xₜ)`. -/
def modqW (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) : ℕ → Ω → ℝ × EuclideanSpace ℝ k :=
  fun t ω => (y t ω, x t ω)

/-- Expectations of functions of the shifted path do not depend on the shift (Assumption 2.2). -/
theorem modq_integral_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : (ℕ → ℝ × EuclideanSpace ℝ k) → ℝ} (hφ : Measurable φ) (s : ℕ) :
    ∫ ω, φ (tshift s (procPath (modqW y x) ω)) ∂P = ∫ ω, φ (procPath (modqW y x) ω) ∂P := by
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  have hst := stat_comp_future hw h.stationary hφ
  have hm : ∀ t, Measurable fun ω => φ (tshift t (procPath (modqW y x) ω)) := fun t =>
    hφ.comp ((measurable_tshift t).comp (measurable_procPath hw))
  have h1 := (stat_identDistrib hm hst s).integral_eq
  rw [h1]
  have h0 : ∀ z : ℕ → ℝ × EuclideanSpace ℝ k, tshift 0 z = z := fun z =>
    funext fun r => by simp [tshift_apply]
  simp only [h0]

/-- Hayashi, (2.10.18), p. 147: `μ = [μ₁, …, μₚ]`, `μⱼ = E(xₜεₜ₋ⱼ)` (the `K × p` matrix `H` of
Analytical Exercise 11), evaluated at `t = j`. -/
noncomputable def modqMu (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p : ℕ) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => ∫ ω, x (j + 1) ω a * olsErr y x β 0 ω ∂P

/-- Hayashi, (2.10.18), p. 147: `Φ = μ'Σ_xx⁻¹μ/σ²`. -/
noncomputable def modqPhi (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (σ2 : ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  σ2⁻¹ • ((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹ * modqMu P y x β p)

/-- `E(xₛ₊ⱼεₛ) = μⱼ` for every `s` (stationarity). -/
theorem modq_mu_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) {p : ℕ}
    (j : Fin p) (a : k) (s : ℕ) :
    ∫ ω, x (s + (j + 1)) ω a * olsErr y x β s ω ∂P = modqMu P y x β p a j := by
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k =>
      (z (j + 1)).2 a * ((z 0).1 - inner ℝ (z 0).2 β) :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _))).mul
      ((measurable_fst.comp (measurable_pi_apply 0)).sub
        ((continuous_id.inner continuous_const).measurable.comp
          (measurable_snd.comp (measurable_pi_apply 0))))
  have h1 := modq_integral_shift h hφ s
  simp only [tshift_apply, procPath_apply, modqW, add_zero] at h1
  rw [modqMu, Matrix.of_apply]
  exact h1

/-- `E(xₛₐxₛᵦ) = (Σ_xx)ₐᵦ` for every `s`. -/
theorem modq_sigma_shift [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (a b : k)
    (s : ℕ) : ∫ ω, x s ω a * x s ω b ∂P = sigmaXX P x a b := by
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z 0).2 a * (z 0).2 b :=
    ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply 0))).mul
      ((covstat_measurable_coord b).comp (measurable_snd.comp (measurable_pi_apply 0)))
  have h1 := modq_integral_shift h hφ s
  simp only [tshift_apply, procPath_apply, modqW, add_zero] at h1
  exact h1

/-- Hayashi, p. 146: under (2.10.15)–(2.10.16), `gₜ = xₜεₜ` is an m.d.s. with
`S = E(εₜ²xₜxₜ') = σ²Σ_xx` nonsingular: Assumption 2.5 holds. -/
theorem modq_assumption25 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) :
    Assumption25 P y x β ∧ smat P y x β = σ2 • sigmaXX P x := by
  have hS := modq_serialHyp h hq
  have hx2 := modq_x_memLp h
  have hcoord : ∀ t a, MemLp (fun ω => x t ω a) 2 P := fun t a => (hx2 t).eval_piLp a
  have hxa : ∀ t a, StronglyMeasurable[ℱ t] (fun ω => x t ω a) := fun t a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
      (hq.x_adapted t)
  have hmom : ∀ a b, Integrable (fun ω => x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2) P ∧
      ∫ ω, x 0 ω a * x 0 ω b * olsErr y x β 0 ω ^ 2 ∂P = σ2 * sigmaXX P x a b := by
    intro a b
    have h1 := modq_mul_condExp (P := P) (ℱ.le 0) (hxa 0 a) (hxa 0 b) (hcoord 0 a) (hcoord 0 b)
      (fun ω => sq_nonneg _) (modq_err_memLp hq 0).integrable_sq (hq.homosk 0)
    rw [modq_sigma_shift h a b 0] at h1
    exact h1
  have hsm : smat P y x β = σ2 • sigmaXX P x := by
    ext a b
    simp only [smat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, olsG, PiLp.smul_apply]
    rw [← (hmom a b).2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  refine ⟨⟨⟨ℱ, fun a => ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩⟩, ?_, ?_⟩, hsm⟩
  · change StronglyMeasurable[ℱ (t + 1)] fun ω => olsErr y x β t ω * x t ω a
    exact (hq.err_adapted t).mul ((hxa t a).mono (ℱ.mono (Nat.le_succ t)))
  · exact (modq_err_memLp hq t).integrable_mul (hcoord t a)
  · change P[fun ω => olsErr y x β t ω * x t ω a | ℱ t] =ᵐ[P] 0
    have h1 := condExp_mul_of_stronglyMeasurable_left (hxa t a)
      ((hcoord t a).integrable_mul (modq_err_memLp hq t))
      ((modq_err_memLp hq t).integrable one_le_two)
    have he : (fun ω => olsErr y x β t ω * x t ω a) =
        (fun ω => x t ω a) * olsErr y x β t := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, hq.mds t] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp
  · refine MemLp.of_eval_piLp fun a => ?_
    refine (memLp_two_iff_integrable_sq ((((continuous_apply a).comp
      (PiLp.continuous_ofLp 2 _)).measurable.comp
        (setup_measurable_g h.meas_y h.meas_x β 0)).aestronglyMeasurable)).2 ?_
    refine (hmom a a).1.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, olsG, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [hsm, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hq.pos.ne') h.rank

/-! ### The stacked martingale difference sequence of Appendix 2.B -/

/-- Hayashi, (2.B.1), p. 166: the stacked vector `(εₜεₜ₋₁, …, εₜεₜ₋ₚ, xₜ'εₜ)'` at date
`t = s + p` (coordinates `Sum.inl j`, lag `j + 1`, and `Sum.inr a`). -/
noncomputable def modqG (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p s : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p ⊕ k) :=
  WithLp.toLp 2 (Sum.elim
    (fun j => olsErr y x β (s + p) ω * olsErr y x β (s + (p - (j + 1))) ω)
    (fun a => olsErr y x β (s + p) ω * x (s + p) ω a))

/-- Hayashi, (2.B.2), p. 167: `E(gₜgₜ') = [[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]`. -/
noncomputable def modqV (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (σ2 : ℝ) (p : ℕ) : Matrix (Fin p ⊕ k) (Fin p ⊕ k) ℝ :=
  Matrix.fromBlocks ((σ2 ^ 2) • 1) (σ2 • (modqMu P y x β p).transpose)
    (σ2 • modqMu P y x β p) (σ2 • sigmaXX P x)

/-- Hayashi, p. 167: the stacked vector is a martingale difference sequence ("this easily
follows from the Law of Total Expectations … and (2.10.15)"). -/
theorem modq_mds [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    IsMDSVec P (servecFiltration ℱ p) (modqG y x β p) := by
  have hS := modq_serialHyp h hq
  intro i
  rcases i with j | a
  · exact servec_mds hS p j
  · have hxa : StronglyMeasurable[ℱ (p + 0)] (fun ω => x p ω a) :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted p)
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
    · change StronglyMeasurable[ℱ (s + 1 + p)]
        fun ω => olsErr y x β (s + p) ω * x (s + p) ω a
      exact ((hq.err_adapted (s + p)).mono (ℱ.mono (by omega))).mul
        ((((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
          (hq.x_adapted (s + p))).mono (ℱ.mono (by omega)))
    · exact (modq_err_memLp hq _).integrable_mul ((modq_x_memLp h _).eval_piLp a)
    · change P[fun ω => olsErr y x β (s + p) ω * x (s + p) ω a | ℱ (s + p)] =ᵐ[P] 0
      have hm : StronglyMeasurable[ℱ (s + p)] (fun ω => x (s + p) ω a) :=
        ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
          (hq.x_adapted (s + p))
      have h1 := condExp_mul_of_stronglyMeasurable_left hm
        (((modq_x_memLp h _).eval_piLp a).integrable_mul (modq_err_memLp hq (s + p)))
        ((modq_err_memLp hq (s + p)).integrable one_le_two)
      have he : (fun ω => olsErr y x β (s + p) ω * x (s + p) ω a) =
          (fun ω => x (s + p) ω a) * olsErr y x β (s + p) := by
        funext ω
        simp [mul_comm]
      rw [he]
      filter_upwards [h1, hq.mds (s + p)] with ω h1ω h2ω
      rw [h1ω, Pi.mul_apply, h2ω]
      simp

/-- The stacked vector is measurable. -/
theorem modq_measurable (h : OLSAssumptions P y x β) (p s : ℕ) :
    Measurable (modqG y x β p s) := by
  have hε := setup_measurable_err h.meas_y h.meas_x β
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  rcases i with j | a
  · exact (hε _).mul (hε _)
  · exact (hε _).mul ((covstat_measurable_coord a).comp (h.meas_x _))

/-- Hayashi, p. 167: "clearly, `gₜ` is ergodic stationary" (a function of the path of
`(yₜ, xₜ)`). -/
theorem modq_erg [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (p : ℕ) :
    IsStrictlyStationary P (modqG y x β p) ∧ IsErgodicProc P (modqG y x β p) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hφ : Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k =>
      (WithLp.toLp 2 (Sum.elim
        (fun j : Fin p => ((z p).1 - inner ℝ (z p).2 β) *
          ((z (p - (j + 1))).1 - inner ℝ (z (p - (j + 1))).2 β))
        (fun a => ((z p).1 - inner ℝ (z p).2 β) * (z p).2 a)) :
        EuclideanSpace ℝ (Fin p ⊕ k)) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
    rcases i with j | a
    · exact (he.comp (measurable_pi_apply _)).mul (he.comp (measurable_pi_apply _))
    · exact (he.comp (measurable_pi_apply _)).mul
        ((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _)))
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  exact ⟨stat_comp_future hw h.stationary hφ, erg_comp_future h.ergodic hφ⟩

/-- The stacked vector has finite second moments (by (2.10.16), without fourth moments). -/
theorem modq_memLp [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p s : ℕ) : MemLp (modqG y x β p s) 2 P := by
  have hS := modq_serialHyp h hq
  refine MemLp.of_eval_piLp fun i => ?_
  rcases i with j | a
  · have hj := j.isLt
    exact serial_memLp_mul hS (by omega)
  · have hxa : StronglyMeasurable[ℱ (s + p)] (fun ω => x (s + p) ω a) :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted (s + p))
    have h1 := modq_mul_condExp (P := P) (ℱ.le (s + p)) hxa hxa
      ((modq_x_memLp h _).eval_piLp a) ((modq_x_memLp h _).eval_piLp a)
      (fun ω => sq_nonneg _) (modq_err_memLp hq (s + p)).integrable_sq (hq.homosk (s + p))
    refine (memLp_two_iff_integrable_sq ((((continuous_apply (Sum.inr a)).comp
      (PiLp.continuous_ofLp 2 _)).measurable.comp
        (modq_measurable h p s)).aestronglyMeasurable)).2 ?_
    refine h1.1.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp_apply, modqG, Sum.elim_inr]
    ring

/-- Hayashi, (2.B.2), p. 167: `E(gₜgₜ') = [[σ⁴Iₚ, σ²μ'], [σ²μ, σ²Σ_xx]]`. -/
theorem modq_cov [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    covMat P (modqG y x β p 0) = modqV P y x β σ2 p := by
  have hS := modq_serialHyp h hq
  have hsc := servec_cov hS p
  rw [mdsclt_covMat_eq (servec_mds hS p) 0] at hsc
  rw [mdsclt_covMat_eq (modq_mds h hq p) 0]
  have hxa : ∀ a, StronglyMeasurable[ℱ p] (fun ω => x p ω a) := fun a =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
      (hq.x_adapted p)
  have hxL : ∀ a, MemLp (fun ω => x p ω a) 2 P := fun a => (modq_x_memLp h p).eval_piLp a
  have hεj : ∀ j : Fin p, StronglyMeasurable[ℱ p] (olsErr y x β (p - (j + 1))) := fun j =>
    (hq.err_adapted _).mono (ℱ.mono (by have := j.isLt; omega))
  have hmix : ∀ (j : Fin p) (a : k),
      ∫ ω, olsErr y x β p ω * olsErr y x β (p - (j + 1)) ω *
        (olsErr y x β p ω * x p ω a) ∂P = σ2 * modqMu P y x β p a j := by
    intro j a
    have h1 := modq_mul_condExp (P := P) (ℱ.le p) (hεj j) (hxa a) (modq_err_memLp hq _) (hxL a)
      (fun ω => sq_nonneg _) (modq_err_memLp hq p).integrable_sq (hq.homosk p)
    have hmu := modq_mu_shift h j a (p - (j + 1))
    rw [show p - (j + 1) + (j + 1) = p by have := j.isLt; omega] at hmu
    rw [← hmu, show (∫ ω, x p ω a * olsErr y x β (p - (j + 1)) ω ∂P) =
      ∫ ω, olsErr y x β (p - (j + 1)) ω * x p ω a ∂P from
        integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _), ← h1.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  ext i i'
  rcases i with j | a <;> rcases i' with l | b
  · have := congrFun (congrFun hsc j) l
    simpa [modqG, servecG, modqV] using this
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    exact hmix j b
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
    rw [← hmix l a]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · simp only [Matrix.of_apply, modqG, PiLp.toLp_apply, Sum.elim_inr, zero_add,
      modqV, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul]
    have h1 := modq_mul_condExp (P := P) (ℱ.le p) (hxa a) (hxa b) (hxL a) (hxL b)
      (fun ω => sq_nonneg _) (modq_err_memLp hq p).integrable_sq (hq.homosk p)
    rw [← modq_sigma_shift h a b p, ← h1.2]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)

/-- Hayashi, p. 167: by the ergodic stationary martingale differences CLT,
`n^{−1/2} Σ_{s<n} gₛ →d N(0, E(gₜgₜ'))`. -/
theorem modq_clt [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, modqG y x β p s ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (modqV P y x β σ2 p)) := by
  obtain ⟨hst, herg⟩ := modq_erg h p
  have := theorem_14_11 (modq_mds h hq p) (modq_measurable h p) hst herg (modq_memLp h hq p 0)
  rwa [modq_cov h hq p] at this

/-- Dropping the last `p` terms of a normalised sum of a stationary sequence does not change its
limit in distribution. -/
theorem modq_clt_trunc [IsProbabilityMeasure P] {ι : Type*} [Finite ι]
    {G : ℕ → Ω → EuclideanSpace ℝ ι} (hG : ∀ s, Measurable (G s))
    (hst : IsStrictlyStationary P G) (p : ℕ) {ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure ν]
    (hclt : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, G s ω)
      atTop id (fun _ => P) ν) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), G s ω) atTop id
      (fun _ => P) ν := by
  let := Fintype.ofFinite ι
  have hid := stat_identDistrib hG hst
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt ?_ fun n => by
    have hs : Measurable fun ω => ∑ s ∈ Finset.range (n - p), G s ω :=
      Finset.measurable_sum _ fun s _ => hG s
    exact (hs.const_smul (√(n : ℝ))⁻¹).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hcj : Measurable fun z : EuclideanSpace ℝ ι => z j :=
    (continuous_apply j).comp (PiLp.continuous_ofLp 2 _) |>.measurable
  have hT : ∀ i ∈ Finset.range p, TendstoInMeasure P
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * G (n - p + i) ω j) atTop (fun _ => 0) := by
    intro i _
    exact serial_negligible (u := fun n ω => G (n - p + i) ω j)
      (fun n => hcj.comp (hG _)) fun n => by
        change IdentDistrib _ (fun ω => G (0 - p + i) ω j) P P
        rw [show 0 - p + i = i by omega]
        exact ((hid (n - p + i)).trans (hid i).symm).comp hcj
  have hS := setup_plim_sum (Finset.range p) hT
  simp only [Finset.sum_const_zero] at hS
  have hfin := cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) hS
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)
  simp only [zero_mul] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : n = (n - p) + p := by omega
  have hsum : ∑ s ∈ Finset.range n, G s ω =
      ∑ s ∈ Finset.range (n - p), G s ω + ∑ i ∈ Finset.range p, G (n - p + i) ω := by
    conv_lhs => rw [hn']
    rw [Finset.sum_range_add]
  have key : (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), G s ω -
      (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range n, G s ω =
        -((√(n : ℝ))⁻¹ • ∑ i ∈ Finset.range p, G (n - p + i) ω) := by
    rw [hsum, smul_add]
    abel
  simp only [Pi.sub_apply, key, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  ring

/-- Lagged ergodic averages: `(1/n) Σ_{s<n−L} φ(wₛ, wₛ₊₁, …) →p E φ(w₀, w₁, …)`. -/
theorem modq_plim_lag [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : (ℕ → ℝ × EuclideanSpace ℝ k) → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω => φ (procPath (modqW y x) ω)) P) (L : ℕ) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ s ∈ Finset.range (n - L), φ (tshift s (procPath (modqW y x) ω))) atTop
      (fun _ => ∫ ω, φ (procPath (modqW y x) ω) ∂P) := by
  have hw : ∀ t, Measurable (modqW y x t) := fun t => (h.meas_y t).prodMk (h.meas_x t)
  have hae := ergthm_path hw h.stationary h.ergodic hφ hint
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
  · exact (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      hφ.comp ((measurable_tshift s).comp (measurable_procPath hw)))).aestronglyMeasurable
  · filter_upwards [hae] with ω hω
    exact ergthm_tendsto_trunc hω L

/-! ### Residual-based autocovariances: (2.10.8)–(2.10.12) -/

/-- The OLS residual `eₜ = yₜ − xₜ'b` of the regression on the first `n` observations. -/
noncomputable def modqRes (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (n t : ℕ) (ω : Ω) :
    ℝ :=
  y t ω - inner ℝ (x t ω) (olsB y x n ω)

/-- Hayashi, (2.10.9), p. 144: `γ̂ = (γ̂₁, …, γ̂ₚ)'` from the OLS residuals. -/
noncomputable def gammaResVec (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaHat (modqRes y x n) (j + 1) n ω

/-- Hayashi, (2.10.8), p. 144: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'` from the OLS residuals. -/
noncomputable def rhoResVec (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => rhoHat (modqRes y x n) (j + 1) n ω

/-- Hayashi, (2.10.10), p. 145: `(1/n) Σ_{t=L}^{n−1} (xₜ₋ₗεₜ + xₜεₜ₋ₗ)`. -/
noncomputable def modqC (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) : EuclideanSpace ℝ k :=
  (n : ℝ)⁻¹ • ∑ s ∈ Finset.range (n - L),
    (olsErr y x β (s + L) ω • x s ω + olsErr y x β s ω • x (s + L) ω)

/-- Hayashi, (2.10.10), p. 145: `(1/n) Σ_{t=L}^{n−1} xₜxₜ₋ₗ'`. -/
noncomputable def modqD (x : ℕ → Ω → EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) : Matrix k k ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L), x (s + L) ω a * x s ω b

omit [Fintype k] [DecidableEq k] mΩ in
/-- The coordinates of `modqC`. -/
theorem modq_C_apply [Fintype k] (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) (a : k) :
    modqC y x β L n ω a = (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      (olsErr y x β (s + L) ω * x s ω a + olsErr y x β s ω * x (s + L) ω a) := by
  simp [modqC, Finset.sum_apply]

omit [DecidableEq k] in
/-- `⟪u, v⟫ = Σₐ uₐvₐ`. -/
theorem modq_inner (u v : EuclideanSpace ℝ k) : inner ℝ u v = ∑ a, u a * v a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

omit mΩ in
/-- `eₜ = εₜ − xₜ'(b − β)` (2.3.9). -/
theorem modq_res_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (n t : ℕ) (ω : Ω) :
    modqRes y x n t ω = olsErr y x β t ω - ∑ a, x t ω a * (olsB y x n ω - β) a := by
  rw [← modq_inner, inner_sub_right, modqRes, olsErr]
  ring

omit mΩ in
/-- Hayashi, (2.10.10), p. 145: with `d = b − β`,
`γ̂ₗ = γ̃ₗ − cₗ'd + d'Dₗd`, `cₗ = (1/n) Σ (xₜ₋ₗεₜ + xₜεₜ₋ₗ)`, `Dₗ = (1/n) Σ xₜxₜ₋ₗ'`. -/
theorem modq_resid_prod (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (L n : ℕ) (ω : Ω) :
    gammaHat (modqRes y x n) L n ω = gammaHat (olsErr y x β) L n ω -
      ∑ a, modqC y x β L n ω a * (olsB y x n ω - β) a +
        ∑ a, ∑ b, (olsB y x n ω - β) a * (olsB y x n ω - β) b * modqD x L n ω a b := by
  set d := olsB y x n ω - β
  set ε := olsErr y x β
  simp only [gammaHat, modq_res_eq y x β n, modq_C_apply, modqD, Matrix.of_apply]
  -- move the sums over coordinates inside the sum over dates
  have h1 : ∑ a, ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      (ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a)) * d a =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L), (ε (s + L) ω * ∑ a, x s ω a * d a +
        ε s ω * ∑ a, x (s + L) ω a * d a) := by
    calc _ = ∑ a, ∑ s ∈ Finset.range (n - L), (n : ℝ)⁻¹ *
          ((ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a) * d a) :=
          Finset.sum_congr rfl fun a _ => by rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ s ∈ Finset.range (n - L), ∑ a, (n : ℝ)⁻¹ *
          ((ε (s + L) ω * x s ω a + ε s ω * x (s + L) ω a) * d a) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum, Finset.mul_sum (s := Finset.univ) (a := ε (s + L) ω),
            Finset.mul_sum (s := Finset.univ) (a := ε s ω), ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
  have h2 : ∑ a, ∑ b, d a * d b * ((n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
      x (s + L) ω a * x s ω b) =
      (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - L),
        (∑ a, x (s + L) ω a * d a) * ∑ b, x s ω b * d b := by
    calc _ = ∑ a, ∑ b, ∑ s ∈ Finset.range (n - L),
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ a, ∑ s ∈ Finset.range (n - L), ∑ b,
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.range (n - L), ∑ a, ∑ b,
          (n : ℝ)⁻¹ * (x (s + L) ω a * d a * (x s ω b * d b)) := Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  rw [h1, h2, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-! ### Probability limits of the sample moments in (2.10.12) -/

omit [DecidableEq k] in
/-- (2.10.15) gives `E(Uεₜ) = 0` for every square integrable `ℱ t`-measurable `U`. -/
theorem modq_orth [IsProbabilityMeasure P] (hq : ModQHyp P ℱ y x β σ2) (t : ℕ) {U : Ω → ℝ}
    (hU : StronglyMeasurable[ℱ t] U) (hU2 : MemLp U 2 P) :
    ∫ ω, U ω * olsErr y x β t ω ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left hU (hU2.integrable_mul (modq_err_memLp hq t))
    ((modq_err_memLp hq t).integrable one_le_two)
  have he : (fun ω => U ω * olsErr y x β t ω) = U * olsErr y x β t := rfl
  rw [he, ← integral_condExp (ℱ.le t), integral_congr_ae h1]
  have h2 : (U * P[olsErr y x β t | ℱ t]) =ᵐ[P] fun _ => (0 : ℝ) := by
    filter_upwards [hq.mds t] with ω hω
    simp [hω]
  rw [integral_congr_ae h2]
  simp

/-- Hayashi, (2.10.13), p. 146, with (2.10.15):
`(1/n) Σ (xₜ₋ⱼεₜ + xₜεₜ₋ⱼ) →p E(xₜ₋ⱼεₜ) + E(xₜεₜ₋ⱼ) = 0 + μⱼ`. -/
theorem modq_plim_C [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) (a : k) :
    TendstoInMeasure P (fun n ω => modqC y x β (j + 1) n ω a) atTop
      (fun _ => modqMu P y x β p a j) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hc : ∀ t, Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z t).2 a := fun t =>
    (covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply t))
  have hxa : ∀ t, MemLp (fun ω => x t ω a) 2 P := fun t => (modq_x_memLp h t).eval_piLp a
  have hA := modq_plim_lag h (φ := fun z => ((z (j + 1)).1 - inner ℝ (z (j + 1)).2 β) * (z 0).2 a)
    ((he.comp (measurable_pi_apply _)).mul (hc 0))
    ((modq_err_memLp hq (j + 1)).integrable_mul (hxa 0)) (j + 1)
  have hB := modq_plim_lag h (φ := fun z => ((z 0).1 - inner ℝ (z 0).2 β) * (z (j + 1)).2 a)
    ((he.comp (measurable_pi_apply _)).mul (hc _))
    ((modq_err_memLp hq 0).integrable_mul (hxa _)) (j + 1)
  have hA0 : ∫ ω, ((procPath (modqW y x) ω (j + 1)).1 -
      inner ℝ (procPath (modqW y x) ω (j + 1)).2 β) * (procPath (modqW y x) ω 0).2 a ∂P = 0 := by
    have hU : StronglyMeasurable[ℱ (j + 1)] (fun ω => x 0 ω a) :=
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (hq.x_adapted 0)).mono (ℱ.mono (Nat.zero_le _))
    rw [← modq_orth hq (j + 1) hU (hxa 0)]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hB0 : ∫ ω, ((procPath (modqW y x) ω 0).1 - inner ℝ (procPath (modqW y x) ω 0).2 β) *
      (procPath (modqW y x) ω (j + 1)).2 a ∂P = modqMu P y x β p a j := by
    rw [modqMu, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  rw [hA0] at hA
  rw [hB0] at hB
  have hsum := cmt_plim_add hA hB
  rw [zero_add] at hsum
  refine hsum.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp only [modq_C_apply, Finset.sum_add_distrib, mul_add]
  rfl

/-- `(1/n) Σ xₜxₜ₋ₗ' →p E(xₗx₀')` (the Ergodic Theorem). -/
theorem modq_plim_D [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (L : ℕ) (a b : k) :
    TendstoInMeasure P (fun n ω => modqD x L n ω a b) atTop
      (fun _ => ∫ ω, x L ω a * x 0 ω b ∂P) := by
  have hc : ∀ t (c : k), Measurable fun z : ℕ → ℝ × EuclideanSpace ℝ k => (z t).2 c :=
    fun t c => (covstat_measurable_coord c).comp (measurable_snd.comp (measurable_pi_apply t))
  have h1 := modq_plim_lag h (φ := fun z => (z L).2 a * (z 0).2 b) ((hc L a).mul (hc 0 b))
    (((modq_x_memLp h L).eval_piLp a).integrable_mul ((modq_x_memLp h 0).eval_piLp b)) L
  exact h1

/-! ### Proposition 2.10 -/

/-- Hayashi, p. 167: `C'` of Appendix 2.B in the form `A = [Iₚ, −μ'Σ_xx⁻¹]`, so that
`√n γ̂ ≈ A √n ḡ` with `ḡ` the mean of the stacked vector. -/
noncomputable def modqA (P : Measure Ω) (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p : ℕ) : Matrix (Fin p) (Fin p ⊕ k) ℝ :=
  Matrix.fromCols 1 (-((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹))

/-- Hayashi, p. 168: `C'E(gₜgₜ')C = σ⁴Iₚ − σ²μ'Σ_xx⁻¹μ = σ⁴(Iₚ − Φ)`. -/
theorem modq_AVA {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k}
    {β : EuclideanSpace ℝ k} (hdet : (sigmaXX P x).det ≠ 0) {σ2 : ℝ} (hσ : σ2 ≠ 0) (p : ℕ) :
    modqA P y x β p * modqV P y x β σ2 p * (modqA P y x β p).transpose =
      σ2 ^ 2 • (1 - modqPhi P y x β σ2 p) := by
  rw [modqA, modqV, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromRows, modqPhi]
  set M := modqMu P y x β p
  set S := sigmaXX P x
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.2 hdet)
  have hX2 : (1 : Matrix (Fin p) (Fin p) ℝ) * (σ2 • M.transpose) +
      -(M.transpose * S⁻¹) * (σ2 • S) = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_smul, hSS, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
  rw [hX2, Matrix.zero_mul, add_zero, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_smul, smul_sub, smul_smul,
    show σ2 ^ 2 * σ2⁻¹ = σ2 by field_simp]
  abel

omit [DecidableEq k] in
/-- `fromCols 1 (−C'S)` applied to `w`: coordinate `j` is `w_{inl j} − Σᵦ Cᵦⱼ Σₐ Sᵦₐ w_{inr a}`. -/
theorem modq_B_apply {p : ℕ} (C : Matrix k (Fin p) ℝ) (S : Matrix k k ℝ)
    (w : EuclideanSpace ℝ (Fin p ⊕ k)) (j : Fin p) :
    mulVecE (Matrix.fromCols 1 (-(C.transpose * S))) w j =
      w (Sum.inl j) - ∑ b, C b j * ∑ a, S b a * w (Sum.inr a) := by
  rw [slutsky_mulVecE_apply, Fintype.sum_sum_type]
  simp only [Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

omit mΩ [DecidableEq k] in
/-- `√n γ̃ₗ` with known mean splits into the first `p − l` products and the normalised sum of
the first block of the stacked vector (`n ≥ p`). -/
theorem modq_gamma_tilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p n : ℕ} (hn : p ≤ n) (j : Fin p) (ω : Ω) :
    √(n : ℝ) * gammaHat (olsErr y x β) (j + 1) n ω =
      (√(n : ℝ))⁻¹ * ∑ u ∈ Finset.range (p - (j + 1)),
        olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω +
      (√(n : ℝ))⁻¹ * ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j) := by
  rw [gammaHat, ← mul_assoc, clt_sqrt_mul_inv, servec_sum_split _ hn j ω, mul_add]
  rfl

omit mΩ in
/-- Hayashi, (2.3.8) with the first `p` dates split off: for `n ≥ p`,
`√n(b − β) = S_xx⁻¹ n^{−1/2}(Σ_{t<p} gₜ + Σ_{s<n−p} g_{s+p}) + √n(S_xx⁻¹S_xx − I)β`. -/
theorem modq_sqrt_d (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p n : ℕ} (hn : p ≤ n) (ω : Ω) (b : k) :
    √(n : ℝ) * (olsB y x n ω - β) b =
      ∑ a, (sxx x n ω)⁻¹ b a * ((√(n : ℝ))⁻¹ * ((∑ t ∈ Finset.range p, olsG y x β t ω) a +
        ∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω a)) +
      √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b := by
  rw [setup_b_sub_beta y x β n ω]
  simp only [PiLp.add_apply, mul_add, slutsky_mulVecE_apply]
  congr 1
  have hg : gbar y x β n ω = (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n, olsG y x β t ω := rfl
  have hsplit : ∑ t ∈ Finset.range n, olsG y x β t ω =
      ∑ t ∈ Finset.range p, olsG y x β t ω + ∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω := by
    rw [show n = p + (n - p) by omega, Finset.sum_range_add]
    congr 1
    · rw [show p + (n - p) - p = n - p by omega]
      exact Finset.sum_congr rfl fun s _ => by rw [add_comm]
  rw [hg, hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
  rw [show √(n : ℝ) * ((sxx x n ω)⁻¹ b a * ((n : ℝ)⁻¹ * ((∑ t ∈ Finset.range p,
      olsG y x β t ω) a + (∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω) a))) =
      (sxx x n ω)⁻¹ b a * ((√(n : ℝ) * (n : ℝ)⁻¹) * ((∑ t ∈ Finset.range p,
      olsG y x β t ω) a + (∑ s ∈ Finset.range (n - p), olsG y x β (s + p) ω) a)) by ring,
    clt_sqrt_mul_inv]
  simp [WithLp.ofLp_sum, Finset.sum_apply, mul_add]

/-- The coordinates of `cₗ` are measurable. -/
theorem modq_measurable_C (h : OLSAssumptions P y x β) (L n : ℕ) (a : k) :
    Measurable fun ω => modqC y x β L n ω a := by
  have hε := setup_measurable_err h.meas_y h.meas_x β
  have hxc : ∀ t, Measurable fun ω => x t ω a := fun t =>
    (covstat_measurable_coord a).comp (h.meas_x t)
  simp only [modq_C_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun s _ =>
    ((hε _).mul (hxc _)).add ((hε _).mul (hxc _)))

/-- The residual autocovariances are measurable. -/
theorem modq_measurable_gammaRes (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • gammaResVec y x p n ω := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hg : Measurable fun ω => gammaResVec y x p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      measurable_const.mul (Finset.measurable_sum _ fun s _ => (hR _).mul (hR _)))
  exact hg.const_smul (√(n : ℝ))

/-- `n^{−1/2} Σ_{s<n−p} gₛ` for the stacked vector. -/
noncomputable def modqWn (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p ⊕ k) :=
  (√(n : ℝ))⁻¹ • ∑ s ∈ Finset.range (n - p), modqG y x β p s ω

/-- The `K × p` matrix with columns `c₁, …, cₚ`. -/
noncomputable def modqCm (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => modqC y x β (j + 1) n ω a

/-- The sample counterpart `[Iₚ, −c'S_xx⁻¹]` of `A`. -/
noncomputable def modqBn (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p ⊕ k) ℝ :=
  Matrix.fromCols 1 (-((modqCm y x β p n ω).transpose * (sxx x n ω)⁻¹))

/-- `S_xx⁻¹ n^{−1/2} Σ_{t<p} gₜ + √n(S_xx⁻¹S_xx − I)β`, the discrepancy between `√n(b − β)` and
`S_xx⁻¹` times the second block of `modqWn`. -/
noncomputable def modqE (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (p n : ℕ) (ω : Ω) (b : k) : ℝ :=
  ∑ a, (sxx x n ω)⁻¹ b a * ((√(n : ℝ))⁻¹ * (∑ t ∈ Finset.range p, olsG y x β t ω) a) +
    √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b

/-- `[Iₚ, −c'S_xx⁻¹] →p A`. -/
theorem modq_plim_Bn [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqBn y x β p) (modqA P y x β p) := by
  have hSi := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hCt : PlimMat P (fun n ω => (modqCm y x β p n ω).transpose)
      (modqMu P y x β p).transpose := fun j a => modq_plim_C h hq j a
  have hprod := cmt_plimMat_mul hCt hSi
  intro i c
  rcases c with l | a
  · simp only [modqBn, modqA, Matrix.fromCols_apply_inl]
    exact modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  · simp only [modqBn, modqA, Matrix.fromCols_apply_inr, Matrix.neg_apply]
    exact theorem_6_6 (hprod i a) continuous_neg.continuousAt

/-- `[Iₚ, −c'S_xx⁻¹]` is measurable. -/
theorem modq_measurable_Bn (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable (modqBn y x β p n) := by
  have hSm : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  refine Measurable.of_eval_matrix _ fun i c => ?_
  rcases c with l | a
  · simp only [modqBn, Matrix.fromCols_apply_inl]
    exact measurable_const
  · simp only [modqBn, Matrix.fromCols_apply_inr, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, modqCm, Matrix.of_apply]
    exact (Finset.measurable_sum _ fun b _ =>
      (modq_measurable_C h _ n b).mul hSm.eval_matrix).neg

/-- Hayashi, p. 167: `[Iₚ, −c'S_xx⁻¹] n^{−1/2} Σ gₛ →d N(0, σ⁴(Iₚ − Φ))` (Lemma 2.4(c)). -/
theorem modq_clt_B [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun n ω => mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω)) atTop
      id (fun _ => P) (multivariateGaussian 0 (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p))) := by
  have hW := modq_clt_trunc (modq_measurable h p) (modq_erg h p).1 p (modq_clt h hq p)
  have hV : (modqV P y x β σ2 p).PosSemidef := by
    rw [← modq_cov h hq p]
    exact clt_covMat_posSemidef (modq_memLp h hq p 0)
  have hWm : ∀ n, Measurable (modqWn y x β p n) := fun n => by
    have hs : Measurable fun ω => ∑ s ∈ Finset.range (n - p), modqG y x β p s ω :=
      Finset.measurable_sum _ fun s _ => modq_measurable h p s
    exact hs.const_smul (√(n : ℝ))⁻¹
  have hY := lemma_2_4_c_gaussian hV hW (modq_plim_Bn h hq p) fun n =>
    (setup_measurable_mulVecE.comp ((modq_measurable_Bn h p n).prodMk (hWm n))).aemeasurable
  simp only [modq_AVA h.rank hq.pos.ne' p] at hY
  exact hY

/-- `modqE →p 0`. -/
theorem modq_plim_E [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (p : ℕ) (b : k) :
    TendstoInMeasure P (fun n ω => modqE y x β p n ω b) atTop (fun _ => 0) := by
  have hSi := cmt_plimMat_inv (setup_plim_sxx h) h.rank
  have hFa : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      (∑ t ∈ Finset.range p, olsG y x β t ω) a) atTop (fun _ => 0) := fun a => by
    have hm : Measurable fun ω => (∑ t ∈ Finset.range p, olsG y x β t ω) a :=
      ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
        (Finset.measurable_sum _ fun t _ => setup_measurable_g h.meas_y h.meas_x β t)
    exact serial_negligible (u := fun _ => _) (fun _ => hm) fun _ =>
      IdentDistrib.refl hm.aemeasurable
  have hR0 := modes_tendstoInMeasure_euclidean_iff.1
    (setup_plim_inv_mul_sub (setup_plim_sxx h) h.rank (fun n => √(n : ℝ)) β) b
  have hR : TendstoInMeasure P (fun (n : ℕ) ω =>
      √(n : ℝ) * mulVecE ((sxx x n ω)⁻¹ * sxx x n ω - 1) β b) atTop (fun _ => 0) :=
    hR0.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => rfl)
      (ae_of_all _ fun ω => by simp)
  have h1 := setup_plim_sum Finset.univ fun a _ => cmt_plim_mul (hSi b a) (hFa a)
  simp only [mul_zero, Finset.sum_const_zero] at h1
  have h2 := cmt_plim_add h1 hR
  simp only [add_zero] at h2
  exact h2

/-- `Σᵦ cᵦ Eᵦ →p 0`. -/
theorem modq_plim_T2 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) :
    TendstoInMeasure P (fun n ω => ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b) atTop
      (fun _ => 0) := by
  have h1 := setup_plim_sum Finset.univ fun b _ =>
    cmt_plim_mul (modq_plim_C h hq j b) (modq_plim_E h p b)
  simp only [mul_zero, Finset.sum_const_zero] at h1
  exact h1

/-- `bⱼ − βⱼ →p 0` (Proposition 2.1(a)). -/
theorem modq_plim_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (b : k) :
    TendstoInMeasure P (fun n ω => (olsB y x n ω - β) b) atTop (fun _ => 0) := by
  have h0 : TendstoInMeasure P (fun n ω => olsB y x n ω - β) atTop 0 :=
    modes_tendstoInMeasure_iff_sub.1 (prop_2_1_a h)
  have h1 := modes_tendstoInMeasure_euclidean_iff.1 h0 b
  exact h1

/-- `√n(bⱼ − βⱼ) = O_p(1)` (Proposition 2.1(b)). -/
theorem modq_isOpOne_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h25 : Assumption25 P y x β) (a : k) :
    IsOpOne P (fun (n : ℕ) ω => √(n : ℝ) * (olsB y x n ω - β) a) := by
  have h1 := (prop_2_1_b h h25).continuous_comp (g := fun z : EuclideanSpace ℝ k => z a)
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
  exact stochorder_isOpOne_of_tendstoInDistribution h1

/-- The last term of (2.10.12), `√n(b − β)'Dₗ(b − β) →p 0` (Lemma 2.4(b)). -/
theorem modq_plim_T3 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (L : ℕ) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b,
      √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b * modqD x L n ω a b) atTop
      (fun _ => 0) := by
  have h25 := (modq_assumption25 h hq).1
  have hd := modq_plim_d (k := k) h
  have hOp := modq_isOpOne_d h h25
  have hu : ∀ a b, TendstoInMeasure P (fun n ω => (olsB y x n ω - β) b * modqD x L n ω a b)
      atTop 0 := fun a b => by
    have h0 := cmt_plim_mul (hd b) (modq_plim_D h L a b)
    rw [zero_mul] at h0
    exact h0
  have hv : ∀ a b, TendstoInMeasure P (fun (n : ℕ) ω => (olsB y x n ω - β) b *
      modqD x L n ω a b * (√(n : ℝ) * (olsB y x n ω - β) a)) atTop (fun _ => 0) :=
    fun a b => stochorder_isop_mul_isOpOne (hu a b) (hOp a)
  have hw : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, (olsB y x n ω - β) b *
      modqD x L n ω a b * (√(n : ℝ) * (olsB y x n ω - β) a)) atTop (fun _ => 0) := fun a => by
    have h2 := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun b _ => hv a b
    simp only [Finset.sum_const_zero] at h2
    exact h2
  have h1 := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ => hw a
  simp only [Finset.sum_const_zero] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit mΩ in
/-- The algebra of Appendix 2.B: for `n ≥ p`,
`√n γ̂ⱼ − (Bₙ Wₙ)ⱼ = n^{−1/2}Σ_{u<p−j}εᵤ₊ⱼεᵤ − Σᵦ cⱼᵦEᵦ + √n(b − β)'Dⱼ(b − β)`. -/
theorem modq_decomp (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    {p n : ℕ} (hn : p ≤ n) (ω : Ω) (j : Fin p) :
    √(n : ℝ) * gammaHat (modqRes y x n) (j + 1) n ω -
      mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω) j =
      (√(n : ℝ))⁻¹ * ∑ u ∈ Finset.range (p - (j + 1)),
        olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω -
      ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b +
      ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b *
        modqD x (j + 1) n ω a b := by
  have hkey : ∀ b, √(n : ℝ) * (olsB y x n ω - β) b -
      ∑ a, (sxx x n ω)⁻¹ b a * modqWn y x β p n ω (Sum.inr a) = modqE y x β p n ω b :=
    fun b => by
      rw [modq_sqrt_d y x β hn ω b, modqE, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hG : ∀ s, modqG y x β p s ω (Sum.inr a) = olsG y x β (s + p) ω a := fun s => by
        simp [modqG, olsG]
      simp only [modqWn, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, hG]
      ring
  have hsum : ∑ b, modqCm y x β p n ω b j * (√(n : ℝ) * (olsB y x n ω - β) b) -
      ∑ b, modqCm y x β p n ω b j * ∑ a, (sxx x n ω)⁻¹ b a * modqWn y x β p n ω (Sum.inr a) =
      ∑ b, modqC y x β (j + 1) n ω b * modqE y x β p n ω b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_sub, hkey b]
    rfl
  have hW : modqWn y x β p n ω (Sum.inl j) = (√(n : ℝ))⁻¹ *
      ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j) := by
    simp [modqWn, WithLp.ofLp_sum, Finset.sum_apply]
  rw [modq_resid_prod y x β (j + 1) n ω, modqBn, modq_B_apply, hW]
  have hγ := modq_gamma_tilde y x β hn j ω
  calc _ = (√(n : ℝ) * gammaHat (olsErr y x β) (j + 1) n ω -
        (√(n : ℝ))⁻¹ * ∑ s ∈ Finset.range (n - p), modqG y x β p s ω (Sum.inl j)) -
        (∑ b, modqCm y x β p n ω b j * (√(n : ℝ) * (olsB y x n ω - β) b) -
          ∑ b, modqCm y x β p n ω b j * ∑ a, (sxx x n ω)⁻¹ b a *
            modqWn y x β p n ω (Sum.inr a)) +
        ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * (olsB y x n ω - β) b *
          modqD x (j + 1) n ω a b := by
        simp only [modqCm, Matrix.of_apply, mul_sub, mul_add, Finset.mul_sum]
        ring_nf
    _ = _ := by
        rw [hsum, hγ]
        ring

/-- Hayashi, **Proposition 2.10** (pp. 146–147), (2.10.17) for `γ̂`, proved as in Appendix 2.B:
under Assumptions 2.1, 2.2, 2.4, (2.10.15) and (2.10.16), the autocovariances of the OLS residuals
satisfy `√n γ̂ →d N(0, σ⁴(Iₚ − Φ))`, `Φ = μ'Σ_xx⁻¹μ/σ²` (2.10.18). -/
theorem prop_2_10_gamma [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • gammaResVec y x p n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p))) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (modq_clt_B h hq p) ?_ fun n =>
    (modq_measurable_gammaRes h p n).aemeasurable
  rw [modes_tendstoInMeasure_euclidean_iff]
  intro j
  have hε := setup_measurable_err h.meas_y h.meas_x β
  have hm : Measurable fun ω => ∑ u ∈ Finset.range (p - (j + 1)),
      olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω :=
    Finset.measurable_sum _ fun u _ => (hε _).mul (hε _)
  have hT1 : TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ u ∈ Finset.range (p - (j + 1)), olsErr y x β (u + (j + 1)) ω * olsErr y x β u ω) atTop
      (fun _ => 0) :=
    serial_negligible (u := fun _ => _) (fun _ => hm) fun _ => IdentDistrib.refl hm.aemeasurable
  have hfin := cmt_plim_add (cmt_plim_add hT1 (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ))
    (modq_plim_T2 h hq j) (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds)))
    (modq_plim_T3 h hq (j + 1))
  simp only [zero_mul, add_zero] at hfin
  refine hfin.congr' ?_ (ae_of_all _ fun ω => by simp)
  filter_upwards [eventually_ge_atTop p] with n hn
  refine Eventually.of_forall fun ω => ?_
  have := modq_decomp y x β hn ω j
  change _ = √(n : ℝ) * gammaHat (modqRes y x n) (j + 1) n ω -
    (mulVecE (modqBn y x β p n ω) (modqWn y x β p n ω)) j
  linarith [this]

/-- Hayashi, p. 145: `γ̂₀ = (1/n) Σ eₜ² →p σ²` (Review Question 2.3.5 with `b` consistent). -/
theorem modq_plim_gamma0 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) :
    TendstoInMeasure P (fun n ω => gammaHat (modqRes y x n) 0 n ω) atTop (fun _ => σ2) := by
  have h1 := ols_review_2_3_5 h.meas_y h.meas_x h.stationary h.ergodic h.x_sq h.g_int
    (modq_err_memLp hq 0).integrable_sq (prop_2_1_a h)
  rw [serial_integral_sq (modq_serialHyp h hq) 0] at h1
  refine h1.congr_left fun n => Eventually.of_forall fun ω => ?_
  simp [gammaHat, modqRes, sq]

/-- `σ⁴(Iₚ − Φ) = A E(gₜgₜ') A'` is positive semidefinite. -/
theorem modq_psd [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p)).PosSemidef := by
  have hV : (modqV P y x β σ2 p).PosSemidef := by
    rw [← modq_cov h hq p]
    exact clt_covMat_posSemidef (modq_memLp h hq p 0)
  have h1 := hV.mul_mul_conjTranspose_same (modqA P y x β p)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, modq_AVA h.rank hq.pos.ne' p] at h1
  exact h1

/-- `Iₚ − Φ` is positive semidefinite. -/
theorem modq_psd_one [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) : (1 - modqPhi P y x β σ2 p).PosSemidef := by
  have h1 := (modq_psd h hq p).smul (inv_nonneg.2 (sq_nonneg σ2))
  rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hq.pos.ne'), one_smul] at h1

/-- Hayashi, **Proposition 2.10** (pp. 146–147), (2.10.17) for `ρ̂`: `√n ρ̂ →d N(0, Iₚ − Φ)`
(Appendix 2.B, p. 168: `√n ρ̂ ~ₐ √n γ̂/σ²`). -/
theorem prop_2_10_rho [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoResVec y x p n ω) atTop id
      (fun _ => P) (multivariateGaussian 0 (1 - modqPhi P y x β σ2 p)) := by
  have hpos := hq.pos
  have hinv : TendstoInMeasure P (fun n ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹) atTop
      (fun _ => σ2⁻¹) := theorem_6_6 (modq_plim_gamma0 h hq) (continuousAt_inv₀ hpos.ne')
  have hA : PlimMat P (fun n ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹ •
      (1 : Matrix (Fin p) (Fin p) ℝ)) (σ2⁻¹ • 1) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a a = σ2⁻¹ := by simp
      rw [e1]
      refine hinv.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp
    · have h0 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) atTop (fun _ => 0) :=
        modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
      have e1 : (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)) a b = 0 := by simp [hab]
      rw [e1]
      refine h0.congr_left fun n => Eventually.of_forall fun ω => ?_
      simp [hab]
  have hR : ∀ t n, Measurable (modqRes y x n t) := fun t n =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hAm : ∀ n, Measurable fun ω => (gammaHat (modqRes y x n) 0 n ω)⁻¹ •
      (1 : Matrix (Fin p) (Fin p) ℝ) := fun n =>
    (measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      (hR _ n).mul (hR _ n))).inv.smul_const _
  have hm : ∀ n, AEMeasurable (fun ω => mulVecE
      ((gammaHat (modqRes y x n) 0 n ω)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ))
      (√(n : ℝ) • gammaResVec y x p n ω)) P := fun n =>
    (setup_measurable_mulVecE.comp ((hAm n).prodMk (modq_measurable_gammaRes h p n))).aemeasurable
  have h1 := lemma_2_4_c_gaussian (modq_psd h hq p) (prop_2_10_gamma h hq p) hA hm
  have hV : σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) * (σ2 ^ 2 • (1 - modqPhi P y x β σ2 p)) *
      (σ2⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ)).transpose = 1 - modqPhi P y x β σ2 p := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul, Matrix.one_mul,
      smul_mul_smul, Matrix.mul_one]
    rw [show σ2⁻¹ * σ2 ^ 2 * σ2⁻¹ = 1 by field_simp, one_smul]
  simp only [hV] at h1
  exact h1.congr (fun n => Eventually.of_forall fun ω =>
    (servec_rho_eq (modqRes y x n) p n ω).symm) .rfl

/-- Hayashi, (2.10.19), p. 147: `μ̂ⱼ = (1/n) Σ_{t=j}^{n−1} xₜeₜ₋ⱼ`, the columns of the `K × p`
matrix `μ̂`. -/
noncomputable def modqMuHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : Matrix k (Fin p) ℝ :=
  Matrix.of fun a j => (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - (j + 1)),
    x (s + (j + 1)) ω a * modqRes y x n s ω

/-- Hayashi, (2.10.19), p. 147: `Φ̂ = μ̂'S_xx⁻¹μ̂/s²`. -/
noncomputable def modqPhiHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (p n : ℕ)
    (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  (olsS2L y x n ω)⁻¹ • ((modqMuHat y x p n ω).transpose * (sxx x n ω)⁻¹ * modqMuHat y x p n ω)

omit mΩ in
/-- `μ̂ⱼ = (1/n) Σ xₜεₜ₋ⱼ − [(1/n) Σ xₜxₜ₋ⱼ'](b − β)` ((2.3.9)). -/
theorem modq_muHat_eq (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) {p : ℕ} (n : ℕ) (ω : Ω) (a : k) (j : Fin p) :
    modqMuHat y x p n ω a j = (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - (j + 1)),
      x (s + (j + 1)) ω a * olsErr y x β s ω -
      ∑ b, modqD x (j + 1) n ω a b * (olsB y x n ω - β) b := by
  simp only [modqMuHat, Matrix.of_apply, modq_res_eq y x β n, mul_sub, Finset.sum_sub_distrib,
    modqD]
  congr 1
  calc _ = ∑ s ∈ Finset.range (n - (j + 1)), ∑ b, (n : ℝ)⁻¹ * (x (s + (j + 1)) ω a * x s ω b) *
        (olsB y x n ω - β) b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- `μ̂ⱼ →p μⱼ`: `μ̂ⱼ = (1/n) Σ xₜεₜ₋ⱼ − [(1/n) Σ xₜxₜ₋ⱼ'](b − β)`. -/
theorem modq_plim_muHat [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqMuHat y x p) (modqMu P y x β p) := by
  intro a j
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have h1 := modq_plim_lag h (φ := fun z => (z (j + 1)).2 a * ((z 0).1 - inner ℝ (z 0).2 β))
    (((covstat_measurable_coord a).comp (measurable_snd.comp (measurable_pi_apply _))).mul
      (he.comp (measurable_pi_apply 0)))
    (((modq_x_memLp h _).eval_piLp a).integrable_mul (modq_err_memLp hq 0)) (j + 1)
  have hd := modq_plim_d (k := k) h
  have h2 : TendstoInMeasure P (fun n ω => ∑ b, modqD x (j + 1) n ω a b *
      (olsB y x n ω - β) b) atTop (fun _ => 0) := by
    have h3 := setup_plim_sum Finset.univ fun b _ => cmt_plim_mul (modq_plim_D h (j + 1) a b)
      (hd b)
    simp only [mul_zero, Finset.sum_const_zero] at h3
    exact h3
  have h4 := cmt_plim_add h1 (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) h2
    (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
  simp only [zero_mul, add_zero] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = modqMuHat y x p n ω a j
  rw [modq_muHat_eq y x β n ω a j]
  simp only [tshift_apply, procPath_apply, modqW, add_zero, olsErr]
  ring

/-- Hayashi, (2.10.19), p. 147: "by the Ergodic Theorem, `Φ` is consistently estimated by its
sample counterpart", `Φ̂ →p Φ` (with `s² →p σ²`, Proposition 2.2). -/
theorem eq_2_10_19 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (p : ℕ) :
    PlimMat P (modqPhiHat y x p) (modqPhi P y x β σ2 p) := by
  have hs2 := prop_2_2 h (modq_err_memLp hq 0).integrable_sq
  rw [serial_integral_sq (modq_serialHyp h hq) 0] at hs2
  have hinv := theorem_6_6 hs2 (continuousAt_inv₀ hq.pos.ne')
  have hM := modq_plim_muHat h hq p
  have hMt : PlimMat P (fun n ω => (modqMuHat y x p n ω).transpose)
      (modqMu P y x β p).transpose := fun i j => hM j i
  have hprod := cmt_plimMat_mul (cmt_plimMat_mul hMt (cmt_plimMat_inv (setup_plim_sxx h) h.rank))
    hM
  intro i j
  exact cmt_plim_mul hinv (hprod i j)

/-- `Φ̂` is measurable. -/
theorem modq_measurable_phiHat (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable (modqPhiHat y x p n) := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hM : Measurable (modqMuHat y x p n) := Measurable.of_eval_matrix _ fun a j =>
    measurable_const.mul (Finset.measurable_sum _ fun s _ =>
      ((covstat_measurable_coord a).comp (h.meas_x _)).mul (hR s))
  have hMt : Measurable fun ω => (modqMuHat y x p n ω).transpose :=
    Measurable.of_eval_matrix _ fun i j => hM.eval_matrix
  have hS : Measurable fun ω => (sxx x n ω)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_sxx h.meas_x n)
  exact (homo_measurable_s2 h.meas_y h.meas_x n).inv.smul
    (setup_measurable_matMul (setup_measurable_matMul hMt hS) hM)

/-- `ρ̂` is measurable. -/
theorem modq_measurable_rhoRes (h : OLSAssumptions P y x β) (p n : ℕ) :
    Measurable fun ω => √(n : ℝ) • rhoResVec y x p n ω := by
  have hR : ∀ t, Measurable (modqRes y x n t) := fun t =>
    (h.meas_y t).sub (continuous_inner.measurable.comp
      ((h.meas_x t).prodMk (setup_measurable_olsB h.meas_y h.meas_x n)))
  have hg : ∀ L, Measurable (gammaHat (modqRes y x n) L n) := fun L =>
    measurable_const.mul (Finset.measurable_sum _ fun s _ => (hR _).mul (hR _))
  have hr : Measurable fun ω => rhoResVec y x p n ω :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j : Fin p =>
      (hg _).div (hg 0))
  exact hr.const_smul (√(n : ℝ))

/-- Hayashi, (2.10.20), p. 147: the modified Box–Pierce statistic
`Q = n ρ̂'(Iₚ − Φ̂)⁻¹ρ̂ →d χ²(p)`, provided `Iₚ − Φ` is nonsingular (an assumption the book leaves
implicit; see `modq_phi_singular`). -/
theorem eq_2_10_20 [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) (hdet : (1 - modqPhi P y x β σ2 p).det ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * inner ℝ (rhoResVec y x p n ω)
      (mulVecE (1 - modqPhiHat y x p n ω)⁻¹ (rhoResVec y x p n ω))) atTop id (fun _ => P)
      (chiSq p) := by
  have hPD : (1 - modqPhi P y x β σ2 p).PosDef :=
    (modq_psd_one h hq p).posDef_iff_det_ne_zero.2 hdet
  have hQn : PlimMat P (fun n ω => 1 - modqPhiHat y x p n ω) (1 - modqPhi P y x β σ2 p) := by
    intro i j
    have h1 := cmt_plim_add (modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_const_nhds (x := (1 : Matrix (Fin p) (Fin p) ℝ) i j)))
      (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) (eq_2_10_19 h hq p i j)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
    refine (h1.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right ?_
    · simp only [Matrix.sub_apply]
      ring
    · exact ae_of_all _ fun ω => by simp only [Matrix.sub_apply]; ring
  have hQm : ∀ n, Measurable fun ω => (1 - modqPhiHat y x p n ω)⁻¹ := fun n =>
    setup_measurable_inv.comp (Measurable.of_eval_matrix _ fun i j =>
      measurable_const.sub (modq_measurable_phiHat h p n).eval_matrix)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (√(n : ℝ) • rhoResVec y x p n ω)
      (mulVecE (1 - modqPhiHat y x p n ω)⁻¹ (√(n : ℝ) • rhoResVec y x p n ω))) P := fun n =>
    (continuous_inner.measurable.comp ((modq_measurable_rhoRes h p n).prodMk
      (setup_measurable_mulVecE.comp ((hQm n).prodMk
        (modq_measurable_rhoRes h p n))))).aemeasurable
  have hcp : IsProbabilityMeasure (chiSq (Fintype.card (Fin p))) := by
    rw [Fintype.card_fin]
    infer_instance
  have h1 := test_wald_core (q := Fin p) hPD (prop_2_10_rho h hq p) hQn hm
  simp only [Fintype.card_fin] at h1
  refine h1.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  have hmv : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin p)),
      mulVecE A (c • v) = c • mulVecE A v := fun A c v => by
    ext i
    simp [mulVecE, Matrix.mulVec_smul]
  simp only [hmv, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-! ### A lagged error among the regressors: `Iₚ − Φ` singular -/

/-- Hayashi, (2.10.20), p. 147 — the modified `Q` needs `Iₚ − Φ` nonsingular, which can fail
under the hypotheses of Proposition 2.10: if a regressor is the lagged error `εₜ₋ⱼ`
(`xₜ₊ⱼ,ₐ = εₜ`), the `j`-th row of `Φ` is the `j`-th unit vector and `det(Iₚ − Φ) = 0` (then
`√n ρ̂ⱼ →p 0`: the residuals are orthogonal to the regressor `eₜ₋ⱼ ≈ εₜ₋ⱼ`). -/
theorem modq_phi_singular [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (hq : ModQHyp P ℱ y x β σ2) {p : ℕ} (j : Fin p) (a : k)
    (hreg : ∀ t ω, x (t + (j + 1)) ω a = olsErr y x β t ω) :
    (1 - modqPhi P y x β σ2 p).det = 0 := by
  have hS := modq_serialHyp h hq
  have hcol : ∀ b, modqMu P y x β p b j = sigmaXX P x b a := fun b => by
    rw [← modq_sigma_shift h b a (j + 1), ← modq_mu_shift h j b 0]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [zero_add]
    rw [← hreg 0 ω, zero_add]
  have hrow : ∀ l : Fin p, modqMu P y x β p a l = if l = j then σ2 else 0 := fun l => by
    rw [← modq_mu_shift h l a (j + 1)]
    have he : ∀ ω, x (j + 1 + (l + 1)) ω a * olsErr y x β (j + 1) ω =
        olsErr y x β (l + 1) ω * olsErr y x β (j + 1) ω := fun ω => by
      rw [← hreg (l + 1) ω, add_comm ((j : ℕ) + 1)]
    simp only [he]
    by_cases hlj : l = j
    · subst hlj
      simp only [ite_true]
      rw [← serial_integral_sq hS (l + 1)]
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · simp only [hlj, ite_false]
      have hne : (l : ℕ) + 1 ≠ j + 1 := fun he => hlj (Fin.ext (by omega))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact theorem_14_10 hS.mds (serial_memLp hS) hlt
      · rw [← theorem_14_10 hS.mds (serial_memLp hS) hgt]
        exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hSS : sigmaXX P x * (sigmaXX P x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.rank)
  have hsy : ∀ a b, sigmaXX P x b a = sigmaXX P x a b := fun a b => by
    conv_rhs => rw [← ols_sigmaXX_transpose P x]
    rfl
  have hMS : ∀ c, ((modqMu P y x β p).transpose * (sigmaXX P x)⁻¹) j c =
      (1 : Matrix k k ℝ) a c := fun c => by
    rw [← hSS, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_apply, hcol b, hsy]
  refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
  rw [Matrix.sub_apply, modqPhi, Matrix.smul_apply, Matrix.mul_apply]
  simp only [hMS, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hrow, smul_eq_mul]
  by_cases hlj : j = l
  · subst hlj
    simp only [ite_true]
    field_simp [hq.pos.ne']
    ring
  · simp [hlj, Ne.symm hlj]

/-! ### Proposition 2.9 with the sample mean: the case `xₜ = 1` -/

variable {ε : ℕ → Ω → ℝ}

/-- Hayashi, p. 142: the series `zₜ = μ + εₜ` of Proposition 2.9. -/
def meanZ (μ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ := fun t ω => μ + ε t ω

/-- The constant regressor `xₜ = 1`. -/
noncomputable def meanX : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ => EuclideanSpace.single 0 1

/-- Hayashi, (2.10.1), p. 142: `γ̂ⱼ = (1/n) Σ_{t=j}^{n−1} (zₜ − z̄ₙ)(zₜ₋ⱼ − z̄ₙ)` with the sample
mean `z̄ₙ`. -/
noncomputable def gammaMean (z : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ s ∈ Finset.range (n - j), (z (s + j) ω - (n : ℝ)⁻¹ *
    ∑ t ∈ Finset.range n, z t ω) * (z s ω - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, z t ω)

/-- Hayashi, (2.10.2), p. 142: `ρ̂ = (ρ̂₁, …, ρ̂ₚ)'`, `ρ̂ⱼ = γ̂ⱼ/γ̂₀`, with the sample mean. -/
noncomputable def rhoMeanVec (z : ℕ → Ω → ℝ) (p n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j => gammaMean z (j + 1) n ω / gammaMean z 0 n ω

omit mΩ in
/-- `εₜ = zₜ − xₜ'β` with `xₜ = 1`, `β = μ`. -/
theorem modq_mean_err (μ : ℝ) (ε : ℕ → Ω → ℝ) :
    olsErr (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) = ε := by
  funext t ω
  simp [olsErr, meanZ, meanX, EuclideanSpace.inner_single_left]

omit mΩ in
/-- With a constant regressor the OLS residual is `zₜ − z̄ₙ` (`n ≥ 1`). -/
theorem modq_mean_res (z : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (t : ℕ) (ω : Ω) :
    modqRes z meanX n t ω = z t ω - (n : ℝ)⁻¹ * ∑ s ∈ Finset.range n, z s ω := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsxx : sxx (meanX (Ω := Ω)) n ω = 1 := by
    ext a b
    rw [setup_sxx_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp [meanX, hn']
  simp only [modqRes, olsB, hsxx, inv_one, EuclideanSpace.inner_single_left, meanX]
  simp [mulVecE, sxy, sampleMean, meanX, Finset.sum_apply, Matrix.one_mulVec]

/-- Under the hypotheses of Proposition 2.9 the regression of `zₜ = μ + εₜ` on a constant satisfies
Assumptions 2.1–2.4 and (2.10.15)–(2.10.16). -/
theorem modq_mean_hyp [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) :
    OLSAssumptions P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) ∧
      ModQHyp P ℱ (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) σ2 := by
  have herr := modq_mean_err (Ω := Ω) μ ε
  have hf : Measurable fun e : ℝ =>
      (μ + e, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) :=
    (measurable_const.add measurable_id).prodMk measurable_const
  have hsxx : sigmaXX P (meanX (Ω := Ω)) = 1 := by
    ext a b
    simp [sigmaXX, meanX, Matrix.one_apply, Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  refine ⟨⟨fun t => measurable_const.add (serial_measurable h t), fun t => measurable_const,
    stat_comp (serial_measurable h) h.stationary hf, erg_comp h.ergodic hf, memLp_const _,
    ?_, fun t a => ?_, by simp [hsxx]⟩, ⟨fun t => stronglyMeasurable_const, ?_, ?_, ?_, h.pos⟩⟩
  · have : olsG (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) 0 =
        fun ω => ε 0 ω • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
      funext ω
      simp [olsG, herr, meanX]
    rw [this]
    exact ((serial_memLp h 0).integrable one_le_two).smul_const _
  · rw [herr, Fin.fin_one_eq_zero a]
    simp only [meanX, PiLp.single_apply, ite_true, one_mul]
    exact mds_integral_eq_zero h.mds t
  · rw [herr]
    exact h.mds.1
  · rw [herr]
    exact h.mds.2.2
  · rw [herr]
    exact h.homosk

/-- With a constant regressor `μⱼ = E(εₜ₋ⱼ) = 0`, so `Φ = 0`. -/
theorem modq_mean_phi [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) (p : ℕ) :
    modqPhi P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) σ2 p = 0 := by
  have hM : modqMu P (meanZ μ ε) meanX (EuclideanSpace.single 0 μ) p = 0 := by
    ext a j
    rw [modqMu, Matrix.of_apply, modq_mean_err, Fin.fin_one_eq_zero a]
    simp only [meanX, PiLp.single_apply, ite_true, one_mul, Matrix.zero_apply]
    exact mds_integral_eq_zero h.mds 0
  simp [modqPhi, hM]

/-- Hayashi, **Proposition 2.9** (p. 142) as printed, with the sample mean `z̄ₙ` in (2.10.1), under
the ergodicity condition of Analytical Exercise 9: if `zₜ = μ + εₜ` with `{εₜ}` a stationary
ergodic m.d.s. with own conditional homoskedasticity, then `√n ρ̂ →d N(0, Iₚ)`. The case
`xₜ = 1` of Proposition 2.10, where `Φ = 0`. -/
theorem prop_2_9_rho_mean [IsProbabilityMeasure P] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) (p : ℕ) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • rhoMeanVec (meanZ μ ε) p n ω) atTop id
      (fun _ => P) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  obtain ⟨h1, h2⟩ := modq_mean_hyp h μ
  have hr := prop_2_10_rho h1 h2 p
  rw [modq_mean_phi h μ p, sub_zero] at hr
  simp only [multivariateGaussian_zero_one] at hr
  refine hr.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · ext j
    simp only [PiLp.smul_apply, smul_eq_mul, rhoResVec, rhoMeanVec, rhoHat, gammaHat,
      gammaMean, modq_mean_res _ hn]

/-- Hayashi, (2.10.4), p. 143, with the sample mean: the Box–Pierce statistic
`Q = n Σⱼ ρ̂ⱼ² →d χ²(p)`. -/
theorem eq_2_10_4_mean [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    [IsProbabilityMeasure (chiSq p)] (h : SerialHyp P ℱ ε σ2) (μ : ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * ∑ j : Fin p,
      (gammaMean (meanZ μ ε) (j + 1) n ω / gammaMean (meanZ μ ε) 0 n ω) ^ 2)
      atTop id (fun _ => P) (chiSq p) := by
  have h1 := (prop_2_9_rho_mean h μ p).continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin p) => ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hlaw := gq_normSq (ι := Fin p) (HasLaw.id (μ := stdGaussian (EuclideanSpace ℝ (Fin p))))
  rw [Fintype.card_fin] at hlaw
  refine (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => ?_) .rfl
  simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, smul_eq_mul,
    rhoMeanVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.mul_sum]

/-! ### Non-vacuity -/

/-- The hypotheses of Proposition 2.10 are satisfiable: i.i.d. `N(0, 1)` observations regressed on
a constant satisfy Assumptions 2.1–2.4 and (2.10.15)–(2.10.16) with `σ² = 1` (own past). -/
theorem modq_instance :
    OLSAssumptions instP (meanZ 0 instY) meanX (EuclideanSpace.single 0 0) ∧
      ModQHyp instP (pastFiltration instY inst_randomSample.1.measurable) (meanZ 0 instY) meanX
        (EuclideanSpace.single 0 0) 1 := by
  have := inst_isProbabilityMeasure
  exact modq_mean_hyp serial_instance 0

/-- The dependent variable of the counterexample to (2.10.20) without its implicit hypothesis:
`yₜ = εₜ`, `εₜ = ωₜ₊₁` with i.i.d. `N(0, 1)` coordinates. -/
def lagY : ℕ → (ℕ → ℝ) → ℝ := fun t ω => ω (t + 1)

/-- The regressor of the counterexample: the lagged error `xₜ = εₜ₋₁ = ωₜ`. -/
noncomputable def lagX : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
  fun t ω => ω t • EuclideanSpace.single 0 1

/-- The information `σ(ω₀, …, ωₜ)` at date `t`. -/
noncomputable def lagF : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  mdsNextFiltration (pastFiltration instY inst_randomSample.1.measurable)

/-- The counterexample is not vacuous: regressing `yₜ = εₜ` on the lagged error `xₜ = εₜ₋₁` with
i.i.d. `N(0, 1)` errors satisfies Assumptions 2.1–2.4 and (2.10.15)–(2.10.16), and
`det(Iₚ − Φ) = 0` for `p = 1` (so the modified `Q` of (2.10.20) is undefined: `Φ = 1`). -/
theorem modq_phi_singular_instance :
    OLSAssumptions instP lagY lagX 0 ∧ ModQHyp instP lagF lagY lagX 0 1 ∧
      (1 - modqPhi instP lagY lagX 0 1 1).det = 0 := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hmeas := hS.measurable
  have hhom := mds_homoskedastic_of_iid hS (inst_memLp_coord 0 2) (inst_integral_coord 0)
  have hE : ∫ ω, instY 0 ω ^ 2 ∂instP = 1 := inst_integral_sq 0
  rw [hE] at hhom
  obtain ⟨hst, herg⟩ := erg_randomSample hS
  have herr : olsErr lagY lagX 0 = lagY := by
    funext t ω
    simp [olsErr]
  have hx0 : ∀ t ω, lagX t ω 0 = ω t := fun t ω => by simp [lagX]
  have hxa : ∀ t ω (a : Fin 1), lagX t ω a = ω t := fun t ω a => by
    rw [Fin.fin_one_eq_zero a, hx0]
  have hxm : ∀ t, Measurable (lagX t) := fun t => (measurable_pi_apply t).smul_const _
  have hφ : Measurable fun z : ℕ → ℝ =>
      (z 1, (z 0 • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) :=
    (measurable_pi_apply 1).prodMk ((measurable_pi_apply 0).smul_const _)
  have hq : ModQHyp instP lagF lagY lagX 0 1 := by
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, one_pos⟩
    · exact ((mds_measurable_pastFiltration hmeas t).smul_const _).stronglyMeasurable
    · rw [herr]
      exact (mds_measurable_pastFiltration hmeas (t + 1)).stronglyMeasurable
    · rw [herr]
      exact hhom.1.2.2 (t + 1)
    · rw [herr]
      exact hhom.2 (t + 1)
  have hx2 : MemLp (lagX 0) 2 instP := by
    refine MemLp.of_eval_piLp fun a => ?_
    simp only [hxa]
    exact inst_memLp_coord 0 2
  have hsxx : sigmaXX instP lagX = 1 := by
    ext a b
    rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simp only [sigmaXX, Matrix.of_apply, hx0, Matrix.one_apply_eq, ← sq]
    exact inst_integral_sq 0
  have h : OLSAssumptions instP lagY lagX 0 := by
    refine ⟨fun t => measurable_pi_apply _, hxm, stat_comp_future hmeas hst hφ,
      erg_comp_future herg hφ, hx2, ?_, fun t a => ?_, by simp [hsxx]⟩
    · refine Integrable.of_eval_piLp fun a => ?_
      simp only [olsG, herr, PiLp.smul_apply, smul_eq_mul, hxa, lagY]
      have h1 : MemLp (fun ω : ℕ → ℝ => ω 1) 2 instP := by exact_mod_cast inst_memLp_coord 1 2
      have h0 : MemLp (fun ω : ℕ → ℝ => ω 0) 2 instP := by exact_mod_cast inst_memLp_coord 0 2
      exact h1.integrable_mul h0
    · have hU : StronglyMeasurable[lagF t] (fun ω => lagX t ω a) := by
        simp only [hxa]
        exact (mds_measurable_pastFiltration hmeas t).stronglyMeasurable
      have hU2 : MemLp (fun ω => lagX t ω a) 2 instP := by
        simp only [hxa]
        exact inst_memLp_coord t 2
      exact modq_orth hq t hU hU2
  refine ⟨h, hq, modq_phi_singular h hq (p := 1) 0 0 fun t ω => ?_⟩
  rw [herr, hx0]
  rfl

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Rational expectations econometrics: the efficient market hypothesis

Hayashi, *Econometrics* (2000), §2.11, pp. 150–158, with Review Question 2.11.2.

The information available at the beginning of month `t` is a filtration `I t` (agents do not
forget, `I t ⊆ I (t+1)`). `π (t+1)` is the inflation rate over month `t`, known at `t + 1`
(`I (t+1)`-measurable), and `R t` the nominal rate, known at `t` (`I t`-measurable).
Rational expectations: the expected inflation is `E(π_{t+1} | I_t)`; the forecast error is
`η_{t+1} = π_{t+1} − E(π_{t+1} | I_t)`. Constant real rates: `R_t − E(π_{t+1} | I_t) = r`.

Proved:
* (2.11.1): `E(η_{t+1} | I_t) = 0`, and (c): `{η_{t+1}}` is a martingale difference sequence
  (`eq_2_11_1`, `remh_eta_mds`);
* (2.11.2): the ex-post real rate is `r_{t+1} = R_t − π_{t+1} = r − η_{t+1}` (`eq_2_11_2`) and
  Implication 1: it has mean `r` and is serially uncorrelated (`remh_implication_1`);
* (2.11.3), Implication 2: `E(π_{t+1} | I_t) = −r + R_t` (`eq_2_11_3`);
* (2.11.4)–(2.11.7): in the Fama regression `π_{t+1} = β₁ + β₂R_t + η_{t+1}` with
  `β = (−r, 1)'` (2.11.5), `E(η_{t+1}) = 0` and `E(R_tη_{t+1}) = 0` (`eq_2_11_6`, `eq_2_11_7`),
  which are also the orthogonality conditions making `−r + R_t` the least squares projection
  `Ê*(π_{t+1} | 1, R_t)` (Review Question 2.11.2, `review_2_11_2`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I : Filtration ℕ mΩ} {π R : ℕ → Ω → ℝ}

/-- The inflation forecast error `η_{t+1} = π_{t+1} − E(π_{t+1} | I_t)` (p. 150). -/
noncomputable def remhEta (P : Measure Ω) (I : Filtration ℕ mΩ) (π : ℕ → Ω → ℝ) (t : ℕ) :
    Ω → ℝ :=
  fun ω => π (t + 1) ω - P[π (t + 1) | I t] ω

/-- Hayashi, (2.11.1), p. 152: under rational expectations `E(η_{t+1} | I_t) = 0`. -/
theorem eq_2_11_1 (hπ : ∀ t, Integrable (π t) P) (t : ℕ) :
    P[remhEta P I π t | I t] =ᵐ[P] 0 := by
  have h := condExp_sub (m := I t) (hπ (t + 1)) (integrable_condExp (m := I t) (f := π (t + 1)))
  have h2 : P[P[π (t + 1) | I t] | I t] = P[π (t + 1) | I t] :=
    condExp_of_stronglyMeasurable (I.le t) stronglyMeasurable_condExp integrable_condExp
  have he : remhEta P I π t = π (t + 1) - P[π (t + 1) | I t] := rfl
  rw [he]
  filter_upwards [h] with ω hω
  rw [hω, h2]
  simp

/-- Hayashi, p. 152, (c): `{η_{t+1}}` is a martingale difference sequence with respect to the
information sets (`η_{t+1}` is known at `t + 1`). -/
theorem remh_eta_mds (hπm : ∀ t, StronglyMeasurable[I t] (π t))
    (hπ : ∀ t, Integrable (π t) P) : IsMDS P I (remhEta P I π) :=
  ⟨fun t => (hπm (t + 1)).sub (stronglyMeasurable_condExp.mono (I.mono (Nat.le_succ t))),
    fun t => (hπ (t + 1)).sub integrable_condExp, fun t => eq_2_11_1 hπ t⟩

omit [IsProbabilityMeasure P] in
/-- Hayashi, (2.11.2), p. 153: with a constant ex-ante real rate `R_t − E(π_{t+1} | I_t) = r`,
the ex-post real rate is `r_{t+1} = R_t − π_{t+1} = r − η_{t+1}`. -/
theorem eq_2_11_2 {r : ℝ} (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) (ω : Ω) :
    R t ω - π (t + 1) ω = r - remhEta P I π t ω := by
  rw [remhEta, ← hr t ω]
  ring

omit [IsProbabilityMeasure P] in
/-- Hayashi, (2.11.3), p. 153, Implication 2: `E(π_{t+1} | I_t) = −r + R_t`. -/
theorem eq_2_11_3 {r : ℝ} (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) (ω : Ω) :
    P[π (t + 1) | I t] ω = -r + R t ω := by
  have := hr t ω
  linarith

/-- Hayashi, (2.11.6), p. 156: `E(η_{t+1}) = 0`. -/
theorem eq_2_11_6 (hπ : ∀ t, Integrable (π t) P) (t : ℕ) : ∫ ω, remhEta P I π t ω ∂P = 0 := by
  rw [← integral_condExp (I.le t), integral_congr_ae (eq_2_11_1 hπ t)]
  simp

/-- Hayashi, (2.11.7), p. 156: `E(R_tη_{t+1}) = 0` for `R_t` known at `t` (with
`E(R_t²), E(π_{t+1}²) < ∞`). -/
theorem eq_2_11_7 (hπ2 : ∀ t, MemLp (π t) 2 P) (hRm : ∀ t, StronglyMeasurable[I t] (R t))
    (hR2 : ∀ t, MemLp (R t) 2 P) (t : ℕ) : ∫ ω, R t ω * remhEta P I π t ω ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have hη2 : MemLp (remhEta P I π t) 2 P := (hπ2 (t + 1)).sub ((hπ2 (t + 1)).condExp one_le_two)
  have h1 := condExp_mul_of_stronglyMeasurable_left (hRm t) ((hR2 t).integrable_mul hη2)
    (hη2.integrable one_le_two)
  have he : (fun ω => R t ω * remhEta P I π t ω) = R t * remhEta P I π t := rfl
  rw [he, ← integral_condExp (I.le t)]
  refine (integral_congr_ae h1).trans ?_
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine integral_congr_ae ?_
  filter_upwards [eq_2_11_1 (I := I) hπ t] with ω hω
  simp [hω]

/-- Hayashi, **Implication 1** (p. 152): under the efficient market hypothesis the ex-post real
rate `r_{t+1} = R_t − π_{t+1}` has mean `r` and is serially uncorrelated. -/
theorem remh_implication_1 {r : ℝ} (hπm : ∀ t, StronglyMeasurable[I t] (π t))
    (hπ2 : ∀ t, MemLp (π t) 2 P) (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) :
    (∀ t, ∫ ω, (R t ω - π (t + 1) ω) ∂P = r) ∧
      ∀ s t, s < t → ∫ ω, (R s ω - π (s + 1) ω - r) * (R t ω - π (t + 1) ω - r) ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have hmds := remh_eta_mds hπm hπ
  have hη2 : ∀ t, MemLp (remhEta P I π t) 2 P := fun t =>
    (hπ2 (t + 1)).sub ((hπ2 (t + 1)).condExp one_le_two)
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · simp_rw [eq_2_11_2 hr t]
    rw [integral_sub (integrable_const r) ((hη2 t).integrable one_le_two), eq_2_11_6 hπ t]
    simp
  · simp_rw [eq_2_11_2 hr, sub_sub_cancel_left, neg_mul_neg]
    have h := condExp_mul_of_stronglyMeasurable_left ((hmds.1 s).mono (I.mono hst))
      ((hη2 s).integrable_mul (hη2 t)) ((hη2 t).integrable one_le_two)
    have he : (fun ω => remhEta P I π s ω * remhEta P I π t ω) =
        remhEta P I π s * remhEta P I π t := rfl
    rw [he, ← integral_condExp (I.le t)]
    refine (integral_congr_ae h).trans ?_
    rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
    refine integral_congr_ae ?_
    filter_upwards [hmds.2.2 t] with ω hω
    simp [hω]

/-- Hayashi, (2.11.4)–(2.11.5), p. 156, and **Review Question 2.11.2** (p. 160): in the Fama
regression `π_{t+1} = β₁ + β₂R_t + η_{t+1}` with `β = (−r, 1)'`, the error `η_{t+1}` satisfies
the orthogonality conditions `E(η_{t+1}) = 0` and `E(R_tη_{t+1}) = 0` (Assumption 2.3); these
are the normal equations (2.9.5) of the projection on `(1, R_t)`, so
`Ê*(π_{t+1} | 1, R_t) = −r + R_t`. -/
theorem review_2_11_2 {r : ℝ} (hπ2 : ∀ t, MemLp (π t) 2 P)
    (hRm : ∀ t, StronglyMeasurable[I t] (R t)) (hR2 : ∀ t, MemLp (R t) 2 P)
    (hr : ∀ t ω, R t ω - P[π (t + 1) | I t] ω = r) (t : ℕ) :
    (∀ ω, π (t + 1) ω = -r + 1 * R t ω + remhEta P I π t ω) ∧
      ∫ ω, (π (t + 1) ω - (-r + 1 * R t ω)) ∂P = 0 ∧
      ∫ ω, R t ω * (π (t + 1) ω - (-r + 1 * R t ω)) ∂P = 0 := by
  have hπ : ∀ t, Integrable (π t) P := fun t => (hπ2 t).integrable one_le_two
  have he : ∀ ω, π (t + 1) ω - (-r + 1 * R t ω) = remhEta P I π t ω := fun ω => by
    have := eq_2_11_3 hr t ω
    rw [remhEta, this]
    ring
  refine ⟨fun ω => by linarith [he ω], ?_, ?_⟩
  · simp_rw [he]
    exact eq_2_11_6 hπ t
  · simp_rw [he]
    exact eq_2_11_7 hπ2 hRm hR2 t

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Time regressions

Hayashi, *Econometrics* (2000), §2.12, pp. 160–164, with Review Questions 2.12.1–2.12.2.

The time regression (2.12.1) `yₜ = α + δt + εₜ`, `t = 1, …, n`, with `xₜ = (1, t)'` and
`β = (α, δ)'` (2.12.2) (observation `t` is index `i = t − 1`). The OLS estimator is Chapter 1's
`b = (X'X)⁻¹X'y` (2.12.3) on the data matrix `timeX n`.

Proved:
* the scaling algebra: with `Υₙ = diag(√n, n^{3/2})` (2.12.6), `X'X = ΥₙQₙΥₙ` and
  `X'ε = Υₙvₙ` (2.12.8), where `Qₙ = Σₜ wₜwₜ'` and `vₙ = Σₜ wₜεₜ` with `wₜ = Υₙ⁻¹xₜ` (F4's
  `trendWeight`); `det Qₙ = (n + 1)(n − 1)/(12n²) > 0` for `n ≥ 2`, so `X'X` is nonsingular;
  the sampling error (2.12.4) and (2.12.7): `Υₙ(b − β) = Qₙ⁻¹vₙ` (`eq_2_12_7`);
* **Proposition 2.11**: `(√n(α̂ − α), n^{3/2}(δ̂ − δ))' →d N(0, σ²Q⁻¹)`,
  `Q = [[1, 1/2], [1/2, 1/3]]` (`prop_2_11`), from F4's (2.12.10)–(2.12.11);
* Review Question 2.12.2's first part: if `vₙ →d N(0, V)` then `Υₙ(b − β) →d N(0, Q⁻¹VQ⁻¹)`
  (`time_review_2_12_2`);
* the residual sum of squares `e'e = ε'ε − vₙ'Qₙ⁻¹vₙ` (`time_ssr`) and Review Question 2.12.1:
  `s² →p σ²` (`time_review_2_12_1`);
* (2.12.12)–(2.12.15): the usual `t`-values equal `[Υₙ(b − β)]ⱼ/√(s²[Qₙ⁻¹]ⱼⱼ)` (`time_t_eq`) and
  are asymptotically `N(0, 1)` for `α` and for `δ` (`time_t_clt`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Hayashi.FiniteSampleOLS

/-- Hayashi, (2.12.2), p. 161: the data matrix with rows `xₜ' = (1, t)`, `t = i + 1`. -/
def timeX (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i => ![1, (i : ℝ) + 1]

/-- Hayashi, (2.12.6), p. 161: the scaling vector `(√n, n^{3/2})` of `Υₙ`. -/
noncomputable def timeU (n : ℕ) : Fin 2 → ℝ := ![√(n : ℝ), (n : ℝ) * √(n : ℝ)]

/-- `Qₙ = Υₙ⁻¹(Σ xₜxₜ')Υₙ⁻¹ = Σ wₜwₜ'` (2.12.8). -/
noncomputable def timeQ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ i : Fin n, vecMulVec (trendWeight n i).ofLp (trendWeight n i).ofLp

/-- `Υₙwₜ = xₜ`. -/
theorem time_U_mul_w {n : ℕ} (hn : 0 < n) (i : Fin n) (a : Fin 2) :
    timeU n a * (trendWeight n i).ofLp a = timeX n i a := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  fin_cases a <;> simp [timeU, trendWeight, timeX] <;> field_simp

/-- Hayashi, (2.12.8), p. 162: `X'X = ΥₙQₙΥₙ`. -/
theorem time_XtX {n : ℕ} (hn : 0 < n) :
    (timeX n).transpose * timeX n = diagonal (timeU n) * timeQ n * diagonal (timeU n) := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply, timeQ, Matrix.sum_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply, vecMulVec_apply]
  rw [← time_U_mul_w hn i a, ← time_U_mul_w hn i b]
  ring

/-- Hayashi, (2.12.8), p. 162: `X'ε = Υₙvₙ`. -/
theorem time_Xte {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    (timeX n).transpose *ᵥ e =
      diagonal (timeU n) *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp := by
  ext a
  rw [Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← time_U_mul_w hn i a]
  ring

/-- Hayashi, (2.12.9), p. 162: `det Qₙ = (n + 1)(n − 1)/(12n²)`, positive for `n ≥ 2`. -/
theorem time_det_Q {n : ℕ} (hn : 2 ≤ n) : (timeQ n).det ≠ 0 := by
  rw [timeQ, eq_2_12_9 (by omega), Matrix.det_fin_two_of]
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show (1 : ℝ) * (((n : ℝ) + 1) * (2 * n + 1) / (6 * n ^ 2)) -
      ((n : ℝ) + 1) / (2 * n) * (((n : ℝ) + 1) / (2 * n)) = ((n : ℝ) + 1) * (n - 1) / (12 * n ^ 2)
    by field_simp; ring]
  have : (0 : ℝ) < ((n : ℝ) + 1) * (n - 1) / (12 * n ^ 2) := by
    apply div_pos <;> nlinarith
  exact this.ne'

/-- Hayashi, (2.12.1), p. 160: `yₜ = α + δt + εₜ`, `t = i + 1`. -/
def timeY (n : ℕ) (α δ : ℝ) (e : Fin n → ℝ) : Fin n → ℝ := fun i => α + δ * ((i : ℝ) + 1) + e i

/-- `y = Xβ + ε` with `β = (α, δ)'`. -/
theorem time_y_eq (n : ℕ) (α δ : ℝ) (e : Fin n → ℝ) :
    timeY n α δ e = timeX n *ᵥ ![α, δ] + e := by
  funext i
  simp [timeY, timeX]

/-- `Υₙ` is nonsingular for `n ≥ 1`. -/
theorem time_det_U {n : ℕ} (hn : 0 < n) : (diagonal (timeU n)).det ≠ 0 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [det_diagonal, Fin.prod_univ_two]
  simp only [timeU, Matrix.cons_val_zero, Matrix.cons_val_one]
  positivity

/-- `X'X` is nonsingular for `n ≥ 2`. -/
theorem time_det_XtX {n : ℕ} (hn : 2 ≤ n) : ((timeX n).transpose * timeX n).det ≠ 0 := by
  rw [time_XtX (by omega), det_mul, det_mul]
  exact mul_ne_zero (mul_ne_zero (time_det_U (by omega)) (time_det_Q hn)) (time_det_U (by omega))

/-- Hayashi, (2.12.4) and (2.12.7), p. 162: `Υₙ(b − β) = Qₙ⁻¹vₙ` for `n ≥ 2`. -/
theorem eq_2_12_7 {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) :
    diagonal (timeU n) *ᵥ (olsCoef (timeX n) (timeY n α δ e) - ![α, δ]) =
      (timeQ n)⁻¹ *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp := by
  have hU : IsUnit (diagonal (timeU n)).det := isUnit_iff_ne_zero.2 (time_det_U (by omega))
  rw [time_y_eq, eq_1_2_14 _ (time_det_XtX hn), time_XtX (by omega), time_Xte (by omega),
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one]

/-- `Q = [[1, 1/2], [1/2, 1/3]]` is positive definite. -/
theorem time_Q_posDef : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have h : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rcases h with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (v 0 + v 1 / 2), sq_nonneg (v 1)]

/-- The OLS estimator `b = (α̂, δ̂)'` of the time regression from the first `n` observations. -/
noncomputable def timeB {Ω : Type*} (α δ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  olsCoef (timeX n) (timeY n α δ fun i => ε i ω)

/-- The scaled sampling error `Υₙ(b − β) = (√n(α̂ − α), n^{3/2}(δ̂ − δ))'`. -/
noncomputable def timeScaled {Ω : Type*} (α δ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (diagonal (timeU n) *ᵥ (timeB α δ ε n ω - ![α, δ]))

/-- `Qₙ →p Q` and `Qₙ⁻¹ →p Q⁻¹` (deterministic limits, (2.12.10)). -/
theorem time_plim_Qinv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    PlimMat P (fun n (_ : Ω) => (timeQ n)⁻¹) (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ := by
  have hQ : PlimMat P (fun n (_ : Ω) => timeQ n) !![1, 1 / 2; 1 / 2, 1 / 3] := fun i j =>
    modes_tendstoInMeasure_of_tendsto_const (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 eq_2_12_10 i) j)
  exact cmt_plimMat_inv hQ ((Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).1)

/-- The time-regression estimator is a measurable function of the errors. -/
theorem time_measurable_scaled {Ω : Type*} [MeasurableSpace Ω] {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i)) (α δ : ℝ) (n : ℕ) : Measurable (timeScaled α δ ε n) := by
  have hy : Measurable fun ω => timeY n α δ fun i => ε i ω :=
    measurable_pi_iff.2 fun i => measurable_const.add (hε i)
  have hb : Measurable fun ω => timeB α δ ε n ω :=
    (Continuous.matrix_mulVec continuous_const
      (Continuous.matrix_mulVec continuous_const continuous_id)).measurable.comp hy
  exact (PiLp.continuous_toLp 2 _).measurable.comp ((Continuous.matrix_mulVec continuous_const
    continuous_id).measurable.comp (hb.sub measurable_const))

/-- Hayashi, **Proposition 2.11** (pp. 162–163): in the time regression (2.12.1) with `εₜ`
independent white noise (`E εₜ = 0`, `E εₜ² = σ²`),
`(√n(α̂ − α), n^{3/2}(δ̂ − δ))' →d N(0, σ²Q⁻¹)`, `Q = [[1, 1/2], [1/2, 1/3]]`. The book also
assumes `E εₜ⁴ < ∞`, which is not needed. -/
theorem prop_2_11 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (α δ : ℝ) :
    TendstoInDistribution (timeScaled α δ ε) atTop id (fun _ => P)
      (multivariateGaussian 0 ((∫ ω, ε 0 ω ^ 2 ∂P) • (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹)) := by
  have hσ : 0 ≤ ∫ ω, ε 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hv := eq_2_12_11 hε hL2 h0
  have hS : ((∫ ω, ε 0 ω ^ 2 ∂P) •
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    time_Q_posDef.posSemidef.smul hσ
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (timeQ n)⁻¹
      (∑ i : Fin n, ε i ω • trendWeight n i)) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hε.measurable i).smul_const _
    exact ((slutsky_continuous_mulVecE _).measurable.comp h2).aemeasurable
  have h1 := lemma_2_4_c_gaussian hS hv (time_plim_Qinv P) hm
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      !![1, 1 / 2; 1 / 2, 1 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.transpose_nonsing_inv, hQt, homo_inv_smul_inv] at h1
  refine setup_tendstoInDistribution_congr h1 2 (fun n hn ω => ?_)
    fun n => (time_measurable_scaled hε.measurable α δ n).aemeasurable
  rw [timeScaled, timeB, eq_2_12_7 hn]
  rfl

/-- Hayashi, **Review Question 2.12.2** (p. 164), first part: if `{εₜ}` is a general process
with `vₙ →d N(0, V)`, then `Υₙ(b − β) →d N(0, Q⁻¹VQ⁻¹)`; in particular `α̂` and `δ̂` are
consistent. -/
theorem time_review_2_12_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hεm : ∀ i, Measurable (ε i))
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (hv : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) (α δ : ℝ) :
    TendstoInDistribution (timeScaled α δ ε) atTop id (fun _ => P)
      (multivariateGaussian 0 ((!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ * V *
        (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹)) := by
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => mulVecE (timeQ n)⁻¹
      (∑ i : Fin n, ε i ω • trendWeight n i)) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hεm i).smul_const _
    exact ((slutsky_continuous_mulVecE _).measurable.comp h2).aemeasurable
  have h1 := lemma_2_4_c_gaussian hV hv (time_plim_Qinv P) hm
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      !![1, 1 / 2; 1 / 2, 1 / 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Matrix.transpose_nonsing_inv, hQt] at h1
  refine setup_tendstoInDistribution_congr h1 2 (fun n hn ω => ?_)
    fun n => (time_measurable_scaled hεm α δ n).aemeasurable
  rw [timeScaled, timeB, eq_2_12_7 hn]
  rfl

/-! ### `s²` and the `t`-values -/

/-- `e'e = ε'ε − vₙ'Qₙ⁻¹vₙ` for `n ≥ 2` (the residual sum of squares of the time regression). -/
theorem time_ssr {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) :
    olsResid (timeX n) (timeY n α δ e) ⬝ᵥ olsResid (timeX n) (timeY n α δ e) =
      e ⬝ᵥ e - (∑ i : Fin n, e i • trendWeight n i).ofLp ⬝ᵥ
        ((timeQ n)⁻¹ *ᵥ (∑ i : Fin n, e i • trendWeight n i).ofLp) := by
  set X := timeX n
  set v := (∑ i : Fin n, e i • trendWeight n i).ofLp
  have hX := time_det_XtX hn
  have hXu : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.2 hX
  set d := (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e)
  have hd : olsCoef X (timeY n α δ e) - ![α, δ] = d := by
    rw [time_y_eq]
    exact eq_1_2_14 X hX _ e
  have hres : olsResid X (timeY n α δ e) = e - X *ᵥ d := by
    rw [olsResid, ← hd, Matrix.mulVec_sub, time_y_eq]
    abel
  have hXd : (Xᵀ * X) *ᵥ d = Xᵀ *ᵥ e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hXu, Matrix.one_mulVec]
  have hq : (Xᵀ *ᵥ e) ⬝ᵥ d = v ⬝ᵥ ((timeQ n)⁻¹ *ᵥ v) := by
    have hU : IsUnit (diagonal (timeU n)).det := isUnit_iff_ne_zero.2 (time_det_U (by omega))
    have hw : ∀ w : Fin 2 → ℝ, ((diagonal (timeU n))⁻¹ *ᵥ w) ᵥ* diagonal (timeU n) = w :=
      fun w => by
        rw [← Matrix.mulVec_transpose, Matrix.diagonal_transpose, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
    rw [show d = (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) from rfl, time_XtX (by omega), time_Xte (by omega) e,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hU, Matrix.mul_one, ← Matrix.mulVec_mulVec, dotProduct_comm,
      Matrix.dotProduct_mulVec, hw, dotProduct_comm]
  rw [hres, ← hq]
  have h1 : (X *ᵥ d) ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ e) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, dotProduct_comm, ← hXd]
    exact dotProduct_comm _ _
  have h2 : e ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ e) ⬝ᵥ d := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [sub_dotProduct, dotProduct_sub, h1, h2, dotProduct_comm (X *ᵥ d) e]
  ring

/-- `n/(n − 2) → 1`. -/
theorem time_tendsto_n_div : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
  have h := ols_tendsto_n_div (k := Fin 2)
  simpa using h

/-- Hayashi, **Review Question 2.12.1** (p. 164): in the time regression with independent white
noise errors, `s² = e'e/(n − 2) →p σ²`. -/
theorem time_review_2_12_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (α δ : ℝ) :
    TendstoInMeasure P (fun n ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) atTop
      (fun _ => ∫ ω, ε 0 ω ^ 2 ∂P) := by
  -- `(1/n) ε'ε →p σ²`
  have hsq : RandomSample P (fun i ω => ε i ω ^ 2) := hε.comp (measurable_id.pow_const 2)
  have h1 := theorem_6_1 hsq (hL2.integrable_sq)
  -- `(1/n) vₙ'Qₙ⁻¹vₙ →p 0`
  have hv := eq_2_12_11 hε hL2 h0
  have hQ : PlimMat P (fun n (_ : Ω) => timeQ n) !![1, 1 / 2; 1 / 2, 1 / 3] := fun i j =>
    modes_tendstoInMeasure_of_tendsto_const (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 eq_2_12_10 i) j)
  have hm : ∀ n : ℕ, AEMeasurable (fun ω => inner ℝ (∑ i : Fin n, ε i ω • trendWeight n i)
      (mulVecE (timeQ n)⁻¹ (∑ i : Fin n, ε i ω • trendWeight n i))) P := fun n => by
    have h2 : Measurable (fun ω => ∑ i : Fin n, ε i ω • trendWeight n i) :=
      Finset.measurable_sum _ fun i _ => (hε.measurable i).smul_const _
    exact ((continuous_id.inner (slutsky_continuous_mulVecE _)).measurable.comp h2).aemeasurable
  have hW := lemma_2_4_d hv hQ (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).1 hm
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop 0 :=
    modes_tendstoInMeasure_of_tendsto_const (P := P)
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 := stochorder_isop_smul_isOpOne hc (stochorder_isOpOne_of_tendstoInDistribution hW)
  have h2' : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      inner ℝ (∑ i : Fin n, ε i ω • trendWeight n i)
        (mulVecE (timeQ n)⁻¹ (∑ i : Fin n, ε i ω • trendWeight n i))) atTop (fun _ => 0) := by
    exact h2
  have hm1 : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (-1 : ℝ)) atTop (fun _ => -1) :=
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have h3 := cmt_plim_mul (cmt_plim_add h1 (cmt_plim_mul hm1 h2'))
    (modes_tendstoInMeasure_of_tendsto_const (P := P) time_tendsto_n_div)
  simp only [mul_zero, add_zero, mul_one] at h3
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine Eventually.of_forall fun ω => ?_
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [olsS2, time_ssr (by omega : 2 ≤ n), Fintype.card_fin,
    Econometrics.Asymptotics.sampleMean, smul_eq_mul, Nat.cast_ofNat]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ε i ω ^ 2) n]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
  rw [dotProduct_comm ((timeQ n)⁻¹ *ᵥ _)]
  simp only [dotProduct, sq]
  field_simp
  ring

/-- `Υₙ` has positive diagonal for `n ≥ 1`. -/
theorem time_U_pos {n : ℕ} (hn : 0 < n) (j : Fin 2) : 0 < timeU n j := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  fin_cases j
  · simpa [timeU] using hs
  · simpa [timeU] using mul_pos hn' hs

/-- `Υₙ⁻¹ = diag(1/√n, n^{−3/2})`. -/
theorem time_U_inv {n : ℕ} (hn : 0 < n) :
    (diagonal (timeU n))⁻¹ = diagonal fun j => (timeU n j)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  exact inv_mul_cancel₀ (time_U_pos hn j).ne'

/-- Hayashi, (2.12.12)–(2.12.13) and (2.12.15), pp. 163–164: for `n ≥ 2` the usual `t`-value
for `βⱼ` (Chapter 1's `t`-ratio) is `[Υₙ(b − β)]ⱼ/√(s²[Qₙ⁻¹]ⱼⱼ)`. -/
theorem time_t_eq {n : ℕ} (hn : 2 ≤ n) (α δ : ℝ) (e : Fin n → ℝ) (j : Fin 2) :
    tRatio (timeX n) (timeY n α δ e) j (![α, δ] j) =
      (diagonal (timeU n) *ᵥ (olsCoef (timeX n) (timeY n α δ e) - ![α, δ])) j /
        √(olsS2 (timeX n) (timeY n α δ e) * (timeQ n)⁻¹ j j) := by
  have hu := time_U_pos (by omega : 0 < n) j
  have hinv : ((timeX n).transpose * timeX n)⁻¹ j j = (timeU n j)⁻¹ * (timeQ n)⁻¹ j j *
      (timeU n j)⁻¹ := by
    rw [time_XtX (by omega), Matrix.mul_inv_rev, Matrix.mul_inv_rev, time_U_inv (by omega),
      ← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [tRatio, hinv, Matrix.mulVec_diagonal]
  rw [show olsS2 (timeX n) (timeY n α δ e) * ((timeU n j)⁻¹ * (timeQ n)⁻¹ j j * (timeU n j)⁻¹) =
      (olsS2 (timeX n) (timeY n α δ e) * (timeQ n)⁻¹ j j) / timeU n j ^ 2 by
    field_simp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le, div_div_eq_mul_div]
  simp only [Pi.sub_apply]
  ring

/-- Chapter 1's `b` and `s²` are continuous functions of `y` for a fixed data matrix. -/
theorem time_continuous_ols {n : ℕ} (X : Matrix (Fin n) (Fin 2) ℝ) :
    Continuous (fun y => olsCoef X y) ∧ Continuous (fun y => olsS2 X y) := by
  have hb : Continuous (fun y => olsCoef X y) :=
    Continuous.matrix_mulVec continuous_const (Continuous.matrix_mulVec continuous_const
      continuous_id)
  refine ⟨hb, ?_⟩
  have hr : Continuous (fun y => olsResid X y) :=
    continuous_id.sub (Continuous.matrix_mulVec continuous_const hb)
  exact (Continuous.dotProduct hr hr).div_const _

/-- The `t`-values and `s²` of the time regression are measurable. -/
theorem time_measurable_t {Ω : Type*} [MeasurableSpace Ω] {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i)) (α δ : ℝ) (n : ℕ) (j : Fin 2) :
    Measurable (fun ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) ∧
      Measurable (fun ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) := by
  have hy : Measurable fun ω => timeY n α δ fun i => ε i ω :=
    measurable_pi_iff.2 fun i => measurable_const.add (hε i)
  obtain ⟨hb, hs⟩ := time_continuous_ols (timeX n)
  have hs' := hs.measurable.comp hy
  refine ⟨hs', ?_⟩
  exact ((((measurable_pi_apply j).comp hb.measurable).comp hy).sub measurable_const).div
    (Real.continuous_sqrt.measurable.comp (hs'.mul measurable_const))

/-- Hayashi, (2.12.14)–(2.12.15), p. 164: in the time regression with independent white noise
errors (`σ² > 0`), the `t`-values for `α` and for `δ` (Chapter 1's `t`-ratios) are asymptotically
`N(0, 1)`: inference is as in the stationary case. -/
theorem time_t_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε) (hL2 : MemLp (ε 0) 2 P) (h0 : ∫ ω, ε 0 ω ∂P = 0)
    (hσ : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (α δ : ℝ) (j : Fin 2) :
    TendstoInDistribution
      (fun n ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) atTop id
      (fun _ => P) (gaussianReal 0 1) := by
  have hQi := (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).2
  set v := (∫ ω, ε 0 ω ^ 2 ∂P) * (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ j j
  have hv : 0 < v := mul_pos hσ hQi.diag_pos
  have hb := prop_2_11 hε hL2 h0 α δ
  have hS : ((∫ ω, ε 0 ω ^ 2 ∂P) •
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosSemidef :=
    hQi.posSemidef.smul hσ.le
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hS (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad, Matrix.smul_apply, smul_eq_mul] at hl
  have hX := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  have hD := cmt_plim_mul (time_review_2_12_1 hε hL2 h0 α δ) (time_plim_Qinv P j j)
  have h2 := test_div_sqrt hv hX hD fun n =>
    (time_measurable_t hε.measurable α δ n j).1.mul measurable_const
  refine setup_tendstoInDistribution_congr h2 2 (fun n hn ω => ?_)
    fun n => (time_measurable_t hε.measurable α δ n j).2.aemeasurable
  rw [time_t_eq hn]
  simp [timeScaled, timeB, EuclideanSpace.inner_single_right]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises of Chapter 2

Hayashi, *Econometrics* (2000), Analytical Exercises, pp. 168–176. Exercises proved elsewhere:
1–2 in F4 (`moments_exercise_2_1`, `modes_chebychev_wlln`), 4 (`prop_2_4`), 8 (`exercise_2_8`),
9 (`exercise_2_9_a`–`exercise_2_9_d`). See the source map for the others.

Proved here:
* Analytical Exercise 3: Proposition 2.1 for random samples (Assumptions 2.2′ and 2.5′),
  as a special case of Proposition 2.1 (`exercise_2_3`);
* Analytical Exercise 10(c), corrected: for a covariance-stationary process with `γⱼ = 0` for
  `j ≥ 3` (e.g. MA(2)), `Var(√n ȳₙ) = γ₀ + 2[(1 − 1/n)γ₁ + (1 − 2/n)γ₂]` holds for `n ≥ 2`
  (`exercise_2_10_c`); for `n = 1` the printed formula gives `γ₀ − 2γ₂`, while
  `Var(√1 ȳ₁) = γ₀`, and the MA(2) process `yₜ = εₜ + εₜ₋₂` with i.i.d. `N(0, 1)` errors has
  `γ₂ = 1 ≠ 0` (`exercise_2_10_c_printed_false`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {k : Type*} [Fintype k] [DecidableEq k]
  {P : Measure Ω} {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

/-- Hayashi, **Analytical Exercise 3** (pp. 168–169), Proposition 2.1 for random samples: under
Assumptions 2.1, 2.3, 2.4 and 2.2′ (`{yᵢ, xᵢ}` is a random sample), `b` is consistent; under the
additional Assumption 2.5′ (`S = E(gᵢgᵢ')` finite) `√n(b − β) →d N(0, Avar(b))`. Part (a): it is
a special case of Proposition 2.1, since a random sample is ergodic stationary and the mean-zero
i.i.d. `gᵢ` are an m.d.s. -/
theorem exercise_2_3 [IsProbabilityMeasure P] (hw : RandomSample P (fun t ω => (y t ω, x t ω)))
    (hx2 : MemLp (x 0) 2 P) (hg : Integrable (olsG y x β 0) P)
    (h0 : ∀ a, ∫ ω, x 0 ω a * olsErr y x β 0 ω ∂P = 0) (hrank : (sigmaXX P x).det ≠ 0) :
    TendstoInMeasure P (olsB y x) atTop (fun _ => β) ∧
      (MemLp (olsG y x β 0) 2 P →
        TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) • (olsB y x n ω - β)) atTop id
          (fun _ => P) (multivariateGaussian 0 (avar P y x β))) := by
  have hy : ∀ t, Measurable (y t) := fun t => measurable_fst.comp (hw.measurable t)
  have hx : ∀ t, Measurable (x t) := fun t => measurable_snd.comp (hw.measurable t)
  obtain ⟨hst, herg⟩ := erg_randomSample hw
  have hf : ∀ a, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a * (w.1 - inner ℝ w.2 β) :=
    fun a => ((covstat_measurable_coord a).comp measurable_snd).mul
      (measurable_fst.sub ((continuous_snd.inner continuous_const).measurable))
  have h : OLSAssumptions P y x β := ⟨hy, hx, hst, herg, hx2, hg, fun t a => by
    have hid := ((hw.identDistrib t).comp (hf a)).integral_eq
    simp only [Function.comp_def] at hid
    simp only [olsErr]
    rw [hid]
    exact h0 a, hrank⟩
  refine ⟨prop_2_1_a h, fun hg2 => ols_asymp_normal h ?_ hg2⟩
  have hgS : RandomSample P (olsG y x β) := hw.comp (setup_measurable_gmap β)
  refine ⟨_, inst_mdsVec_of_iid hgS hg fun a => ?_⟩
  rw [← clt_integral_euclidean_apply hg a, setup_integral_g h]
  rfl

/-- Hayashi, **Analytical Exercise 10(c)** (p. 173), corrected: for a covariance-stationary
process with `γⱼ = 0` for `j ≥ 3` (an MA(2) process), and `n ≥ 2`,
`Var(√n ȳₙ) = γ₀ + 2[(1 − 1/n)γ₁ + (1 − 2/n)γ₂]` (F5's (6.5.2)). -/
theorem exercise_2_10_c {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsCovStationary P X)
    (h3 : ∀ j, 3 ≤ j → autocov P X j = 0) {n : ℕ} (hn : 2 ≤ n) :
    Var[fun ω => √(n : ℝ) * sampleMean X n ω; P] =
      autocov P X 0 + 2 * ((1 - 1 / (n : ℝ)) * autocov P X 1 +
        (1 - 2 / (n : ℝ)) * autocov P X 2) := by
  rw [eq_6_5_2 hX (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun l _ => by
    rw [h3 (l + 1 + 1 + 1) (by omega), mul_zero]]
  push_cast
  ring

/-- The MA(2) process `yₜ = εₜ₊₂ + εₜ` (`θ₁ = 0`, `θ₂ = 1`) with i.i.d. `N(0, 1)` errors. -/
def exMA2 (t : ℕ) (ω : ℕ → ℝ) : ℝ := ω (t + 2) + ω t

/-- `E(εᵢεⱼ) = 0` for `i ≠ j`. -/
theorem ex_integral_mul_coord {i j : ℕ} (hij : i ≠ j) : ∫ ω, ω i * ω j ∂instP = 0 := by
  have hP := inst_isProbabilityMeasure
  have hind : IndepFun (fun ω : ℕ → ℝ => ω i) (fun ω => ω j) instP :=
    inst_randomSample.1.indep.indepFun hij
  have h := hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
  simp only [Pi.mul_apply] at h
  rw [h, inst_integral_coord i]
  simp

/-- Hayashi, Analytical Exercise 10(c) (p. 173), as printed, is false for `n = 1`: by (6.5.2)
`Var(√1 ȳ₁) = γ₀`, while the printed formula gives `γ₀ + 2[0·γ₁ − γ₂] = γ₀ − 2γ₂`; for the MA(2)
process `yₜ = εₜ₊₂ + εₜ` with i.i.d. `N(0, 1)` errors `γ₂ = 1`, so the two differ. -/
theorem exercise_2_10_c_printed_false :
    IsCovStationary instP exMA2 ∧ autocov instP exMA2 2 = 1 ∧
      Var[fun ω => √((1 : ℕ) : ℝ) * sampleMean exMA2 1 ω; instP] ≠
        autocov instP exMA2 0 + 2 * ((1 - 1 / ((1 : ℕ) : ℝ)) * autocov instP exMA2 1 +
          (1 - 2 / ((1 : ℕ) : ℝ)) * autocov instP exMA2 2) := by
  have hP := inst_isProbabilityMeasure
  obtain ⟨hS, -⟩ := inst_randomSample
  have hφ : Measurable fun x : ℕ → ℝ => x 2 + x 0 :=
    (measurable_pi_apply 2).add (measurable_pi_apply 0)
  have hst : IsStrictlyStationary instP exMA2 :=
    stat_comp_future (fun t => measurable_pi_apply t) (erg_randomSample hS).1 hφ
  have hm : ∀ t, Measurable (exMA2 t) := fun t =>
    (measurable_pi_apply (t + 2)).add (measurable_pi_apply t)
  have hL2' : ∀ i, MemLp (fun ω : ℕ → ℝ => ω i) 2 instP := fun i => by
    simpa using inst_memLp_coord i 2
  have hL : ∀ t, MemLp (exMA2 t) 2 instP := fun t => (hL2' (t + 2)).add (hL2' t)
  have hcs : IsCovStationary instP exMA2 := covstat_of_stationary hm hst (hL 0)
  have hL2 : ∀ i, MemLp (fun ω : ℕ → ℝ => ω i) 2 instP := fun i => by
    simpa using inst_memLp_coord i 2
  have hmean : ∀ t, ∫ ω, exMA2 t ω ∂instP = 0 := fun t => by
    have i1 : Integrable (fun ω : ℕ → ℝ => ω (t + 2)) instP := (hL2 (t + 2)).integrable one_le_two
    have i2 : Integrable (fun ω : ℕ → ℝ => ω t) instP := (hL2 t).integrable one_le_two
    simp only [exMA2]
    rw [integral_add i1 i2, inst_integral_coord, inst_integral_coord, add_zero]
  have hint : ∀ i j : ℕ, Integrable (fun ω : ℕ → ℝ => ω i * ω j) instP := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  have hcov : ∀ s t, cov[exMA2 s, exMA2 t; instP] =
      ∫ ω, (ω (s + 2) * ω (t + 2) + ω (s + 2) * ω t + ω s * ω (t + 2) + ω s * ω t) ∂instP := by
    intro s t
    rw [covariance_eq_sub (hL s) (hL t), hmean, hmean, mul_zero, sub_zero]
    congr 1
    funext ω
    simp only [exMA2, Pi.mul_apply]
    ring
  have hsplit : ∀ a b c d : ℕ, ∫ ω, (ω a * ω b + ω a * ω c + ω d * ω b + ω d * ω c) ∂instP =
      ∫ ω, ω a * ω b ∂instP + ∫ ω, ω a * ω c ∂instP + ∫ ω, ω d * ω b ∂instP +
        ∫ ω, ω d * ω c ∂instP := fun a b c d => by
    have i12 : Integrable (fun ω : ℕ → ℝ => ω a * ω b + ω a * ω c) instP :=
      (hint a b).add (hint a c)
    have i123 : Integrable (fun ω : ℕ → ℝ => ω a * ω b + ω a * ω c + ω d * ω b) instP :=
      i12.add (hint d b)
    rw [integral_add i123 (hint d c), integral_add i12 (hint d b),
      integral_add (hint a b) (hint a c)]
  have hsq : ∀ i : ℕ, ∫ ω, ω i * ω i ∂instP = 1 := fun i => by
    simpa [sq] using inst_integral_sq i
  have h2 : autocov instP exMA2 2 = 1 := by
    rw [autocov, hcov, hsplit, ex_integral_mul_coord (by norm_num : (2 + 2 : ℕ) ≠ 0 + 2),
      ex_integral_mul_coord (by norm_num : (2 + 2 : ℕ) ≠ 0),
      ex_integral_mul_coord (by norm_num : (2 : ℕ) ≠ 0), hsq]
    norm_num
  have h0 : autocov instP exMA2 0 = 2 := by
    rw [autocov, hcov, hsplit, ex_integral_mul_coord (by norm_num : (0 + 2 : ℕ) ≠ 0),
      ex_integral_mul_coord (by norm_num : (0 : ℕ) ≠ 0 + 2), hsq, hsq]
    norm_num
  refine ⟨hcs, h2, ?_⟩
  rw [eq_6_5_2 hcs one_pos, h0, h2]
  norm_num

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Analytical Exercises of Chapter 2 (second part)

Hayashi, *Econometrics* (2000), Analytical Exercises 7 and 10, pp. 170–173.

Proved here:
* Analytical Exercise 10(a): the MA(2) process `yₜ = εₜ + θ₁εₜ₋₁ + θ₂εₜ₋₂` (i.i.d. `εₜ` with mean
  `0` and variance `σ²`) is covariance stationary with `γ₀ = σ²(1 + θ₁² + θ₂²)`,
  `γ₁ = σ²(θ₁ + θ₁θ₂)`, `γ₂ = σ²θ₂`, `γⱼ = 0` for `j ≥ 3` (`exercise_2_10_a`);
* Analytical Exercise 10(d): `√n ȳₙ →d N(0, σ²(1 + θ₁ + θ₂)²)`, so the limit has mean `0` and
  variance `Avar(ȳₙ) = γ₀ + 2γ₁ + 2γ₂ = σ²(1 + θ₁ + θ₂)²` (`exercise_2_10_d`,
  `exercise_2_10_d_avar`). The book's hint goes through Lemma 2.1, which is false as printed
  (F4 corrections); the proof here writes `Σₜ yₜ = (1 + θ₁ + θ₂) Σₜ εₜ` up to four end terms and
  uses the Lindeberg–Lévy CLT;
* Analytical Exercise 7: WLS is asymptotically more efficient than OLS,
  `Avar(β̂(V)) = E(xᵢxᵢ'/vᵢ)⁻¹ ≤ Σ_xx⁻¹E(vᵢxᵢxᵢ')Σ_xx⁻¹ = Avar(b)` (`exercise_2_7`), by the book's
  route: the finite-sample inequality (∗) (F1 `loewner_ols_gls`) divided by `n`, and probability
  limits, which preserve positive semidefiniteness (`exb_psd_of_plim`); under (2.8.1)
  `E(εᵢ² | xᵢ) = vᵢ` the matrix `E(vᵢxᵢxᵢ')` is `S` (`exercise_2_7_S`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Hayashi.FiniteSampleOLS
open Econometrics.SamplingDistributions
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### Analytical Exercise 10 -/

/-- Hayashi, Analytical Exercise 10, p. 172: the MA(2) process, `ma2 θ₁ θ₂ ε t = y_{t+1} =
ε_{t+2} + θ₁ε_{t+1} + θ₂ε_t` (the book's `ε₋₁, ε₀, ε₁, …` are `ε 0, ε 1, ε 2, …`). -/
def ma2 (θ₁ θ₂ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ε (t + 2) ω + θ₁ * ε (t + 1) ω + θ₂ * ε t ω

variable {ε : ℕ → Ω → ℝ} {σ2 : ℝ}

/-- For an i.i.d. sequence with mean `0` and `E(ε₀²) = σ²`, `E(εₐεᵦ) = σ²` if `a = b` and `0`
otherwise. -/
theorem exb_cross [IsProbabilityMeasure P] (hε : RandomSample P ε)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (a b : ℕ) :
    ∫ ω, ε a ω * ε b ω ∂P = if a = b then σ2 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 := ((hε.identDistrib a).comp (measurable_id.pow_const 2)).integral_eq
    simp only [Function.comp_def, id] at h1
    rw [← hσ, ← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
  · simp only [hab, ite_false]
    have h := (hε.indep.indepFun hab).integral_mul_eq_mul_integral
      (hε.measurable a).aestronglyMeasurable (hε.measurable b).aestronglyMeasurable
    simp only [Pi.mul_apply] at h
    rw [h, (hε.identDistrib a).integral_eq, h0, zero_mul]

/-- `E(yₜ) = 0`. -/
theorem exb_ma2_mean [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (θ₁ θ₂ : ℝ) (t : ℕ) : ∫ ω, ma2 θ₁ θ₂ ε t ω ∂P = 0 := by
  have hi : ∀ s, Integrable (ε s) P := fun s =>
    (hε.identDistrib s).integrable_iff.2 (hL.integrable one_le_two)
  have hm : ∀ s, ∫ ω, ε s ω ∂P = 0 := fun s => by rw [(hε.identDistrib s).integral_eq, h0]
  simp only [ma2]
  repeat rw [integral_add (by fun_prop (disch := exact hi _)) (by fun_prop
    (disch := exact hi _))]
  simp only [integral_const_mul, hm]
  ring

/-- `E(yₜ₊ⱼyₜ) = σ²(θ-polynomial in j)`, the expansion of the nine cross moments. -/
theorem exb_ma2_cross [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (θ₁ θ₂ : ℝ) (t j : ℕ) :
    ∫ ω, ma2 θ₁ θ₂ ε (t + j) ω * ma2 θ₁ θ₂ ε t ω ∂P =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := by
  have hL2 : ∀ s, MemLp (ε s) 2 P := fun s => (hε.identDistrib s).memLp_iff.2 hL
  have hx := exb_cross hε h0 hσ
  have hii : ∀ a b, Integrable (fun ω => ε a ω * ε b ω) P := fun a b =>
    (hL2 a).integrable_mul (hL2 b)
  have hexp : ∀ ω, ma2 θ₁ θ₂ ε (t + j) ω * ma2 θ₁ θ₂ ε t ω =
      ε (t + j + 2) ω * ε (t + 2) ω + θ₁ * (ε (t + j + 2) ω * ε (t + 1) ω) +
      θ₂ * (ε (t + j + 2) ω * ε t ω) + θ₁ * (ε (t + j + 1) ω * ε (t + 2) ω) +
      θ₁ ^ 2 * (ε (t + j + 1) ω * ε (t + 1) ω) + θ₁ * θ₂ * (ε (t + j + 1) ω * ε t ω) +
      θ₂ * (ε (t + j) ω * ε (t + 2) ω) + θ₁ * θ₂ * (ε (t + j) ω * ε (t + 1) ω) +
      θ₂ ^ 2 * (ε (t + j) ω * ε t ω) := fun ω => by
    simp only [ma2]
    ring
  simp only [hexp]
  repeat rw [integral_add (by fun_prop (disch := exact hii _ _)) (by fun_prop
    (disch := exact hii _ _))]
  simp only [integral_const_mul, hx]
  have c1 : (t + j + 2 = t + 2) ↔ j = 0 := by omega
  have c2 : (t + j + 2 = t + 1) ↔ False := iff_false_intro (by omega)
  have c3 : (t + j + 2 = t) ↔ False := iff_false_intro (by omega)
  have c4 : (t + j + 1 = t + 2) ↔ j = 1 := by omega
  have c5 : (t + j + 1 = t + 1) ↔ j = 0 := by omega
  have c6 : (t + j + 1 = t) ↔ False := iff_false_intro (by omega)
  have c7 : (t + j = t + 2) ↔ j = 2 := by omega
  have c8 : (t + j = t + 1) ↔ j = 1 := by omega
  have c9 : (t + j = t) ↔ j = 0 := by omega
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, ite_false]
  rcases j with _ | _ | _ | j <;> simp <;> ring

/-- `yₜ` is square integrable. -/
theorem exb_ma2_memLp (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P) (θ₁ θ₂ : ℝ) (t : ℕ) :
    MemLp (ma2 θ₁ θ₂ ε t) 2 P := by
  have hL2 : ∀ s, MemLp (ε s) 2 P := fun s => (hε.identDistrib s).memLp_iff.2 hL
  exact ((hL2 _).add ((hL2 _).const_mul θ₁)).add ((hL2 _).const_mul θ₂)

/-- Hayashi, **Analytical Exercise 10(a)** (p. 172): the MA(2) process is covariance stationary,
with `γ₀ = σ²(1 + θ₁² + θ₂²)`, `γ₁ = σ²(θ₁ + θ₁θ₂)`, `γ₂ = σ²θ₂` and `γⱼ = 0` for `j ≥ 3`. -/
theorem exercise_2_10_a [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (hσ : ∫ ω, ε 0 ω ^ 2 ∂P = σ2) (θ₁ θ₂ : ℝ) :
    IsCovStationary P (ma2 θ₁ θ₂ ε) ∧ autocov P (ma2 θ₁ θ₂ ε) 0 = σ2 * (1 + θ₁ ^ 2 + θ₂ ^ 2) ∧
      autocov P (ma2 θ₁ θ₂ ε) 1 = σ2 * (θ₁ + θ₁ * θ₂) ∧ autocov P (ma2 θ₁ θ₂ ε) 2 = σ2 * θ₂ ∧
      ∀ j, 3 ≤ j → autocov P (ma2 θ₁ θ₂ ε) j = 0 := by
  have hcov : ∀ t j, cov[ma2 θ₁ θ₂ ε (t + j), ma2 θ₁ θ₂ ε t; P] =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := fun t j => by
    rw [covariance_eq_sub (exb_ma2_memLp hε hL θ₁ θ₂ _) (exb_ma2_memLp hε hL θ₁ θ₂ _),
      exb_ma2_mean hε hL h0, exb_ma2_mean hε hL h0, mul_zero, sub_zero]
    exact exb_ma2_cross hε hL h0 hσ θ₁ θ₂ t j
  have hac : ∀ j, autocov P (ma2 θ₁ θ₂ ε) j =
      σ2 * ((if j = 0 then 1 + θ₁ ^ 2 + θ₂ ^ 2 else 0) +
        (if j = 1 then θ₁ + θ₁ * θ₂ else 0) + (if j = 2 then θ₂ else 0)) := fun j => by
    rw [autocov, ← hcov 0 j, zero_add]
  refine ⟨⟨exb_ma2_memLp hε hL θ₁ θ₂, fun t => by rw [exb_ma2_mean hε hL h0,
    exb_ma2_mean hε hL h0], fun t j => by rw [hcov, ← hac, autocov]⟩, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hac]
    simp
  · rw [hac]
    simp
  · rw [hac]
    simp
  · rw [hac]
    have h1 : j ≠ 0 := by omega
    have h2 : j ≠ 1 := by omega
    have h3 : j ≠ 2 := by omega
    simp [h1, h2, h3]

/-- `Σ_{t<n} f(t + 1) = Σ_{t<n} f(t) − f(0) + f(n)`. -/
theorem exb_sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, f (t + 1) = ∑ t ∈ Finset.range n, f t - f 0 + f n := by
  have h1 := Finset.sum_range_succ' f n
  have h2 := Finset.sum_range_succ f n
  linarith

omit mΩ in
/-- `Σ_{t<n} yₜ = (1 + θ₁ + θ₂) Σ_{t<n} εₜ + (εₙ + εₙ₊₁ − ε₀ − ε₁) + θ₁(εₙ − ε₀)`. -/
theorem exb_ma2_sum (θ₁ θ₂ : ℝ) (n : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range n, ma2 θ₁ θ₂ ε t ω = (1 + θ₁ + θ₂) * ∑ t ∈ Finset.range n, ε t ω +
      (ε n ω + ε (n + 1) ω - ε 0 ω - ε 1 ω + θ₁ * (ε n ω - ε 0 ω)) := by
  simp only [ma2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := exb_sum_shift (fun t => ε t ω) n
  have h2 := exb_sum_shift (fun t => ε (t + 1) ω) n
  have h3 : ∑ t ∈ Finset.range n, ε (t + 2) ω = ∑ t ∈ Finset.range n, ε (t + 1 + 1) ω := rfl
  rw [h3, h2, h1, zero_add]
  ring

/-- Hayashi, **Analytical Exercise 10(d)** (p. 173): `√n ȳₙ →d N(0, σ²(1 + θ₁ + θ₂)²)`: the
limit has mean `0`, and `Avar(ȳₙ) = σ²(1 + θ₁ + θ₂)²` (`= γ₀ + 2γ₁ + 2γ₂`,
`exercise_2_10_d_avar`). -/
theorem exercise_2_10_d [IsProbabilityMeasure P] (hε : RandomSample P ε) (hL : MemLp (ε 0) 2 P)
    (h0 : ∫ ω, ε 0 ω ∂P = 0) (θ₁ θ₂ : ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) ω => √(n : ℝ) * Econometrics.Asymptotics.sampleMean (ma2 θ₁ θ₂ ε) n ω) atTop id
      (fun _ => P) (gaussianReal 0 ((∫ ω, ε 0 ω ^ 2 ∂P) * (1 + θ₁ + θ₂) ^ 2).toNNReal) := by
  set c := 1 + θ₁ + θ₂ with hc
  have hmds := mds_of_iid hε (hL.integrable one_le_two) h0
  obtain ⟨hst, herg⟩ := erg_randomSample hε
  have hclt := mdsclt_scalar hmds hst herg hL
    (HasLaw.id (μ := gaussianReal 0 (∫ ω, ε 0 ω ^ 2 ∂P).toNNReal))
  have h1 := hclt.continuous_comp (g := fun z => c * z) (continuous_const.mul continuous_id)
  have hσ0 : 0 ≤ ∫ ω, ε 0 ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hlaw : HasLaw (fun z : ℝ => c * id z)
      (gaussianReal 0 ((∫ ω, ε 0 ω ^ 2 ∂P) * c ^ 2).toNNReal)
      (gaussianReal 0 (∫ ω, ε 0 ω ^ 2 ∂P).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => c * id z) = (c * ·) from rfl, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hσ0,
      Real.coe_toNNReal _ (mul_nonneg hσ0 (sq_nonneg c))]
    ring
  have h2 := slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw
  have hεm := hε.measurable
  have hneg : ∀ u : ℕ → Ω → ℝ, (∀ n, Measurable (u n)) → (∀ n, IdentDistrib (u n) (u 0) P P) →
      TendstoInMeasure P (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * u n ω) atTop (fun _ => 0) :=
    fun u hu hid => serial_negligible hu hid
  have hA := hneg (fun n => ε n) (fun n => hεm n) fun n => hε.identDistrib n
  have hB := hneg (fun n => ε (n + 1)) (fun n => hεm _) fun n =>
    (hε.identDistrib (n + 1)).trans (hε.identDistrib 1).symm
  have hC := hneg (fun _ => ε 0) (fun _ => hεm 0) fun _ => IdentDistrib.refl (hεm 0).aemeasurable
  have hD := hneg (fun _ => ε 1) (fun _ => hεm 1) fun _ => IdentDistrib.refl (hεm 1).aemeasurable
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hT := cmt_plim_add (cmt_plim_add (cmt_plim_add (cmt_plim_add hA hB)
    (cmt_plim_mul (hk (-1)) hC)) (cmt_plim_mul (hk (-1)) hD))
    (cmt_plim_mul (hk θ₁) (cmt_plim_add hA (cmt_plim_mul (hk (-1)) hC)))
  simp only [mul_zero, add_zero] at hT
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h2 ?_ fun n =>
    (measurable_const.mul (randomSample_measurable_sampleMean (fun t =>
      ((hεm _).add ((hεm _).const_mul θ₁)).add ((hεm _).const_mul θ₂)) n)).aemeasurable
  refine hT.congr' (Eventually.of_forall fun n => Eventually.of_forall fun ω => ?_)
    (ae_of_all _ fun ω => by simp)
  simp only [Pi.sub_apply, Function.comp_apply, Econometrics.Asymptotics.sampleMean,
    smul_eq_mul, exb_ma2_sum]
  rw [hc]
  linear_combination (-((1 + θ₁ + θ₂) * ∑ t ∈ Finset.range n, ε t ω +
    (ε n ω + ε (n + 1) ω - ε 0 ω - ε 1 ω + θ₁ * (ε n ω - ε 0 ω)))) * clt_sqrt_mul_inv (n : ℝ)

/-- Hayashi, Analytical Exercise 10(d): `γ₀ + 2γ₁ + 2γ₂ = σ²(1 + θ₁ + θ₂)²`. -/
theorem exercise_2_10_d_avar (σ2 θ₁ θ₂ : ℝ) :
    σ2 * (1 + θ₁ ^ 2 + θ₂ ^ 2) + 2 * (σ2 * (θ₁ + θ₁ * θ₂)) + 2 * (σ2 * θ₂) =
      σ2 * (1 + θ₁ + θ₂) ^ 2 := by
  ring

/-! ### Analytical Exercise 7 -/

/-- If `Zₙ →p c` and `P(Zₙ < 0) → 0`, then `c ≥ 0` (closedness of `[0, ∞)` in probability). -/
theorem exb_nonneg_of_plim [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {c : ℝ}
    (hZ : TendstoInMeasure P Z atTop (fun _ => c))
    (hneg : Tendsto (fun n => P {ω | Z n ω < 0}) atTop (𝓝 0)) : 0 ≤ c := by
  by_contra hc
  push Not at hc
  rw [tendstoInMeasure_iff_dist] at hZ
  have h1 := hZ (-c) (by linarith)
  have hle : ∀ n, (1 : ℝ≥0∞) ≤ P {ω | Z n ω < 0} + P {ω | -c ≤ dist (Z n ω) c} := fun n => by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | Z n ω < 0} ∪ {ω | -c ≤ dist (Z n ω) c}) := measure_mono fun ω _ => by
          by_cases hz : Z n ω < 0
          · exact Or.inl hz
          · refine Or.inr ?_
            push Not at hz
            change -c ≤ dist (Z n ω) c
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]
            linarith
      _ ≤ _ := measure_union_le _ _
  have h2 := hneg.add h1
  rw [add_zero] at h2
  exact absurd (ge_of_tendsto' h2 hle) (by norm_num)

/-- Positive semidefiniteness is preserved by probability limits: if `Mₙ →p M` and
`P(Mₙ is not positive semidefinite) → 0`, then `M` is positive semidefinite. -/
theorem exb_psd_of_plim [IsProbabilityMeasure P] {ι : Type*} [Finite ι]
    {M : ℕ → Ω → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ} (hM : PlimMat P M M₀)
    (hpsd : Tendsto (fun n => P {ω | ¬ (M n ω).PosSemidef}) atTop (𝓝 0)) : M₀.PosSemidef := by
  let := Fintype.ofFinite ι
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hlim : ∀ (f : Matrix ι ι ℝ → ℝ), (∀ A : Matrix ι ι ℝ, A.PosSemidef → 0 ≤ f A) →
      TendstoInMeasure P (fun n ω => f (M n ω)) atTop (fun _ => f M₀) → 0 ≤ f M₀ :=
    fun f hf hfl => exb_nonneg_of_plim hfl (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hpsd (fun _ => zero_le) fun n =>
        measure_mono fun ω hω h => absurd (hf _ h) (not_le.2 hω))
  have hsym : ∀ (A : Matrix ι ι ℝ), A.PosSemidef → ∀ i j, A i j = A j i := fun A hA i j => by
    have := hA.isHermitian.apply i j
    simp only [star_trivial] at this
    exact this.symm
  have hdiff : ∀ i j, TendstoInMeasure P (fun n ω => M n ω i j - M n ω j i) atTop
      (fun _ => M₀ i j - M₀ j i) := fun i j => by
    have h3 := cmt_plim_add (hM i j) (cmt_plim_mul (hk (-1)) (hM j i))
    refine (h3.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => ?_)
    · ring
    · ring
  have hherm : M₀.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial]
    have h1 := hlim (fun A => A i j - A j i) (fun A hA => by rw [hsym A hA i j, sub_self])
      (hdiff i j)
    have h2 := hlim (fun A => A j i - A i j) (fun A hA => by rw [hsym A hA j i, sub_self])
      (hdiff j i)
    linarith
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u => ?_
  simp only [star_trivial]
  have hq : TendstoInMeasure P (fun n ω => u ⬝ᵥ (M n ω *ᵥ u)) atTop
      (fun _ => u ⬝ᵥ (M₀ *ᵥ u)) := by
    have h1 := setup_plim_sum Finset.univ fun i _ => cmt_plim_mul (hk (u i))
      (setup_plim_sum Finset.univ fun j _ => cmt_plim_mul (hM i j) (hk (u j)))
    refine (h1.congr_left (fun n => Eventually.of_forall fun ω => ?_)).congr_right
      (ae_of_all _ fun ω => ?_)
    · simp [dotProduct, Matrix.mulVec]
    · simp [dotProduct, Matrix.mulVec]
  exact hlim (fun A => u ⬝ᵥ (A *ᵥ u)) (fun A hA => by
    simpa using hA.dotProduct_mulVec_nonneg u) hq

variable {k : Type*} [Fintype k] [DecidableEq k] {y : ℕ → Ω → ℝ}
  {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

omit mΩ [Fintype k] [DecidableEq k] in
/-- `X'diag(w)X = n · (1/n) Σ wₜxₜxₜ'` with `w = (√wₜ)²`, written with the rescaled regressors
`√wₜ xₜ`. -/
theorem exb_XtWX (x : ℕ → Ω → EuclideanSpace ℝ k) (w : EuclideanSpace ℝ k → ℝ)
    (hw : ∀ z, 0 ≤ w z) (n : ℕ) (ω : Ω) :
    (dataX x n ω).transpose * Matrix.diagonal (fun i : Fin n => w (x i ω)) * dataX x n ω =
      (n : ℝ) • sxx (fun t ω => √(w (x t ω)) • x t ω) n ω := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dataX, Matrix.of_apply,
    Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.smul_apply, setup_sxx_apply, smul_eq_mul, PiLp.smul_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => x i ω a * w (x i ω) * x i ω b) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := Real.mul_self_sqrt (hw (x t ω))
    linear_combination (-(x t ω a * x t ω b)) * this

/-- Hayashi, **Analytical Exercise 7** (pp. 170–171): WLS is asymptotically more efficient than
OLS. With weights `vₜ = v(xₜ) > 0` (in §2.8 `vₜ = zₜ'α`), the transformed regressors
`x̃ₜ = xₜ/√vₜ` and `x̂ₜ = √vₜ xₜ`, and `Σ̃ = E(x̃x̃') = E(xx'/v)` nonsingular,
`Σ_xx⁻¹E(vxx')Σ_xx⁻¹ − E(xx'/v)⁻¹` is positive semidefinite: `Avar(β̂(V)) ≤ Avar(b)` ((∗∗),
with `S = E(vxx')`, `exercise_2_7_S`). Proof as in the book: the finite-sample inequality (∗)
(F1 `loewner_ols_gls`), divided by `n`, and probability limits. -/
theorem exercise_2_7 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {v : EuclideanSpace ℝ k → ℝ} (hvm : Measurable v) (hv : ∀ z, 0 < v z)
    (h1 : MemLp (fun ω => (√(v (x 0 ω)))⁻¹ • x 0 ω) 2 P)
    (h2 : MemLp (fun ω => √(v (x 0 ω)) • x 0 ω) 2 P)
    (hdet : (sigmaXX P (fun t ω => (√(v (x t ω)))⁻¹ • x t ω)).det ≠ 0) :
    ((sigmaXX P x)⁻¹ * sigmaXX P (fun t ω => √(v (x t ω)) • x t ω) * (sigmaXX P x)⁻¹ -
      (sigmaXX P (fun t ω => (√(v (x t ω)))⁻¹ • x t ω))⁻¹).PosSemidef := by
  set xt : ℕ → Ω → EuclideanSpace ℝ k := fun t ω => (√(v (x t ω)))⁻¹ • x t ω with hxt
  set xh : ℕ → Ω → EuclideanSpace ℝ k := fun t ω => √(v (x t ω)) • x t ω with hxh
  have hsq : Measurable fun z : EuclideanSpace ℝ k => √(v z) :=
    Real.continuous_sqrt.measurable.comp hvm
  have fm1 : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, (√(v w.2))⁻¹ • w.2) :=
    measurable_fst.prodMk (((hsq.comp measurable_snd).inv).smul measurable_snd)
  have fm2 : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, √(v w.2) • w.2) :=
    measurable_fst.prodMk ((hsq.comp measurable_snd).smul measurable_snd)
  have hxtm : ∀ t, Measurable (xt t) := fun t =>
    ((hsq.comp (h.meas_x t)).inv).smul (h.meas_x t)
  have hxhm : ∀ t, Measurable (xh t) := fun t => (hsq.comp (h.meas_x t)).smul (h.meas_x t)
  obtain ⟨st1, er1⟩ := setup_erg_comp h fm1
  obtain ⟨st2, er2⟩ := setup_erg_comp h fm2
  have hA := setup_plim_sxx h
  have hC : PlimMat P (sxx xt) (sigmaXX P xt) := setup_plim_sxx' h.meas_y hxtm st1 er1 h1
  have hB : PlimMat P (sxx xh) (sigmaXX P xh) := setup_plim_sxx' h.meas_y hxhm st2 er2 h2
  have hAi := cmt_plimMat_inv hA h.rank
  have hCi := cmt_plimMat_inv hC hdet
  have hM : PlimMat P (fun n ω => (sxx x n ω)⁻¹ * sxx xh n ω * (sxx x n ω)⁻¹ - (sxx xt n ω)⁻¹)
      ((sigmaXX P x)⁻¹ * sigmaXX P xh * (sigmaXX P x)⁻¹ - (sigmaXX P xt)⁻¹) := fun i j => by
    have h3 := cmt_plim_add (cmt_plimMat_mul (cmt_plimMat_mul hAi hB) hAi i j)
      (cmt_plim_mul (Y := fun _ _ => (-1 : ℝ)) (hCi i j)
        (modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds))
    refine (h3.congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => ?_)
    · simp only [Matrix.sub_apply]
      ring
    · simp only [Matrix.sub_apply]
      ring
  refine exb_psd_of_plim hM ?_
  -- the event where the finite-sample inequality applies has probability tending to one
  have hbad : ∀ n, 0 < n → {ω | ¬ ((sxx x n ω)⁻¹ * sxx xh n ω * (sxx x n ω)⁻¹ -
      (sxx xt n ω)⁻¹).PosSemidef} ⊆ {ω | (sxx x n ω).det = 0} ∪ {ω | (sxx xt n ω).det = 0} := by
    intro n hn ω hω
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hgood
    apply hω
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hV : (Matrix.diagonal fun i : Fin n => v (x i ω)).PosDef :=
      Matrix.PosDef.diagonal fun i => hv _
    have hVi : (Matrix.diagonal fun i : Fin n => v (x i ω))⁻¹ =
        Matrix.diagonal fun i : Fin n => (v (x i ω))⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hv _).ne'
    have eA := homo_XtX x n ω
    have eB := exb_XtWX x v (fun z => (hv z).le) n ω
    have eC : (dataX x n ω).transpose * Matrix.diagonal (fun i : Fin n => (v (x i ω))⁻¹) *
        dataX x n ω = (n : ℝ) • sxx xt n ω := by
      have := exb_XtWX x (fun z => (v z)⁻¹) (fun z => (inv_pos.2 (hv z)).le) n ω
      rw [this]
      congr 2
      funext t ω'
      rw [Real.sqrt_inv]
    have hdA : ((dataX x n ω).transpose * dataX x n ω).det ≠ 0 := by
      rw [eA, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.1
    have hdC : ((dataX x n ω).transpose * (Matrix.diagonal fun i : Fin n => v (x i ω))⁻¹ *
        dataX x n ω).det ≠ 0 := by
      rw [hVi, eC, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.2
    have key := Econometrics.MatrixAlgebra.loewner_ols_gls hV (dataX x n ω) hdA hdC
    rw [eA, eB, hVi, eC, homo_inv_smul hn', homo_inv_smul hn', smul_mul_smul, smul_mul_smul,
      show (n : ℝ)⁻¹ * n * (n : ℝ)⁻¹ = (n : ℝ)⁻¹ by field_simp, ← smul_sub] at key
    have key2 := key.smul (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul] at key2
    exact key2
  have hdA := setup_prob_det_eq_zero hA h.rank
  have hdC := setup_prob_det_eq_zero hC hdet
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hdA.add hdC) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (measure_mono (hbad n hn)).trans (measure_union_le _ _)

omit [DecidableEq k] in
/-- Hayashi, (2.8.1) and Analytical Exercise 7: if `E(εᵢ² | xᵢ) = v(xᵢ)` with `v > 0`, then
`S = E(εᵢ²xᵢxᵢ') = E(vᵢxᵢxᵢ') = E(x̂ᵢx̂ᵢ')`, `x̂ᵢ = √vᵢ xᵢ`, so the right side of (∗∗) is
`Avar(b) = Σ_xx⁻¹SΣ_xx⁻¹`. -/
theorem exercise_2_7_S [IsProbabilityMeasure P] (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) {v : EuclideanSpace ℝ k → ℝ} (hv : ∀ z, 0 < v z)
    (hcond : P[fun ω => olsErr y x β 0 ω ^ 2 | MeasurableSpace.comap (x 0) inferInstance] =ᵐ[P]
      fun ω => v (x 0 ω)) :
    smat P y x β = sigmaXX P (fun t ω => √(v (x t ω)) • x t ω) := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  have hint : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P := by
    by_contra hn
    rw [condExp_of_not_integrable hn] at hcond
    obtain ⟨ω, hω⟩ := hcond.exists
    exact (hv (x 0 ω)).ne' (by simpa using hω.symm)
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have he : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← he]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod hint
  simp only [smat, sigmaXX, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
  rw [he, ← integral_condExp hm, integral_congr_ae h1]
  refine integral_congr_ae ?_
  filter_upwards [hcond] with ω hω
  simp only [Pi.mul_apply, hω]
  have := Real.mul_self_sqrt (hv (x 0 ω)).le
  linear_combination (x 0 ω a * x 0 ω b) * this.symm

/-! ### Analytical Exercise 5 -/

omit mΩ [Fintype k] [DecidableEq k] in
/-- `S_xx` is symmetric. -/
theorem exb_sxx_transpose (x : ℕ → Ω → EuclideanSpace ℝ k) (n : ℕ) (ω : Ω) :
    (sxx x n ω).transpose = sxx x n ω := by
  ext a b
  simp only [Matrix.transpose_apply, setup_sxx_apply]
  congr 1
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

omit mΩ in
/-- Hayashi, **Analytical Exercise 5** (p. 169), the identity: on the event `det S_xx ≠ 0` (which
has probability tending to one, `exercise_2_5_event`), under the null `Rβ = r` (`R` of full row
rank), `SSR_R − SSR_U = (√n ḡ)'S_xx⁻¹R'(RS_xx⁻¹R')⁻¹RS_xx⁻¹(√n ḡ)`. -/
theorem exercise_2_5_identity {q : Type*} [Fintype q] [DecidableEq q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k) {n : ℕ} (hn : 0 < n) (ω : Ω)
    (hS : (sxx x n ω).det ≠ 0) (R : Matrix q k ℝ) (hR : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0)
    (r : EuclideanSpace ℝ q) (h0 : mulVecE R β = r) :
    ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω)) =
      (√(n : ℝ) • gbar y x β n ω).ofLp ⬝ᵥ (((sxx x n ω)⁻¹ * R.transpose *
        (R * (sxx x n ω)⁻¹ * R.transpose)⁻¹ * R * (sxx x n ω)⁻¹) *ᵥ
          (√(n : ℝ) • gbar y x β n ω).ofLp) := by
  set X := dataX x n ω
  set S := sxx x n ω
  set g := (gbar y x β n ω).ofLp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hXX : X.transpose * X = (n : ℝ) • S := homo_XtX x n ω
  have hX : (X.transpose * X).det ≠ 0 := by
    rw [hXX, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hn') hS
  have hW := rls_W_det_ne_zero X hX R hR
  have h := rls_ssr_diff X hX R hW (dataY y n ω) r.ofLp
  rw [h.1, h.2.1, homo_olsCoef_eq y x hn ω]
  have hb : R *ᵥ (olsB y x n ω).ofLp - r.ofLp = R *ᵥ (S⁻¹ *ᵥ g) := by
    have e := eq_2_3_7 y x β n ω hS
    rw [← h0]
    have e2 : (olsB y x n ω).ofLp = β.ofLp + S⁻¹ *ᵥ g := by
      have := congrArg WithLp.ofLp e
      simp only [WithLp.ofLp_sub, mulVecE] at this
      rw [← this]
      abel
    rw [e2, Matrix.mulVec_add]
    simp [mulVecE]
  have hWi : (R * (X.transpose * X)⁻¹ * R.transpose)⁻¹ =
      (n : ℝ) • (R * S⁻¹ * R.transpose)⁻¹ := by
    rw [hXX, homo_inv_smul hn', Matrix.mul_smul, Matrix.smul_mul,
      homo_inv_smul (inv_ne_zero hn'), inv_inv]
  have hSt : S⁻¹.transpose = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, exb_sxx_transpose]
  have key : g ⬝ᵥ ((S⁻¹ * R.transpose * (R * S⁻¹ * R.transpose)⁻¹ * R * S⁻¹) *ᵥ g) =
      (R *ᵥ (S⁻¹ *ᵥ g)) ⬝ᵥ ((R * S⁻¹ * R.transpose)⁻¹ *ᵥ (R *ᵥ (S⁻¹ *ᵥ g))) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec g S⁻¹, ← Matrix.mulVec_transpose, hSt,
      Matrix.dotProduct_mulVec _ R.transpose, Matrix.vecMul_transpose]
  rw [hb, hWi, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, key,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Hayashi, Analytical Exercise 5: the event `det S_xx ≠ 0` on which the identity holds has
probability tending to one (Assumptions 2.2 and 2.4). -/
theorem exercise_2_5_event [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) :
    Tendsto (fun n => P {ω | (sxx x n ω).det = 0}) atTop (𝓝 0) :=
  setup_prob_det_eq_zero (setup_plim_sxx h) h.rank

/-- Measurability of the restricted and unrestricted sums of squared residuals as functions of
the data `(X, y)`. -/
theorem exb_measurable_ssr {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q] (R : Matrix q k ℝ)
    (r : q → ℝ) :
    Measurable (fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      (ssr p.1 p.2 (rlsCoef p.1 p.2 R r) - ssr p.1 p.2 (olsCoef p.1 p.2)) / olsS2 p.1 p.2) := by
  have hA : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => (p.1.transpose * p.1)⁻¹ :=
    setup_measurable_inv.comp (continuous_fst.matrix_transpose.matrix_mul continuous_fst).measurable
  have hb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsCoef p.1 p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable)
  have hW : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      (R * (p.1.transpose * p.1)⁻¹ * R.transpose)⁻¹ :=
    setup_measurable_inv.comp (setup_measurable_matMul (setup_measurable_matMul
      measurable_const hA) measurable_const)
  have hRb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => R *ᵥ olsCoef p.1 p.2 - r :=
    ((continuous_const.matrix_mulVec continuous_id).measurable.comp hb).sub measurable_const
  have hl : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rlsLambda p.1 p.2 R r :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp (hW.prodMk hRb)
  have hRl : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) =>
      R.transpose *ᵥ rlsLambda p.1 p.2 R r :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp hl
  have hr : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rlsCoef p.1 p.2 R r :=
    hb.sub ((Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk hRl))
  have hssr : ∀ {β : Matrix (Fin n) k ℝ × (Fin n → ℝ) → k → ℝ}, Measurable β →
      Measurable fun p => ssr p.1 p.2 (β p) := fun hβ => by
    have hc : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
        ssr z.1.1 z.1.2 z.2 := by
      unfold ssr
      have h1 : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
          z.1.2 - z.1.1 *ᵥ z.2 :=
        (continuous_snd.comp continuous_fst).sub
          ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_snd)
      exact h1.dotProduct h1
    exact hc.measurable.comp (measurable_id.prodMk hβ)
  have hs2 : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsS2 p.1 p.2 := by
    have := hssr hb
    simp only [ssr] at this
    exact this.div_const _
  exact ((hssr hr).sub (hssr hb)).div hs2

/-- The statistic `(SSR_R − SSR_U)/s²` is measurable. -/
theorem exb_measurable_stat {q : Type*} [Fintype q] [DecidableEq q] (hy : ∀ t, Measurable (y t))
    (hx : ∀ t, Measurable (x t)) (R : Matrix q k ℝ) (r : EuclideanSpace ℝ q) (n : ℕ) :
    Measurable fun ω =>
      (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
          olsS2 (dataX x n ω) (dataY y n ω) := by
  have hX : Measurable fun ω => dataX x n ω :=
    Measurable.of_eval_matrix (fun ω => dataX x n ω) fun i a =>
      (covstat_measurable_coord a).comp (hx i)
  have hY : Measurable fun ω => dataY y n ω := measurable_pi_iff.2 fun i => hy i
  have h1 := exb_measurable_ssr (n := n) R r.ofLp
  have h2 := Measurable.comp (f := fun ω => (dataX x n ω, dataY y n ω)) h1 (hX.prodMk hY)
  exact h2

omit mΩ in
/-- `(SSR_R − SSR_U)/s² = #r·F` (Wald form) whenever `det S_xx ≠ 0` (any `s²`, by the
convention `0⁻¹ = 0`). -/
theorem exb_ssr_eq_F {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q] (y : ℕ → Ω → ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ k) (R : Matrix q k ℝ) (hRi : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0)
    (r : EuclideanSpace ℝ q) (n : ℕ) (hn : 0 < n) (ω : Ω) (hS : (sxx x n ω).det ≠ 0) :
    (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
      ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
        olsS2 (dataX x n ω) (dataY y n ω) =
      (Fintype.card q : ℝ) * fWald (dataX x n ω) (dataY y n ω) R r.ofLp := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hX : ((dataX x n ω).transpose * dataX x n ω).det ≠ 0 := by
    rw [homo_XtX, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hn') hS
  have hW := rls_W_det_ne_zero _ hX R hRi
  have hd := rls_ssr_diff _ hX R hW (dataY y n ω) r.ofLp
  have hq : (Fintype.card q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set s2 := olsS2 (dataX x n ω) (dataY y n ω)
  have hinv : (R * (s2 • ((dataX x n ω).transpose * dataX x n ω)⁻¹) * R.transpose)⁻¹ =
      s2⁻¹ • (R * ((dataX x n ω).transpose * dataX x n ω)⁻¹ * R.transpose)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    by_cases hs : s2 = 0
    · simp [hs]
    · exact homo_inv_smul hs _
  rw [fWald, hinv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hd.1, hd.2.1,
    mul_div_assoc', mul_div_cancel_left₀ _ hq, div_eq_inv_mul]

/-- Hayashi, **Analytical Exercise 5** (p. 169): under the hypotheses of Proposition 2.5 and the
null `Rβ = r` (`R` of full row rank), `(SSR_R − SSR_U)/s² →d χ²(#r)` directly: on the event
`det S_xx ≠ 0`, whose probability tends to one (`exercise_2_5_event`), the statistic equals
`#r·F` (with `exercise_2_5_identity` the quadratic form in `√n ḡ`), and Proposition 2.5(c)
gives the limit. -/
theorem exercise_2_5 {q : Type*} [Fintype q] [DecidableEq q] [Nonempty q]
    [IsProbabilityMeasure (chiSq (Fintype.card q))] [IsProbabilityMeasure P] {σ2 : ℝ}
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (R : Matrix q k ℝ) (hR : R.rank = Fintype.card q) (r : EuclideanSpace ℝ q)
    (h0 : mulVecE R β = r) :
    TendstoInDistribution (fun n ω =>
      (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R r.ofLp) -
        ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
          olsS2 (dataX x n ω) (dataY y n ω)) atTop id (fun _ => P) (chiSq (Fintype.card q)) := by
  have hF := prop_2_5_c_F h h5 h27 R hR r h0
  have hRi : ∀ z : q → ℝ, z ᵥ* R = 0 → z = 0 := by
    have hinj := (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective
      R.transpose).1 (by rw [Matrix.rank_transpose, hR])
    intro z hz
    apply hinj
    rw [Matrix.mulVec_transpose, hz, Matrix.mulVec_zero]
  have hid := exb_ssr_eq_F y x R hRi r
  have hev := exercise_2_5_event h
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hF ?_ fun n =>
    (exb_measurable_stat h.meas_y h.meas_x R r n).aemeasurable
  refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hev (Eventually.of_forall fun _ => zero_le) ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine measure_mono fun ω hω => ?_
  by_contra hS
  apply hω
  simp only [Pi.sub_apply]
  rw [hid n hn ω hS, sub_self]

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Review Questions of Chapter 2

Hayashi, *Econometrics* (2000), Questions for Review, pp. 96–164. Review Questions proved in
other modules (or in F4/F5) are listed in the source map.

Proved here:
* 2.1.5: `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` (`review_2_1_5`);
* 2.2.4: with nonrandom `xᵢ` and i.i.d. mean-zero `εᵢ`, `{xᵢεᵢ}` is an m.d.s. but not stationary
  when `xᵢ²` varies (`review_2_2_4_mds`, `review_2_2_4_not_stationary`);
* 2.3.1: `E(y | x) = x'β` implies `E(xε) = 0` (`review_2_3_1`);
* 2.3.2(b): with a constant regressor, finite `S` implies finite `E(εᵢ²)` (`review_2_3_2_b`);
* 2.3.3: `S = E[f(xᵢ)xᵢxᵢ']` with `f(xᵢ) = E(εᵢ² | xᵢ)` (`review_2_3_3`);
* 2.6.2: under Assumption 2.7 (and 2.6) the robust `Avar(b)^` (2.3.5) is also consistent for
  `σ²Σ_xx⁻¹` (`review_2_6_2`);
* 2.8.1: `E(ηᵢ | xᵢ) = 0` and `zᵢ = f(xᵢ)` give `E(zᵢηᵢ) = 0` (`review_2_8_1`).
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology
open Econometrics.Asymptotics Econometrics.ErgodicStationary

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Hayashi, **Review Question 2.1.5** (p. 97): for an i.i.d. sequence with mean `μ ≠ 0` and
variance `σ²`, `√n(1/z̄ₙ − 1/μ) →d N(0, σ²/μ⁴)` (the delta method with Lindeberg–Lévy). -/
theorem review_2_1_5 [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (hz : RandomSample P z)
    (hL : MemLp (z 0) 2 P) {μ : ℝ} (hμ : ∫ ω, z 0 ω ∂P = μ) (hμ0 : μ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * ((sampleMean z n ω)⁻¹ - μ⁻¹)) atTop id
      (fun _ => P) (gaussianReal 0 (Var[z 0; P] / μ ^ 4).toNNReal) := by
  set u : ℕ → Ω → ℝ := fun i ω => z i ω - μ
  have huS : RandomSample P u := hz.comp (measurable_id.sub_const μ)
  have hu0 : ∫ ω, u 0 ω ∂P = 0 := by
    simp only [u]
    rw [integral_sub (hL.integrable one_le_two) (integrable_const μ), hμ]
    simp
  have huL : MemLp (u 0) 2 P := hL.sub (memLp_const μ)
  have hmds := mds_of_iid huS (huL.integrable one_le_two) hu0
  obtain ⟨hst, herg⟩ := erg_randomSample huS
  have hvar : ∫ ω, u 0 ω ^ 2 ∂P = Var[z 0; P] := by
    rw [variance_eq_sub hL, hμ]
    have h1 : (fun ω => u 0 ω ^ 2) = fun ω => z 0 ω ^ 2 - 2 * μ * z 0 ω + μ ^ 2 := by
      funext ω
      simp only [u]
      ring
    have i1 : Integrable (fun ω => z 0 ω ^ 2) P := hL.integrable_sq
    have i2 : Integrable (fun ω => 2 * μ * z 0 ω) P := (hL.integrable one_le_two).const_mul _
    have i12 : Integrable (fun ω => z 0 ω ^ 2 - 2 * μ * z 0 ω) P := i1.sub i2
    change _ = ∫ ω, z 0 ω ^ 2 ∂P - μ ^ 2
    rw [h1, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, hμ]
    simp
    ring
  have hclt := mdsclt_scalar hmds hst herg huL (HasLaw.id (μ := gaussianReal 0
    (∫ ω, u 0 ω ^ 2 ∂P).toNNReal))
  have hX : TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (sampleMean z n ω - μ)) atTop id
      (fun _ => P) (gaussianReal 0 (Var[z 0; P]).toNNReal) := by
    rw [← hvar]
    refine hclt.congr (fun n => Eventually.of_forall fun ω => ?_) .rfl
    simp only [u, sampleMean, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hs : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
      have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := clt_sqrt_mul_inv n
      have h2 : (√(n : ℝ))⁻¹ * n = √(n : ℝ) := by
        rw [inv_mul_eq_div, div_eq_iff hs, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      set S := ∑ x ∈ Finset.range n, z x ω
      rw [show (√(n : ℝ))⁻¹ * (S - n * μ) = (√(n : ℝ))⁻¹ * S - ((√(n : ℝ))⁻¹ * n) * μ by ring,
        h2, show √(n : ℝ) * ((n : ℝ)⁻¹ * S - μ) = (√(n : ℝ) * (n : ℝ)⁻¹) * S - √(n : ℝ) * μ by
          ring, h1]
  have hm : ∀ n, AEMeasurable (fun ω => (sampleMean z n ω)⁻¹) P := fun n =>
    (randomSample_measurable_sampleMean hz.measurable n).inv.aemeasurable
  have h := delta_method_real hX (hasDerivAt_inv hμ0) hm
  convert h using 3
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal', inv_pow, neg_sq]
  rw [max_eq_left (div_nonneg (variance_nonneg _ _) (by positivity)),
    max_eq_left (variance_nonneg _ _)]
  ring

/-- Hayashi, **Review Question 2.3.1** (p. 116): if `E(y | x) = x'β`, then with `ε = y − x'β`,
`E(xε) = 0` (since `E(ε | x) = 0`). -/
theorem review_2_3_1 [IsProbabilityMeasure P] {k : Type*} [Fintype k] {x : Ω → EuclideanSpace ℝ k}
    (hxm : Measurable x) (hx : MemLp x 2 P) {y : Ω → ℝ} (hy : MemLp y 2 P)
    {β : EuclideanSpace ℝ k}
    (hlin : P[y | MeasurableSpace.comap x inferInstance] =ᵐ[P] fun ω => inner ℝ (x ω) β)
    (a : k) : ∫ ω, x ω a * (y ω - inner ℝ (x ω) β) ∂P = 0 := by
  have hφ : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => x ω a :=
    ((covstat_measurable_coord a).comp (comap_measurable x)).stronglyMeasurable
  have h := review_2_9_1 hxm hy hφ (lln_memLp_two_coord hx a)
  have he : (fun ω => x ω a * (y ω - inner ℝ (x ω) β)) =ᵐ[P]
      fun ω => (y ω - P[y | MeasurableSpace.comap x inferInstance] ω) * x ω a := by
    filter_upwards [hlin] with ω hω
    rw [hω]
    ring
  rw [integral_congr_ae he, h]

/-- Hayashi, **Review Question 2.8.1** (p. 137): if `E(ηᵢ | xᵢ) = 0` and `zᵢ` is a
(square-integrable) function of `xᵢ`, then `E(zᵢηᵢ) = 0` (Law of Total Expectations). -/
theorem review_2_8_1 [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {x : Ω → E}
    (hxm : Measurable x) {η : Ω → ℝ} (hη : MemLp η 2 P)
    (h0 : P[η | MeasurableSpace.comap x inferInstance] =ᵐ[P] 0) {f : E → ℝ} (hf : Measurable f)
    (hz : MemLp (fun ω => f (x ω)) 2 P) : ∫ ω, f (x ω) * η ω ∂P = 0 := by
  have hφ : StronglyMeasurable[MeasurableSpace.comap x inferInstance] fun ω => f (x ω) :=
    (hf.comp (comap_measurable x)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hφ (hz.integrable_mul hη)
    (hη.integrable one_le_two)
  have he : (fun ω => f (x ω) * η ω) = (fun ω => f (x ω)) * η := rfl
  rw [he, ← integral_condExp hxm.comap_le]
  refine (integral_congr_ae h1).trans ?_
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P by simp]
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω hω
  simp [hω]

variable {k : Type*} [Fintype k] [DecidableEq k]
  {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.2 (b)** (p. 116): if the first regressor is the constant `1`,
finite `S = E(gᵢgᵢ')` implies a finite `E(εᵢ²)` (the corresponding element of `S`). -/
theorem review_2_3_2_b {a : k} (hone : ∀ ω, x 0 ω a = 1) (hg2 : MemLp (olsG y x β 0) 2 P) :
    MemLp (olsErr y x β 0) 2 P := by
  have h := lln_memLp_two_coord hg2 a
  exact h.ae_eq (Eventually.of_forall fun ω => by simp [olsG, hone ω])

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.3.3** (p. 116): with `f(xᵢ) = E(εᵢ² | xᵢ)`,
`S = E(εᵢ²xᵢxᵢ') = E[f(xᵢ)xᵢxᵢ']` (Law of Total Expectations). -/
theorem review_2_3_3 [IsProbabilityMeasure P] (hx0 : Measurable (x 0))
    (hg2 : MemLp (olsG y x β 0) 2 P) (he : Integrable (fun ω => olsErr y x β 0 ω ^ 2) P) :
    smat P y x β = Matrix.of fun a b => ∫ ω,
      P[fun ω => olsErr y x β 0 ω ^ 2 | MeasurableSpace.comap (x 0) inferInstance] ω *
        (x 0 ω a * x 0 ω b) ∂P := by
  have hm : MeasurableSpace.comap (x 0) inferInstance ≤ mΩ := hx0.comap_le
  ext a b
  have hab : StronglyMeasurable[MeasurableSpace.comap (x 0) inferInstance]
      fun ω => x 0 ω a * x 0 ω b :=
    (((covstat_measurable_coord a).comp (comap_measurable (x 0))).mul
      ((covstat_measurable_coord b).comp (comap_measurable (x 0)))).stronglyMeasurable
  have hgg : (fun ω => olsG y x β 0 ω a * olsG y x β 0 ω b) =
      (fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2 := by
    funext ω
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Pi.mul_apply]
    ring
  have hprod : Integrable ((fun ω => x 0 ω a * x 0 ω b) * fun ω => olsErr y x β 0 ω ^ 2) P := by
    rw [← hgg]
    exact (lln_memLp_two_coord hg2 a).integrable_mul (lln_memLp_two_coord hg2 b)
  have h1 := condExp_mul_of_stronglyMeasurable_left hab hprod he
  simp only [smat, Matrix.of_apply]
  rw [hgg, ← integral_condExp hm, integral_congr_ae h1]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)

/-- Hayashi, **Review Question 2.6.2** (p. 130): under Assumptions 2.1–2.7 the robust estimator
(2.3.5) with Proposition 2.4's `Ŝ` is also consistent for `Avar(b) = σ²Σ_xx⁻¹` (2.6.5); the
finite-sample formula (2.6.2) needs fewer estimated parameters. -/
theorem review_2_6_2 [IsProbabilityMeasure P] {σ2 : ℝ} (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (h26 : Assumption26 P x) (h27 : Assumption27 P y x β σ2) :
    PlimMat P (avarHat x (sHat y x (olsB y x))) (σ2 • (sigmaXX P x)⁻¹) := by
  rw [← eq_2_6_5 (h.meas_x 0) h5.g_sq h27]
  exact (eq_2_5_4 h h5 h26).2

/-- Hayashi, **Review Question 2.2.4** (p. 108), the m.d.s. part: for nonrandom `xᵢ` and i.i.d.
`εᵢ` with mean zero, `{xᵢεᵢ}` is a martingale difference sequence (with respect to the past of
`ε`). -/
theorem review_2_2_4_mds [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hε : RandomSample P ε)
    (hint : Integrable (ε 0) P) (h0 : ∫ ω, ε 0 ω ∂P = 0) (c : ℕ → ℝ) :
    IsMDS P (pastFiltration ε hε.measurable) (fun k ω => c k * ε k ω) := by
  have hmds := mds_of_iid hε hint h0
  exact mds_mul_predictable hmds (h := fun k _ => c k) (fun k => stronglyMeasurable_const)
    fun k => (hmds.2.1 k).const_mul _

/-- Hayashi, **Review Question 2.2.4** (p. 108), the stationarity part: if `x₀² ≠ x₁²` and
`Var(εᵢ) > 0`, `{xᵢεᵢ}` is not (strictly) stationary: `E[(xᵢεᵢ)²] = xᵢ²E(εᵢ²)` varies with
`i`. -/
theorem review_2_2_4_not_stationary [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hε : RandomSample P ε) (hpos : 0 < ∫ ω, ε 0 ω ^ 2 ∂P) (c : ℕ → ℝ)
    (hc : c 1 ^ 2 ≠ c 0 ^ 2) : ¬IsStrictlyStationary P (fun k ω => c k * ε k ω) := by
  intro hst
  have hm : ∀ k, Measurable fun ω => c k * ε k ω := fun k => measurable_const.mul
    (hε.measurable k)
  have hid := ((stat_identDistrib hm hst 1).comp (measurable_id.pow_const 2)).integral_eq
  have he1 := ((hε.identDistrib 1).comp (measurable_id.pow_const 2)).integral_eq
  simp only [Function.comp_def, mul_pow, id] at hid he1
  rw [integral_const_mul, integral_const_mul, he1] at hid
  exact hc (mul_right_cancel₀ hpos.ne' hid)

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Estimation with parameterized conditional heteroskedasticity: Analytical Exercise 6

Hayashi, *Econometrics* (2000), §2.8 (pp. 133–137) and Analytical Exercise 6 (pp. 169–170).
With `E(εᵢ² | xᵢ) = zᵢ'α` (2.8.1), `zᵢ = ζ(xᵢ)`, the auxiliary regression (2.8.8)
`εᵢ² = zᵢ'α + ηᵢ`, `ηᵢ = εᵢ² − E(εᵢ² | xᵢ)`, has orthogonal regressors (Review Question 2.8.1).

Proved:
* Analytical Exercise 6(a): under Assumptions 2.1–2.4 for the original regression, (2.8.1),
  `E(ηᵢ²) < ∞`, `E‖zᵢ‖² < ∞` and the rank condition `E(zᵢzᵢ')` nonsingular (the hint), the
  auxiliary regression satisfies Assumptions 2.1–2.4 and the infeasible `α̃` (OLS of `εᵢ²` on
  `zᵢ`) is consistent (`exercise_2_6_a`);
* Analytical Exercise 6(b): `α̂ − α̃ = S_zz⁻¹ (1/n) Σ zᵢvᵢ`,
  `vᵢ = −2(b − β)'xᵢεᵢ + ((b − β)'xᵢ)²` (`exercise_2_6_b`);
* Analytical Exercise 6(c)–(d): if `E(xᵢₐεᵢzᵢ꜀) = 0` (the hint: `E(εᵢ | xᵢ) = 0`) and
  `E|xᵢₐxᵢᵦzᵢ꜀| < ∞`, then `√n(α̂ − α̃) →p 0` (`exercise_2_6_d`), hence `α̂ − α̃ →p 0`
  (`exercise_2_6_c`) and `α̂ →p α` (`exercise_2_6`). The book's (c) is for scalar `xᵢ`; the proof
  here is for any `K`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k] {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ k} {β : EuclideanSpace ℝ k}
  {m : Type*} [Fintype m] [DecidableEq m] {ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m}

/-- Hayashi, (2.8.8) and Analytical Exercise 6, p. 170: `α̃`, the OLS estimate of `α` from the
regression of `εᵢ²` on `zᵢ = ζ(xᵢ)` (infeasible: `εᵢ` is unobserved). -/
noncomputable def alphaTilde (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ m :=
  olsB (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) n ω

/-- Hayashi, §2.8, p. 136: `α̂`, the OLS estimate from the regression of `eᵢ²` (OLS residuals of
the original regression) on `zᵢ`. -/
noncomputable def alphaHat (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ m :=
  olsB (fun t ω => (y t ω - inner ℝ (x t ω) (olsB y x n ω)) ^ 2) (fun t ω => ζ (x t ω)) n ω

omit [Fintype k] [DecidableEq k] [DecidableEq m] in
/-- `Au − Av = A(u − v)`. -/
theorem wls_mulVecE_sub (A : Matrix m m ℝ) (u v : EuclideanSpace ℝ m) :
    mulVecE A u - mulVecE A v = mulVecE A (u - v) := by
  ext i
  simp [slutsky_mulVecE_apply, mul_sub, Finset.sum_sub_distrib]

omit mΩ in
/-- Hayashi, **Analytical Exercise 6(b)** (p. 170): `α̂ − α̃ = S_zz⁻¹ (1/n) Σ zᵢvᵢ` with
`vᵢ = eᵢ² − εᵢ² = −2(b − β)'xᵢεᵢ + ((b − β)'xᵢ)²` ((2.3.10)). -/
theorem exercise_2_6_b (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k) (β : EuclideanSpace ℝ k)
    (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω) :
    alphaHat y x ζ n ω - alphaTilde y x β ζ n ω =
      mulVecE (sxx (fun t ω => ζ (x t ω)) n ω)⁻¹ ((n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
        (-2 * inner ℝ (olsB y x n ω - β) (olsG y x β t ω) +
          inner ℝ (x t ω) (olsB y x n ω - β) ^ 2) • ζ (x t ω)) := by
  rw [alphaHat, alphaTilde, olsB, olsB, wls_mulVecE_sub, sxy, sxy, sampleMean, sampleMean,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sub_smul, eq_2_3_10 y x β (olsB y x n ω) t ω]
  congr 1
  ring

/-- Ergodic averages of a function of the data: `(1/n) Σ φ(yᵢ, xᵢ) →p E φ(y₀, x₀)`. -/
theorem wls_ergmean [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    {φ : ℝ × EuclideanSpace ℝ k → ℝ} (hφ : Measurable φ)
    (hint : Integrable (fun ω => φ (y 0 ω, x 0 ω)) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, φ (y t ω, x t ω))
      atTop (fun _ => ∫ ω, φ (y 0 ω, x 0 ω) ∂P) := by
  obtain ⟨hst, herg⟩ := setup_erg_comp h hφ
  have h1 := ergthm_tendstoInMeasure (X := fun t ω => φ (y t ω, x t ω))
    (fun t => hφ.comp ((h.meas_y t).prodMk (h.meas_x t))) hst herg hint
  exact h1.congr_left fun n => Eventually.of_forall fun ω => by
    simp [sampleMean, smul_eq_mul]

omit [Fintype m] [DecidableEq m] [DecidableEq k] mΩ in
/-- The coordinates of `(1/n) Σ √n vᵢzᵢ` (Analytical Exercise 6(c)–(d)) as
`−2 Σₐ √n(bₐ − βₐ) Aₐ꜀ + Σₐ Σᵦ √n(bₐ − βₐ)(bᵦ − βᵦ) Bₐᵦ꜀` with the sample moments
`Aₐ꜀ = (1/n) Σ εᵢxᵢₐzᵢ꜀`, `Bₐᵦ꜀ = (1/n) Σ xᵢₐxᵢᵦzᵢ꜀`. -/
theorem wls_coord (y : ℕ → Ω → ℝ) (x : ℕ → Ω → EuclideanSpace ℝ k)
    (β : EuclideanSpace ℝ k) (ζ : EuclideanSpace ℝ k → EuclideanSpace ℝ m) (n : ℕ) (ω : Ω)
    (d : EuclideanSpace ℝ k) (c : m) :
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, √(n : ℝ) * (-2 * inner ℝ d (olsG y x β t ω) +
      inner ℝ (x t ω) d ^ 2) * ζ (x t ω) c =
    -2 * ∑ a, √(n : ℝ) * d a * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
    ∑ a, ∑ b, √(n : ℝ) * d a * (d b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      x t ω a * x t ω b * ζ (x t ω) c)) := by
  have hper : ∀ t, √(n : ℝ) * (-2 * inner ℝ d (olsG y x β t ω) + inner ℝ (x t ω) d ^ 2) *
      ζ (x t ω) c = -2 * ∑ a, √(n : ℝ) * d a * (olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
      ∑ a, ∑ b, √(n : ℝ) * d a * (d b * (x t ω a * x t ω b * ζ (x t ω) c)) := fun t => by
    rw [modq_inner, modq_inner, sq, Finset.sum_mul_sum]
    simp only [olsG, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [hper]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

omit [DecidableEq m] in
/-- `S_zz →p E(zᵢzᵢ')` (Assumption 2.2 for `zᵢ = ζ(xᵢ)`). -/
theorem wls_plim_szz [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (hζ : Measurable ζ)
    (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P) :
    PlimMat P (sxx (fun t ω => ζ (x t ω))) (sigmaXX P (fun t ω => ζ (x t ω))) := by
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => (w.1, ζ w.2) :=
    measurable_fst.prodMk (hζ.comp measurable_snd)
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  exact setup_plim_sxx' h.meas_y (fun t => hζ.comp (h.meas_x t)) hst herg hz2

/-- Hayashi, **Analytical Exercise 6(d)** (p. 170): `√n(α̂ − α̃) →p 0`, under Assumptions
2.1–2.5, the rank condition for `zᵢ`, `E(xᵢₐεᵢzᵢ꜀) = 0` (the hint of (c): `E(εᵢ | xᵢ) = 0`) and
`E|xᵢₐxᵢᵦzᵢ꜀| < ∞` (Lemma 2.4(b)). -/
theorem exercise_2_6_d [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (fun (n : ℕ) ω => √(n : ℝ) • (alphaHat y x ζ n ω - alphaTilde y x β ζ n ω))
      atTop (fun _ => 0) := by
  have hSi := cmt_plimMat_inv (wls_plim_szz h hζ hz2) hzz
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hc : ∀ a, Measurable fun w : ℝ × EuclideanSpace ℝ k => w.2 a := fun a =>
    (covstat_measurable_coord a).comp measurable_snd
  have hzc : ∀ c, Measurable fun w : ℝ × EuclideanSpace ℝ k => ζ w.2 c := fun c =>
    (covstat_measurable_coord c).comp (hζ.comp measurable_snd)
  have hAl : ∀ a c, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      olsErr y x β t ω * x t ω a * ζ (x t ω) c) atTop (fun _ => 0) := fun a c => by
    have := wls_ergmean h (φ := fun w => (w.1 - inner ℝ w.2 β) * w.2 a * ζ w.2 c)
      ((he.mul (hc a)).mul (hzc c)) (hA a c)
    rw [show ∫ ω, (y 0 ω - inner ℝ (x 0 ω) β) * x 0 ω a * ζ (x 0 ω) c ∂P = 0 from hA0 a c]
      at this
    exact this
  have hBl : ∀ a b c, TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
      x t ω a * x t ω b * ζ (x t ω) c) atTop
      (fun _ => ∫ ω, x 0 ω a * x 0 ω b * ζ (x 0 ω) c ∂P) := fun a b c =>
    wls_ergmean h (φ := fun w => w.2 a * w.2 b * ζ w.2 c) (((hc a).mul (hc b)).mul (hzc c))
      (hB a b c)
  have hd := modq_plim_d (k := k) h
  have hOp := modq_isOpOne_d h h5
  have hV : ∀ c, TendstoInMeasure P (fun (n : ℕ) ω =>
      -2 * ∑ a, √(n : ℝ) * (olsB y x n ω - β) a * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
        olsErr y x β t ω * x t ω a * ζ (x t ω) c) +
      ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a * ((olsB y x n ω - β) b *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * ζ (x t ω) c))) atTop
      (fun _ => 0) := fun c => by
    have h1 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, √(n : ℝ) * (olsB y x n ω - β) a *
        ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, olsErr y x β t ω * x t ω a * ζ (x t ω) c)) atTop
        (fun _ => 0) := by
      have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ =>
        (stochorder_isop_mul_isOpOne (hAl a c) (hOp a)).congr_left fun n =>
          Eventually.of_forall fun ω => mul_comm _ _
      simpa using this
    have h2 : TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, ∑ b, √(n : ℝ) * (olsB y x n ω - β) a *
        ((olsB y x n ω - β) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
          x t ω a * x t ω b * ζ (x t ω) c))) atTop (fun _ => 0) := by
      have hu : ∀ a b, TendstoInMeasure P (fun (n : ℕ) ω => (olsB y x n ω - β) b *
          ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, x t ω a * x t ω b * ζ (x t ω) c)) atTop 0 :=
        fun a b => by
          have h0 := cmt_plim_mul (hd b) (hBl a b c)
          rw [zero_mul] at h0
          exact h0
      have hw : ∀ a, TendstoInMeasure P (fun (n : ℕ) ω => ∑ b, √(n : ℝ) * (olsB y x n ω - β) a *
          ((olsB y x n ω - β) b * ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n,
            x t ω a * x t ω b * ζ (x t ω) c))) atTop (fun _ => 0) := fun a => by
        have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun b _ =>
          (stochorder_isop_mul_isOpOne (hu a b) (hOp a)).congr_left fun n =>
            Eventually.of_forall fun ω => mul_comm _ _
        simpa using this
      have := setup_plim_sum (c := fun _ => (0 : ℝ)) Finset.univ fun a _ => hw a
      simpa using this
    have h3 := cmt_plim_add (cmt_plim_mul (modes_tendstoInMeasure_of_tendsto_const
      (P := P) (tendsto_const_nhds (x := (-2 : ℝ)))) h1) h2
    simp only [mul_zero, add_zero] at h3
    exact h3
  have hVv : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ t ∈ Finset.range n,
      (√(n : ℝ) * (-2 * inner ℝ (olsB y x n ω - β) (olsG y x β t ω) +
        inner ℝ (x t ω) (olsB y x n ω - β) ^ 2)) • ζ (x t ω)) atTop (fun _ => 0) := by
    rw [modes_tendstoInMeasure_euclidean_iff]
    intro c
    refine ((hV c).congr_left fun n => Eventually.of_forall fun ω => ?_).congr_right
      (ae_of_all _ fun ω => by simp)
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← wls_coord y x β ζ n ω (olsB y x n ω - β) c]
  have h4 := setup_plim_mulVecE hSi hVv
  have hz0 : mulVecE (sigmaXX P (fun t ω => ζ (x t ω)))⁻¹ (0 : EuclideanSpace ℝ m) = 0 := by
    ext i
    simp [slutsky_mulVecE_apply]
  rw [hz0] at h4
  refine h4.congr_left fun n => Eventually.of_forall fun ω => ?_
  change _ = √(n : ℝ) • (alphaHat y x ζ n ω - alphaTilde y x β ζ n ω)
  rw [exercise_2_6_b]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, slutsky_mulVecE_apply, WithLp.ofLp_sum,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Hayashi, **Analytical Exercise 6(c)** (p. 170): `α̂ − α̃ →p 0` (from (d)). -/
theorem exercise_2_6_c [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) (hz2 : MemLp (fun ω => ζ (x 0 ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (fun n ω => alphaHat y x ζ n ω - alphaTilde y x β ζ n ω) atTop
      (fun _ => 0) := by
  have h1 := exercise_2_6_d h h5 hζ hz2 hzz hA hA0 hB
  have hc : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (√(n : ℝ))⁻¹) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have h2 := theorem_6_6_pair hc h1 (g := fun p : ℝ × EuclideanSpace ℝ m => p.1 • p.2)
    (continuous_fst.smul continuous_snd).continuousAt
  simp only [zero_smul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine Eventually.of_forall fun ω => ?_
  have : (√(n : ℝ))⁻¹ * √(n : ℝ) = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hn))
  simp only [smul_smul, this, one_smul]

/-- Hayashi, **Analytical Exercise 6(a)** (p. 170): with (2.8.1) `E(εᵢ² | xᵢ) = zᵢ'α`, finite
second moments of `ηᵢ = εᵢ² − zᵢ'α` and of `zᵢ`, and the rank condition on `E(zᵢzᵢ')` (the hint),
the auxiliary regression (2.8.8) satisfies Assumptions 2.1–2.4 (its regressors are orthogonal
to `ηᵢ` by Review Question 2.8.1), so `α̃ →p α` (Proposition 2.1(a)). -/
theorem exercise_2_6_a [IsProbabilityMeasure P] (h : OLSAssumptions P y x β) (hζ : Measurable ζ)
    {α : EuclideanSpace ℝ m} (hz2 : ∀ t, MemLp (fun ω => ζ (x t ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hη : ∀ t, MemLp (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) 2 P)
    (hcond : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance]
      =ᵐ[P] fun ω => inner ℝ (ζ (x t ω)) α) :
    OLSAssumptions P (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) α ∧
      TendstoInMeasure P (alphaTilde y x β ζ) atTop (fun _ => α) := by
  have he : Measurable fun w : ℝ × EuclideanSpace ℝ k => w.1 - inner ℝ w.2 β :=
    measurable_fst.sub ((continuous_id.inner continuous_const).measurable.comp measurable_snd)
  have hf : Measurable fun w : ℝ × EuclideanSpace ℝ k => ((w.1 - inner ℝ w.2 β) ^ 2, ζ w.2) :=
    (he.pow_const 2).prodMk (hζ.comp measurable_snd)
  obtain ⟨hst, herg⟩ := setup_erg_comp h hf
  have hzα : ∀ t, Measurable fun ω => inner ℝ (ζ (x t ω)) α := fun t =>
    (continuous_id.inner continuous_const).measurable.comp (hζ.comp (h.meas_x t))
  have hA : OLSAssumptions P (fun t ω => olsErr y x β t ω ^ 2) (fun t ω => ζ (x t ω)) α := by
    refine ⟨fun t => (setup_measurable_err h.meas_y h.meas_x β t).pow_const 2,
      fun t => hζ.comp (h.meas_x t), hst, herg, hz2 0, ?_, fun t a => ?_, hzz⟩
    · refine Integrable.of_eval_piLp fun c => ?_
      have := (hη 0).integrable_mul ((hz2 0).eval_piLp c)
      exact this.congr (ae_of_all _ fun ω => by simp [olsG, olsErr])
    · have hcm : StronglyMeasurable[MeasurableSpace.comap (x t) inferInstance]
          fun ω => inner ℝ (ζ (x t ω)) α :=
        (((continuous_id.inner continuous_const).measurable.comp hζ).comp
          (comap_measurable (x t))).stronglyMeasurable
      have h0 : P[fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α |
          MeasurableSpace.comap (x t) inferInstance] =ᵐ[P] 0 := by
        have hi1 : Integrable (fun ω => olsErr y x β t ω ^ 2) P := by
          have := (hη t).integrable one_le_two
          refine (this.add ((hz2 t).integrable one_le_two |>.inner_const α)).congr
            (ae_of_all _ fun ω => ?_)
          simp
        have h1 := condExp_sub hi1 ((hz2 t).integrable one_le_two |>.inner_const α)
          (MeasurableSpace.comap (x t) inferInstance)
        rw [condExp_of_stronglyMeasurable (h.meas_x t).comap_le hcm
          ((hz2 t).integrable one_le_two |>.inner_const α)] at h1
        filter_upwards [h1, hcond t] with ω h1ω h2ω
        rw [show (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) =
          (fun ω => olsErr y x β t ω ^ 2) - fun ω => inner ℝ (ζ (x t ω)) α from rfl, h1ω]
        simp [h2ω]
      have := review_2_8_1 (h.meas_x t) (hη t) h0
        (f := fun z => ζ z a) ((covstat_measurable_coord a).comp hζ) ((hz2 t).eval_piLp a)
      simpa [olsErr] using this
  exact ⟨hA, prop_2_1_a hA⟩

/-- Hayashi, §2.8, p. 136 and Analytical Exercise 6: "when `εᵢ` is replaced by `eᵢ` in the
regression (2.8.8), the OLS estimator `α̂` is consistent for `α`". -/
theorem exercise_2_6 [IsProbabilityMeasure P] (h : OLSAssumptions P y x β)
    (h5 : Assumption25 P y x β) (hζ : Measurable ζ) {α : EuclideanSpace ℝ m}
    (hz2 : ∀ t, MemLp (fun ω => ζ (x t ω)) 2 P)
    (hzz : (sigmaXX P (fun t ω => ζ (x t ω))).det ≠ 0)
    (hη : ∀ t, MemLp (fun ω => olsErr y x β t ω ^ 2 - inner ℝ (ζ (x t ω)) α) 2 P)
    (hcond : ∀ t, P[fun ω => olsErr y x β t ω ^ 2 | MeasurableSpace.comap (x t) inferInstance]
      =ᵐ[P] fun ω => inner ℝ (ζ (x t ω)) α)
    (hA : ∀ a c, Integrable (fun ω => olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c) P)
    (hA0 : ∀ a c, ∫ ω, olsErr y x β 0 ω * x 0 ω a * ζ (x 0 ω) c ∂P = 0)
    (hB : ∀ a b c, Integrable (fun ω => x 0 ω a * x 0 ω b * ζ (x 0 ω) c) P) :
    TendstoInMeasure P (alphaHat y x ζ) atTop (fun _ => α) := by
  have h1 := (exercise_2_6_a h hζ hz2 hzz hη hcond).2
  have h2 := exercise_2_6_c h h5 hζ (hz2 0) hzz hA hA0 hB
  have h3 := cmt_plim_add h2 h1
  rw [zero_add] at h3
  exact h3.congr_left fun n => Eventually.of_forall fun ω => by simp

end Hayashi.LargeSampleTheory

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Derivations and Review Questions of Chapter 2 (second part)

Hayashi, *Econometrics* (2000), §§2.3–2.12, pp. 111–164.

Proved here:
* (2.3.1)–(2.3.2), pp. 111–112: if `E(εᵢ | ℱ i) = 0` for an information set containing `xᵢ`, then
  `gᵢ = xᵢεᵢ` is an m.d.s. (`eq_2_3_2`); (2.3.3): with a constant regressor, `{gᵢ}` an m.d.s.
  makes `{εᵢ}` an m.d.s. with respect to its own past (`eq_2_3_3`);
* (2.4.6), p. 121: if `tₖ →d N(μ, 1)` along a Pitman drift, the power of the two-sided test
  converges to `Prob(|x| > c)`, `x ~ N(μ, 1)` (`eq_2_4_6`); the Wald statistic under local
  alternatives (`√n(Rb − r) →d N(δ, RAvar(b)R')`) converges to the noncentral `χ²(#r, λ)`,
  `λ = δ'(RAvar(b)R')⁻¹δ` (`eq_2_4_wald_local`), whose upper tail increases with `λ`
  (`F3.nc_power_mono`);
* Review Question 2.9.4 (a)–(b): in `yᵢ = xᵢ'β + zᵢ'δ + εᵢ` with `E(xᵢεᵢ) = 0`, `E(zᵢxᵢ') = 0`,
  the coefficient of `xᵢ` is `β` both in the projection on `(xᵢ, zᵢ)` (`review_2_9_4_a`) and in
  the projection on `xᵢ` alone (`review_2_9_4_b`);
* Review Question 2.6.5: with a constant among the regressors, under the hypotheses of
  Proposition 2.5 and the null that the `K − 1` slopes are zero, `nR² →d χ²(K − 1)`
  (`review_2_6_5`), via `nR² = W·n/(n − K + W)` with `W = (SSR_R − SSR_U)/s²` (Chapter 1's
  `rls_constant_only`, Analytical Exercise 5);
* Review Question 2.12.2 (second part): with `vₙ →d N(0, V)`, `V ≠ σ²Q`, and `s² →p σ²`, the
  `t`-values are asymptotically normal with variance `(Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ)`, not unity
  (`review_2_12_2_t`), via the scalar Slutsky step `rqb_div_sqrt`.
-/

namespace Hayashi.LargeSampleTheory

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open Econometrics.Asymptotics Econometrics.ErgodicStationary Econometrics.SamplingDistributions
open Hayashi.FiniteSampleOLS
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : Type*} [Fintype k]
  [DecidableEq k]

/-! ### (2.3.1)–(2.3.3) -/

omit [DecidableEq k] in
/-- Hayashi, (2.3.1)–(2.3.2), pp. 111–112: if `E(εᵢ | ℱ i) = 0`, where the information `ℱ i`
contains `xᵢ` (and `εᵢ` is known at `i + 1`), then `gᵢ = xᵢεᵢ` is a martingale difference
sequence ("by the Law of Iterated Expectations"). -/
theorem eq_2_3_2 [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hx : ∀ i, StronglyMeasurable[ℱ i] (x i))
    (hε : ∀ i, StronglyMeasurable[ℱ (i + 1)] (ε i)) (hx2 : ∀ i, MemLp (x i) 2 P)
    (hε2 : ∀ i, MemLp (ε i) 2 P) (h0 : ∀ i, P[ε i | ℱ i] =ᵐ[P] 0) :
    IsMDSVec P ℱ (fun i ω => ε i ω • x i ω) := by
  intro a
  have hxa : ∀ i, StronglyMeasurable[ℱ i] (fun ω => x i ω a) := fun i =>
    ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable (hx i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change StronglyMeasurable[ℱ (i + 1)] fun ω => ε i ω * x i ω a
    exact (hε i).mul ((hxa i).mono (ℱ.mono (Nat.le_succ i)))
  · exact (hε2 i).integrable_mul ((hx2 i).eval_piLp a)
  · change P[fun ω => ε i ω * x i ω a | ℱ i] =ᵐ[P] 0
    have h1 := condExp_mul_of_stronglyMeasurable_left (hxa i)
      (((hx2 i).eval_piLp a).integrable_mul (hε2 i)) ((hε2 i).integrable one_le_two)
    have he : (fun ω => ε i ω * x i ω a) = (fun ω => x i ω a) * ε i := by
      funext ω
      simp [mul_comm]
    rw [he]
    filter_upwards [h1, h0 i] with ω h1ω h2ω
    rw [h1ω, Pi.mul_apply, h2ω]
    simp

omit [Fintype k] [DecidableEq k] in
/-- Hayashi, (2.3.3), p. 112: if a regressor is the constant `1` and `{gᵢ}` is an m.d.s. (with
respect to some filtration, as in Assumption 2.5), then `{εᵢ}` is a scalar m.d.s. with respect to
its own past, `E(εᵢ | εᵢ₋₁, …, ε₁) = 0` (the Law of Iterated Expectations). -/
theorem eq_2_3_3 [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ε : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} {a₀ : k} (hone : ∀ i ω, x i ω a₀ = 1)
    (hg : IsMDSVec P ℱ (fun i ω => ε i ω • x i ω)) (hεm : ∀ i, Measurable (ε i)) :
    IsMDS P (pastFiltration ε hεm) ε := by
  have he : (fun i ω => (ε i ω • x i ω) a₀) = ε := by
    funext i ω
    simp [hone]
  have h1 : IsMDS P ℱ ε := by
    have := hg a₀
    rwa [he] at this
  refine mds_of_le h1 (fun i => ?_) fun i =>
    (mds_measurable_pastFiltration hεm i).stronglyMeasurable
  refine iSup₂_le fun j hj => ?_
  have hjm : Measurable[ℱ i] (ε j) :=
    ((h1.1 j).mono (ℱ.mono (Nat.succ_le_of_lt (Set.mem_Iio.1 hj)))).measurable
  exact hjm.comap_le

/-! ### (2.4.6): asymptotic power, and the noncentral `χ²` -/

/-- Hayashi, (2.4.6), p. 121: if the `t`-ratio converges in distribution to `N(μ, 1)` (along a
Pitman drift, (2.4.4)–(2.4.5)), the power of the test that rejects when `|tₖ| > c` converges to
`Prob(|x| > c)`, `x ~ N(μ, 1)`. -/
theorem eq_2_4_6 {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {T : ℕ → Ω' → ℝ} {μ c : ℝ}
    (hT : TendstoInDistribution T atTop id (fun _ => Q) (gaussianReal μ 1)) :
    Tendsto (fun n => Q {ω | c < |T n ω|}) atTop (𝓝 (gaussianReal μ 1 {x | c < |x|})) := by
  have hns := nullSingletonClass_gaussianReal (μ := μ) (v := 1) one_ne_zero
  have hopen : IsOpen {x : ℝ | c < |x|} := isOpen_lt continuous_const continuous_abs
  have hfr : (gaussianReal μ 1) (frontier {x : ℝ | c < |x|}) = 0 := by
    refine measure_mono_null (t := {c, -c}) (fun x hx => ?_) ((Set.toFinite _).measure_zero _)
    have h1 : c = |x| := frontier_lt_subset_eq continuous_const continuous_abs hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_choice x with h | h
    · left
      linarith
    · right
      linarith
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT.tendsto
    (E := {x : ℝ | c < |x|}) (by simpa using hfr)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h1
  refine h1.congr fun n => ?_
  rw [Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n) hopen.measurableSet]
  rfl

/-- Hayashi, p. 121: "the Wald statistic converges to a distribution called noncentral
chi-squared". If `cₙ →d N(δ, Q)` (e.g. `cₙ = √n(Rb − r)` along local alternatives
`Rβ⁽ⁿ⁾ − r = δ/√n`), `Q` positive definite and `Qₙ →p Q`, then
`cₙ'Qₙ⁻¹cₙ →d χ²(#r, λ)` with `λ = δ'Q⁻¹δ`. -/
theorem eq_2_4_wald_local {q : Type*} [Fintype q] [DecidableEq q] [IsProbabilityMeasure P]
    {Q₀ : Matrix q q ℝ} (hQ : Q₀.PosDef) {δ : EuclideanSpace ℝ q}
    [IsProbabilityMeasure (ncChiSq (Fintype.card q) (δ.ofLp ⬝ᵥ (Q₀⁻¹ *ᵥ δ.ofLp)))]
    {c : ℕ → Ω → EuclideanSpace ℝ q}
    (hc : TendstoInDistribution c atTop id (fun _ => P) (multivariateGaussian δ Q₀))
    {Qn : ℕ → Ω → Matrix q q ℝ} (hQn : PlimMat P Qn Q₀)
    (hm : ∀ n, AEMeasurable (fun ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) P) :
    TendstoInDistribution (fun n ω => inner ℝ (c n ω) (mulVecE (Qn n ω)⁻¹ (c n ω))) atTop id
      (fun _ => P) (ncChiSq (Fintype.card q) (δ.ofLp ⬝ᵥ (Q₀⁻¹ *ᵥ δ.ofLp))) := by
  have h1 := lemma_2_4_d hc hQn (Econometrics.MatrixAlgebra.theorem_A_4_2 hQ).1 hm
  refine slutsky_tendstoInDistribution_id_of_hasLaw h1 ?_
  have h2 := nc_quadForm_multivariateGaussian hQ (HasLaw.id (μ := multivariateGaussian δ Q₀))
  have he : (fun ω : EuclideanSpace ℝ q => WithLp.ofLp (id ω) ⬝ᵥ (Q₀⁻¹ *ᵥ WithLp.ofLp (id ω)))
      = fun z => inner ℝ (id z) (mulVecE Q₀⁻¹ (id z)) := by
    funext z
    simp only [id, EuclideanSpace.inner_eq_star_dotProduct, mulVecE, star_trivial]
    exact dotProduct_comm _ _
  rwa [he] at h2

/-! ### Review Question 2.9.4 -/

omit [DecidableEq k] in
/-- `∫ U·⟪v, w⟫ = Σₐ wₐ ∫ U vₐ` for square-integrable `U, v`. -/
theorem rqb_integral_inner [IsProbabilityMeasure P] {m : Type*} [Fintype m] {U : Ω → ℝ}
    {v : Ω → EuclideanSpace ℝ m} (hU : MemLp U 2 P) (hv : MemLp v 2 P)
    (w : EuclideanSpace ℝ m) :
    ∫ ω, U ω * inner ℝ (v ω) w ∂P = ∑ b, w b * ∫ ω, U ω * v ω b ∂P := by
  have he : (fun ω => U ω * inner ℝ (v ω) w) = fun ω => ∑ b, w b * (U ω * v ω b) := by
    funext ω
    rw [modq_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hi : ∀ b, Integrable (fun ω => w b * (U ω * v ω b)) P := fun b =>
    (hU.integrable_mul (hv.eval_piLp b)).const_mul (w b)
  rw [he, integral_finsetSum _ fun b _ => hi b]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.4 (a)** (p. 141): in `yᵢ = xᵢ'β + zᵢ'δ + εᵢ` with
`E(xᵢεᵢ) = 0`, `E(zᵢεᵢ) ≠ 0` allowed and `E(zᵢxᵢ') = 0`, the least squares projection of `yᵢ`
on `(xᵢ, zᵢ)` has `x`-coefficient `β`: the orthogonality conditions (2.9.5) hold for
`(β, δ + E(zz')⁻¹E(zε))` (the projection of `εᵢ` on `(xᵢ, zᵢ)` has zero `x`-coefficient). -/
theorem review_2_9_4_a [IsProbabilityMeasure P] {m : Type*} [Fintype m] [DecidableEq m]
    {y ε : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} {z : Ω → EuclideanSpace ℝ m}
    (hx : MemLp x 2 P) (hz : MemLp z 2 P) (hε : MemLp ε 2 P) {β : EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ m} (hy : ∀ ω, y ω = inner ℝ (x ω) β + inner ℝ (z ω) δ + ε ω)
    (hxε : ∀ a, ∫ ω, x ω a * ε ω ∂P = 0) (hzx : ∀ b a, ∫ ω, z ω b * x ω a ∂P = 0)
    (hzz : (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P).det ≠ 0) :
    (∀ a, ∫ ω, x ω a * (y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ +
      mulVecE (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P)⁻¹
        (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P))) ∂P = 0) ∧
    (∀ b, ∫ ω, z ω b * (y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ +
      mulVecE (Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P)⁻¹
        (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P))) ∂P = 0) := by
  set M : Matrix m m ℝ := Matrix.of fun b b' => ∫ ω, z ω b * z ω b' ∂P
  set c : EuclideanSpace ℝ m := mulVecE M⁻¹ (WithLp.toLp 2 fun b => ∫ ω, z ω b * ε ω ∂P)
  have hres : ∀ ω, y ω - inner ℝ (x ω) β - inner ℝ (z ω) (δ + c) =
      ε ω - inner ℝ (z ω) c := fun ω => by
    rw [hy, inner_add_right]
    ring
  have hzc : MemLp (fun ω => inner ℝ (z ω) c) 2 P := proj_memLp_inner hz c
  have hi : ∀ (U : Ω → ℝ) (V : Ω → ℝ), MemLp U 2 P → MemLp V 2 P →
      Integrable (fun ω => U ω * V ω) P := fun U V hU hV => hU.integrable_mul hV
  refine ⟨fun a => ?_, fun b => ?_⟩
  · simp only [hres, mul_sub]
    rw [integral_sub (hi _ _ (hx.eval_piLp a) hε) (hi _ _ (hx.eval_piLp a) hzc),
      hxε a, rqb_integral_inner (hx.eval_piLp a) hz c]
    simp only [show ∀ b, ∫ ω, x ω a * z ω b ∂P = 0 from fun b => by
      rw [← hzx b a]
      exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)]
    simp
  · simp only [hres, mul_sub]
    rw [integral_sub (hi _ _ (hz.eval_piLp b) hε) (hi _ _ (hz.eval_piLp b) hzc),
      rqb_integral_inner (hz.eval_piLp b) hz c]
    have hMc : M *ᵥ c.ofLp = fun b => ∫ ω, z ω b * ε ω ∂P := by
      simp only [c, mulVecE, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hzz), Matrix.one_mulVec]
    have h1 := congrFun hMc b
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
    rw [← h1, sub_eq_zero]
    exact Finset.sum_congr rfl fun b' _ => mul_comm _ _

omit [DecidableEq k] in
/-- Hayashi, **Review Question 2.9.4 (b)** (p. 141): under the same conditions the projection of
`yᵢ` on `xᵢ` alone also has coefficient `β` (`zᵢ'δ + εᵢ` is orthogonal to `xᵢ`). -/
theorem review_2_9_4_b [IsProbabilityMeasure P] {m : Type*} [Fintype m]
    {y ε : Ω → ℝ} {x : Ω → EuclideanSpace ℝ k} {z : Ω → EuclideanSpace ℝ m}
    (hx : MemLp x 2 P) (hz : MemLp z 2 P) (hε : MemLp ε 2 P) {β : EuclideanSpace ℝ k}
    {δ : EuclideanSpace ℝ m} (hy : ∀ ω, y ω = inner ℝ (x ω) β + inner ℝ (z ω) δ + ε ω)
    (hxε : ∀ a, ∫ ω, x ω a * ε ω ∂P = 0) (hzx : ∀ b a, ∫ ω, z ω b * x ω a ∂P = 0) (a : k) :
    ∫ ω, x ω a * (y ω - inner ℝ (x ω) β) ∂P = 0 := by
  have hres : ∀ ω, x ω a * (y ω - inner ℝ (x ω) β) =
      x ω a * inner ℝ (z ω) δ + x ω a * ε ω := fun ω => by
    rw [hy]
    ring
  have hi : ∀ (U : Ω → ℝ) (V : Ω → ℝ), MemLp U 2 P → MemLp V 2 P →
      Integrable (fun ω => U ω * V ω) P := fun U V hU hV => hU.integrable_mul hV
  simp only [hres]
  rw [integral_add (hi _ _ (hx.eval_piLp a) (proj_memLp_inner hz δ))
    (hi _ _ (hx.eval_piLp a) hε), hxε a, rqb_integral_inner (hx.eval_piLp a) hz δ]
  simp only [show ∀ b, ∫ ω, x ω a * z ω b ∂P = 0 from fun b => by
    rw [← hzx b a]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)]
  simp

/-! ### Review Question 2.12.2 -/

/-- Lemma 2.4(c) for a scalar ratio: if `Xₙ →d N(0, v)` (`v > 0`) and `Dₙ →p d > 0`, then
`Xₙ/√Dₙ →d N(0, v/d)`. -/
theorem rqb_div_sqrt {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X D : ℕ → Ω' → ℝ} {v d : ℝ} (hv : 0 < v) (hd : 0 < d)
    (hX : TendstoInDistribution X atTop id (fun _ => Q) (gaussianReal 0 v.toNNReal))
    (hD : TendstoInMeasure Q D atTop (fun _ => d)) (hDm : ∀ n, Measurable (D n)) :
    TendstoInDistribution (fun n ω => X n ω / √(D n ω)) atTop id (fun _ => Q)
      (gaussianReal 0 (v / d).toNNReal) := by
  have hc : ContinuousAt (fun z : ℝ => (√z)⁻¹) d :=
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_ne_zero'.2 hd)
  have hU := theorem_6_6 hD hc
  have hUm : ∀ n, AEMeasurable (fun ω => (√(D n ω))⁻¹) Q := fun n =>
    (Real.continuous_sqrt.measurable.comp (hDm n)).inv.aemeasurable
  have h1 := hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hU hUm
  have hlaw : HasLaw (fun z : ℝ => id z * (√d)⁻¹) (gaussianReal 0 (v / d).toNNReal)
      (gaussianReal 0 v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun z : ℝ => id z * (√d)⁻¹) = (· * (√d)⁻¹) from rfl,
      gaussianReal_map_mul_const, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hv.le,
      Real.coe_toNNReal _ (div_pos hv hd).le, inv_pow, Real.sq_sqrt hd.le]
    ring
  exact (slutsky_tendstoInDistribution_id_of_hasLaw h1 hlaw).congr
    (fun n => Eventually.of_forall fun ω => by simp [div_eq_mul_inv]) .rfl

/-- Hayashi, **Review Question 2.12.2** (p. 164), the `t`-values: if `vₙ →d N(0, V)` with
`V ≠ σ²Q` (a general stationary, serially uncorrelated error) and `s² →p σ² > 0`, the `t`-value
for each coefficient of the time regression is asymptotically normal with variance
`(Q⁻¹VQ⁻¹)ⱼⱼ/(σ²(Q⁻¹)ⱼⱼ)`, "but the variance will not be unity". -/
theorem review_2_12_2_t [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ} (hεm : ∀ i, Measurable (ε i))
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (hv : TendstoInDistribution (fun (n : ℕ) ω => ∑ i : Fin n, ε i ω • trendWeight n i) atTop id
      (fun _ => P) (multivariateGaussian 0 V)) {σ2 : ℝ} (hσ : 0 < σ2) (α δ : ℝ)
    (hs2 : TendstoInMeasure P (fun n ω => olsS2 (timeX n) (timeY n α δ fun i => ε i ω)) atTop
      (fun _ => σ2)) (j : Fin 2)
    (hVj : 0 < (((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * V *
      (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) j j)) :
    TendstoInDistribution
      (fun n ω => tRatio (timeX n) (timeY n α δ fun i => ε i ω) j (![α, δ] j)) atTop id
      (fun _ => P) (gaussianReal 0 ((((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        V * (!![1, 1 / 2; 1 / 2, 1 / 3])⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) j j) /
          (σ2 * (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ j j)).toNNReal) := by
  have hQi := (Econometrics.MatrixAlgebra.theorem_A_4_2 time_Q_posDef).2
  have hQt : (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.transpose =
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hS : ((!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * V *
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).PosSemidef := by
    have h1 := hV.mul_mul_conjTranspose_same
      (!![1, 1 / 2; 1 / 2, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] at h1
  have hb := time_review_2_12_2 hεm hV hv α δ
  have h1 := hb.continuous_comp (g := fun z => inner ℝ z (EuclideanSpace.single j (1 : ℝ)))
    (continuous_id.inner continuous_const)
  have hl := test_inner_gaussian hS (EuclideanSpace.single j (1 : ℝ))
  rw [test_single_quad] at hl
  have hX := slutsky_tendstoInDistribution_id_of_hasLaw h1 hl
  have hD := cmt_plim_mul hs2 (time_plim_Qinv P j j)
  have h2 := rqb_div_sqrt hVj (mul_pos hσ hQi.diag_pos) hX hD fun n =>
    (time_measurable_t hεm α δ n j).1.mul measurable_const
  refine setup_tendstoInDistribution_congr h2 2 (fun n hn ω => ?_)
    fun n => (time_measurable_t hεm α δ n j).2.aemeasurable
  rw [time_t_eq hn]
  simp [timeScaled, timeB, EuclideanSpace.inner_single_right]

/-! ### Review Question 2.6.5 -/

omit mΩ in
/-- With a constant first regressor the data matrix is `[1 ⋮ X₂]`. -/
theorem rqb_dataX_fromCols {k₂ : Type*} {x : ℕ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ k₂)}
    (hone : ∀ t ω, x t ω (Sum.inl 0) = 1) (n : ℕ) (ω : Ω) :
    dataX x n ω = Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)) := by
  ext i (a | b)
  · rw [Fin.fin_one_eq_zero a]
    simp [dataX, oneCol, hone]
  · simp [dataX]

omit mΩ in
/-- Hayashi, Review Question 2.6.5 (p. 130), the algebra: if `SSR_U ≠ 0` and `n ≠ K`,
`nR² = W·n/(n − K + W)` with `W = (SSR_R − SSR_U)/s²`, `SSR_R = Σ (yᵢ − ȳ)²` (regression on the
constant only). -/
theorem rqb_nR2_eq {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] {n : ℕ} [NeZero n]
    (X₂ : Matrix (Fin n) k₂ ℝ)
    (hX : ((Matrix.fromCols (oneCol (Fin n)) X₂).transpose *
      Matrix.fromCols (oneCol (Fin n)) X₂).det ≠ 0) (yv : Fin n → ℝ)
    (hA : ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
      (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv) ≠ 0)
    (hN : (n : ℝ) - Fintype.card (Fin 1 ⊕ k₂) ≠ 0) :
    (n : ℝ) * rsq (Matrix.fromCols (oneCol (Fin n)) X₂) yv =
      (ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
          (rlsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv (rlsSlopeR k₂) 0) -
        ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
          (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) /
          olsS2 (Matrix.fromCols (oneCol (Fin n)) X₂) yv *
        ((n : ℝ) / ((n : ℝ) - Fintype.card (Fin 1 ⊕ k₂) +
          (ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
              (rlsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv (rlsSlopeR k₂) 0) -
            ssr (Matrix.fromCols (oneCol (Fin n)) X₂) yv
              (olsCoef (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) /
            olsS2 (Matrix.fromCols (oneCol (Fin n)) X₂) yv)) := by
  set X := Matrix.fromCols (oneCol (Fin n)) X₂
  have hc := rls_constant_only X₂ hX yv
  have hW := rls_W_det_ne_zero X hX (rlsSlopeR k₂) (rls_slopeR_inj (k₂ := k₂))
  have hd := rls_ssr_diff X hX (rlsSlopeR k₂) hW yv 0
  set A := ssr X yv (olsCoef X yv)
  set T := ssr X yv (rlsCoef X yv (rlsSlopeR k₂) 0)
  have hTA : 0 ≤ T - A := by
    rw [hd.1, hc.2.2]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA0 : 0 < A := lt_of_le_of_ne (by
    change 0 ≤ (yv - X *ᵥ olsCoef X yv) ⬝ᵥ (yv - X *ᵥ olsCoef X yv)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm hA)
  have hT0 : T ≠ 0 := by linarith
  have hs2 : olsS2 X yv = A / ((n : ℝ) - Fintype.card (Fin 1 ⊕ k₂)) := by
    rw [olsS2, Fintype.card_fin]
    rfl
  have hrsq : rsq X yv = 1 - A / T := by
    rw [rsq, ← hc.2.1]
    rfl
  rw [hrsq, hs2]
  set N := (n : ℝ) - Fintype.card (Fin 1 ⊕ k₂)
  have hden : N + (T - A) / (A / N) ≠ 0 := by
    rw [div_div_eq_mul_div]
    have : N + (T - A) * N / A = N * T / A := by field_simp; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero hN hT0) hA0.ne'
  field_simp
  ring

/-- `R²` is a measurable function of the data. -/
theorem rqb_measurable_rsq {k : Type*} [Fintype k] [DecidableEq k] {y : ℕ → Ω → ℝ}
    {x : ℕ → Ω → EuclideanSpace ℝ k} (hy : ∀ t, Measurable (y t)) (hx : ∀ t, Measurable (x t))
    (n : ℕ) : Measurable fun ω => rsq (dataX x n ω) (dataY y n ω) := by
  have hA : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => (p.1.transpose * p.1)⁻¹ :=
    setup_measurable_inv.comp (continuous_fst.matrix_transpose.matrix_mul continuous_fst).measurable
  have hb : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsCoef p.1 p.2 :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).measurable.comp
      (hA.prodMk (continuous_fst.matrix_transpose.matrix_mulVec continuous_snd).measurable)
  have he : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => olsResid p.1 p.2 := by
    have hc : Continuous fun z : (Matrix (Fin n) k ℝ × (Fin n → ℝ)) × (k → ℝ) =>
        z.1.2 - z.1.1 *ᵥ z.2 :=
      (continuous_snd.comp continuous_fst).sub
        ((continuous_fst.comp continuous_fst).matrix_mulVec continuous_snd)
    exact hc.measurable.comp (measurable_id.prodMk hb)
  have ht : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => tss p.2 := by
    unfold tss Hayashi.FiniteSampleOLS.sampleMean
    fun_prop
  have hr : Measurable fun p : Matrix (Fin n) k ℝ × (Fin n → ℝ) => rsq p.1 p.2 :=
    measurable_const.sub ((((continuous_fst.dotProduct continuous_snd :
      Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ q.2).measurable.comp
        (he.prodMk he))).div ht)
  have hX : Measurable fun ω => dataX x n ω :=
    Measurable.of_eval_matrix (fun ω => dataX x n ω) fun i a =>
      (covstat_measurable_coord a).comp (hx i)
  have hY : Measurable fun ω => dataY y n ω := measurable_pi_iff.2 fun i => hy i
  have h2 := Measurable.comp (f := fun ω => (dataX x n ω, dataY y n ω)) hr (hX.prodMk hY)
  exact h2

/-- Hayashi, **Review Question 2.6.5** (p. 130): for a regression with a constant
(`xᵢ = (1, xᵢ₂')'`), under the hypotheses of Proposition 2.5 and the null that the `K − 1`
slope coefficients are zero, `nR² →d χ²(K − 1)`. -/
theorem review_2_6_5 {k₂ : Type*} [Fintype k₂] [DecidableEq k₂] [Nonempty k₂]
    [IsProbabilityMeasure (chiSq (Fintype.card k₂))] [IsProbabilityMeasure P] {σ2 : ℝ}
    {y : ℕ → Ω → ℝ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin 1 ⊕ k₂)}
    {β : EuclideanSpace ℝ (Fin 1 ⊕ k₂)} (hone : ∀ t ω, x t ω (Sum.inl 0) = 1)
    (h : OLSAssumptions P y x β) (h5 : Assumption25 P y x β) (h27 : Assumption27 P y x β σ2)
    (hnull : ∀ b, β (Sum.inr b) = 0) :
    TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) * rsq (dataX x n ω) (dataY y n ω)) atTop
      id (fun _ => P) (chiSq (Fintype.card k₂)) := by
  set R := rlsSlopeR k₂
  have hinj : Function.Injective R.transpose.mulVec := by
    intro a b hab
    have : (a - b) ᵥ* R = 0 := by
      rw [Matrix.sub_vecMul, ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hab, sub_self]
    exact sub_eq_zero.1 (rls_slopeR_inj _ this)
  have hR : R.rank = Fintype.card k₂ := by
    rw [← Matrix.rank_transpose]
    exact (Econometrics.MatrixAlgebra.loewner_rank_eq_card_iff_injective R.transpose).2 hinj
  have h0 : mulVecE R β = (0 : EuclideanSpace ℝ k₂) := by
    ext b
    simp [R, rlsSlopeR, mulVecE, hnull]
  have hW := exercise_2_5 h h5 h27 R hR 0 h0
  have hWm := exb_measurable_stat h.meas_y h.meas_x R (0 : EuclideanSpace ℝ k₂)
  set W : ℕ → Ω → ℝ := fun n ω =>
    (ssr (dataX x n ω) (dataY y n ω) (rlsCoef (dataX x n ω) (dataY y n ω) R
      (0 : EuclideanSpace ℝ k₂).ofLp) -
      ssr (dataX x n ω) (dataY y n ω) (olsCoef (dataX x n ω) (dataY y n ω))) /
        olsS2 (dataX x n ω) (dataY y n ω) with hWdef
  set K : ℝ := (Fintype.card (Fin 1 ⊕ k₂) : ℝ)
  have hk : ∀ a : ℝ, TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => a) atTop (fun _ => a) := fun a =>
    modes_tendstoInMeasure_of_tendsto_const tendsto_const_nhds
  have hinvn : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (n : ℝ)⁻¹) atTop (fun _ => 0) :=
    modes_tendstoInMeasure_of_tendsto_const
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hWn : TendstoInMeasure P (fun (n : ℕ) ω => (n : ℝ)⁻¹ * W n ω) atTop (fun _ => 0) :=
    stochorder_isop_mul_isOpOne hinvn (stochorder_isOpOne_of_tendstoInDistribution hW)
  have hKn : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => K * (n : ℝ)⁻¹) atTop (fun _ => 0) := by
    have := cmt_plim_mul (hk K) hinvn
    rwa [mul_zero] at this
  have hden := cmt_plim_add (cmt_plim_add (hk 1) (cmt_plim_mul (hk (-1)) hKn)) hWn
  simp only [mul_zero, add_zero] at hden
  have hc := theorem_6_6 hden (continuousAt_inv₀ one_ne_zero)
  simp only [inv_one] at hc
  have hY := hW.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.1 * p.2) (continuous_fst.mul continuous_snd) hc fun n =>
      ((measurable_const.add (measurable_const.mul measurable_const)).add
        (measurable_const.mul (hWm n))).inv.aemeasurable
  have hY' : TendstoInDistribution (fun (n : ℕ) ω => W n ω *
      (1 + -1 * (K * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * W n ω)⁻¹) atTop id (fun _ => P)
      (chiSq (Fintype.card k₂)) :=
    hY.congr (fun n => Eventually.of_forall fun ω => rfl) (ae_of_all _ fun ω => by simp)
  -- the bad events
  obtain ⟨hint, hσ⟩ := homo_integral_sq (h.meas_x 0) h27
  have hs2 := prop_2_2 h hint
  rw [hσ] at hs2
  have hs0 : Tendsto (fun n => P {ω | olsS2L y x n ω = 0}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_dist] at hs2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs2 σ2 h27.1)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    change olsS2L y x n ω = 0 at hω
    change σ2 ≤ dist (olsS2L y x n ω) σ2
    rw [hω, Real.dist_eq, zero_sub, abs_neg, abs_of_pos h27.1]
  have hdet := setup_prob_det_eq_zero (setup_plim_sxx h) h.rank
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hY' ?_ fun n => ?_
  · refine setup_tendstoInMeasure_of_ne_zero (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hdet.add hs0) (Eventually.of_forall fun _ => zero_le) ?_)
    filter_upwards [eventually_gt_atTop (Fintype.card (Fin 1 ⊕ k₂))] with n hn
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hgood
    apply hω
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
    have : NeZero n := ⟨hn0.ne'⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have hN : (n : ℝ) - K ≠ 0 := by
      have : K < (n : ℝ) := by
        change ((Fintype.card (Fin 1 ⊕ k₂) : ℕ) : ℝ) < n
        exact_mod_cast hn
      linarith
    have hXd := rqb_dataX_fromCols hone n ω
    have hX : ((Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))).transpose
        * Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))).det ≠ 0 := by
      rw [← hXd, homo_XtX, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hn') hgood.1
    have hA : ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω)) ≠ 0 := by
      intro hz
      apply hgood.2
      rw [← homo_olsS2_eq y x hn0 ω, hXd, olsS2]
      change ssr _ _ _ / _ = 0
      rw [hz, zero_div]
    have key := rqb_nR2_eq _ hX (dataY y n ω) hA hN
    simp only [Pi.sub_apply, hWdef]
    rw [hXd, key, WithLp.ofLp_zero]
    rw [sub_eq_zero]
    congr 1
    rw [show (1 + -1 * (K * (n : ℝ)⁻¹) + (n : ℝ)⁻¹ * ((ssr (Matrix.fromCols (oneCol (Fin n))
        (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) (rlsCoef (Matrix.fromCols
        (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) R 0) -
      ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω))) /
        olsS2 (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
          (dataY y n ω))) = ((n : ℝ) - K + (ssr (Matrix.fromCols (oneCol (Fin n))
        (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) (rlsCoef (Matrix.fromCols
        (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω) R 0) -
      ssr (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
        (dataY y n ω) (olsCoef (Matrix.fromCols (oneCol (Fin n))
          (Matrix.of fun i b => x i ω (Sum.inr b))) (dataY y n ω))) /
        olsS2 (Matrix.fromCols (oneCol (Fin n)) (Matrix.of fun i b => x i ω (Sum.inr b)))
          (dataY y n ω)) / n by field_simp; ring, inv_div]
  · exact (measurable_const.mul (rqb_measurable_rsq h.meas_y h.meas_x n)).aemeasurable

end Hayashi.LargeSampleTheory

set_option linter.style.longLine false
#print axioms Hayashi.LargeSampleTheory.olsErr
#print axioms Hayashi.LargeSampleTheory.olsG
#print axioms Hayashi.LargeSampleTheory.sxx
#print axioms Hayashi.LargeSampleTheory.sxy
#print axioms Hayashi.LargeSampleTheory.olsB
#print axioms Hayashi.LargeSampleTheory.gbar
#print axioms Hayashi.LargeSampleTheory.sigmaXX
#print axioms Hayashi.LargeSampleTheory.smat
#print axioms Hayashi.LargeSampleTheory.avar
#print axioms Hayashi.LargeSampleTheory.avarHat
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.mk
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.meas_y
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.meas_x
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.stationary
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.ergodic
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.x_sq
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.g_int
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.predetermined
#print axioms Hayashi.LargeSampleTheory.OLSAssumptions.rank
#print axioms Hayashi.LargeSampleTheory.Assumption25
#print axioms Hayashi.LargeSampleTheory.Assumption25.mk
#print axioms Hayashi.LargeSampleTheory.Assumption25.mds
#print axioms Hayashi.LargeSampleTheory.Assumption25.g_sq
#print axioms Hayashi.LargeSampleTheory.Assumption25.S_nonsing
#print axioms Hayashi.LargeSampleTheory.Assumption26
#print axioms Hayashi.LargeSampleTheory.Assumption27
#print axioms Hayashi.LargeSampleTheory.setup_sxx_apply
#print axioms Hayashi.LargeSampleTheory.setup_sxy_eq
#print axioms Hayashi.LargeSampleTheory.setup_b_sub_beta
#print axioms Hayashi.LargeSampleTheory.eq_2_3_7
#print axioms Hayashi.LargeSampleTheory.setup_measurable_inv
#print axioms Hayashi.LargeSampleTheory.setup_continuous_mulVecE
#print axioms Hayashi.LargeSampleTheory.setup_measurable_mulVecE
#print axioms Hayashi.LargeSampleTheory.setup_measurable_matMul
#print axioms Hayashi.LargeSampleTheory.setup_measurable_sxx
#print axioms Hayashi.LargeSampleTheory.setup_measurable_err
#print axioms Hayashi.LargeSampleTheory.setup_measurable_g
#print axioms Hayashi.LargeSampleTheory.setup_measurable_gbar
#print axioms Hayashi.LargeSampleTheory.setup_measurable_sxy
#print axioms Hayashi.LargeSampleTheory.setup_measurable_olsB
#print axioms Hayashi.LargeSampleTheory.setup_plim_sum
#print axioms Hayashi.LargeSampleTheory.setup_plim_prod
#print axioms Hayashi.LargeSampleTheory.setup_plim_mulVecE
#print axioms Hayashi.LargeSampleTheory.setup_plim_det
#print axioms Hayashi.LargeSampleTheory.setup_prob_det_eq_zero
#print axioms Hayashi.LargeSampleTheory.setup_tendstoInMeasure_of_ne_zero
#print axioms Hayashi.LargeSampleTheory.setup_plim_inv_mul_sub
#print axioms Hayashi.LargeSampleTheory.setup_erg_comp'
#print axioms Hayashi.LargeSampleTheory.setup_erg_comp
#print axioms Hayashi.LargeSampleTheory.setup_plim_sxx'
#print axioms Hayashi.LargeSampleTheory.setup_plim_sxx
#print axioms Hayashi.LargeSampleTheory.setup_integral_g
#print axioms Hayashi.LargeSampleTheory.setup_g_eq_comp
#print axioms Hayashi.LargeSampleTheory.setup_measurable_gmap
#print axioms Hayashi.LargeSampleTheory.setup_erg_g'
#print axioms Hayashi.LargeSampleTheory.setup_plim_gbar'
#print axioms Hayashi.LargeSampleTheory.setup_plim_gbar
#print axioms Hayashi.LargeSampleTheory.setup_tendstoInDistribution_congr
#print axioms Hayashi.LargeSampleTheory.inst_mdsVec_of_iid
#print axioms Hayashi.LargeSampleTheory.instP
#print axioms Hayashi.LargeSampleTheory.instY
#print axioms Hayashi.LargeSampleTheory.instX
#print axioms Hayashi.LargeSampleTheory.inst_isProbabilityMeasure
#print axioms Hayashi.LargeSampleTheory.inst_randomSample
#print axioms Hayashi.LargeSampleTheory.inst_err
#print axioms Hayashi.LargeSampleTheory.inst_x_apply
#print axioms Hayashi.LargeSampleTheory.inst_integral_coord
#print axioms Hayashi.LargeSampleTheory.inst_integral_sq
#print axioms Hayashi.LargeSampleTheory.inst_memLp_coord
#print axioms Hayashi.LargeSampleTheory.inst_assumptions
#print axioms Hayashi.LargeSampleTheory.ols_mulVecE_smul
#print axioms Hayashi.LargeSampleTheory.ols_sqrt_smul_gbar
#print axioms Hayashi.LargeSampleTheory.ols_sigmaXX_transpose
#print axioms Hayashi.LargeSampleTheory.prop_2_1_a
#print axioms Hayashi.LargeSampleTheory.ols_asymp_normal
#print axioms Hayashi.LargeSampleTheory.prop_2_1_b
#print axioms Hayashi.LargeSampleTheory.prop_2_1_c
#print axioms Hayashi.LargeSampleTheory.eq_2_3_9
#print axioms Hayashi.LargeSampleTheory.eq_2_3_10
#print axioms Hayashi.LargeSampleTheory.ols_sxx_mulVecE
#print axioms Hayashi.LargeSampleTheory.ols_quad_sxx
#print axioms Hayashi.LargeSampleTheory.ols_inner_gbar
#print axioms Hayashi.LargeSampleTheory.ols_resid_sq_mean
#print axioms Hayashi.LargeSampleTheory.ols_review_2_3_5
#print axioms Hayashi.LargeSampleTheory.olsS2L
#print axioms Hayashi.LargeSampleTheory.ols_tendsto_n_div
#print axioms Hayashi.LargeSampleTheory.prop_2_2
#print axioms Hayashi.LargeSampleTheory.test_inner_gaussian
#print axioms Hayashi.LargeSampleTheory.test_avar_posDef
#print axioms Hayashi.LargeSampleTheory.test_wald_core
#print axioms Hayashi.LargeSampleTheory.tRobust
#print axioms Hayashi.LargeSampleTheory.waldStat
#print axioms Hayashi.LargeSampleTheory.test_measurable_avarHat
#print axioms Hayashi.LargeSampleTheory.prop_2_3_b
#print axioms Hayashi.LargeSampleTheory.test_div_sqrt
#print axioms Hayashi.LargeSampleTheory.test_single_quad
#print axioms Hayashi.LargeSampleTheory.test_coord_clt
#print axioms Hayashi.LargeSampleTheory.prop_2_3_a
#print axioms Hayashi.LargeSampleTheory.test_t_consistent
#print axioms Hayashi.LargeSampleTheory.eq_2_4_4
#print axioms Hayashi.LargeSampleTheory.waldNL
#print axioms Hayashi.LargeSampleTheory.eq_2_4_7
#print axioms Hayashi.LargeSampleTheory.prop_2_3_c
#print axioms Hayashi.LargeSampleTheory.test_review_2_4_1
#print axioms Hayashi.LargeSampleTheory.test_review_2_4_2
#print axioms Hayashi.LargeSampleTheory.test_review_2_4_3
#print axioms Hayashi.LargeSampleTheory.sHat
#print axioms Hayashi.LargeSampleTheory.estS_entry
#print axioms Hayashi.LargeSampleTheory.estS_ergmean
#print axioms Hayashi.LargeSampleTheory.estS_measurable_gcoord
#print axioms Hayashi.LargeSampleTheory.prop_2_4
#print axioms Hayashi.LargeSampleTheory.eq_2_5_4
#print axioms Hayashi.LargeSampleTheory.eq_2_5_1'
#print axioms Hayashi.LargeSampleTheory.example_2_6
#print axioms Hayashi.LargeSampleTheory.dataX
#print axioms Hayashi.LargeSampleTheory.dataY
#print axioms Hayashi.LargeSampleTheory.homo_inv_smul
#print axioms Hayashi.LargeSampleTheory.homo_inv_mul_mul_inv
#print axioms Hayashi.LargeSampleTheory.homo_XtX
#print axioms Hayashi.LargeSampleTheory.homo_Xty
#print axioms Hayashi.LargeSampleTheory.homo_olsCoef_eq
#print axioms Hayashi.LargeSampleTheory.homo_olsResid_eq
#print axioms Hayashi.LargeSampleTheory.homo_olsS2_eq
#print axioms Hayashi.LargeSampleTheory.sHom
#print axioms Hayashi.LargeSampleTheory.eq_2_6_2
#print axioms Hayashi.LargeSampleTheory.eq_2_6_3
#print axioms Hayashi.LargeSampleTheory.homo_wald_eq_F
#print axioms Hayashi.LargeSampleTheory.homo_integral_sq
#print axioms Hayashi.LargeSampleTheory.eq_2_6_4
#print axioms Hayashi.LargeSampleTheory.homo_rank_of_S
#print axioms Hayashi.LargeSampleTheory.homo_inv_smul_inv
#print axioms Hayashi.LargeSampleTheory.eq_2_6_5
#print axioms Hayashi.LargeSampleTheory.prop_2_5_a
#print axioms Hayashi.LargeSampleTheory.homo_measurable_s2
#print axioms Hayashi.LargeSampleTheory.homo_plim_sHom
#print axioms Hayashi.LargeSampleTheory.prop_2_5_b
#print axioms Hayashi.LargeSampleTheory.prop_2_5_c_t
#print axioms Hayashi.LargeSampleTheory.homo_measurable_sHom
#print axioms Hayashi.LargeSampleTheory.prop_2_5_c_F
#print axioms Hayashi.LargeSampleTheory.homo_review_2_6_1
#print axioms Hayashi.LargeSampleTheory.eq_2_7_1
#print axioms Hayashi.LargeSampleTheory.eq_2_7_2
#print axioms Hayashi.LargeSampleTheory.whiteM
#print axioms Hayashi.LargeSampleTheory.example_2_7
#print axioms Hayashi.LargeSampleTheory.review_2_7_1
#print axioms Hayashi.LargeSampleTheory.review_2_9_1
#print axioms Hayashi.LargeSampleTheory.prop_2_7
#print axioms Hayashi.LargeSampleTheory.proj_memLp_inner
#print axioms Hayashi.LargeSampleTheory.prop_2_8
#print axioms Hayashi.LargeSampleTheory.eq_2_9_6
#print axioms Hayashi.LargeSampleTheory.proj_ols_consistent
#print axioms Hayashi.LargeSampleTheory.exercise_2_8
#print axioms Hayashi.LargeSampleTheory.review_2_9_3
#print axioms Hayashi.LargeSampleTheory.ex24P
#print axioms Hayashi.LargeSampleTheory.ex24Z
#print axioms Hayashi.LargeSampleTheory.ex24_prob
#print axioms Hayashi.LargeSampleTheory.ex24_integral
#print axioms Hayashi.LargeSampleTheory.ex24_cos_int
#print axioms Hayashi.LargeSampleTheory.ex24_cos_mean
#print axioms Hayashi.LargeSampleTheory.ex24_mean
#print axioms Hayashi.LargeSampleTheory.ex24_cross
#print axioms Hayashi.LargeSampleTheory.ex24_measurable
#print axioms Hayashi.LargeSampleTheory.ex24_memLp
#print axioms Hayashi.LargeSampleTheory.example_2_4_whiteNoise
#print axioms Hayashi.LargeSampleTheory.ex24_double
#print axioms Hayashi.LargeSampleTheory.example_2_4_not_stationary
#print axioms Hayashi.LargeSampleTheory.ex24_ne_zero
#print axioms Hayashi.LargeSampleTheory.review_2_2_2
#print axioms Hayashi.LargeSampleTheory.review_2_9_2
#print axioms Hayashi.LargeSampleTheory.review_2_9_2_example
#print axioms Hayashi.LargeSampleTheory.gammaHat
#print axioms Hayashi.LargeSampleTheory.rhoHat
#print axioms Hayashi.LargeSampleTheory.SerialHyp
#print axioms Hayashi.LargeSampleTheory.SerialHyp.mk
#print axioms Hayashi.LargeSampleTheory.SerialHyp.mds
#print axioms Hayashi.LargeSampleTheory.SerialHyp.stationary
#print axioms Hayashi.LargeSampleTheory.SerialHyp.ergodic
#print axioms Hayashi.LargeSampleTheory.SerialHyp.homosk
#print axioms Hayashi.LargeSampleTheory.SerialHyp.pos
#print axioms Hayashi.LargeSampleTheory.serial_integral_mul_condExp
#print axioms Hayashi.LargeSampleTheory.serial_measurable
#print axioms Hayashi.LargeSampleTheory.serial_memLp
#print axioms Hayashi.LargeSampleTheory.serial_integral_sq
#print axioms Hayashi.LargeSampleTheory.serial_sq_mul_sq
#print axioms Hayashi.LargeSampleTheory.serial_memLp_mul
#print axioms Hayashi.LargeSampleTheory.exercise_2_9_a
#print axioms Hayashi.LargeSampleTheory.exercise_2_9_b
#print axioms Hayashi.LargeSampleTheory.serial_erg_g
#print axioms Hayashi.LargeSampleTheory.serial_negligible
#print axioms Hayashi.LargeSampleTheory.exercise_2_9_c
#print axioms Hayashi.LargeSampleTheory.serial_measurable_gamma
#print axioms Hayashi.LargeSampleTheory.serial_plim_gamma0
#print axioms Hayashi.LargeSampleTheory.exercise_2_9_d
#print axioms Hayashi.LargeSampleTheory.eq_2_10_4
#print axioms Hayashi.LargeSampleTheory.serial_tendsto_ratio
#print axioms Hayashi.LargeSampleTheory.eq_2_10_5
#print axioms Hayashi.LargeSampleTheory.review_2_10_2
#print axioms Hayashi.LargeSampleTheory.review_2_10_3
#print axioms Hayashi.LargeSampleTheory.serial_instance
#print axioms Hayashi.LargeSampleTheory.servecFiltration
#print axioms Hayashi.LargeSampleTheory.servecG
#print axioms Hayashi.LargeSampleTheory.gammaVec
#print axioms Hayashi.LargeSampleTheory.rhoVec
#print axioms Hayashi.LargeSampleTheory.servec_mds
#print axioms Hayashi.LargeSampleTheory.servec_measurable
#print axioms Hayashi.LargeSampleTheory.servec_erg
#print axioms Hayashi.LargeSampleTheory.servec_memLp
#print axioms Hayashi.LargeSampleTheory.servec_cross
#print axioms Hayashi.LargeSampleTheory.servec_cov
#print axioms Hayashi.LargeSampleTheory.servec_clt
#print axioms Hayashi.LargeSampleTheory.servec_sum_split
#print axioms Hayashi.LargeSampleTheory.servec_measurable_gammaVec
#print axioms Hayashi.LargeSampleTheory.prop_2_9_gamma
#print axioms Hayashi.LargeSampleTheory.servec_rho_eq
#print axioms Hayashi.LargeSampleTheory.prop_2_9_rho
#print axioms Hayashi.LargeSampleTheory.eq_2_10_4_p
#print axioms Hayashi.LargeSampleTheory.eq_2_10_5_p
#print axioms Hayashi.LargeSampleTheory.ModQHyp
#print axioms Hayashi.LargeSampleTheory.ModQHyp.mk
#print axioms Hayashi.LargeSampleTheory.ModQHyp.x_adapted
#print axioms Hayashi.LargeSampleTheory.ModQHyp.err_adapted
#print axioms Hayashi.LargeSampleTheory.ModQHyp.mds
#print axioms Hayashi.LargeSampleTheory.ModQHyp.homosk
#print axioms Hayashi.LargeSampleTheory.ModQHyp.pos
#print axioms Hayashi.LargeSampleTheory.modq_mul_condExp
#print axioms Hayashi.LargeSampleTheory.modq_err_memLp
#print axioms Hayashi.LargeSampleTheory.modq_serialHyp
#print axioms Hayashi.LargeSampleTheory.modq_x_memLp
#print axioms Hayashi.LargeSampleTheory.modqW
#print axioms Hayashi.LargeSampleTheory.modq_integral_shift
#print axioms Hayashi.LargeSampleTheory.modqMu
#print axioms Hayashi.LargeSampleTheory.modqPhi
#print axioms Hayashi.LargeSampleTheory.modq_mu_shift
#print axioms Hayashi.LargeSampleTheory.modq_sigma_shift
#print axioms Hayashi.LargeSampleTheory.modq_assumption25
#print axioms Hayashi.LargeSampleTheory.modqG
#print axioms Hayashi.LargeSampleTheory.modqV
#print axioms Hayashi.LargeSampleTheory.modq_mds
#print axioms Hayashi.LargeSampleTheory.modq_measurable
#print axioms Hayashi.LargeSampleTheory.modq_erg
#print axioms Hayashi.LargeSampleTheory.modq_memLp
#print axioms Hayashi.LargeSampleTheory.modq_cov
#print axioms Hayashi.LargeSampleTheory.modq_clt
#print axioms Hayashi.LargeSampleTheory.modq_clt_trunc
#print axioms Hayashi.LargeSampleTheory.modq_plim_lag
#print axioms Hayashi.LargeSampleTheory.modqRes
#print axioms Hayashi.LargeSampleTheory.gammaResVec
#print axioms Hayashi.LargeSampleTheory.rhoResVec
#print axioms Hayashi.LargeSampleTheory.modqC
#print axioms Hayashi.LargeSampleTheory.modqD
#print axioms Hayashi.LargeSampleTheory.modq_C_apply
#print axioms Hayashi.LargeSampleTheory.modq_inner
#print axioms Hayashi.LargeSampleTheory.modq_res_eq
#print axioms Hayashi.LargeSampleTheory.modq_resid_prod
#print axioms Hayashi.LargeSampleTheory.modq_orth
#print axioms Hayashi.LargeSampleTheory.modq_plim_C
#print axioms Hayashi.LargeSampleTheory.modq_plim_D
#print axioms Hayashi.LargeSampleTheory.modqA
#print axioms Hayashi.LargeSampleTheory.modq_AVA
#print axioms Hayashi.LargeSampleTheory.modq_B_apply
#print axioms Hayashi.LargeSampleTheory.modq_gamma_tilde
#print axioms Hayashi.LargeSampleTheory.modq_sqrt_d
#print axioms Hayashi.LargeSampleTheory.modq_measurable_C
#print axioms Hayashi.LargeSampleTheory.modq_measurable_gammaRes
#print axioms Hayashi.LargeSampleTheory.modqWn
#print axioms Hayashi.LargeSampleTheory.modqCm
#print axioms Hayashi.LargeSampleTheory.modqBn
#print axioms Hayashi.LargeSampleTheory.modqE
#print axioms Hayashi.LargeSampleTheory.modq_plim_Bn
#print axioms Hayashi.LargeSampleTheory.modq_measurable_Bn
#print axioms Hayashi.LargeSampleTheory.modq_clt_B
#print axioms Hayashi.LargeSampleTheory.modq_plim_E
#print axioms Hayashi.LargeSampleTheory.modq_plim_T2
#print axioms Hayashi.LargeSampleTheory.modq_plim_d
#print axioms Hayashi.LargeSampleTheory.modq_isOpOne_d
#print axioms Hayashi.LargeSampleTheory.modq_plim_T3
#print axioms Hayashi.LargeSampleTheory.modq_decomp
#print axioms Hayashi.LargeSampleTheory.prop_2_10_gamma
#print axioms Hayashi.LargeSampleTheory.modq_plim_gamma0
#print axioms Hayashi.LargeSampleTheory.modq_psd
#print axioms Hayashi.LargeSampleTheory.modq_psd_one
#print axioms Hayashi.LargeSampleTheory.prop_2_10_rho
#print axioms Hayashi.LargeSampleTheory.modqMuHat
#print axioms Hayashi.LargeSampleTheory.modqPhiHat
#print axioms Hayashi.LargeSampleTheory.modq_muHat_eq
#print axioms Hayashi.LargeSampleTheory.modq_plim_muHat
#print axioms Hayashi.LargeSampleTheory.eq_2_10_19
#print axioms Hayashi.LargeSampleTheory.modq_measurable_phiHat
#print axioms Hayashi.LargeSampleTheory.modq_measurable_rhoRes
#print axioms Hayashi.LargeSampleTheory.eq_2_10_20
#print axioms Hayashi.LargeSampleTheory.modq_phi_singular
#print axioms Hayashi.LargeSampleTheory.meanZ
#print axioms Hayashi.LargeSampleTheory.meanX
#print axioms Hayashi.LargeSampleTheory.gammaMean
#print axioms Hayashi.LargeSampleTheory.rhoMeanVec
#print axioms Hayashi.LargeSampleTheory.modq_mean_err
#print axioms Hayashi.LargeSampleTheory.modq_mean_res
#print axioms Hayashi.LargeSampleTheory.modq_mean_hyp
#print axioms Hayashi.LargeSampleTheory.modq_mean_phi
#print axioms Hayashi.LargeSampleTheory.prop_2_9_rho_mean
#print axioms Hayashi.LargeSampleTheory.eq_2_10_4_mean
#print axioms Hayashi.LargeSampleTheory.modq_instance
#print axioms Hayashi.LargeSampleTheory.lagY
#print axioms Hayashi.LargeSampleTheory.lagX
#print axioms Hayashi.LargeSampleTheory.lagF
#print axioms Hayashi.LargeSampleTheory.modq_phi_singular_instance
#print axioms Hayashi.LargeSampleTheory.remhEta
#print axioms Hayashi.LargeSampleTheory.eq_2_11_1
#print axioms Hayashi.LargeSampleTheory.remh_eta_mds
#print axioms Hayashi.LargeSampleTheory.eq_2_11_2
#print axioms Hayashi.LargeSampleTheory.eq_2_11_3
#print axioms Hayashi.LargeSampleTheory.eq_2_11_6
#print axioms Hayashi.LargeSampleTheory.eq_2_11_7
#print axioms Hayashi.LargeSampleTheory.remh_implication_1
#print axioms Hayashi.LargeSampleTheory.review_2_11_2
#print axioms Hayashi.LargeSampleTheory.timeX
#print axioms Hayashi.LargeSampleTheory.timeU
#print axioms Hayashi.LargeSampleTheory.timeQ
#print axioms Hayashi.LargeSampleTheory.time_U_mul_w
#print axioms Hayashi.LargeSampleTheory.time_XtX
#print axioms Hayashi.LargeSampleTheory.time_Xte
#print axioms Hayashi.LargeSampleTheory.time_det_Q
#print axioms Hayashi.LargeSampleTheory.timeY
#print axioms Hayashi.LargeSampleTheory.time_y_eq
#print axioms Hayashi.LargeSampleTheory.time_det_U
#print axioms Hayashi.LargeSampleTheory.time_det_XtX
#print axioms Hayashi.LargeSampleTheory.eq_2_12_7
#print axioms Hayashi.LargeSampleTheory.time_Q_posDef
#print axioms Hayashi.LargeSampleTheory.timeB
#print axioms Hayashi.LargeSampleTheory.timeScaled
#print axioms Hayashi.LargeSampleTheory.time_plim_Qinv
#print axioms Hayashi.LargeSampleTheory.time_measurable_scaled
#print axioms Hayashi.LargeSampleTheory.prop_2_11
#print axioms Hayashi.LargeSampleTheory.time_review_2_12_2
#print axioms Hayashi.LargeSampleTheory.time_ssr
#print axioms Hayashi.LargeSampleTheory.time_tendsto_n_div
#print axioms Hayashi.LargeSampleTheory.time_review_2_12_1
#print axioms Hayashi.LargeSampleTheory.time_U_pos
#print axioms Hayashi.LargeSampleTheory.time_U_inv
#print axioms Hayashi.LargeSampleTheory.time_t_eq
#print axioms Hayashi.LargeSampleTheory.time_continuous_ols
#print axioms Hayashi.LargeSampleTheory.time_measurable_t
#print axioms Hayashi.LargeSampleTheory.time_t_clt
#print axioms Hayashi.LargeSampleTheory.exercise_2_3
#print axioms Hayashi.LargeSampleTheory.exercise_2_10_c
#print axioms Hayashi.LargeSampleTheory.exMA2
#print axioms Hayashi.LargeSampleTheory.ex_integral_mul_coord
#print axioms Hayashi.LargeSampleTheory.exercise_2_10_c_printed_false
#print axioms Hayashi.LargeSampleTheory.ma2
#print axioms Hayashi.LargeSampleTheory.exb_cross
#print axioms Hayashi.LargeSampleTheory.exb_ma2_mean
#print axioms Hayashi.LargeSampleTheory.exb_ma2_cross
#print axioms Hayashi.LargeSampleTheory.exb_ma2_memLp
#print axioms Hayashi.LargeSampleTheory.exercise_2_10_a
#print axioms Hayashi.LargeSampleTheory.exb_sum_shift
#print axioms Hayashi.LargeSampleTheory.exb_ma2_sum
#print axioms Hayashi.LargeSampleTheory.exercise_2_10_d
#print axioms Hayashi.LargeSampleTheory.exercise_2_10_d_avar
#print axioms Hayashi.LargeSampleTheory.exb_nonneg_of_plim
#print axioms Hayashi.LargeSampleTheory.exb_psd_of_plim
#print axioms Hayashi.LargeSampleTheory.exb_XtWX
#print axioms Hayashi.LargeSampleTheory.exercise_2_7
#print axioms Hayashi.LargeSampleTheory.exercise_2_7_S
#print axioms Hayashi.LargeSampleTheory.exb_sxx_transpose
#print axioms Hayashi.LargeSampleTheory.exercise_2_5_identity
#print axioms Hayashi.LargeSampleTheory.exercise_2_5_event
#print axioms Hayashi.LargeSampleTheory.exb_measurable_ssr
#print axioms Hayashi.LargeSampleTheory.exb_measurable_stat
#print axioms Hayashi.LargeSampleTheory.exb_ssr_eq_F
#print axioms Hayashi.LargeSampleTheory.exercise_2_5
#print axioms Hayashi.LargeSampleTheory.review_2_1_5
#print axioms Hayashi.LargeSampleTheory.review_2_3_1
#print axioms Hayashi.LargeSampleTheory.review_2_8_1
#print axioms Hayashi.LargeSampleTheory.review_2_3_2_b
#print axioms Hayashi.LargeSampleTheory.review_2_3_3
#print axioms Hayashi.LargeSampleTheory.review_2_6_2
#print axioms Hayashi.LargeSampleTheory.review_2_2_4_mds
#print axioms Hayashi.LargeSampleTheory.review_2_2_4_not_stationary
#print axioms Hayashi.LargeSampleTheory.alphaTilde
#print axioms Hayashi.LargeSampleTheory.alphaHat
#print axioms Hayashi.LargeSampleTheory.wls_mulVecE_sub
#print axioms Hayashi.LargeSampleTheory.exercise_2_6_b
#print axioms Hayashi.LargeSampleTheory.wls_ergmean
#print axioms Hayashi.LargeSampleTheory.wls_coord
#print axioms Hayashi.LargeSampleTheory.wls_plim_szz
#print axioms Hayashi.LargeSampleTheory.exercise_2_6_d
#print axioms Hayashi.LargeSampleTheory.exercise_2_6_c
#print axioms Hayashi.LargeSampleTheory.exercise_2_6_a
#print axioms Hayashi.LargeSampleTheory.exercise_2_6
#print axioms Hayashi.LargeSampleTheory.eq_2_3_2
#print axioms Hayashi.LargeSampleTheory.eq_2_3_3
#print axioms Hayashi.LargeSampleTheory.eq_2_4_6
#print axioms Hayashi.LargeSampleTheory.eq_2_4_wald_local
#print axioms Hayashi.LargeSampleTheory.rqb_integral_inner
#print axioms Hayashi.LargeSampleTheory.review_2_9_4_a
#print axioms Hayashi.LargeSampleTheory.review_2_9_4_b
#print axioms Hayashi.LargeSampleTheory.rqb_div_sqrt
#print axioms Hayashi.LargeSampleTheory.review_2_12_2_t
#print axioms Hayashi.LargeSampleTheory.rqb_dataX_fromCols
#print axioms Hayashi.LargeSampleTheory.rqb_nR2_eq
#print axioms Hayashi.LargeSampleTheory.rqb_measurable_rsq
#print axioms Hayashi.LargeSampleTheory.review_2_6_5
