/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import EMFAsymptotics.Slutsky
import EMFAsymptotics.LLN
import EMFErgodicStationary.ErgodicTheorem
import EMFErgodicStationary.MDSCLT
import Mathlib.Analysis.Matrix.MeasurableSpace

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
