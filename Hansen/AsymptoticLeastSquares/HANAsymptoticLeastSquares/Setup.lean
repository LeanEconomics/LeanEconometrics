/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HAYLargeSampleTheory.Projection
import HAYLargeSampleTheory.Instance
import HAYLargeSampleTheory.EstimatingS
import EMFAsymptotics.LLN
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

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
