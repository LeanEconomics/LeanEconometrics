/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.Setup
import HAYLargeSampleTheory.OLSAsymptotics
import EMFAsymptotics.StochasticOrder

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
