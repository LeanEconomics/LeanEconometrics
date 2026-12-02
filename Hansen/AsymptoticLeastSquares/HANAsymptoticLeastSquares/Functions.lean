/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HANAsymptoticLeastSquares.AlternativeHC
import EMFAsymptotics.DeltaMethod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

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
